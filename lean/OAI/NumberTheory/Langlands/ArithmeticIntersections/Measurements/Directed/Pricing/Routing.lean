module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.JobsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BatchStructural
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Coherence

/-!
# Job simulation under rewiring

Panel testers fan out over the ports. Reordering the factors gives
a correspondence of testers, with the offers matching up to the
associated deck Links.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] (w : World I C H)

structure Matching (P Q : Ports C) (e : ∀ i, IsoA (cable w.t P i) (cable w.t Q i)) : Prop where
  fwd {d L} {x : Probe H d L (cable w.t P)} (p : Panel w.t w.k P x) :
    ∃ y, Panel w.t w.k Q y ∧ x.Twin w (fun i => (e i).hom) y
  back {d L} {y : Probe H d L (cable w.t Q)} (p : Panel w.t w.k Q y) :
    ∃ x, Panel w.t w.k P x ∧ x.Twin w (fun i => (e i).hom) y

namespace Matching

lemma refl (P : Ports C) : Matching w P P (fun _ => .refl _) where
  fwd p := ⟨_,p,p.legal.same⟩
  back p := ⟨_,p,p.legal.same⟩

variable {w} {P Q A B : Ports C} {e : ∀ i, IsoA (cable w.t P i) (cable w.t Q i)}

lemma symm (h : Matching w P Q e) :
    Matching w Q P (fun i => (e i).symm) where
  fwd p := let ⟨_,q,t⟩ := h.back p; ⟨_,q,t.symm⟩
  back p := let ⟨_,q,t⟩ := h.fwd p; ⟨_,q,t.symm⟩

lemma trans {f} (h : Matching w P Q e) (k : Matching w Q A f) :
    Matching w P A (fun i => (e i).trans (f i)) where
  fwd p :=
    let ⟨_,q,t⟩ := h.fwd p
    let ⟨_,a,u⟩ := k.fwd q
    ⟨_,a,t.trans u⟩
  back p :=
    let ⟨_,q,t⟩ := k.back p
    let ⟨_,a,u⟩ := h.back q
    ⟨_,a,u.trans t⟩

lemma tensor {f} (h : Matching w P Q e) (k : Matching w A B f) :
    Matching w (P ⊗ₚ A) (Q ⊗ₚ B) (fun i => (e i).tensor (f i)) where
  fwd p := by
    obtain ⟨_,_,l,r,rfl⟩ := p.as_pair
    obtain ⟨_,q,t⟩ := h.fwd l
    obtain ⟨_,b,u⟩ := k.fwd r
    exact ⟨_,q.pair b,t.pair u⟩
  back p := by
    obtain ⟨_,_,l,r,rfl⟩ := p.as_pair
    obtain ⟨_,q,t⟩ := h.back l
    obtain ⟨_,b,u⟩ := k.back r
    exact ⟨_,q.pair b,t.pair u⟩

variable (w P Q A)

lemma assoc :
    Matching w ((P ⊗ₚ Q) ⊗ₚ A) (P ⊗ₚ Q ⊗ₚ A) (fun _ => tAssoc ..) where
  fwd p := by
    obtain ⟨_,_,l,c,rfl⟩ := p.as_pair
    obtain ⟨_,_,a,b,rfl⟩ := l.as_pair
    exact ⟨_,a.pair (b.pair c),Probe.twin_assoc a.legal b.legal c.legal⟩
  back p := by
    obtain ⟨_,_,a,r,rfl⟩ := p.as_pair
    obtain ⟨_,_,b,c,rfl⟩ := r.as_pair
    exact ⟨_,(a.pair b).pair c,Probe.twin_assoc a.legal b.legal c.legal⟩

lemma braid :
    Matching w (P ⊗ₚ Q) (Q ⊗ₚ P) (fun _ => tBraid ..) where
  fwd p := by
    obtain ⟨_,_,a,b,rfl⟩ := p.as_pair
    exact ⟨_,b.pair a,Probe.twin_braid a.legal b.legal⟩
  back p := by
    obtain ⟨_,_,b,a,rfl⟩ := p.as_pair
    exact ⟨_,a.pair b,Probe.twin_braid a.legal b.legal⟩

lemma lunit :
    Matching w (.one ⊗ₚ P) P (fun _ => tLUnit _) where
  fwd p := by
    obtain ⟨_,_,a,b,rfl⟩ := p.as_pair
    rw [a.as_one]
    exact ⟨_,b,Probe.twin_lunit b.legal⟩
  back p := ⟨_,Panel.one.pair p,Probe.twin_lunit p.legal⟩

lemma runit :
    Matching w (P ⊗ₚ .one) P (fun _ => tRUnit _) where
  fwd p := by
    obtain ⟨_,_,a,b,rfl⟩ := p.as_pair
    rw [b.as_one]
    exact ⟨_,a,Probe.twin_runit a.legal⟩
  back p := ⟨_,p.pair Panel.one,Probe.twin_runit p.legal⟩

end Matching

lemma matching {P Q : Ports C} {e} (h : Rewire P Q e) :
    Matching w P Q (fun i => batchIso P Q (phase w.t i) fun _ => e) := by
  induction h with
  | refl => simp only [batchIso_refl]; exact .refl ..
  | symm _ ih => simp only [batchIso_symm]; exact ih.symm
  | trans _ _ h k => simp only [batchIso_trans]; exact h.trans k
  | tensor _ _ h k => simp only [batchIso_tensor]; exact h.tensor k
  | assoc => simp only [batchIso_assoc]; exact .assoc ..
  | braid => simp only [batchIso_braid]; exact .braid ..
  | lunit => simp only [batchIso_lunit]; exact .lunit ..
  | runit => simp only [batchIso_runit]; exact .runit ..

public theorem routes : Routes w := by
  intro P P' Q Q' a b A B L _ f f' comm
  rintro S _ ⟨x,y,h,k,rfl⟩
  obtain ⟨x',h',t⟩ := (matching w A).fwd h
  obtain ⟨y',k',u⟩ := (matching w B).fwd k
  refine ⟨_,parcel_permits f' h' k',?_⟩
  apply (t.pull _).attach (u.pull _)
  refine .of_forall fun i l => ?_
  change batch P Q _ (fun j => f (l.2 j)) ≫ₐ batch Q Q' _ (fun _ => b.hom) =
    batch P P' _ (fun _ => a.hom) ≫ₐ batch P' Q' _ (fun j => f' (l.2 j))
  rw [← batch_seq, ← batch_seq]
  exact congrArg _ (funext fun _ => comm _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
