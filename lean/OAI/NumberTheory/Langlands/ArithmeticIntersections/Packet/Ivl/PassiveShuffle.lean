module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
public import OAI.NumberTheory.Langlands.CutLimit

/-!
# Passive cylinder transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Ivl

open _root_.Filter Topology

section Limits

variable {S : Space} {I J : Ivl S} {x y z : Cut S}

lemma dist_cyl (hx : I.Has x) (hy : I.Has y) (b : J.Bare) (d : Apart J I)
    (dx : Apart J x) (dy : Apart J y) :
    dist (I.cyl J x) (I.cyl J y) = dist x y * J.rk := by
  rw [Cut.dist_eq_gap,Cut.dist_eq_gap,gap_cyl hx hy b d dx dy,gap_cyl hy hx b d dy dx,add_mul]

variable {ι : Type*}

lemma tendsto_cyl (hx : I.Has x) (b : J.Bare) (d : Apart J I) (dx : Apart J x)
    {l : Filter ι} {f : ι → Cut S} (t : Tendsto f l (𝓝 x))
    (h : ∀ᶠ i in l, I.Has (f i) ∧ Apart J (f i)) :
    Tendsto (fun i => I.cyl J (f i)) l (𝓝 (I.cyl J x)) := by
  rw [tendsto_iff_dist_tendsto_zero] at t ⊢
  rw [← zero_mul J.rk]
  exact (t.mul_const _).congr' (h.mono fun _ a => (dist_cyl a.1 hx b d a.2 dx).symm)

lemma cyl_span_le {f : ι → Cut S} (e : x = I.lo ⊔ Cut.span f)
    (h : ∀ i, I.Has (f i)) (b : J.Bare) (d : Apart J I) (df : ∀ i, Apart J (f i)) (dx : Apart J x)
    (lo : (I ⊗ᵥ J).lo ≤ z) (fz : ∀ i, I.cyl J (f i) ≤ z) :
    I.cyl J x ≤ z := by
  classical
  subst x
  have hx : I.Has (I.lo ⊔ Cut.span f) :=
    ⟨le_sup_left,sup_le I.le (Cut.span_le fun i => (h i).2)⟩
  have t := Cut.tendsto_span (f := f) ⟨I.hi,by rintro _ ⟨i,rfl⟩; exact (h i).2⟩
  have fin (s : Finset ι) :
      (I.Has (I.lo ⊔ s.sup f) ∧ Apart J (I.lo ⊔ s.sup f)) ∧ I.cyl J (I.lo ⊔ s.sup f) ≤ z := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty,sup_bot_eq,cyl_lo]
      exact ⟨⟨I.has_lo,d.loK⟩,lo⟩
    | @insert i s _ ih =>
      rw [Finset.sup_insert,sup_left_comm,cyl_sup _ b (df i) ih.1.2]
      exact ⟨⟨(h i).sup ih.1.1,(df i).supK ih.1.2⟩,sup_le (fz i) ih.2⟩
  exact le_of_tendsto (tendsto_cyl hx b d dx (tendsto_const_nhds.sup_nhds t)
    (.of_forall fun s => (fin s).1)) (.of_forall fun s => (fin s).2)

end Limits

variable {R : Type} [CommRing R] [LinearOrder R] {S : RawSpace R}
variable {I J K : Ivl S} {x y z : Cut S}

lemma cyl_shuffle (hx : I.Has x) (bj : J.Bare) (bk : K.Bare)
    (dj : Apart J (I,x)) (dk : Apart K (I,x)) (d : Apart J K) :
    (I ⊗ᵥ J).cyl K (I.cyl J x) = (I ⊗ᵥ K).cyl J (I.cyl K x) := by
  rw [cyl_cyl hx bj bk dj.fst dk.fst dj.snd dk.snd d,
    cyl_cyl hx bk bj dk.fst dj.fst dk.snd dj.snd d.symm,tensor_comm]

lemma rect_shuffle (hx : I.Has x) (hy : J.Has y) (bj : J.Bare) (bk : K.Bare)
    (d : Apart (I,x) (J,y)) (di : Apart K (I,x)) (dj : Apart K (J,y)) :
    (I ⊗ᵥ J).cyl K (I.rect J x y) =
    (I ⊗ᵥ K).rect J (I.cyl K x) y := by
  have di := di.symm.prod di.symm.hiK
  have dj := dj.symm.prod dj.symm.hiK
  unfold cyl
  rw [rect_assoc hx hy K.has_hi bj bk d di dj,
    rect_assoc hx K.has_hi hy bk bj di d dj.symm,rect_comm J K,tensor_comm]

variable {I' : Ivl S}

/-- Cylinder takes along a filled subspace of a quotient. -/
lemma IsQuot.fill_cyl (q : I'.IsQuot I) (hx : I.Has x) (bk : K.Bare)
    (di : Apart K I) (di' : Apart K I') (dx : Apart K x) :
    I.cyl K x ⊔ (I' ⊗ᵥ K).lo = I'.cyl K (x ⊔ I'.lo) := by
  have e := q.fwd.hom_step.rel.image_wk hx bk di di'
    (di.identK.seqK di'.identK) dx
  rwa [q.fwd.image_step hx,q.fwd.wk_step bk,
    (q.fwd.tensor (.refl _)).image_step (hx.cyl _)] at e

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
