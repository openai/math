module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSplit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Beam
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint

/-!
# Proper triangle with support
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function
set_option autoImplicit false

namespace Sh

open NumberTheory.Langlands

variable {X Y U : Spc} {f : X ⟶ Y} {A : Sh etale X}

/-- Image at a geometric point vanishes if all stalks above it vanish. -/
lemma BC.blank (h : A.BC f) (q : etale.Pt Y)
    (v : ∀ p : etale.Pt X, ptMap f p.loc = q.loc → Subsingleton (A.pt p)) (k : ℕ) :
    Subsingleton ((A.image f k).pt q) := by
  have z : (A.pull (pb.fst f q.x)).Blank := fun p => v (p.map _) (by
    rw [Pt.loc_map, (pb.isPullback f q.x).pt_comm]
    exact (q.loc_eq _).symm)
  have := z.H k
  exact (h q k).injective.subsingleton

private lemma map_inj (f : X ⟶ Y) [Mono f] :
    Injective (fun p : etale.Pt X => p.map f) := by
  rintro ⟨r,x⟩ ⟨t,y⟩ e
  obtain ⟨rfl,he⟩ := Pt.mk.inj e
  obtain rfl : x = y := (cancel_mono f).mp (eq_of_heq he)
  rfl

variable [IntegralBC] {i : U ⟶ X}
variable (hf : Proper f) (hj : Immersion (i ≫ f)) (h : A.BC f)
variable (s : ∀ p, (¬ ∃ r, Pt.map r i = p) → Subsingleton (A.pt p))
include hj h s

omit [IntegralBC] in
lemma triangle_off (k : ℕ) (q : etale.Pt Y) (hq : ¬ ∃ r, Pt.map r (i ≫ f) = q) :
    Subsingleton ((A.image f k).pt q) := by
  refine h.blank q (fun p e => s p ?_) k
  rintro ⟨r,rfl⟩
  refine hq (etale.lift_lft (lft_immersion hj) q ⟨r.loc, ?_⟩)
  rw [← e, Pt.loc_map, ptMap_comp]

include hf

lemma triangle_fiber (r : etale.Pt U) (k : ℕ) :
    Bijective (A.fiberTo f (r.map (i ≫ f)) (r.x ≫ i) (𝟙 _) rfl k) := by
  let u := r.x ≫ i ≫ f
  have := hj.mono
  have sq := pb.isPullback f u
  have base := hf.base sq
  have : IsScheme (etale.space r.probe) := by change IsScheme (spec _); infer_instance
  have := base.finiteType.locallyFiniteType.representable.scheme
  let t := pb.lift (r.x ≫ i) (𝟙 _) (show _ ≫ f = _ ≫ u from rfl)
  have ht : ClosedImm t := closed_section base.separated rfl
  have := ht.mono
  change Bijective (((A.pull (pb.fst f u)).pullH t k) ∘ A.fiber f (r.map (i ≫ f)) k)
  refine Bijective.comp (IntegralBC.pullH (B := A.pull (pb.fst f u))
    ht.finiteMap.integralMap (map_inj _) ?_ k) (h _ k)
  intro p hp
  refine s (p.map (pb.fst f u)) ?_
  rintro ⟨q,e⟩
  let p' := p.map (pb.snd f u)
  have : p'.map r.x = q := by
    apply map_inj (i ≫ f)
    change p.map (pb.snd f u ≫ u) = (q.map i).map f
    rw [e, ← sq.w]
    rfl
  subst q
  refine hp ⟨p',?_⟩
  exact congrArg (Pt.mk _) (pb.hom_ext (eq_of_heq (Pt.mk.inj e).2) rfl)

lemma triangle_review : ((A.review f).pull i).Bijective := by
  intro r
  let p := r.map i
  let c := fun x => (A.pull p.x).enter (A.probeSec p x)
  have hc : Injective c := by
    intro x y e
    have := (A.pull p.x).enter_bijective.injective e
    have h' := congrArg (·.val ⟨p.probe,𝟙 _⟩) this
    rw [A.probeSec_id,A.probeSec_id] at h'
    exact h'
  have w : Bijective (fun x => c ((A.review f).pt p x)) := by
    unfold c
    simp_rw [A.review_fiberTo]
    exact triangle_fiber hf hj h s r 0
  refine ⟨fun _ _ e => w.injective (congrArg c e), ?_⟩
  intro y
  obtain ⟨x,hx⟩ := w.surjective (c y)
  exact ⟨x,hc hx⟩

lemma triangle_higher (k : ℕ) (q : etale.Pt Y) :
    Subsingleton ((A.image f (k+1)).pt q) := by
  by_cases e : ∃ r, Pt.map r (i ≫ f) = q
  · obtain ⟨r,rfl⟩ := e
    have := (A.pull (r.x ≫ i)).split_vanish ⟨r.probe,𝟙 _⟩ (fun N => ⟨N.t,rfl,N.w⟩) k
    exact (triangle_fiber hf hj h s r _).injective.subsingleton
  · exact triangle_off hj h s _ q e

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
