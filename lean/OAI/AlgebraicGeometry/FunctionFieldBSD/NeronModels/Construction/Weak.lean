module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Vertical
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Open
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.SmoothVertical
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Frac
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise

/-! Weak Néron property of the smooth locus of a proper model
with smooth total space. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open IsLocalRing

variable {B : Base} {A : AGp (Sp B.K)} {X S : SFT B.X}

def Weak (X : SFT B.X) : Prop :=
  ∀ {R F : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    {s : B.X.pt R} {t : B.X.pt F}
    (_ : MaximalExact s) (h : s.map (algebraMap R F) = t),
    Function.Surjective (mv _ h : X.pt s → X.pt t)

lemma weak_sm [IsProper X.π] [Smooth (X.π ≫ B.π)] : Weak (sm X) := by
  intro R F _ _ _ _ _ _ s t he h y
  let x := (inc X).pt y
  obtain ⟨z,hz,e⟩ := (X.π.existsUnique_val s x.val (x.property.trans h.symm)).exists
  obtain ⟨w,hw⟩ := lift_inc (X := X) ⟨z,hz⟩
    (smoothVertical B X.π z (by rwa [hz]) ((X.π ≫ B.π).smoothAt _))
  refine ⟨w,Subtype.ext ((inc X).hom.pt_injective ?_)⟩
  change ((inc X).pt _).val = x.val
  rw [pt_mv, hw]
  exact e

variable {v : B.V}

lemma Over.maximal_iff {R : Type} [CommRing R] [IsLocalRing R]
    {s : B.X.pt R} (hs : Over v s) :
    MaximalExact s ↔ maximalIdeal _ = Ideal.span {hs.par} := by
  have e : MaximalExact s ↔ (maximalIdeal _).map hs.hom = maximalIdeal R := by
    suffices ∀ x (h : s.support = x),
        MaximalExact s ↔ (maximalIdeal _).map (s.evalOs' x h) = maximalIdeal R from
      this _ hs
    rintro _ rfl; rfl
  rw [e, ← v.span_uniformizer, Ideal.map_span, Set.image_singleton]
  exact eq_comm

lemma horiz_dvr {R F : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    {s : B.X.pt R} {t : B.X.pt F}
    (he : MaximalExact s) (h : s.map (algebraMap R F) = t) :
    Horiz t := by
  subst t
  rcases horiz_or_over s with h|⟨v,hs⟩
  · exact h.map _
  rw [hs.horiz_map_iff, isUnit_iff_ne_zero,
    map_ne_zero_iff _ (IsFractionRing.injective ..)]
  intro e
  exact IsDiscreteValuationRing.not_isField R
    (isField_iff_maximalIdeal_eq.mpr (by rw [hs.maximal_iff.mp he,e]; simp))

lemma Weak.reg [Smooth S.π] (w : Weak X) (f : Hor S X)
    {z : S.X} (t : FibTop S.π z) (hz : S.π z = v.x) : f.Reg z := by
  have := t.dvr hz
  have u := (osDense z).frac
  obtain ⟨x,e⟩ := w ((overOs hz).maximal_iff.mpr (t.span hz)) rfl
    (f.value (osPt z) _ u)
  exact ⟨x, f.match_of_field _ _ _ (IsFractionRing.injective ..) u e.symm⟩

lemma Weak.hit (w : Weak X) (m : Model A X) (v : B.V) : ∃ x, X.π x = v.x := by
  have he : MaximalExact v.localPt := by
    change MaximalExact (B.X.ptOs v.x)
    rw [← (B.X.ptOs v.x).map_id]
    exact maximalExact_of_ptOs _ _ (by simp)
  obtain ⟨x,_⟩ := w he v.localPt_incl ((m.rd (horiz_eta B)).symm 0)
  exact ⟨loc x,(base_loc x).trans (Scheme.pt.support_ptOs ..)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
