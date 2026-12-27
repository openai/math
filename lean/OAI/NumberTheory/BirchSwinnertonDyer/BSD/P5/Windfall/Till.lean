module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScaleVP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Toll

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Cache
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Booth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Ward.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Affordable

/-!
# Paying in cash

Integers of subquadratic log size are still tolls on the loose budget.
They respect all wards at the sharp budget. And the nonzero ones act
invertibly at the sharp price (subject, if counting denominators,
to a caching condition).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory BSD.Bound Log

variable {α : Type} {b : Budget α}

section

variable {R : Type*} [Ring R] [Algebra ℚ R] {L : Plot R} {S : α → Subring R}
  [∀ i, HoldsScalars ℚ (S i)]

-- Adapted from [ReciprocalProof.pay](../../P4/PinInversion.lean) for a general rational family.
@[expose] def ration (r : α → ℚ) (t : L.Tame b (fun i => algebraMap ℚ _ (r i))) :
    CatCenter (VP L b S) where
  app X :=
    ⟨fun i => r i • 𝟙 _,
     fun i => Proj.Hom.over_smul (X.over i).id _, by
       change VP.Good X X (fun i => r i • 𝟙 _)
       intro p q hp hq
       have hf := X.compare hp hq
       refine ⟨hf.row, hf.col, ?_⟩
       refine ((t.comp Sigma.fst).mul hf.tame).congr fun i => ?_
       rw [present, present, Presentation.encode_smul, Matrix.smul_apply, Algebra.smul_def]⟩
  naturality := by
    intro X Y f
    refine VP.Hom.ext fun i => ?_
    simp

@[simp]
lemma raw_ration (r : α → ℚ) (t : L.Tame b (fun i => algebraMap ℚ _ (r i))) (X : VP L b S) (i : α) :
    ((ration r t).app X).raw i = r i • 𝟙 _ := rfl

lemma ration_unit (r : α → ℚ) (t : L.Tame b (fun i => algebraMap ℚ _ (r i))) (h : ∀ i, r i ≠ 0)
    (u : L.Tame b (fun i => algebraMap ℚ _ ((r i)⁻¹))) :
    IsUnit (ration r t : CatCenter (VP L b S)) := by
  refine .of_mul_eq_one (ration (fun i => (r i)⁻¹) u) ?_
  refine CatCenter.ext _ _ fun X => ?_
  rw [CatCenter.mul_app]
  refine VP.Hom.ext fun i => ?_
  simp [smul_smul, h]

lemma ration_iso (r : α → ℚ) (t : L.Tame b (fun i => algebraMap ℚ _ (r i))) (h : ∀ i, r i ≠ 0)
    (u : L.Tame b (fun i => algebraMap ℚ _ ((r i)⁻¹))) (x : P2.Obj (VP L b S)) :
    IsIso ((ration r t).onObj.app x) :=
  CatCenter.Invertible.isIso ⟨𝟙 x, Category.comp_id _, Category.id_comp _⟩
    ((ration_unit r t h u).map CatCenter.onObj)

end

open P2 P4

/-- Subquadratic toll on the loose budget. -/
@[expose] def toll (b : Budget α) (z : α → ℤ)
    (hz : Subquad b.u (fun i => ell (z i))) : Toll b.loose :=
  ⟨z, b.loose_light.scaledModerate_iff.mpr (by rw [Budget.loose_u]; exact hz.poly)⟩

instance (R : Realization) (s : Set ℝ) : HoldsScalars ℚ (patch R s) :=
  ⟨patch_algebraMap R s⟩

namespace Ward

/-- Central action in both pricing systems. -/
lemma match_center {W : Store} {a : Obj W.O} (x : Ward W a)
    {n : CatCenter W.O} {m : CatCenter W.S} {k : CatCenter W.T}
    (p : n.Pairs k W.rinse) (q : m.Pairs k W.relax) :
    x.Match x (n.onObj.app a) (m.onObj.app x.rep) := by
  rw [match_iff, p.onObj, q.onObj]
  exact (k.onObj.naturality x.iso.hom).symm

end Ward

variable {I : Type} {R : Realization} [R.World] {B : α → AxBlock ℝ I}
  {cash : Bool}
variable {a : Obj (House R b.loose B)} (x : Ward (booth R b B cash) a)
variable (z : α → ℤ) (hz : Subquad b.u (fun i => ell (z i)))

/-- Sharp companion of `toll`. -/
@[expose] def rationToll (R : Realization) [R.World] (B : α → AxBlock ℝ I) (cash : Bool) :
    CatCenter (Shed R b B cash) :=
  ration (fun i => z i) (by simpa using fund_intCast_tame R cash hz)

lemma rationToll_iso (hn : ∀ i, z i ≠ 0) (hk : cash = true → Cached b.u z)
    (y : Obj (Shed R b B cash)) :
    IsIso ((rationToll z hz R B cash).onObj.app y) :=
  ration_iso _ _ (fun i => by exact_mod_cast hn i) (fund_inv_tame R cash hk) y

-- Here is the toll_vp calculation in our case
-- (not importing the PinInversion stack).
private lemma pairs (R : Realization) [R.World] (B : α → AxBlock ℝ I) (cash : Bool)
    (n : Toll b.loose) :
    n.center.Pairs n.center (step R b.loose B cash) := by
  intro X
  refine VP.Hom.ext fun i => ?_
  simp [step]

lemma Ward.match_toll :
    x.Match x ((toll b z hz).center.onObj.app a)
      ((rationToll z hz R B cash).onObj.app x.rep) := by
  refine x.match_center (pairs R B cash _) ?_
  intro X
  refine VP.Hom.ext fun i => ?_
  exact Int.cast_smul_eq_zsmul ℚ (z i) (𝟙 (X.raw i))

lemma Ward.paid_toll : x.Paid x ((toll b z hz).center.onObj.app a) :=
  (x.match_toll z hz).paid

lemma Ward.psm_toll (hn : ∀ i, z i ≠ 0) (hk : cash = true → Cached b.u z) :
    x.PSM x ((toll b z hz).center.onObj.app a) := by
  have := rationToll_iso z hz hn hk x.rep
  exact (x.match_toll z hz).psm (by infer_instance)

lemma Ward.pse_toll (hn : ∀ i, z i ≠ 0) (hk : cash = true → Cached b.u z) :
    x.PSE x ((toll b z hz).center.onObj.app a) := by
  have := rationToll_iso z hz hn hk x.rep
  exact (x.match_toll z hz).pse (by infer_instance)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
