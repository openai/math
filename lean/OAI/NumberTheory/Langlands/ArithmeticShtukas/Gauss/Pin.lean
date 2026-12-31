module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.VocalRoom
public import OAI.CategoryTheory.Langlands.MC.Tablet
public import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Sail.Mark
import OAI.NumberTheory.Langlands.CForm.PeepChip
import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# The Mist flag of a Vocal beam
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands

open _root_.MeasureTheory
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}


section

omit [LocalCore C] [SemTensor C] [TailTensor C]

lemma tablet_chip {X : FB C} {h : ℝ} (hh : 0 ≤ h) (S : Sb (gen _ X)) :
    (MC.tablet (genRed h S)).val =
      CForm.chip (0 : MC X).val S h := by
  change (shift (MC.embed _) h).val = _
  rw [← show ∀ x : BL X, MC.embed (shift x h) = shift (MC.embed x) h from
    fun x => LForm.Chart.embed_shift _ x h, MC.val_embed, EBT.Cell.val_zero,
    CForm.chip_base S hh]
  rfl

end

variable [BT.AptAPI.{0}] [VelocityKit.{0}]
variable {V : Vocal R G} {A : Lab K}

lemma peep_vocal (good : V.Good) (b : RayBeam (State G A))
    {h t k : ℝ} (hh : 0 ≤ h) (ht : 0 < t) :
    peep 0 (fun s => V.draw (b.point s)) k h 0 t ≤
      MC.tablet (genRed h ((V.score b.dir).ge k)) := by
  have a := good.advance b.dir 0 t
  rw [b.dir_ray ht.le, good.cold] at a
  erw [peep, see, ← EBT.Cell.val_le, tablet_chip hh, EBT.Cell.val_sup, EBT.Cell.val_inf,
    EBT.Cell.val_shift, EBT.Cell.val_shift, ← a]
  exact CForm.peep_chip _ hh ht (Score.gt_le_ge ..)

lemma ge_vocal (good : V.Good) {b : RayBeam (State G A)}
    (unit : b.variance = 1) (k : ℝ) :
    rk ((V.score b.dir).ge k) = chance k := by
  have law : (V.score b.dir).law = bell 1 := by rw [good.law, b.speed, unit, bell, one_pow]
  have : NullSingletonClass (bell 1) := ⟨bell_no_atom⟩
  rw [← Score.law_real_Ici, law, measureReal_def, ← measure_congr Ioi_ae_eq_Ici]
  rfl

lemma ge_vocal_scale (good : V.Good) (b : RayBeam (State G A))
    {σ : ℝ} (hσ : 0 < σ) (f : ℝ) :
    (V.score (b.scale σ⁻¹).dir).ge (f/σ) = (V.score b.dir).ge f := by
  rw [good.score_scale, abs_of_pos (inv_pos.mpr hσ), Score2.toScore_scale,
    Score.ge_scale _ (inv_pos.mpr hσ), div_inv_eq_mul, div_mul_cancel₀ _ hσ.ne']

omit [GenericKit] [BT.AptAPI] [VelocityKit] in
lemma beam_sail {X : Type} [MetricSpace X] [Zero X] {b : RayBeam X}
    (unit : b.variance = 1) : Sail b.point where
  zero := b.start
  speed _ _ hs ht := by rw [b.dist_eq hs ht, unit, Real.sqrt_one, mul_one]

variable [Subsingleton (Eval C)] [BFSingAPI C]

lemma vocal_pin (good : V.Good)
    {I : Type} (U : Ultrafilter I) {b : I → RayBeam (State G A)}
    (unit : ∀ i, (b i).variance = 1)
    {h : ℝ} (hh : 0 ≤ h) (k : ℝ) :
    (venue good).rep
      (fun i => MC.tablet (genRed h ((V.score (b i).dir).ge k)))
      ((venue good).flag (fun t => puff U (fun i => (b i).point t)) k h) := by
  refine Sail.rep (fun i => beam_sail (unit i)) k hh _ (fun _ => MC.tablet_mem hh _) ?_
    (fun i _ ht => peep_vocal good (b i) hh ht)
  intro i
  rw [MC.tablet_rk hh, rk_genRed, max_eq_left hh, ge_vocal good (unit i)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
