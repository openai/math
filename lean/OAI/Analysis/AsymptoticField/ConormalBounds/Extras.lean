module

public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.Analysis.AsymptoticField.ConormalBounds.Algebra
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Additional conormal calculus

## Square roots on discs and conormal scalar functions

If the input varies within the ball centered at a positive point, of
radius the norm of the point, then `csqrt` also has estimates at its own
size. For discs it suffices to check closed-ball containment, by Schwarz.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace ConormalBounds

open Set Metric
open scoped FastCol

variable [Scale]

variable {X : Type} {X₀} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {P : Set (X → X)} {x : X} {A R : ℝ}

theorem CoAt.coMap_scalar {f : X → 𝓡} (hf : CoAt P f x R) (hR : 0 < R) :
    CoMap P (constFields {v | ‖v‖ ≤ R}) f x := by
  refine ⟨hf.reg, fun v hv => ?_⟩
  rw [constFields, image_image]
  exact (hf.cv hv).scalar_span hR

theorem CoAt.csqrt {f : X → 𝓡} (hf : CoAt P f x A) (hx : 0 < f x) (h : A ≤ ‖f x‖) :
    CoAt P (fun y => csqrt (f y)) x ‖csqrt (f x)‖ :=
  (CJet.coAt (cjet_csqrt hx)).comp ((hf.mono h).coMap_scalar (norm_pos_iff.mpr hx.ne'))

theorem Disc.csqrt {p : 𝓡 → 𝓡} (hp : Disc p) (hp₀ : 0 < p 0)
    (hb : ∀ z, ‖z‖ < 1 → ‖p z‖ ≤ ‖p 0‖) :
    Disc (fun z => csqrt (p z)) := by
  have pos : ball (p 0) ‖p 0‖ ⊆ Ioi 0 := by
    intro y hy
    rw [mem_ball, dist_comm, dist_eq_norm] at hy
    exact lt_of_not_ge fun h => hy.not_ge (norm_mono hp₀.le (by simpa using sub_le_sub_left h (p 0)))
  refine hp.compose_cjet (norm_pos_iff.mpr hp₀.ne') ?_ (regularOn_csqrt.mono pos)
    (A := Real.sqrt ‖p 0‖) ?_
  · intro z hz
    trop [hb z hz]
  · intro y hy
    have e : ‖y‖ = ‖p 0‖ := by trop [mem_ball_iff_norm.mp hy]
    have hy' : 0 < y := pos hy
    rw [← e, ← norm_csqrt hy'.le]
    exact cjet_csqrt hy'

/-! ## Linear maps and products -/

variable {Y Z : Type} {Y₀ Z₀} [Model Y Y₀] [Model Z Z₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]
variable {f : X → Y} {g : X → Z} {k : ℕ} {B : ℝ}

theorem CoLe.clm [FiniteDimensional 𝓡 Y] (hf : CoLe k P f x A) (L : Y →L[𝓡] Z) :
    CoLe k P (fun y => L (f y)) x (‖L‖ * A) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    refine coLe_step (hf.reg.clm L)
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hf.le (norm_nonneg _))) ?_
    rintro j rfl v hv
    apply (ih j (Nat.lt_succ_self _) (hf.cv hv)).congr
    filter_upwards [hf.reg.eventually] with y hy
    simpa only [dirDerivWithin_univ] using! hy.cdr.dirDerivWithin_clm L (v y)

theorem CoAt.clm [FiniteDimensional 𝓡 Y] (hf : CoAt P f x A) (L : Y →L[𝓡] Z) :
    CoAt P (fun y => L (f y)) x (‖L‖ * A) :=
  coAt_iff_coLe.mpr fun _ => (hf.coLe _).clm L

omit [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]

theorem CoLe.prodMk (hf : CoLe k P f x A) (hg : CoLe k P g x B) :
    CoLe k P (fun y => (f y, g y)) x (max A B) := by
  induction k using Nat.strong_induction_on generalizing f g with
  | h k ih =>
    refine coLe_step (hf.reg.prod hg.reg) (max_le_max hf.le hg.le) ?_
    rintro j rfl v hv
    apply (ih j (Nat.lt_succ_self _) (hf.cv hv) (hg.cv hv)).congr
    filter_upwards [hf.reg.eventually, hg.reg.eventually] with y h k
    simpa only [dirDerivWithin_univ] using! h.cdr.dirDerivWithin_prod k.cdr (v y)

theorem CoAt.prodMk (hf : CoAt P f x A) (hg : CoAt P g x B) :
    CoAt P (fun y => (f y, g y)) x (max A B) :=
  coAt_iff_coLe.mpr fun _ => (hf.coLe _).prodMk (hg.coLe _)

open scoped Matrix Matrix.Norms.Elementwise
variable {m n : Type} [Fintype m] [Fintype n] {F : X → Matrix m n Y}

theorem CoAt.entry (hf : CoAt P F x A) (i : m) (j : n) :
    CoAt P (fun x => F x i j) x A := (CoAt.apply hf i).apply j

theorem CoAt.of_entry (ha : 0 ≤ A) (h : ∀ i j, CoAt P (fun x => F x i j) x A) :
    CoAt P F x A :=
  CoAt.pi ha fun i => CoAt.pi ha (h i)

end ConormalBounds

end

end OAI.Analysis.AsymptoticField
