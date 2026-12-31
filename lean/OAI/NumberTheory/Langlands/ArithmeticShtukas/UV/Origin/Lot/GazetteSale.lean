module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Lot.Gazette
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Printing

/-!
# Selling all the lots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open Almanac

variable {B : Backdrop} [GenericKit.{0}] {o : Outpost B}
variable {l : S.Scope o.p} {a : S.QuakeShape}
variable (z : Origin l a) (x y : ℕ)

variable {z x y} [VelocityKit.{0}] [Serre.Available.{0}]
variable (r : z.Lot x y)
variable {good : ∀ o : Outpost B, S.Scope o.p → Prop}

/-- Arbitrarily high relative capacity is attained in print.
Uniform in all equipped campaigns, even though the sticker and Era
are not fixed until after ordering. -/
lemma Lot.advertise
    (vera : Vera o l)
    (theatre : Playhouse S B good) (ok : good o l)
    (hz : 0 < z.ρ) (hr : 0 ≤ r.μ)
    {t : S.Timbre o.p} (shine : z.cradle.nest.Shines t)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ Ω in Mask.tiny, ∃ D d, r.Advertises t ε Ω D d := by
  classical
  rcases hr.eq_or_lt with hr|hr
  · refine Eventually.of_forall fun Ω =>
      ⟨∅,1,by simp,zero_lt_one,?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _
    unfold budget
    rw [← hr, zero_mul, mul_zero, Finset.sup_empty, Almanac.Tariff.space_base]
  filter_upwards [vera.menu r.manifest shine (mul_pos pos hr)] with Ω hΩ
  obtain ⟨M,hM⟩ := hΩ
  let k (d : M.prompts) := (print_exists theatre ok hz d.val M.pos).some
  let w (i : M.Index) := (k i.1).receipt i.2
  refine ⟨Finset.univ.image w, M.H, ?_, M.pos, ?_⟩
  · intro i hi
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hi
    exact (k j.1).offer (M.fits _ j.2.property)
  intro I U _ T s P locked sync equip inv W hW
  rw [show (1-ε)*budget r.μ Ω = budget (r.μ - ε*r.μ) Ω from by
      unfold budget; rw [← mul_assoc, sub_mul, one_mul]]
  let c := fun d : M.prompts => (k d).centers (venues T)
  have a : M.Answer U c := fun d => (k d).reaches locked
  refine ((hM equip inv sync a).2.2 W hW).trans ?_
  refine rk_mono (Finset.sup_le fun i hi => ?_)
  have e : z.ticket x y (venues T) (w i).1 (w i).2 = M.plaint c i :=
    (k i.1).ticket_receipt _ i.2
  rw [← e]
  exact Finset.le_sup
    (f := fun j : Pose l × Pose l => P.couponW U W (z.ticket x y _ j.1 j.2))
    (Finset.mem_image_of_mem w hi)

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
