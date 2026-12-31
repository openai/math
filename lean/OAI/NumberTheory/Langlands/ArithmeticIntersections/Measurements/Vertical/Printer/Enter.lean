module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.State
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentFit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ops
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Test
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Meaning
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Absorb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading

/-!
# Trial test in worlds

Generalizes Trial.Test's pricing argument to arbitrary worlds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

namespace Printer

open Assembly Assembly.Model _root_.MeasureTheory

variable [Engine] [Finite L] [∀ n, Finite (Ls n)] [Finite M] [Nontrivial N]
variable {P : UpgradeProgram p M} {a : Apt N} (A : Printer P a)
variable {r : P.R → QpBar p} {t b d : ℝ}
variable {D : Stage p N κ} {w : World D} {f : L → M}

lemma permit_state
    (h : ∀ B, w.Holds (0,t) (f ⁻¹' B))
    (hd : Grade (w.value P a t f r) d) (b : ℝ) :
    w.Permit (fun n => (A.state (D.c n) t r b).pull (f ∘ κ n))
      (max (b-d) 0 * (Λ Plane).real P.target) := by
  obtain ⟨u,hu,hl⟩ := World.exists_ledger h
  obtain ⟨e,k⟩ := A.fits D.tail (fun _ => r) hl
  have hg : Grade (k.install.value P a t f r) d := by
    rw [← World.map_value _ _ _ _ _ (hu.le.trans k.free.le) h]
    exact hd.of_norm_le (Good.norm_map_le ..)
  refine World.Permit.reflect (k.permit (afford r (A.means_value k.inside) hg b) ?_) hu
  exact (A.approxStack (D := D) r b t f e).ge


/-- If a stack purchase is available, it gives the grade. -/
lemma grade_paid {m : Ω → ℕ} (hm : Tendsto m D.U atTop) (e : Perms Ω)
    (h : (A.stack D hm (fun _ => r) t f e).buy b ≤ w) :
    Grade (w.value P a t f r) b := by
  let s := A.stack D hm (fun _ => r) t f e
  have hx := A.means_value ((s.in_buy b).extend h)
  exact (hx.grade_iff b).mpr ⟨hx.live,(World.Has.full ((s.paid_buy b).extend h)).read⟩

lemma allows_state :
    w.Allows (fun n => (A.state (D.c n) t r b).pull (f ∘ κ n)) ↔
      (∀ B, w.Holds (0,t) (f ⁻¹' B)) ∧ Grade (w.value P a t f r) b := by
  constructor
  · intro h
    have he := World.allows_record.mp (h.mono (y := fun n => (D.c n).D.record (0,t) (f ∘ κ n))
      (fun n => by
        simpa [Function.comp_def] using
          State.pull_mono (f ∘ κ n) (A.record_le_state (D.c n) t r b)))
    obtain ⟨u,hu,hl⟩ := World.exists_ledger he
    obtain ⟨e,k⟩ := A.fits D.tail (fun _ => r) hl
    obtain ⟨v,hv,hb⟩ := k.merge (World.Permit.extend h hu.le)
      (A.approxStack (D := D) r b t f e).le
    refine ⟨he,(A.grade_paid _ _ hb).of_norm_le ?_⟩
    have hf := hu.trans hv
    rw [← World.map_value _ _ _ _ _ hf.le he,Good.norm_map_free hf]
  · rintro ⟨he,hg⟩
    simpa [World.Allows] using A.permit_state he hg b

end Printer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
