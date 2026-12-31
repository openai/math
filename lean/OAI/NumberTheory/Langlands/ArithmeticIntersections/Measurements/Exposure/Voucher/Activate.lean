module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Voucher.Prices
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ActivateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request.Solo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request.Fair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab

/-!
# Residue activation in voucher spectra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open scoped ENNReal
open Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N X L : Type} [Finite X]
variable {D : Data p N L} [Law D] {u : D.W} {M : Model D} [M.Good] {x : L → X}
variable [Nontrivial N] [VerticalSystem]

namespace Voucher
open Request MeasureTheory
open scoped RealInnerProductSpace

variable {ok : ShopItem p N X → Prop} (w : Voucher M u x ok)
include w
variable [VerticalSystem.Law] [DigitLaws] [TestAPI]

theorem test (a : Apt N) (t : ℝ)
    {r : Reading p X} (hr : r.Valid) {f} (hf : IsDepth f)
    (hi : (∫⁻ q, ENNReal.ofReal (f q) ∂Λ Plane) < ∞) :
    ok (fun c => c.test a t r f) ↔ Bits (D.Holds u) (0,t) x ∧
      ∀ hu : D.Proper u, (M.spectrum hu).Accepts a t x r f := by
  have fair : (solo a t r f).Fair := ⟨valid_solo _ _ hr hf,
    fun _ => (lintegral_mono fun _ => tsub_le_self).trans_lt hi⟩
  rw [← funext (exact_solo a t hr hf), w.request fair.managed]
  simp_rw [agrees_solo]
  simp [solo,Apt.atTime]

theorem activate [Activation] {C : Type} [Finite C]
    {t} (hx : Bits (D.Holds u) (0,t) x)
    {a : Apt N} {v : Plane} (side : X → C)
    (hc : Bits (D.Holds u) (a.atTime t v) (side ∘ x))
    {K : ℕ} (hK : 1 < K) (hcard : ∀ c, Nat.card {i // side i = c} ≤ K)
    {s : Plane} (hs : s ≠ 0) {r : ℝ} (hr : 0 < r)
    (y : X → unitBall (Cp p))
    (hsep : ∀ i j, side i = side j → i ≠ j → ‖(y i : Cp p) - y j‖ = 1)
    (h : ∀ hu : D.Proper u, ∀ᵐ q ∂Λ Plane, q ∈ slab s r (K*r) → ENNReal.ofReal ⟪v,q⟫ ≤
      (M.spectrum hu).profile a t x (Reading.physical y) q) :
    Bits (D.Holds u) (a.atTime t v) x := by
  let B := slab s r (K*r)
  let f := B.indicator fun q => ⟪v,q⟫
  have hf : IsDepth f := .indicator (.of_continuous (by fun_prop)) isOpen_slab
  have hi : Integrable f (Λ Plane) :=
    (integrable_indicator_iff measurableSet_slab).mpr (integrableOn_inner_slab hs hr v)
  have hy := Reading.valid_physical y
  have oh : ok (fun c => c.test a t (Reading.physical y) f) := by
    rw [w.test a t hy hf hi.lintegral_lt_top]
    refine ⟨hx,fun hu => ((M.spectrum hu).accepts_iff hy hf).mpr ⟨hx,?_⟩⟩
    filter_upwards [h hu] with q hq
    by_cases hq' : q ∈ B
    · simpa [f,hq'] using hq hq'
    · simp [f,hq']
  rw [← w.rec_id]
  refine w.mono ((w.sup _ _).mpr ⟨oh,(w.record _ _).mpr hc⟩) fun c => ?_
  obtain _|_ := isEmpty_or_nonempty X
  · exact (Subsingleton.elim ..).le
  rw [← c.held_iff]
  have g := (c.test_le_iff_id (a:=a) (t:=t) hy hf).mp
    (le_sup_left (b := c.D.record (a.atTime t v) side))
  refine c.window.activate (show c.Held _ (0,t) id from g.1) side
    (show c.Held _ _ side from c.held_iff.mpr le_sup_right) hK hcard hs hr y hsep ?_
  filter_upwards [g.ae] with q gq
  intro (hq : q ∈ B)
  rw [show f q = ⟪v,q⟫ from Set.indicator_of_mem hq _] at gq
  exact gq

end Voucher
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
