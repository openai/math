module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Bearing
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.Replay
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Year compact trap: go out a band to specialize high invoice values
to compact inner endpoints. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Display.Witness

lemma weather {p : ℕ} [Fact p.Prime] {B : Cloud} {P : Pod B (chart p)}
    (w : Witness P) (h : P.Warm) :
    Cyc.Pt.wpsh w.read ∧ Continuous w.read ∧ ∃ M, ∀ z, w.read z ≤ M := by
  refine ⟨?_, continuous_const.add (h.cont w.poly _), ?_⟩
  · exact (BLine.wpshOn_const _).add (h.wpsh w.poly _)
  · exact ⟨_,fun z => add_le_add_right ((len B.C).rk_le_src _) _⟩

end Display.Witness

namespace Timbral.Tally

private lemma route {i c s s' c' x y : ℝ}
    (a : i - c ≤ x*y) (b : c - s ≤ x*y)
    (h : s ≤ s' + x*y) (d : s' - c' ≤ x*y) :
    i - c' ≤ 4 * (x*y) := by linarith

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
variable (a : t.Tally l y) {m : Cabin}

lemma collected_eq (b : a.Basket m) (z : a.v.a.Ends m.J) :
    a.collected a.v.inside b z =
      a.collected a.v.outside b (a.v.inc ∘ z) :=
  tendsto_nhds_unique (a.receipt_lim a.v.inside b z)
    (a.receipt_lim a.v.outside b (a.v.inc ∘ z))

namespace OK

variable {a : t.Tally l y} {ε : ℝ} (s : a.OK ε) {b : a.Basket m} (hb : a.Bought b)
variable {R : Vesper.Rack p} (h : R.Latches ε) (cap : a.v.bill a.w ≤ a.w.mass)
include s hb h cap

lemma shadow_hop (z : a.v.a.Ends m.J) :
    ∃ z' : a.v.a.Ends m.J, (∀ᶠ j in m.V.f, (z' j).val ∈ R.set a.v.a a.v.b) ∧
      s.shadow a.v.outside b (a.v.inc ∘ z) ≤
        s.shadow a.v.outside b (a.v.inc ∘ z') + b.n * a.loss ε := by
  rw [show (b.n : ℝ) * a.loss ε = ε * (b.n * (a.R * a.w.mass)) by unfold loss; ring]
  obtain ⟨r,_,hz⟩ := s.test a.v.outside b
  have valid := s.h.valid a.v.b
  obtain ⟨w,hw⟩ := valid.cert _ r
  refine a.v.hop h m.V _ (fun i => (w i).weather s.h.warm) (s.shadow a.v.outside b)
    ?_ ?_ ?_ z
  · intro z
    rw [← hz]
    exact hw.ep_self valid z
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg s.cap.le ((a.v.bill_pos _).le.trans cap))
  · intro z z'
    refine ((s.shadow_le a.v.outside b z).trans (s.invoice_bound _ hb)).trans ?_
    refine le_add_of_nonneg_of_le ((len _).sb_nonneg _) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap s.cap.le) (Nat.cast_nonneg _)


lemma trapped :
    ∃ z : a.v.a.Ends m.J, (∀ᶠ j in m.V.f, (z j).val ∈ R.set a.v.a a.v.b) ∧
      a.invoice a.v.inside b - a.collected a.v.inside b z ≤ 4 * (b.n * a.loss ε) := by
  obtain ⟨z,e⟩ := s.upper a.v.inside hb
  obtain ⟨z', hz', hop⟩ := s.shadow_hop hb h cap z
  refine ⟨z',hz',?_⟩
  rw [a.collected_eq] at e ⊢
  exact route e (s.shadow_lower a.v.outside hb _) hop (s.shadow_upper a.v.outside hb _)

end OK
end Timbral.Tally
end OAI.NumberTheory.Langlands.ArithmeticShtukas
