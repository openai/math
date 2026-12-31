module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season

/-! Season Lower/Upper comparison. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season

private lemma cushion {r C : ℝ} (hr : 0 < r) (hc : 0 < C) :
    ∃ δ > 0, δ*C ≤ r/2 ∧ 5*(δ*C) ≤ r/2 := by
  refine ⟨(r/10)/C,by positivity,?_⟩
  rw [div_mul_cancel₀ _ hc.ne']
  constructor <;> linarith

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
open Ordinary
variable {I : Type} {U : UFrame I}

abbrev Racked (s : t.Season l y U) (m : I → Cabin) (z : s.posts m) :=
  Vesper.Racked (Cabin.era U m) (Host.flat (s.hosts m)) z

namespace Fair

variable {s : t.Season l y U}
variable (h : s.Fair) (m : I → Cabin)
include h

variable {r : ℝ}

lemma lower (z : s.posts m)
    (lo : Lower (Cabin.era U m) (s.Pe m) (s.De m) r (s.raw m z)) :
    Lower U s.P s.D r (s.lineup m) := by
  rw [lower_iff_wins] at *
  intro e he
  obtain ⟨n,C,hc,lo⟩ := lo _ (half_pos he)
  obtain ⟨δ,hδ,le,_⟩ := cushion he hc
  obtain ⟨ε,_,fair⟩ := h n δ hδ
  refine ⟨n,C,hc,?_⟩
  filter_upwards [fair,U.eventually_bind.mp lo] with i hi win
  exact (hi.ascend (m := m i) (s.row m z i) win).mono hi.unit.le le_rfl
    (by linarith only [le])

private lemma ship {r' C : ℝ} {n : ℕ} (hr : r' < r) (hc : 0 < C)
    (win : ∀ᶠ i in U.f, Wins (s.P i) (s.D i) C r (s.lineup m i n)) :
    ∃ z, s.Racked m z ∧ ∀ᶠ j in (Cabin.era U m).f,
      Wins (s.Pe m j) (s.De m j) C r' (s.raw m z j n) := by
  obtain ⟨δ,hδ,_,le⟩ := cushion (sub_pos.mpr hr) hc
  obtain ⟨ε,he,fair⟩ := h n δ hδ
  obtain ⟨R,hR⟩ := Vesper.latches p he
  have q := (fair.and win).mono fun i h => h.1.descend (m := m i) hR hc h.2
  have (i : I) : Nonempty (s.year i n).v.a.End := by
    obtain ⟨x,hx⟩ := (s.year i n).v.a.ae.exists
    exact ⟨⟨x,hx⟩⟩
  rw [U.eventually_exists] at q
  obtain ⟨z,q⟩ := q
  refine ⟨(fun j => z j.1 j.2),⟨R,U.eventually_bind.mpr (q.mono fun _ h => h.1)⟩,
    U.eventually_bind.mpr ?_⟩
  exact (fair.and q).mono fun i h =>
    h.2.2.mono fun _ w => w.mono h.1.unit.le le_rfl (by linarith only [le,hr])

lemma upper (hi : ∀ z, s.Racked m z →
      Upper (Cabin.era U m) (s.Pe m) (s.De m) r (s.raw m z)) :
    Upper U s.P s.D r (s.lineup m) := by
  rw [upper_iff_wins h.money]
  intro n C hc e he
  rw [U.ultra.eventually_not]
  intro win
  obtain ⟨z,hz,w⟩ := h.ship m (r' := r+e/2) (by linarith) hc win
  obtain ⟨_,hw,no⟩ := (w.and ((upper_iff_wins (h.money_e m)).mp (hi z hz)
    n C hc _ (half_pos he))).exists
  exact no hw

lemma reach (lo : Lower U s.P s.D r (s.lineup m))
    {e} (he : 0 < e) :
    ∃ z, s.Racked m z ∧ Lower (Cabin.era U m) (s.Pe m) (s.De m) (r-e) (s.raw m z) := by
  obtain ⟨n,C,hc,w⟩ := lower_iff_wins.mp lo _ (half_pos he)
  obtain ⟨z,hz,w⟩ := h.ship m (r' := r-e) (by linarith) hc w
  refine ⟨z,hz,lower_iff_wins.mpr fun ε hε => ⟨n,C,hc,?_⟩⟩
  filter_upwards [w,h.money_e m] with j w d
  exact w.mono d.le le_rfl (sub_le_self _ hε.le)

end Fair
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season
