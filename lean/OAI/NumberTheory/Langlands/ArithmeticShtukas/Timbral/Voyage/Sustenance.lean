module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Plain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season.SeasonWins

/-! Ordinary income supplied on Epic guests ⇒ Sky on Voyage. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage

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
variable {I : Type} {U : UFrame I} (v : t.Voyage l y U)

structure Funded (r : ℝ) : Prop where
  valid {z w g} : v.Hosts z w g → (v.fcap w).Valid v.era
  paid {z w g} : v.Hosts z w g → (v.fcap w).Paid v.era (v.ftier w) r
  win {z w g} : v.Hosts z w g → ∀ e, (∀ i, 1 ≤ e i) →
    (v.fcap w).WinLower v.era (v.ftier w) r (v.width e)

lemma efficient : v.cap.Efficient U := by
  intro k hk
  filter_upwards [v.glitters 0 zero_lt_one] with i g x
  have l : rk (v.cap.cut i x) ≤ v.cap.mass i :=
    (t.logged (v.x i) (v.x i).1.inside (v.word i) x).rank.trans
      (g.bound.trans (Shed.cap_mass _ _ _ _ _).symm.le)
  exact l.trans (le_mul_of_one_le_left (v.cap.mass_pos i).le hk.le)

namespace Funded

variable {v} {r : ℝ} (h : v.Funded r)
include h

lemma money : v.cap.Valid U := by
  obtain ⟨_,w,_,g⟩ := v.visit
  obtain ⟨k,hk⟩ := (h.valid g).mass_le
  exact ⟨⟨k,v.fst.eventually_iff.mp hk⟩,⟨2,v.efficient 2 one_lt_two⟩⟩

lemma high : Upper U v.cap.mass v.cap.unit r (v.cap.inbox v.dtier) := by
  apply upper_of_win
  intro e he
  have pos i := zero_lt_one.trans_le (he i)
  have earn := (v.plain_fair pos).upper v.core (r := r) fun z hz => by
    obtain ⟨w,g,hg⟩ := v.trap z hz
    exact (v.plain_raw pos hg).symm.upper
      (win_upper (d := v.width e) (h.paid hg).upper (fun j => pos j.1))
  rw [v.plain_lineup] at earn
  exact earn

lemma low : Lower U v.cap.mass v.cap.unit r (v.cap.inbox v.dtier) := by
  obtain ⟨z,w,g,hg⟩ := v.visit
  apply WinLower.lower (d := fun _ => 1) _ (fun _ => zero_lt_one)
  have pos (_ : I) : (0:ℝ) < 1 := one_pos
  have earn := (v.plain_fair pos).lower v.core z (r := r)
    ((v.plain_raw pos hg).symm.lower (h.win hg (fun _ => 1) (fun _ => le_rfl)))
  rw [v.plain_lineup] at earn
  exact earn

lemma sky : t.Sky U v.x v.z v.A r := ⟨h.money,v.efficient,h.high,h.low⟩

end Funded
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage
