module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season

/-! Season Hits comparison. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season.Fair

private lemma pad {x δ m : ℝ} (hd : 0 < δ) (hm : 0 < m)
    (hx : x ≤ (δ/4)*m) :
    x + (δ/4)*m < δ*m ∧ x + (x + (δ/4)*m) < δ*m := by
  constructor <;> linarith only [hx,mul_pos hd hm]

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
variable {I : Type} {U : UFrame I} {s : t.Season l y U}
variable (h : s.Fair) (m : I → Cabin)
include h

lemma replay_hits (m' : I → Cabin) (j : ∀ i, (m' i).Reindex (m i))
    {p : s.purses m} {q : s.purses m'}
    (e : ∀ᶠ i in U.f, t.Replays (s.hosts m i) (j i) (L := (s.base i).lab) (p i) (q i))
    (w : Hits U s.P (s.lineup m) p) :
    Hits U s.P (s.lineup m') q := by
  intro n δ hd
  have hp : 0 < δ/4 := by positivity
  obtain ⟨ε,_,fair⟩ := h n _ hp
  filter_upwards [e,w n _ hp,fair] with i e hi g
  exact Tally.pass_lineup.mpr (g.toOK.replay (j i) e
    (Tally.pass_lineup.mp hi) (pad hd g.mass g.cost).2)

lemma air_hits {p : s.purses m} {k : s.inlays m}
    (e : ∀ᶠ i in U.f, p i = (s.base i).paste (m i) (fun j => k ⟨i,j⟩))
    (w : Hits (s.loft m) (s.Ph m) (s.air m) k) :
    Hits U s.P (s.lineup m) p := by
  intro n δ hd
  have hp : 0 < δ/4 := by positivity
  obtain ⟨ε,_,fair⟩ := h n _ hp
  filter_upwards [e,U.eventually_bind.mp (w n _ hp),fair] with i e hi g
  rw [e]
  exact Tally.pass_lineup.mpr ((g.toOK.loft
    (hi.mono fun _ w => Tally.pass_raw.mp w)).mono (pad hd g.mass g.cost).1.le)

lemma ep_hits (z : s.posts m) (v : t.Valid) (pos : ∀ i, 0 < (s.base i).H)
    {p : s.purses m} {q : s.notes m}
    (seen : ∀ᶠ i in U.f, (s.base i).Seen (m i) (pos i) (p i))
    (e : ∀ᶠ i in U.f, washYear (s.hosts m i) v (L := (s.base i).lab) (s.row m z i) (pos i) (p i) =
      t.pave (s.hosts m i) (fun j => q ⟨i,j⟩))
    (w : Hits U s.P (s.lineup m) p) :
    Hits (Cabin.era U m) (s.Pe m) (s.raw m z) q := by
  intro n δ hd
  have hp : 0 < δ/4 := by positivity
  obtain ⟨ε,_,fair⟩ := h n _ hp
  apply U.eventually_bind.mpr
  filter_upwards [seen,e,w n _ hp,fair] with i seen e hi g
  exact (g.toOK.ep (Tally.pass_lineup.mp hi) seen (s.row m z i) _ e
    (pad hd g.mass g.cost).1).mono fun _ h => Tally.pass_raw.mpr h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season.Fair
