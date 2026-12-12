module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.InertiaLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
Connect to the cyclotomic action in IteratedPeriods and PeriodBounds.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

open Filter _root_.Topology
open Edge

variable (p : ℕ) [Fact p.Prime]

private lemma flashing (g : ℂ ≃+* ℂ) :
    ∃ n : ℕ → ℕ, (∀ e, ∀ᶠ i in atTop, g (flash e 1) = flash e (n i)) ∧
      Tendsto (fun i => (n i : ℤ_[p])) atTop (𝓝 (cyclotomicCharacter ℂ p g).val) := by
  have : ∀ i : ℕ, ∃ n : ℕ, ∀ z : ℂ, z ^ i.factorial = 1 → g z = z ^ n := by
    intro i
    have : NeZero i.factorial := ⟨i.factorial_pos.ne'⟩
    refine ⟨(modularCyclotomicCharacter ℂ (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ i.factorial) g).val.val,
      fun z hz => ?_⟩
    have h : z ≠ 0 := fun e => by rw [e,zero_pow this.out] at hz; exact zero_ne_one hz
    exact modularCyclotomicCharacter.spec ℂ _ g (t := Units.mk0 z h)
      ((mem_rootsOfUnity' i.factorial _).mpr hz)
  choose n hn using this
  have m (d : ℕ) (hd : 0 < d) : ∀ᶠ i in atTop, ∀ z : ℂ, z ^ d = 1 → g z = z ^ n i := by
    filter_upwards [eventually_ge_atTop d] with i hi z hz
    apply hn
    obtain ⟨k,hk⟩ := Nat.dvd_factorial hd hi
    rw [hk,pow_mul,hz,one_pow]
  refine ⟨n,fun e => ?_, ?_⟩
  · filter_upwards [m e e.pos] with i hi
    rw [hi (flash e 1) ((Puiseux.q_div_pow _ _).trans (q_int _)), flash, flash, Puiseux.q, Puiseux.q, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  apply tendsto_nhds_of_unique_mapClusterPt
  intro x hx
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rw [cyclotomicCharacter.toZModPow]
  refine (isClosed_eq (PadicInt.continuous_toZModPow k) continuous_const).mem_of_mapClusterPt hx ?_
  filter_upwards [m (p^k) (pow_pos (Fact.out (p := p.Prime)).pos _)] with i hi
  simp only [map_natCast]
  apply modularCyclotomicCharacter.unique
  intro t ht
  have z := (mem_rootsOfUnity' _ t).mp ht
  rw [hi _ z,ZMod.val_natCast]
  exact pow_eq_pow_mod _ z

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.holds
open _root_.AlgebraicGeometry

lemma high {H : Hall} {x y : H.Pt} (r : H.Route x y) :
    H.chi p r =
      OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.character p (x := Sp.pt rat_pt) (y := Sp.pt rat_pt)
        (tide (x := x.toRingHom) (y := y.toRingHom) r) := by
  rw [Hall.chi,dite_eq_left (inferInstance : OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory)]
  suffices ∀ {a b} (i : H.rational.pt (Sp.pt x.toRingHom) = a)
      (j : H.rational.pt (Sp.pt y.toRingHom) = b),
      OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.pullback p H.rational (x := Sp.pt x.toRingHom) (y := Sp.pt y.toRingHom) r =
        OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.character p (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath _ i j r)
    from this _ _
  intro a b i j
  cases i; cases j; rfl

namespace Edge

variable [Current] {H J : Hall} {x y : H.Pt} {u v : J.Pt}
  {E : Edge H.A J.A}
  {a b : Ray E.A} (h : E.Runs a x.toRingHom u.toRingHom)
  (j : E.Runs b y.toRingHom v.toRingHom) (r : H.Route x y)

lemma tide_up :
    tide (E.up h j r) = tide (x := x.toRingHom) (y := y.toRingHom) r :=
  have : Nonempty (H.A →+* ℂ) := ⟨x.toRingHom⟩
  (up_sound h.pack j.pack r 1).fits.same

lemma chi_up : J.chi p (x := u) (y := v) (E.up h j r) = H.chi p r := by
  erw [high,high]
  exact congrArg _ (tide_up h j r)

lemma conjugate_inertia :
    ∃ n : ℕ → ℕ,
      Tendsto (fun i => (n i : ℤ_[p])) atTop (𝓝 (H.chi p r).val) ∧
      Tendsto (fun i => E.inertia j ^ n i) atTop
        (𝓝 ((E.up h j r).symm.trans ((E.inertia h).trans (E.up h j r)))) := by
  have := Algebra.FiniteType.isNoetherianRing H.E H.A
  rw [high]
  obtain ⟨g,hg⟩ := OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.surjective_ofAutomorphism (x := Sp.pt rat_pt) (y := Sp.pt rat_pt)
    (tide (x := x.toRingHom) (y := y.toRingHom) r)
  rw [← hg,OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.character_ofAutomorphism]
  obtain ⟨n,hn,t⟩ := flashing p g
  exact ⟨n,t,inertia_limit h j r hg.symm n hn⟩

end Edge
end OAI.AlgebraicGeometry.ZilberPink.Tangent
