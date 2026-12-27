module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Finite-precision tags of a matrix representation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace PadicInt
open _root_.PadicInt

variable {p : ℕ} [Fact p.Prime]

lemma toZModPow_eq_iff (n : ℕ) (a b : ℤ_[p]) :
    toZModPow n a = toZModPow n b ↔ (p : ℤ_[p])^n ∣ a-b := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow,
    Ideal.mem_span_singleton]

lemma lc_toZModPow (n : ℕ) :
    IsLocallyConstant (toZModPow (p := p) n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine Metric.eventually_nhds_iff.mpr ⟨_, zpow_pos hp (-(n:ℤ)), ?_⟩
  intro y hy
  rw [toZModPow_eq_iff, ← Ideal.mem_span_singleton, ← norm_le_pow_iff_mem_span_pow,
    ← dist_eq_norm]
  exact hy.le

lemma continuous_toZModPow (n : ℕ) :
    Continuous (toZModPow (p := p) n) :=
  (lc_toZModPow n).continuous

lemma map_eq_of_toZModPow {R : Type*} [Ring R] {n : ℕ} (hp : (p : R)^n = 0)
    (f : ℤ_[p] →+* R) {a b} (h : toZModPow n a = toZModPow n b) :
    f a = f b := by
  have d := map_dvd f ((toZModPow_eq_iff ..).mp h)
  simpa [hp,sub_eq_zero] using d

lemma map_eq_val {R : Type*} [Ring R] {n : ℕ} (hp : (p : R)^n = 0)
    (f : ℤ_[p] →+* R) (a) :
    f a = (toZModPow n a).val := by
  rw [← map_natCast f]
  exact map_eq_of_toZModPow hp f (by simp)

lemma map_toZModPow {R : Type*} [Ring R] {n : ℕ}
    (f : ℤ_[p] →+* R) (g : ZMod (p^n) →+* R) (a) :
    g (toZModPow n a) = f a := by
  have hp : (p : R)^n = 0 := by
    rw [← Nat.cast_pow, ← map_natCast g, ZMod.natCast_self, map_zero]
  rw [map_eq_val hp f, ← map_natCast g, ZMod.natCast_zmod_val]

end PadicInt

namespace BSD.P4.MatRep

variable {p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (X : MatRep ℤ_[p] G ι) (Y : MatRep ℤ_[p] G κ) (n : ℕ)

/-- Reduction of the matrix representation mod p^n. -/
def clip : MatRep (ZMod (p^n)) G ι :=
  X.map _ (PadicInt.continuous_toZModPow n)

lemma clip_act (g) :
    (X.clip n).act g = (X.act g).map (PadicInt.toZModPow n) := rfl

lemma clip_res (ρ : H →ₜ* G) :
    (X.res ρ).clip n = (X.clip n).res ρ := rfl

lemma clip_act_lc :
    IsLocallyConstant (X.clip n).act :=
  (IsLocallyConstant.of_discrete id).comp_continuous (X.clip n).continuous_act

lemma cast_clip_act {m} (le : m ≤ n) (g) :
    ((X.clip n).act g).map
      (ZMod.castHom (pow_dvd_pow p le) (ZMod (p^m))) =
      (X.clip m).act g :=
  Matrix.ext fun i j =>
    PadicInt.map_toZModPow (PadicInt.toZModPow m)
      (ZMod.castHom (pow_dvd_pow p le) _) (X.act g i j)

variable {X Y}

lemma IsEquivariant.clip {f} (h : X.IsEquivariant Y f) :
    (X.clip n).IsEquivariant (Y.clip n) (f.map (PadicInt.toZModPow n)) :=
  h.map _ _

end BSD.P4.MatRep

end OAI.NumberTheory.BirchSwinnertonDyer
