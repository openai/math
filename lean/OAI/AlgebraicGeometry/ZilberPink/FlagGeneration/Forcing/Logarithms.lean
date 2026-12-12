module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.FlagSystems
public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests
import all OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.GraphClosure
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Shifts
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Lattice

/-!
# Generating graph flags by ratios of logarithms
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

open MatrixApprox
open PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.Schanuel.Osculation (logSlope constant_logSlope coeff_one_logSlope logSlope_mul
  logLine logLine_one_ne_zero)

namespace FlagCategory

variable {K : Type} [Field K] {C : FlagCategory K} {A B : C.Obj Unit} {d : ℤ}

lemma ratio {x y : K⟦X⟧} (nx : x ≠ 0)
    (hx : C.LR (C.sum A B) ((ModuleFlag.graph x).shift d))
    (hy : C.LR (C.sum A B) ((ModuleFlag.graph (y*x)).shift d)) :
    C.LR (C.sum B B) ((ModuleFlag.graph y).shift d) := by
  have f := C.map_fst A (C.sum B B)
  have g := C.map_snd A (C.sum B B)
  have m : C.Map (C.sum A (C.sum B B)) (C.sum (C.sum A B) (C.sum A B)) (align _) :=
    C.map_pair (C.map_pair f (C.map_comp (C.map_fst B B) g))
      (C.map_pair f (C.map_comp (C.map_snd B B) g))
  have h := C.lr_map g msurj_matSnd (C.lr_comap m align_injective (C.lr_plus hx hy))
  have nz : (x : K⸨X⸩) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr nx
  rw [← graph_ratio nz y]
  rw [castL, castL, map_align, map_matSnd] at h
  exact h

lemma untwist {F}
    (h : C.LR (C.sum B B) F) (j : C.LR B (ModuleFlag.jump d)) :
    C.LR (C.sum C.unit C.unit) (F.shift (-d)) := by
  have m := C.map_pair
    (C.map_comp (C.map_ev B) (C.map_tens (C.dual B) (C.map_fst B B)))
    (C.map_comp (C.map_ev B) (C.map_tens (C.dual B) (C.map_snd B B)))
  have e (f : Matrix Unit PairIx K) :
      matEv Unit K * (f ⊗ₖ (1 : Matrix Unit Unit K)) =
        f * basisMap K (Equiv.prodPUnit _) := by
    rw [ev_PUnit, basisMap_mul, mul_basisMap]
    ext _ ⟨_,_⟩
    simp [kroneckerMap_apply, one_apply]
  rw [e, e, matFst_mul, matSnd_mul, fromRows_toRows] at m
  have g := C.lr_map m (mbij_basisMap _).2 (C.lr_tensor h (C.lr_dual j))
  rwa [castL, basisMap_map, dualF_jump, tintor (C.lr_good h).anti] at g

lemma add_one {a : K⟦X⟧} (h : C.LR (C.sum A A) (ModuleFlag.graph a)) :
    C.LR (C.sum A A) (ModuleFlag.graph (1+a)) := by
  let f (R : Type) [Field R] :=
    fromRows (matFst Unit Unit R) (matSnd Unit Unit R - matFst Unit Unit R)
  have inu (R : Type) [Field R] : Function.Injective (f R).mulVec := by
    intro v w e
    simp only [f, fromRows_mulVec, sub_mulVec, matFst_mulVec, matSnd_mulVec] at e
    have p := congrFun e (.inl ())
    have q := congrFun e (.inr ())
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.sub_apply] at p q
    rw [p, sub_left_inj] at q
    funext i
    cases i
    · exact p
    · exact q
  have m := C.map_pair (C.map_fst A A) (C.map_sub (C.map_snd A A) (C.map_fst A A))
  have g := C.lr_comap m (inu K) h
  rw [castL, fromRows_map, Matrix.map_sub _ (_root_.map_sub _), map_matFst, map_matSnd] at g
  suffices (ModuleFlag.graph a).comap (f K⸨X⸩) = ModuleFlag.graph (1+a) by rwa [← this]
  funext i
  rcases lt_trichotomy i 1 with hi|rfl|hi
  · have : i ≤ 0 := by omega
    rw [ModuleFlag.comap, ModuleFlag.graph_top _ this, ModuleFlag.graph_top _ this, Submodule.comap_top]
  · ext v
    rw [ModuleFlag.mem_comap, ModuleFlag.mem_graph, ModuleFlag.mem_graph]
    simp [f, fromRows_mulVec, sub_mulVec, matFst_mulVec, matSnd_mulVec, add_mul, sub_eq_iff_eq_add',
      add_comm]
  · rw [ModuleFlag.comap, ModuleFlag.graph_bot _ hi, ModuleFlag.graph_bot _ hi]
    exact LinearMap.ker_eq_bot.mpr (inu _)

open PowerSeries

public lemma rich_of_log [CharZero K]
    (h : ∀ b : K, C.LR (C.sum A B) ((ModuleFlag.graph (logLine b)).shift d)) : C.Rich := by
  have angles (b : K) : C.LR (C.sum B B) ((ModuleFlag.graph (logSlope b)).shift d) :=
    ratio logLine_one_ne_zero (h 1) (by rw [logSlope_mul]; exact h b)
  have j : C.LR B (ModuleFlag.jump d) := by
    have g := C.lr_comap (C.map_inl B B) minj_matInl (angles 1)
    have nz : (logSlope (1 : K) : K⸨X⸩) ≠ 0 :=
      (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr fun hc => by
        have := constant_logSlope (1 : K)
        rw [hc, map_zero] at this
        exact zero_ne_one this
    rw [castL, map_matInl] at g
    rw [show ModuleFlag.jump d = (ModuleFlag.jump 0 : ModuleFlag K⸨X⸩ Unit).shift d by rw [ModuleFlag.shift_jump, zero_add],
      ← ModuleFlag.graph_comap nz]
    exact g
  have u (b : K) : C.LR (C.sum C.unit C.unit) (ModuleFlag.graph (logSlope b)) := by
    have g := untwist (angles b) j
    rwa [← ModuleFlag.shift_add, neg_add_cancel, ModuleFlag.shift_zero] at g
  refine ⟨fun b => ⟨_,u b,constant_logSlope b⟩,?_⟩
  have hz : constantCoeff (1 + logSlope (-1 : K)) = 0 := by simp [constant_logSlope]
  have h1 : coeff 1 (1 + logSlope (-1 : K)) ≠ 0 := by norm_num [coeff_one_logSlope]
  obtain ⟨t,e⟩ := X_dvd_iff.mpr hz
  rw [e, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply] at h1
  exact ⟨(isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h1)).unit,
    show C.LR _ (ModuleFlag.graph (X * t)) from by rw [← e]; exact add_one (u _)⟩

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
