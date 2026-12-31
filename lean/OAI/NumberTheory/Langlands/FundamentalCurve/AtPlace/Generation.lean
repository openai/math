module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Singles
public import OAI.NumberTheory.Langlands.ArchGalois

/-!
# Generation by tiny times
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [HasPicard K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} (P : Prolong K ι v)

/-- Arch conjugation (identity in the complex case). -/
abbrev flip (v : InfinitePlace F) := AbsGal.archConj v.Comp

lemma single_of_tiny
    (h : ∀ d : P.D, Tiny (P.time d) → P.toGal d = flip v →
      pic P d ∈ range (IdeleClass.single v))
    (d : P.D) : pic P d ∈ range (IdeleClass.single v) := by
  let H := Subgroup.comap (pic P).toMonoidHom (IdeleClass.single v.toPlace).toMonoidHom.range
  let c := Real.log 2 / 2
  have cp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨y,gy,ty⟩ := P.exists_toGal_time_inf (flip v) (.ofAdd c)
  have hy : y ∈ H := h y (by rw [ty]; exact ⟨half_pos cp,half_lt_self cp⟩) gy
  have small (x : P.D) (g : P.toGal x = 1) (hx : |(P.time x).toAdd| < c) : x ∈ H := by
    have : y * x ∈ H := h _ (by
      rw [map_mul,ty]
      obtain ⟨hl,hu⟩ := abs_lt.mp hx
      change 0 < c + _ ∧ c + _ < Real.log 2
      unfold c at *
      constructor <;> linarith) (by rw [map_mul,g,gy,mul_one])
    simpa using H.mul_mem (H.inv_mem hy) this
  have plus (x : P.D) (g : P.toGal x = 1) : x ∈ H := by
    let t := (P.time x).toAdd
    obtain ⟨n,hn⟩ := exists_nat_gt (|t| / c)
    have cp' : 0 < c := half_pos cp
    have np : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    obtain ⟨z,gz,tz⟩ := P.exists_toGal_time_inf 1 (.ofAdd (t / n))
    have hz : z ∈ H := small z gz (by
      rw [tz]
      change |t / n| < c
      rw [abs_div, abs_of_pos np,div_lt_iff₀ np,mul_comm]
      exact (div_lt_iff₀ cp').mp hn)
    have te : P.time (z ^ n) = P.time x := by
      apply Multiplicative.toAdd.injective
      rw [map_pow,tz, toAdd_pow,nsmul_eq_mul]
      exact mul_div_cancel₀ _ np.ne'
    have hm : x / z ^ n ∈ H := small _ (by simp [g,gz]) (by
      rw [map_div,te,div_self']
      simpa using cp')
    simpa using H.mul_mem hm (H.pow_mem hz n)
  rcases AbsGal.eq_one_or_archConj (P.toGal d) with g|g
  · exact plus d g
  · change d ∈ H
    simpa using H.mul_mem (plus (d / y) (by rw [map_div,g,gy]; exact div_self' _)) hy

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
