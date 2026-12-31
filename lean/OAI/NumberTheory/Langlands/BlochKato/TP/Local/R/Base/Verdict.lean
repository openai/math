module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Report
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Convert
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Raise
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Firing

/-!
# Applying joint-support bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


theorem boundaries (js : JS.Report B.S.bed.Wrap (B.g.clock 1)) :
    Boundaries B.firing := by
  intro a e l h b he _ I J no d high t ht
  obtain ⟨_,_,v⟩ := js a.ne l h b
  rw [op_def,Duet.gap,Duet.box,map_mul,act_L,act_R]
  exact (v he ht high _ _).jo no

theorem effective (js : JS.Report B.S.bed.Wrap (B.g.clock 1)) :
    Effective B.firing := by
  have pp := (Fact.out : p.Prime)
  have pp' : (1:ℝ) < p := by exact_mod_cast pp.one_lt
  intro a l h b _ I J i al
  obtain ⟨C,Cp,hv⟩ := js a.ne l h b
  refine ⟨C * (p:ℝ)^i.natAbs,by positivity,?_⟩
  intro L L2 e he d high t ht cost c F ho
  constructor
  intro r g hue
  refine ⟨JS.castBy g c,rfl,?_⟩
  rw [mass_real,mass_real,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [cents_root,coin,Duet.gap,Duet.tag,Duet.box,map_mul,map_sub,map_pow,act_L,act_R]
  have size : 4 ≤ p^L := calc
    4 = 2^2 := rfl
    _ ≤ p^2 := Nat.pow_le_pow_left pp.two_le _
    _ ≤ _ := Nat.pow_le_pow_right pp.pos L2
  apply (hv he ht high _ _).adj al r.1 r.2 g hue size ho.1 _ le_rfl
  · rw [sharp_wind]; exact ho.2
  · rw [add_comm]
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right Cp.le (one_le_pow₀ pp'.le)) (by positivity)).trans cost.le

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
