module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Covol
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Slope
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Spend

/-! # Archimedean rank of the tangent -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)


open scoped NNReal Topology

private lemma margin_pos : 0 < A.margin 2 :=
  zero_lt_one.trans_le (A.one_margin (by norm_num))

lemma disk_cost {r : ℝ} (hr : 0 < r) (a : ℝ≥0) :
    T.target.h (A.disk T (r*a)) (A.disk T r) = (A.cloud T).H a :=
  (A.cloud T).h_mul (r := (⟨r,hr.le⟩)) hr a

private lemma pay (x : A.Fiber T) :
    T.target.cost {m | ∃ y, m • x - A.lat T y ∈ A.disk T (A.margin 2)} ≤
      .ofReal (A.v/2) :=
  T.target.h_le.mp (A.lat_cover T le_rfl) x (mem_univ x)

lemma detect_lat {n : ℕ} (hn : 0 < n) {x} (hx : A.lat T x ∈ A.disk T (n*A.step))
    (hd : x ∈ range (fun y : T.copy X => n • y)) : x = 0 := by
  obtain ⟨y,rfl⟩ := hd
  rw [map_nsmul] at hx
  change n • y = 0
  rw [A.lat_small T (A.disk_div T hn hx),smul_zero]


private lemma upper {a : ℝ≥0} {n : ℕ} (hn : 0 < n)
    (hs : A.margin 2 * a + A.margin 2 ≤ n * A.step) :
    (A.cloud T).H a ≤ .ofReal (A.v/2) + A.index n := by
  rw [← A.copy_index T,← A.disk_cost T A.margin_pos]
  apply T.target.h_le.mpr
  intro x hx
  apply T.target.payBind (A.pay T x)
  rintro u ⟨y,hy⟩
  refine T.target.payMono (T.target.le_h (mem_univ y) _) ?_
  intro v hd
  rw [mul_smul]
  have h : A.lat T y ∈ A.disk T (n*A.step) :=
    A.disk_mono T hs (by
      simpa using A.disk_add T ((A.disk_compact T _).stable u hx) (A.disk_neg T hy))
  have h' := (A.disk_compact T _).stable v h
  rw [← T.target.equivar_linearMap] at h'
  have hz := (A.disk_compact T _).stable v hy
  rwa [smul_sub,← T.target.equivar_linearMap, A.detect_lat T hn h' hd,map_zero,sub_zero] at hz


private lemma lower {a : ℝ≥0} {n : ℕ} (hn : 0 < n)
    (hs : n * A.margin 2 ≤ A.step*a) :
    A.index n ≤ .ofReal (A.v/2) + (A.cloud T).H a := by
  rw [← A.copy_index T,← A.disk_cost T A.step_pos]
  apply T.target.h_le.mpr
  intro x _
  obtain ⟨z,hz⟩ := (A.fiber_unique_div T hn).surjective (A.lat T x)
  apply T.target.payBind (A.pay T z)
  rintro u ⟨y,hy⟩
  let w := u • x - n • y
  have hw : A.lat T w ∈ A.disk T (A.step*a) := by
    unfold w
    change n • z = _ at hz
    rw [map_sub, T.target.equivar_linearMap, ← hz, map_nsmul, smul_comm,← smul_sub]
    refine A.disk_mono T hs ?_
    let b : ℝ≥0 := ⟨_,A.margin_pos.le⟩
    rw [show n * A.margin 2 = (↑((n:ℝ≥0)*b):ℝ) by push_cast; rfl]
    exact (A.cloud T).nsmul n hy
  refine T.target.payMono (T.target.le_h hw _) ?_
  intro v hv
  rw [← T.target.equivar_linearMap] at hv
  have he := A.lat_small T hv
  rw [mul_smul]
  exact ⟨v • y,(smul_comm n v y).trans (sub_eq_zero.mp ((smul_sub ..).symm.trans he)).symm⟩


lemma bounded_above :
    ∃ c ≠ ⊤, ∀ n : ℕ, 0 < n → (A.cloud T).H n ≤ c + A.index n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*A.margin 2/A.step)
  have hp := A.margin_pos
  have hs := A.step_pos
  have hm' : 0 < m := by exact_mod_cast show (0:ℝ) < m from lt_trans (by positivity) hm
  refine ⟨_, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top (r := A.v/2),
    A.index_finite hm'⟩, fun n hn => ?_⟩
  rw [add_assoc,← A.index_mul hm']
  apply A.upper T (mul_pos hm' hn)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  calc
    _ ≤ 2*A.margin 2*n := by nlinarith
    _ ≤ (m*A.step)*n := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hs).mp hm).le (by positivity)
    _ = _ := by ring

theorem finite_rank : (A.cloud T).rank ≠ ⊤ := by
  obtain ⟨_,hc,h⟩ := A.bounded_above T
  exact ((A.cloud T).finite_iff (a := (2:ℕ)) (by norm_num)).mpr
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hc,A.index_finite (by decide : 0 < 2)⟩)
      (h _ (by decide)))


lemma bounded_below :
    ∃ c ≠ ⊤, ∀ n : ℕ, 0 < n → A.index n ≤ c + (A.cloud T).H n := by
  have hp := A.margin_pos
  have hs := A.step_pos
  let d : ℝ≥0 := ⟨A.margin 2/A.step,by positivity⟩
  refine ⟨_, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top (r := A.v/2),
    (A.cloud T).H_fin (A.finite_rank T) d⟩, fun n hn => ?_⟩
  rw [add_assoc]
  refine (A.lower T (a := d*n) hn ?_).trans (add_le_add le_rfl ((A.cloud T).H_mul _ _))
  push_cast
  rw [← mul_assoc, show A.step*d = A.margin 2 from mul_div_cancel₀ _ hs.ne',mul_comm]


private theorem compare {f g : ℕ → ℝ≥0∞} {l r : ℝ≥0∞} {m : ℕ} (hm : 0 < m)
    (hf : Tendsto (fun n : ℕ => f (m^n) / n) atTop (𝓝 l))
    (hg : Tendsto (fun n : ℕ => g (m^n) / n) atTop (𝓝 r))
    (h : ∃ c ≠ ⊤, ∀ k, 0 < k → f k ≤ c + g k) :
    l ≤ r := by
  obtain ⟨c,hc,h⟩ := h
  have z : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div tendsto_const_nhds (.inr ENNReal.top_ne_zero)
      ENNReal.tendsto_nat_nhds_top (.inr hc)
  rw [← zero_add r]
  apply le_of_tendsto_of_tendsto' hf (z.add hg)
  intro n
  simpa only [ENNReal.add_div] using ENNReal.div_le_div_right (h _ (pow_pos hm n)) n

theorem rank_mul_log {m : ℕ} (hm : 1 < m) :
    (A.cloud T).rank * ENNReal.ofReal (Real.log m) = A.index m := by
  have mp : 0 < m := by omega
  have g : Tendsto (fun n : ℕ => A.index (m^n) / n) atTop (𝓝 (A.index m)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [A.index_pow mp, ENNReal.mul_div_right_comm,
      ENNReal.div_self (by positivity) (by simp), one_mul]

  let f (n : ℕ) := (A.cloud T).H n
  have h : Tendsto (fun n : ℕ => f (m^n) / n) atTop
      (𝓝 ((A.cloud T).rank * ENNReal.ofReal (Real.log m))) := by
    simpa only [f,Nat.cast_pow,NNReal.coe_natCast] using
      (A.cloud T).tendsto_power (a := m) (by exact_mod_cast hm)
  exact le_antisymm (compare mp h g (A.bounded_above T))
    (compare mp g h (A.bounded_below T))

/-- Read rank from any mod-m quotient. -/
theorem rank_eq {m : ℕ} (hm : 1 < m) :
    (A.cloud T).rank = A.index m / ENNReal.ofReal (Real.log m) := by
  have hp : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  rw [← A.rank_mul_log T hm,mul_comm, ENNReal.mul_div_right_comm,
    ENNReal.div_self (by positivity) ENNReal.ofReal_ne_top,one_mul]

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
