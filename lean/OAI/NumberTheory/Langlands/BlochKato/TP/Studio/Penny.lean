module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tiny
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.QPVolume

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

open scoped Slices
variable {I : ℕ → Type}

local notation "t" => P.hbar I b
local notation "t'" => P.bar b

open scoped Topology

namespace Raw

/-- Tiny costs, in any fixed QP scale, cost nothing in the transferred inclusion. -/
lemma OK.penny {U : Raw P b T} (h : U.OK) (hI : QBatch I)
    {f : RowSeq I ℝ} (hf : RowQP f) :
    ∀ᶠ ε in HB.tiny I, 0 ≤ ε ∧ ε ≤ 1 ∧
      ∀ A B, (∀ᶠ n in uf.f, ∀ i,
        (E n).h (A n i : Set (U.M n)) (B n i) ≤
          ENNReal.ofReal (U.c n * (f n i * reps ε n i))) →
        U.take A ≤ U.take B := by
  have := hI.finite
  let := fun n => Fintype.ofFinite (I n)
  let D (n : ℕ) := (s n).toReal * U.c n * (∑ i, |f n i|) * (n : ℝ)
  have mul {x y} (a : QP' x) (b : QP' y) : QP' (fun n => x n * y n) := by
    have z := QP.mul a b
    have eq : uf.cls x * uf.cls y = uf.cls (fun n => x n * y n) := by ultra; simp
    rwa [eq] at z
  have dq : QP' D := mul (mul h.qp (hI.sum hf.abs)) (show QP' (fun n => n) from qp_N)
  have dc := HB.draw_mk _ (RowQP.uniform (I := I) dq)
  filter_upwards [HB.eventually_small (reel dc)] with ε hε
  obtain ⟨hl,hu⟩ := hε
  refine ⟨hl,hu.trans (HB.recip_le _),fun A B hAB => (T.lane_le_iff ..).mpr ?_⟩
  have k : Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ)⁻¹) uf.f (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_inv_atTop_nhds_zero_nat.mono_left uf_le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
    (Eventually.of_forall fun _ => bot_le) ?_
  ultra [hl,hu,hAB,(eventually_gt_atTop 0).filter_mono uf_le] with n hl hu hAB hn
  have dp : 0 < max (D n) 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have cp := h.nonneg n
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ s n * ENNReal.ofReal (U.c n * ((∑ i, |f n i|) * (max (D n) 1)⁻¹)) := by
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [Finset.sum_mul, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      refine Finset.sum_le_sum fun i _ => (hAB i).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul (le_abs_self _) (hu i) (hl i) (abs_nonneg _)) cp)
    _ ≤ _ := by
      conv_lhs => lhs; rw [← ENNReal.ofReal_toReal (h.finite n)]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc, ← mul_assoc, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ dp np, one_mul]
      exact le_max_left ..

namespace OK

variable {U : Raw P b T}

lemma vol_nonneg (h : U.OK) (d : Paint K) : 0 ≤ vol P b d := by
  rw [vol_eq_box P b h.pos d ((P.bed b).shift d).support]
  · exact box_nonneg P b (fun i => (h.pos i).le) _ _
  · intro j hj
    rw [Bed.w,Finsupp.notMem_support_iff.mp hj, add_zero]; rfl

lemma penny_step (h : U.OK) (n : ℕ) {d e} (hd : (t').High d) (he : (t').High e) (l : d ≤ e)
    {x : ℝ} (k : vol P b e - vol P b d ≤ x) :
    (E n).h (U.X n e : Set (U.M n)) (U.X n d) ≤ ENNReal.ofReal (U.c n * x) := by
  have m := (E n).h_add_length ((h.source n).mono hd he l)
  rw [h.length _ _ hd, h.length _ _ he] at m
  rw [← ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (U.c n * vol P b d))
    ENNReal.ofReal_ne_top, m]
  refine le_trans ?_ ENNReal.ofReal_add_le
  rw [← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp k) (h.nonneg n))

lemma penny_cross (h : U.OK) (n : ℕ) {d a c} (hd : (t').High d)
    (ha : 0 ≤ a) (na : (t').Null a) (hc : 0 ≤ c) (nc : (t').Null c)
    (touch : (t').Touch (U.X n) a c)
    {x : ℝ} (k : vol P b (d+a+c) + vol P b d - (vol P b (d+a) + vol P b (d+c)) ≤ x) :
    (E n).h (U.X n (d+a+c) : Set (U.M n)) ↑(U.X n (d+a) ⊔ U.X n (d+c)) ≤ ENNReal.ofReal (U.c n * x) := by
  have s := h.source n
  have h₁ := hd.add s.ok ha na
  have h₂ := hd.add s.ok hc nc
  have he := h₁.add s.ok hc nc
  have l := le_add_of_nonneg_right (a := d) ha
  have meet := le_antisymm (touch _ hd) (le_inf (s.mono hd h₁ l)
    (s.mono hd h₂ (le_add_of_nonneg_right hc)))
  have m := (E n).h_add_length (sup_le (s.mono h₁ he (le_add_of_nonneg_right hc))
    (s.mono h₂ he (by gcongr)))
  have nv (d) := mul_nonneg (h.nonneg n) (h.vol_nonneg d)
  rw [← ENNReal.add_le_add_iff_right
    (a := ENNReal.ofReal (U.c n * (vol P b (d+a) + vol P b (d+c))))
    ENNReal.ofReal_ne_top]
  apply le_trans _ ENNReal.ofReal_add_le
  conv_lhs =>
    rw [mul_add, ENNReal.ofReal_add (nv _) (nv _), ← h.length _ _ h₁, ← h.length _ _ h₂,
      ← (E n).length_sup_add_length_inf, meet, ← add_assoc, m,
      h.length _ _ he, h.length _ _ hd, ← ENNReal.ofReal_add (nv _) (nv _), ← mul_add]
  rw [← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp k) (h.nonneg n))

end OK
end Raw
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
