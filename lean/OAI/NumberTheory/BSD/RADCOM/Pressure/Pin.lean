module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Set
open scoped Topology NNReal

variable {L : Type*} [ValLat L] {D : Deg L ℝ} {x y : L} {t s c : ℝ}

lemma pinCost_of_host (hy : ∀ ⦃x⦄, D.Reg x → x ≤ y) (t s : ℝ) :
    D.pinCost y t s = t * len y - D.H (-t) := by
  rw [pinCost, ← P_empty]
  exact congrArg (_ - ·) (D.P_loss_congr fun _ hx ↦ by simp [gap_of_le (hy hx)])

lemma pinCost_restrict_le (D : Deg L ℝ) (y : L) (t s : ℝ) :
    (D.restrict (· ≤ y)).pinCost y t s =
      t * len y - (D.restrict (· ≤ y)).H (-t) :=
  pinCost_of_host (D := D.restrict (· ≤ y)) (fun _ hx ↦ hx.2) _ _

lemma pinCost_shift (D : Deg L ℝ) (x : L) (c t s : ℝ) :
    (D.shift c).pinCost x t s = D.pinCost x (t+c) (s-c) - c * len x := by
  rw [pinCost, pinCost, P_shift, show t+c+(s-c) = t+s by ring]
  ring

lemma Same.pinCost_eq {E : Deg L ℝ} (h : D.Same E) :
    D.pinCost = E.pinCost := by
  funext x t s
  rw [pinCost, pinCost, h.P_eq]

variable [OrderBot L] [LenZero L]

namespace Feasible
variable (h : D.Feasible)
include h

lemma le_pinCost_iff :
    c ≤ D.pinCost x t s ↔ ∀ y, D.Reg y →
      c ≤ -D.deg y + t * gap x y + s * gap y x := by
  simp only [pinCost, ← D.pinCost_pObj, le_sub_comm (a := c), h.P_le_iff]

lemma pinCost_lt_iff :
    D.pinCost x t s < c ↔ ∃ y, D.Reg y ∧ -D.deg y + t * gap x y + s * gap y x < c := by
  simp [← not_le, h.le_pinCost_iff]

lemma pinCost_le (x : L) (t s : ℝ) (hy : D.Reg y) :
    D.pinCost x t s ≤ -D.deg y + t * gap x y + s * gap y x :=
  h.le_pinCost_iff.mp le_rfl y hy

lemma pinCost_le_neg (hx : D.Reg x) (t s : ℝ) : D.pinCost x t s ≤ -D.deg x := by
  simpa using h.pinCost_le x t s hx

lemma pinCost_le_d1 (x : L) (t : ℝ) (hy : D.Reg y) :
    D.pinCost x t t ≤ -D.deg y + t * d1 x y := by
  rw [d1, mul_add, ← add_assoc]
  exact h.pinCost_le x t t hy

lemma le_pinCost_diag_iff :
    c ≤ D.pinCost x t t ↔ ∀ y, D.Reg y → c ≤ -D.deg y + t * d1 x y := by
  simp only [h.le_pinCost_iff, d1, mul_add, ← add_assoc]

lemma pinCost_nonneg (hn : ∀ y, D.Reg y → D.deg y ≤ 0) (x : L)
    (ht : 0 ≤ t) (hs : 0 ≤ s) : 0 ≤ D.pinCost x t s :=
  h.le_pinCost_iff.mpr fun y hy ↦ add_nonneg
    (add_nonneg (neg_nonneg.mpr (hn y hy)) (mul_nonneg ht (gap_nonneg ..)))
    (mul_nonneg hs (gap_nonneg ..))

lemma pinCost_mono (x : L) {u v : ℝ} (ht : t ≤ u) (hs : s ≤ v) :
    D.pinCost x t s ≤ D.pinCost x u v :=
  h.le_pinCost_iff.mpr fun _ hy ↦ (h.pinCost_le x t s hy).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (gap_nonneg ..)))
    (mul_le_mul_of_nonneg_right hs (gap_nonneg ..)))

lemma monotone_pinCost (x : L) : Monotone (fun t ↦ D.pinCost x t t) :=
  fun _ _ hts ↦ h.pinCost_mono x hts hts

lemma pinCost_of_lower (hx : ∀ ⦃y⦄, D.Reg y → x ≤ y) (t s : ℝ) :
    D.pinCost x t s = -s * len x - D.H s := by
  apply eq_of_forall_le_iff
  intro c
  rw [h.le_pinCost_iff, le_sub_comm (c := D.H s), h.H_le_iff]
  refine forall_congr' fun y ↦ imp_congr_right fun hy ↦ ?_
  rw [gap_of_le (hx hy), gap_of_ge (hx hy), le_sub_comm (a := D.score _ _), score]
  ring_nf

lemma pinCost_bot (t s : ℝ) : D.pinCost ⊥ t s = -D.H s := by
  simp [h.pinCost_of_lower (x := ⊥) (fun _ _ ↦ bot_le), LenZero.len_bot]

lemma sub_pinCost_le (ht : 0 ≤ t + s) (x y : L) :
    D.pinCost x t s - D.pinCost y t s ≤ t * gap x y + s * gap y x := by
  have k : D.P (.single (t+s) y) t - D.P (.single (t+s) x) t ≤ (t+s) * gap y x := by
    simpa using h.P_change (q := Pens.single (t+s) y)
      ((Pens.single_nonneg (t+s) x).mpr ht) rfl t
  rw [pinCost, pinCost]
  linear_combination k - t * gap_sub_rev x y

lemma abs_sub_pinCost_le (ht : 0 ≤ t + s) (x y : L) :
    |D.pinCost x t s - D.pinCost y t s| ≤ max t s * d1 x y := by
  have aux (x y : L) : D.pinCost x t s - D.pinCost y t s ≤ max t s * d1 x y := by
    rw [d1, mul_add]
    exact (h.sub_pinCost_le ht x y).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left ..) (gap_nonneg ..))
      (mul_le_mul_of_nonneg_right (le_max_right ..) (gap_nonneg ..)))
  exact abs_sub_le_iff.mpr ⟨aux x y, by rw [d1_comm]; exact aux y x⟩

lemma abs_sub_pinCost_diag_le (ht : 0 ≤ t) (x y : L) :
    |D.pinCost x t t - D.pinCost y t t| ≤ t * d1 x y := by
  simpa using h.abs_sub_pinCost_le (add_nonneg ht ht) x y

lemma pinCost_le_restrict {r : L → Prop} (ne : ∃ x, D.Reg x ∧ r x) (x : L) (t s : ℝ) :
    D.pinCost x t s ≤ (D.restrict r).pinCost x t s :=
  sub_le_sub_left (h.P_restrict_le ne _ _) _

lemma concaveOn_pinCost (x : L) : ConcaveOn ℝ univ (Function.uncurry (D.pinCost x)) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨t, s⟩ _ ⟨u, v⟩ _ a b ha hb hab
  simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [h.le_pinCost_iff]
  intro y hy
  linear_combination a * h.pinCost_le x t s hy + b * h.pinCost_le x u v hy - D.deg y * hab

lemma concaveOn_pinCost_diag (x : L) : ConcaveOn ℝ univ (fun t ↦ D.pinCost x t t) :=
  ⟨convex_univ, fun {a} _ {b} _ ↦ (h.concaveOn_pinCost x).2 (mem_univ (a,a)) (mem_univ (b,b))⟩

variable [TopologicalSpace L] [ContinuousLen L] [ContinuousInf L] {α : Type*}

lemma continuous_pinCost' [TopologicalSpace α] {f : α → L} {g k : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun i ↦ D.pinCost (f i) (g i) (k i)) :=
  (hg.mul hf.len).sub (h.continuous_P' (Pens.continuous_single (hg.add hk) hf) hg)

lemma tendsto_pinCost_params {l : Filter α} {f : α → L} {g k : α → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 t)) (hk : Tendsto k l (𝓝 s)) :
    Tendsto (fun i ↦ D.pinCost (f i) (g i) (k i)) l (𝓝 (D.pinCost x t s)) :=
  ((h.continuous_pinCost' (α := L × ℝ × ℝ) continuous_fst continuous_snd.fst
    continuous_snd.snd).tendsto _).comp (hf.prodMk_nhds (hg.prodMk_nhds hk))

end Feasible

lemma Feasible.exists_le_pinCost (h : D.Feasible) {δ : ℝ} (hδ : 0 < δ)
    (near : ∀ y, D.Reg y → d1 y x < δ → c ≤ -D.deg y) :
    ∃ t : ℝ, c ≤ D.pinCost x t t := by
  obtain ⟨b, hb⟩ := h.bdd
  let t := max 0 ((c + b) / δ)
  have ht : 0 ≤ t := le_max_left ..
  have ht' : c + b ≤ t * δ := (div_le_iff₀ hδ).mp (le_max_right ..)
  refine ⟨t, h.le_pinCost_diag_iff.mpr fun y hy ↦ ?_⟩
  rw [d1_comm]
  rcases lt_or_ge (d1 y x) δ with hl | hl
  · exact (near y hy hl).trans (le_add_of_nonneg_right (mul_nonneg ht (d1_nonneg ..)))
  · linarith only [hb hy, ht', mul_le_mul_of_nonneg_left hl ht]

lemma Feasible.pinCost_scale_le (h : D.Feasible) (hn : ∀ y, D.Reg y → D.deg y ≤ 0)
    (x : L) (t s : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    D.pinCost x (c*t) (c*s) ≤ c * D.pinCost x t s := by
  have cp : 0 < c := zero_lt_one.trans_le hc
  rw [← div_le_iff₀' cp, h.le_pinCost_iff]
  intro y hy
  rw [div_le_iff₀' cp]
  apply (h.pinCost_le x _ _ hy).trans
  linear_combination mul_nonneg (sub_nonneg.mpr hc) (neg_nonneg.mpr (hn y hy))

lemma Feasible.antitoneOn_pinCost_ratio (h : D.Feasible) (hn : ∀ y, D.Reg y → D.deg y ≤ 0)
    (x : L) :
    AntitoneOn (fun t ↦ D.pinCost x t t / t) (Ioi 0) := by
  intro t ht s hs hts
  rw [mem_Ioi] at ht hs
  change _ / _ ≤ _ / _
  rw [div_le_iff₀' hs, ← mul_div_assoc, ← div_mul_eq_mul_div]
  simpa [div_mul_cancel₀ _ ht.ne'] using
    h.pinCost_scale_le hn x t t ((one_le_div ht).mpr hts)

end OAI.NumberTheory.BSD.RADCOM.Deg
