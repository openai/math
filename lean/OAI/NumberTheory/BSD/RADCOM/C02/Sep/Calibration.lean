module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Panel

/-!
# Size calibration

The request-dependent menu mesh and number of ordinary test items
are fixed by the request tolerance parameter. There is an admissible
repetition count for the additional (swap) test as soon as D is large.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open Real Filter

def panelMesh (p : ℕ) : ℝ := (eps p / 100000)^2

lemma panelMesh_pos (p : ℕ) : 0 < panelMesh p := by unfold panelMesh eps; positivity

lemma panel_eps_le_one (p : ℕ) : eps p ≤ 1 := by
  unfold eps; rw [div_le_one (by positivity)]; simp

lemma panelMesh_small (p : ℕ) : panelMesh p ≤ 1e-10 := calc
  _ ≤ (1 / 100000 : ℝ)^2 := by
    unfold panelMesh; have := panel_eps_le_one p; unfold eps at *; gcongr
  _ = _ := by norm_num

abbrev Grid (p : ℕ) := Fin (⌈20 / panelMesh p⌉₊ + 1)
abbrev Menu (p : ℕ) := Fin 3 × Bool × Grid p

def strike {p : ℕ} (j : Grid p) : ℝ := panelMesh p * j.val

lemma strike_nn {p : ℕ} (j : Grid p) : 0 ≤ strike j := by
  unfold strike; have := panelMesh_pos p; positivity

lemma round_strike (p : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 20) :
    ∃ j : Grid p, t ≤ strike j ∧ strike j ≤ t + panelMesh p := by
  have h := panelMesh_pos p
  refine ⟨⟨⌈t / panelMesh p⌉₊, Nat.lt_succ_of_le (Nat.ceil_mono (by gcongr))⟩, ?_⟩
  dsimp only [strike]
  constructor
  · exact (div_le_iff₀' h).mp (Nat.le_ceil _)
  · linear_combination panelMesh p * (Nat.ceil_lt_add_one
      (div_nonneg ht h.le)).le + div_mul_cancel₀ t h.ne'

/-- Reciprocal height. -/
def rises (D : ℕ) : ℝ := 2 * √(log D)

def depth (D : ℕ) : ℝ := 10 * rises D

def count (p : ℕ) : ℝ := Fintype.card (Menu p)

structure Plan extends Request where
  L : ℕ
  [ne : NeZero L]
  huge : (2 + depth D)^4 * (100 * count p + 1) ≤ L * (1e-9 : ℝ)
  tiny : height D ≤ panelMesh p
  fine : height D / 2 * count p * (1 + log (L + count p)) ≤ panelMesh p

attribute [instance] Plan.ne

open scoped Topology

lemma count_nn (p : ℕ) : 0 ≤ count p := Nat.cast_nonneg _

private lemma calibration (ρ N : ℝ) (hp : 0 < ρ) (hn : 0 ≤ N) :
    ∀ᶠ r : ℝ in atTop, ∃ L : ℕ, 0 < L ∧
      (2 + 10*r)^4 * (100*N + 1) ≤ L * (1e-9 : ℝ) ∧
      1/r ≤ ρ ∧
      1/r/2*N*(1 + log (L + N)) ≤ ρ := by
  let c := (100*N + 1) * 12^4 * 1e9
  have hc : 0 < c := by unfold c; positivity
  let b := c + 1 + N
  have hb : 0 < b := by unfold b; positivity
  have ht : Tendsto (fun r : ℝ => N/2 * ((1 + log b)/r + 4 * (log r / r)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_id.const_div_atTop (1 + log b)).add
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 4)).const_mul (N/2)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_div_atTop 1).eventually (ge_mem_nhds hp),
    ht.eventually (ge_mem_nhds hp)] with r hr h1 h2
  have hr' : 0 < r := by positivity
  refine ⟨⌈c*r^4⌉₊, by positivity, ?_, h1, ?_⟩
  · calc
      _ ≤ (12*r)^4 * (100*N + 1) := by gcongr; linarith
      _ = c*r^4 * 1e-9 := by unfold c; ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  · calc
      _ ≤ 1/r/2*N*(1 + log (b*r^4)) := by
        gcongr
        unfold b
        linear_combination (Nat.ceil_lt_add_one (show 0 ≤ c*r^4 by positivity)).le +
          (1+N) * (one_le_pow₀ (n:=4) hr)
      _ = N/2 * ((1 + log b)/r + 4 * (log r/r)) := by
        rw [log_mul hb.ne' (by positivity), log_pow]
        push_cast; ring
      _ ≤ _ := h2

lemma plans : ∃ A : ℕ → ℕ, ∀ q : Request, A q.p ≤ q.D →
    ∃ r : Plan, r.toRequest = q := by
  have h : Tendsto rises atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      ).const_mul_atTop (by norm_num)
  choose A hA using fun p => eventually_atTop.1
    (h.eventually (calibration _ _ (panelMesh_pos p) (count_nn p)))
  refine ⟨A, fun q hq => ?_⟩
  obtain ⟨L, hl, ha, hb, hc⟩ := hA _ _ hq
  exact ⟨@Plan.mk q L ⟨hl.ne'⟩ ha hb hc, rfl⟩

namespace Plan
variable (r : Plan)

def h : ℝ := height r.D
def ρ : ℝ := panelMesh r.p
def M : ℝ := depth r.D
def N : ℝ := count r.p

lemma log_pos : 0 < log r.D := Real.log_pos (by exact_mod_cast r.ge)
lemma rises_pos : 0 < rises r.D := by have := r.log_pos; unfold rises; positivity
lemma h_pos : 0 < r.h := height_pos r.ge
lemma ρ_pos : 0 < r.ρ := panelMesh_pos _
lemma M_pos : 0 < r.M := mul_pos (by norm_num) r.rises_pos
lemma N_nn : 0 ≤ r.N := count_nn _
lemma L_one : 1 ≤ (r.L : ℝ) := by exact_mod_cast NeZero.pos r.L
lemma h_le : r.h ≤ r.ρ := r.tiny
lemma ρ_small : r.ρ ≤ 1e-10 := panelMesh_small r.p
lemma h_small : r.h ≤ 1e-10 := r.h_le.trans r.ρ_small
lemma h_rises : r.h * rises r.D = 1 := div_mul_cancel₀ 1 r.rises_pos.ne'
lemma h_sqrt : r.h * √(log r.D) = 0.5 := by
  have := r.h_rises; unfold rises at this; linarith
lemma sq_log : r.h^2 * log r.D = 0.25 := by
  rw [← sq_sqrt r.log_pos.le, ← mul_pow, r.h_sqrt]; norm_num

lemma hM : r.h * r.M = 10 := by unfold M depth; linarith [r.h_rises]

lemma reserve : (2 + r.M)^4 * (100*r.N + 1) ≤ r.L * (1e-9 : ℝ) := r.huge

def u (k : ℕ) : ℝ := r.h + r.h * √(log k)

lemma h_u (k : ℕ) : r.h ≤ r.u k := by
  have := r.h_pos
  unfold u; rw [le_add_iff_nonneg_right]; positivity

lemma u_pos (k : ℕ) : 0 < r.u k := r.h_pos.trans_le (r.h_u k)

lemma fits_fee (k : ℕ) {d : ℝ} (hd : d^2 ≤ 128*(r.u k)^2 + 240*r.ρ) :
    d ≤ eps r.p / 2 + fee r.D k := by
  have he : 0 ≤ eps r.p := by unfold eps; positivity
  have hu := r.u_pos k
  have hd' : d ≤ 12*r.u k + 16*(eps r.p / 100000) := by
    refine le_of_sq_le_sq (hd.trans ?_) (by positivity)
    unfold ρ panelMesh; nlinarith
  have hh : r.h ≤ eps r.p / 100000 := by
    refine r.h_le.trans ?_; unfold ρ panelMesh; nlinarith [panel_eps_le_one r.p]
  have hf : 18 * (r.u k - r.h) = fee r.D k := by
    unfold u fee
    rw [sqrt_div' _ r.log_pos.le]
    have : √(log r.D) ≠ 0 := (sqrt_pos.mpr r.log_pos).ne'
    field_simp
    linear_combination 18 * √(log k) * r.h_sqrt
  linarith [r.h_u k]

end Plan
end OAI.NumberTheory.BSD.RADCOM.Sep
