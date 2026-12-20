module
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.BSD.C02.Slot
public import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter Topology

@[ext] structure Time where
  n : ℕ+
  t : ℕ+

def timeUF : Ultrafilter Time :=
  divUF.bind fun n => divUF.map fun t => ⟨n, t⟩

abbrev timeF : Filter Time := timeUF

lemma eventually_timeUF {P : Time → Prop} :
    (∀ᶠ i in timeF, P i) ↔ ∀ᶠ n in divF, ∀ᶠ t in divF, P ⟨n,t⟩ :=
  Iff.rfl

namespace Time

lemma tendsto_n : Tendsto n timeF divF := by
  apply tendsto_iff_eventually.2
  intro p hp
  rw [eventually_timeUF]
  exact hp.mono fun _ hn => .of_forall fun _ => hn

lemma tendsto_t : Tendsto t timeF divF := by
  apply tendsto_iff_eventually.2
  intro p hp
  rw [eventually_timeUF]
  exact .of_forall fun _ => hp

end Time

structure GridLayer where
  slot : Slot
  d : slot → ℕ+

abbrev Grid := ℕ+ → GridLayer

/-- The repetition parameter `N`. -/
def batches (n : ℕ+) : ℕ+ := n ^ 100

lemma eventually_dvd_batches (k : ℕ+) : ∀ᶠ n in divF, k ∣ batches n :=
  (eventually_dvd k).mono fun _ h => dvd_pow h (by decide)

lemma batches_cast (n : ℕ+) : (batches n : ℝ) = (n : ℝ) ^ 100 := by
  simp [batches]

section
variable (g : Grid) (M : Scale) (n : ℕ+)

def feed : ℝ :=
  Real.sqrt ((n : ℝ)^3 * M.M n * batches n * Fintype.card (g n).slot / 2)

lemma feed_pos : 0 < feed g M n := by
  unfold feed
  positivity

lemma feed_sq :
    (feed g M n)^2 =
      (n : ℝ)^3 * M.M n * batches n * Fintype.card (g n).slot / 2 :=
  Real.sq_sqrt (by positivity)

lemma feed_lb : (n : ℝ)^51 ≤ feed g M n * Real.sqrt 2 := by
  apply le_of_sq_le_sq _ (mul_nonneg (feed_pos ..).le (by positivity))
  rw [mul_pow, feed_sq, Real.sq_sqrt (by norm_num), div_mul_cancel₀ _ (by norm_num), batches_cast]
  calc ((n : ℝ)^51)^2 = (n : ℝ)^2 * 1 * (n : ℝ)^100 * 1 := by ring
       _ ≤ _ := by
         have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
         have hM : 1 ≤ (M.M n : ℝ) := by exact_mod_cast (M.M n).pos
         have hc : 1 ≤ (Fintype.card (g n).slot : ℝ) := by exact_mod_cast Fintype.card_pos
         gcongr
         norm_num

lemma tendsto_feed : Tendsto (feed g M) divF atTop :=
  tendsto_atTop_mono
    (fun n => (div_le_iff₀ (by positivity)).mpr (feed_lb g M n))
    (((tendsto_pow_atTop (by decide : (51:ℕ) ≠ 0)).comp tendsto_real).atTop_div_const
      (by positivity))

lemma tendsto_pow_div_feed {k : ℕ} (hk : k ≤ 50) :
    Tendsto (fun n : ℕ+ => (n : ℝ)^k / feed g M n) divF (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (by positivity) (feed_pos ..).le)
    (fun n => ?_) (tendsto_real.const_div_atTop (Real.sqrt 2))
  apply (div_le_div_iff₀ (feed_pos ..) (by positivity)).mpr
  rw [mul_comm (Real.sqrt 2), ← pow_succ]
  apply le_trans _ (feed_lb ..)
  exact pow_le_pow_right₀ (by exact_mod_cast n.pos) (by omega)

end

namespace GridLayer

variable (l : GridLayer)

/-- Index a repetition within a batch. -/
abbrev Zone := Σ i : l.slot, Fin ((l.d i)^2 : ℕ+)

/-- Indices of all repetitions in `N` batches. -/
abbrev Rep (N : ℕ+) := Fin N × l.Zone

lemma sum_zone (f : l.slot → ℝ) :
    (∑ z : l.Zone, f z.1) = ∑ i, (l.d i : ℝ) ^ 2 * f i := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

lemma sum_rep (f : l.slot → ℝ) (N : ℕ+) :
    (∑ r : l.Rep N, f r.2.1) = N * ∑ i, (l.d i : ℝ) ^ 2 * f i := by
  rw [Fintype.sum_prod_type]
  simp [sum_zone]

end GridLayer

/-! ### Rows for the entropy web -/

open HeckeWeil.Ent (Reg Gate)
open scoped HeckeWeil.Ent Classical

/-- Row shape at level n before repeating. -/
abbrev letter {s : Scale} (A : Reg s.ent) : Row ℕ+ :=
  fun n => { carrier := A n, fin := Fintype.ofFinite _ }

namespace Grid
variable (g : Grid) {s : Scale}

abbrev rep (n : ℕ+) := (g n).Rep (batches n)

/-- Repeated at a fixed batch count. -/
abbrev batch (A : Row ℕ+) (n N : ℕ+) : Slot :=
  .of ((g n).Rep N → A n)

/-- All repetitions. -/
abbrev reprint (A : Row ℕ+) : Row Time :=
  fun i => g.batch A i.n (batches i.n)

abbrev label (A : Reg s.ent) : Row Time :=
  g.reprint (letter A)

abbrev map {A B : Reg s.ent} (e : Gate A B) :
    Row.Iso (g.label A) (g.label B) :=
  fun i => Equiv.piCongrRight fun _ => e i.n

abbrev zip (A B : Reg s.ent) :
    Row.Iso (g.label A * g.label B) (g.label (A ×ₑ B)) :=
  fun i => (Equiv.arrowProdEquivProdArrow (g.rep i.n) (fun _ => A i.n) (fun _ => B i.n)).symm

end Grid
end OAI.NumberTheory.BSD.C02
