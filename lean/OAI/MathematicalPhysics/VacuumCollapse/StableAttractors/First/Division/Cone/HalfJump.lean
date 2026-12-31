module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.Cone.HalfCorona
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary

/-!
# Direction ideal

Part of angular division.
Sum up over angles, and relate the third direction to the other two.
Result: all products of components of direction differences are
`Free` (see `free_jump`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.Cone

set_option autoImplicit false

open Semi
open Torus hiding Slow D
open scoped Accelerate
attribute [local instance] Run.curr
set_option synthInstance.maxSize 512 -- for the finite product spaces

variable [Run]

variable {b : Board}
open scoped Dominance
variable (c : Cone b)

/-! ### Calculus of the ideal -/

namespace Free
variable {c} {r s : ℝ} {f g : ℋ (Desk → ℝ)}

lemma congr (hf : c.Free r f)
    (he : ∀ z : ℋ Desk, Live z c.mask → Ev (f z = g z)) :
    c.Free r g := by
  intro a ha
  apply (hf _ ha).congr
  intro z
  evt [Ev.imp_iff.mpr fun hn => he z (live_of_nz hn)] with h
  by_cases hz : c.mask z = 0
  · simp [hz]
  rw [h hz]

lemma zero : c.Free r (fun _ => 0) := by
  intro a _
  simpa using (Board.ok.zero (b := b) (r := r))

lemma add (hf : c.Free r f) (hg : c.Free r g) : c.Free r (fun z => f z + g z) := by
  intro a ha
  simp only [add_smul, smul_add]
  exact (hf _ ha).add (hg _ ha)

lemma mul (hf : c.Free r f) (hg : c.Paint g) : c.Free r (fun z => f z * g z) := by
  intro a ha
  simp only [mul_smul]
  exact hf _ fun z hz => (hg z hz).smul (ha z hz)

lemma scale (hf : c.Free r f) {u : ℋ ℝ} (hu : N.Bd (r-s) u) :
    c.Free s (fun z => u * f z) := by
  intro a ha
  apply ((hf _ ha).scale hu).congr
  intro z
  evt []
  rw [mul_smul, smul_comm u]

lemma mono (hf : c.Free r f) (h : s ≤ r) : c.Free s f :=
  fun a ha m hm => hf a ha m (by dominance only [hm, h])

lemma neg (hf : c.Free r f) : c.Free r (fun z => -f z) := by
  intro a ha
  simp only [neg_smul, smul_neg]
  exact (hf _ ha).neg

lemma sub (hf : c.Free r f) (hg : c.Free r g) : c.Free r (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {ι : Type} [Fintype ι] {f : ι → ℋ (Desk → ℝ)}
    (hf : ∀ i, c.Free r (f i)) : c.Free r (fun z => ∑ i, f i z) := by
  intro a ha
  simp only [Finset.sum_smul, Finset.smul_sum]
  exact Board.ok.sum fun i => hf i _ ha

lemma range (n : ℋ ℕ) (hn : N.Bd 0 (Nat.cast (R := ℝ) n))
    (f : ℋ (ℕ → Desk → ℝ))
    (hf : ∀ i : ℋ ℕ, Ev (i < n) → c.Free r (f i)) :
    c.Free r (fun z => ∑ i ∈ Finset.range n, f i z) := by
  intro a ha
  simp only [Finset.sum_smul, Finset.smul_sum]
  apply Board.ok.finset (fun i z => c.mask z • f i z • a z) (by simpa)
  exact fun i hi => hf i (by simpa using hi) _ ha

end Free

/-! ### Dyadic partition -/

def scale (i : ℕ) := (2:ℝ) / 2^i

lemma scale_soft (i : ℋ ℕ) : Soft (scale i) := by
  have h : Ev (1 ≤ (2:ℝ)^i) := Ev.all (one_le_pow₀ (by norm_num))
  unfold Soft scale
  dominance! only [h]

lemma last_scale (s : ℝ) (hs : 0 < s) :
    ∃ n : ℋ ℕ, N.Bd 0 (Nat.cast (R := ℝ) n) ∧ N.Mag (-s/2) (scale n) := by
  obtain ⟨hw, hn⟩ := N.dyadic_index (d := s/2) (by positivity)
  refine ⟨_, hn, ?_⟩
  unfold DSS.level at hw
  unfold scale
  dominance! only [hw]

lemma patch_corona (a : ℋ Tri) : Corona (patch c.mask false a) := by
  intro q hq
  have he : Ev (1/2 ≤ len q.2) := hq.mem
    (Ev.all (isClosed_le continuous_const (continuous_len.comp continuous_snd)))
    fun _ hy => hy.mono fun h =>
      (domeRing_loc (fun he => h (by simp [patch, band, he]))).1.trans (norm_le_len _)
  dominance only [he]

section
variable (k l : D)

lemma free_band (cap : Bool) {i : ℋ ℕ} (hi : N.Lo (-(low b.p)/2) (scale i))
    (halt : cap = true → N.Bd (-(low b.p)/2) (scale i)) :
    c.Free (2 * spread b.p) (fun z => c.jump 2 z k * c.jump 2 z l *
      band cap ((scale i)⁻¹ • c.turn z)) := by
  intro a ha
  have halt' : N.Bd (-(low b.p)/2) (scale i) ∨ Corona (patch c.mask cap a) := by
    cases cap
    · exact Or.inr (c.patch_corona a)
    · exact Or.inl (halt rfl)
  apply (fixed_angle (c := c) (scale_soft i) hi (c.window.patch_wide ha cap) halt' k l).congr
  intro z
  evt []
  rw [run, patch, smul_comm _ (c.mask z), smul_smul]

omit [Run] in
lemma partition (n : ℕ) {w : X 3} (h : len w ≤ 2) :
    band true ((scale n)⁻¹ • w) +
      ∑ i ∈ Finset.range n, band false ((scale i)⁻¹ • w) = 1 := by
  have hscale (i : ℕ) : 2 * (scale i)⁻¹ = (scale (i+1))⁻¹ := by
    simp only [scale, pow_succ, inv_div]
    ring
  have hone : len ((scale 0)⁻¹ • w) ≤ 1 := by
    norm_num [scale]
    linarith
  simp only [band, Bool.false_eq_true, ↓reduceIte, domeRing, smul_smul, hscale]
  rw [Finset.sum_range_sub' (fun i => dome ((scale i)⁻¹ • w)),
    add_sub_cancel, dome_one ((norm_le_len _).trans hone)]

/-- All jump products for port 2 are free, even after spending twice the spread. -/
lemma free_double :
    c.Free (2 * spread b.p) (fun z => c.jump 2 z k * c.jump 2 z l) := by
  obtain ⟨n, hn, hs⟩ := last_scale _ b.low_pos
  have hi (i : ℋ ℕ) (hi : Ev (i < n)) : N.Lo (-(low b.p)/2) (scale i) := by
    apply hs.2.mono_left
    evt [hi]
    unfold scale
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
    norm_num
  apply ((c.free_band k l true hs.2 (fun _ => hs.1)).add
    (Free.range n hn (fun i z => c.jump 2 z k * c.jump 2 z l *
        band false ((scale i)⁻¹ • c.turn z)) fun i ih =>
      c.free_band k l false (hi i ih) (by simp))).congr
  intro z hz
  evt [c.lit hz] with hz
  rw [← Finset.mul_sum, ← mul_add, partition n hz.turn_le, mul_one]

end

/-! ### The remaining port -/

lemma free_delta (n : D) :
    c.Free (fee b.p) (fun z => c.delta z n) := by
  intro a ha
  apply ((Tangent.trivial c).delta_ok (c.window.patch_wide ha true) n).congr
  intro z
  evt []
  simp only [run, patch, band, smul_zero, dome_one (by simp : ‖(0 : X 3)‖ ≤ 1),
    ↓reduceIte, one_smul]
  rw [smul_comm]

lemma free_delta_peak :
    c.Free (fee b.p) (fun z => b.pair z τ (c.delta z)) := by
  have hf (n) : c.Paint (fun z => (b.metric z).inv 0 n) :=
    fun z hz => ((c.inverse_f z hz).apply 0).apply n
  apply (Free.sum (fun n => (c.free_delta n).mul (hf n))).congr
  intro z _
  evt []
  change _ = (b.metric z).inv.bil _ _
  rw [Mat.bil_axis_left]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma Lit.jump_eq {c : Cone b} [Cur] {z : Desk} (h : c.Lit z) :
    b.pair z τ (c.delta z) • c.front 1 z - c.delta z -
      c.weight 2 z • c.jump 2 z = c.weight 0 z • c.jump 0 z := by
  rw [h.delta_eq]
  simp only [map_add, map_smul, h.front_peak, smul_eq_mul, jump]
  module

lemma jump_f (i : Port) : c.Paint (c.jump i) :=
  fun z hz => (c.front_f 1 z hz).sub (c.front_f i z hz)

/-- Change port in the first jump factor, at cost at most the spread.
Do this one factor at a time to control errors (involving delta). -/
lemma transfer (i : Port) (k : D) {r : ℝ} (hr : r ≤ spread b.p)
    {f : ℋ (Desk → ℝ)} (hf : c.Paint f)
    (h : c.Free (r + spread b.p) (fun z => c.jump 2 z k * f z)) :
    c.Free r (fun z => c.jump i z k * f z) := by
  fin_cases i
  case «1» =>
    exact Free.zero.congr fun z _ => Ev.all (by simp [jump])
  case «2» =>
    exact h.mono (le_add_of_nonneg_right b.spread_nn)
  change c.Free r (fun z => c.jump 0 z k * f z)
  have hd : N.Bd (fee b.p - r) (b.t 0)⁻¹ := by
    unfold fee
    dominance only [b.ht 0, hr, (b.bounds 0).1, b.spread_nn]
  have hs : N.Bd (r + spread b.p - r) (b.t 2 / b.t 0) := by
    unfold spread
    dominance! only [b.ht 0, b.ht 2, (b.bounds 2).2]
  have hw := ((c.free_delta_peak.mul (fun z hz => (c.front_f 1 z hz).apply k)).sub
    (c.free_delta k)).mul hf
  apply (((hw.scale hd).sub ((h.scale hs).mul (c.impulse_f 2))).mul
    (fun z hz => (c.impulse_f 0 z hz).inv (c.impulse_lo hz 0))).congr
  intro z hz
  evt [c.lit hz, (b.ht 0).2.ne_zero] with h hn
  have he := congrFun h.jump_eq k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weight] at he
  field_simp [h.impulse_ne]
  linear_combination f z * he

/-- Products of two components of direction differences are free. -/
lemma free_jump (i j : Port) (k l : D) :
    c.Free 0 (fun z => c.jump i z k * c.jump j z l) := by
  have hp i k : c.Paint (fun z => c.jump i z k) :=
    fun z hz => (c.jump_f i z hz).apply k
  apply c.transfer i k b.spread_nn (hp j l)
  rw [zero_add]
  exact (c.transfer j l le_rfl (hp 2 k) (by rw [← two_mul]; exact c.free_double l k)).congr
    (fun _ _ => Ev.all (mul_comm ..))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.Cone
