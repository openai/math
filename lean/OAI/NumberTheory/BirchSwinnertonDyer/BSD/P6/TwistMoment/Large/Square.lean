module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Large.Bills

/-!
# Second moment of twists via the quadratic large sieve

On each block, write the summation index as b²m with m squarefree.
For fixed b, bound the ℓ² norm of the coefficients and apply the
quadratic large sieve to the sum over m. Summing over b and over
the blocks gives `second_moment`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

namespace Large

open MeasureTheory

/-- Test packet of twists (models the primitive family here). -/
structure Pack (s : Setup) (T : ℝ) where
  nonneg : 0 ≤ T
  J : Finset ℕ+
  data : ∀ f ∈ J, Odd f.val ∧ Squarefree f.val ∧ ht f ≤ T
  t : ℕ+ → Setup
  spins : ∀ f ∈ J, s.Spins f (t f)

variable {s : Setup} {T : ℝ}

lemma Pack.height (P : Pack s T) : ∀ f ∈ P.J, ht f ≤ T :=
  fun f hf => (P.data f hf).2.2

lemma Pack.scale_eq (P : Pack s T) (f : ℕ+) (hf : f ∈ P.J) :
    scale (P.t f).N = scale s.N + ht f := by
  rw [(P.spins f hf).level, scale_sq]

/-- At fixed b the character matrix differs from chi by the
coprimality mask chi f (b²) on rows. -/
lemma Pack.term (P : Pack s T) (f : ℕ+) (hf : f ∈ P.J) (u : ℂ) (b m : ℕ+) :
    (P.t f).globe.term u (b^2*m) =
      chi f ((b:ℤ)^2) * s.globe.term u (b^2*m) * chi f m := by
  rw [Globe.term, Globe.term, Setup.globe_a, Setup.globe_a, (P.spins f hf).coeff]
  rw [PNat.mul_coe, PNat.pow_coe, Nat.cast_mul, Nat.cast_pow, chi_mul]
  ring

/-- Block on n, log heights in [L−1, L]. -/
structure Block (L : ℝ) where
  nonneg : 0 ≤ L
  I : Finset ℕ+
  size : ∀ n ∈ I, L-1 ≤ ht n ∧ ht n ≤ L

variable {L : ℝ}

lemma Block.core (B : Block L) (b : ℕ+) :
    ∀ m ∈ fiber B.I b, Squarefree m.val ∧ ht m ≤ L-2*ht b := by
  intro m hm
  refine ⟨(of_fiber hm).2, ?_⟩
  have h := (B.size _ (of_fiber hm).1).2
  simp at h
  linarith

lemma Block.widths (B : Block L) : ∀ b ∈ B.I.image width, 2*ht b ≤ L := by
  intro b hb
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
  exact (width_ht n).trans (B.size n hn).2

variable {η : ℝ} (s : Setup)

lemma coeff_bill (he : 0 < η) :
    ∃ C, ∀ (L : ℝ) (B : Block L) (u : ℂ), 0 ≤ u.re → ∀ b,
      Bill (fiber B.I b) (fun m => s.globe.term u (b^2*m)) (C + η*L - ht b) := by
  obtain ⟨C, h⟩ := term_tab he
  refine ⟨C+1/2, fun L B u hu b =>
    (flat _ (fun m hm => (B.core b m hm).2) (C - (L-1)/2 + η*L) ?_).mono (by linarith)⟩
  intro m hm
  obtain ⟨l, r⟩ := B.size _ (of_fiber hm).1
  exact (h s _ u).mono (by linarith [mul_nonneg hu (ht_nonneg (b^2*m)),
    mul_le_mul_of_nonneg_left r he.le])

lemma at_width (he : 0 < η) :
    ∃ C, ∀ (T L : ℝ) (P : Pack s T) (B : Block L) (u : ℂ), 0 ≤ u.re →
      ∀ b ∈ B.I.image width,
      Bill P.J (fun f => ∑ m ∈ fiber B.I b, (P.t f).globe.term u (b^2*m))
        (C + η*(T+2*L) + piece T L b) := by
  obtain ⟨C, h⟩ := quadratic_sieve he
  obtain ⟨D, g⟩ := coeff_bill s he
  refine ⟨C+D, fun T L P B u hu b hb => bill fun θ y k => ?_⟩
  have r := h P.nonneg (sub_nonneg.mpr (B.widths b hb)) P.J (fiber B.I b)
    (fun f => chi f ((b:ℤ)^2) * θ f) _ P.data (B.core b) (k.scale (fun f _ => tab_chi ..))
    (g L B u hu b)
  have le : max T (L-2*ht b) ≤ T+L := max_le
    (by linarith [B.nonneg]) (by linarith [P.nonneg, ht_nonneg b])
  unfold piece
  refine le_trans (le_of_eq ?_) (r.mono ?_).le
  · congr 1
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [P.term f hf]
    ring
  · linarith [mul_le_mul_of_nonneg_left le he.le]

lemma at_block (he : 0 < η) :
    ∃ C, ∀ (T L : ℝ) (P : Pack s T) (B : Block L) (u : ℂ), 0 ≤ u.re →
      Bill P.J (fun f => ∑ n ∈ B.I, (P.t f).globe.term u n)
        (C + η*(T+2*L) + weight T L) := by
  obtain ⟨C, h⟩ := at_width s he
  refine ⟨C+3, fun T L P B u hu => ?_⟩
  have g := gather T B.nonneg (B.I.image width) (fun b hb => by linarith [B.widths b hb, B.nonneg])
  exact ((bill_sum g _ (h T L P B u hu)).congr (fun f _ => group B.I _)).mono (by linarith)

/-- The block estimate on moving to the η line. -/
lemma atom_block (he : 0 < η) (small : η ≤ 1/4) :
    ∃ C, ∀ (T L : ℝ) (P : Pack s T) (B : Block L) (w : ℂ), |w.re| ≤ η →
      Bill P.J (fun f => ∑ n ∈ B.I, atom (P.t f) w n)
        (C + η*(2*T+2*L+wind w.im) + weight T L) := by
  obtain ⟨C, h⟩ := at_block s he
  obtain ⟨D, g⟩ := feather_tab he η
  refine ⟨C+D+η*scale s.N, fun T L P B w hw =>
    bill_line (fun f _ => Line.sum (fun n _ => atom_line _ (hw.trans small) n he)) ?_⟩
  intro z hz
  simp only [petal, ← Finset.mul_sum]
  refine ((h T L P B (w+z) (by simp; linarith [abs_le.mp hw])).scale
    (y := D + η * (scale s.N + T + wind w.im) - 2*wind z.im) ?_).mono (by linarith)
  intro f hf
  refine (g _ w z (hw.trans small) hz.ge hz.le).mono ?_
  rw [P.scale_eq f hf, hz]
  linarith [mul_le_mul_of_nonneg_left (P.height f hf) he.le]

/-! ## Sum the blocks -/

lemma blocks {H : ℝ} (hH : 0 ≤ H) {J : Finset ℕ+} (u : ℕ+ → ℕ+ → ℂ) (x : ℝ)
    (h : ∀ (L : ℝ), L ≤ H → ∀ B : Block L, Bill J (fun f => ∑ n ∈ B.I, u f n) x) :
    Bill J (fun f => ∑ n ∈ upto H, u f n) (x+wind H) := by
  let k (n) := ⌊H-ht n⌋₊
  let K := Finset.range (⌊H⌋₊+1)
  have km n (_ : n ∈ upto H) : k n ∈ K :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (sub_le_self _ (ht_nonneg n))))
  simp_rw [← Finset.sum_fiberwise_of_maps_to km]
  refine bill_sum (r := fun _ => 0) ?_ x (fun j hj => ?_)
  · simp [K, exp_wind, abs_of_nonneg hH]
    linarith [Nat.floor_le hH]
  rw [add_zero]
  have jle : (j : ℝ) ≤ H :=
    (Nat.le_floor_iff hH).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine h (H-j) (by simp) ⟨sub_nonneg.mpr jle, _, ?_⟩
  intro n hn
  obtain ⟨hn', rfl⟩ := Finset.mem_filter.mp hn
  unfold k
  exact ⟨by linarith [Nat.lt_floor_add_one (H-ht n)],
    by linarith [Nat.floor_le (sub_nonneg.mpr ((mem_upto _ _).mp hn'))]⟩

lemma weight_bound {H : ℝ} (hH : T ≤ H) (l : 0 ≤ L) (r : L ≤ H) :
    weight T L ≤ H/2 + wind H := by
  have hw : wind L ≤ wind H := by
    rw [← Real.exp_le_exp, exp_wind, exp_wind, abs_of_nonneg l, abs_of_nonneg (l.trans r)]
    linarith
  exact max_le (by linarith) (by linarith [wind_nonneg H])

def target (η T : ℝ) (w : ℂ) := (1/2+8*η)*T + 4*wind w.im

lemma cost_cutoff (he : 0 < η) (small : η ≤ 1/4) (hT : 0 ≤ T) (w : ℂ) :
    let H := cutoff η T w
    η*(2*T+2*H+wind w.im) + H/2 + 2*wind H ≤ -2*Real.log η + target η T w := by
  intro H
  have hw := wind_nonneg w.im
  have hH : 0 ≤ H := by unfold H cutoff; positivity
  have p := Real.add_one_le_exp (Real.log η + wind H)
  rw [Real.exp_add, exp_wind, abs_of_nonneg hH, Real.exp_log he] at p
  unfold target
  unfold H cutoff at *
  linarith [mul_le_mul_of_nonneg_right small hw,
    mul_le_mul_of_nonneg_right small (mul_nonneg he.le hT), mul_nonneg he.le hT]

lemma atom_cutoff (he : 0 < η) (small : η ≤ 1/4) :
    ∃ C, ∀ (T : ℝ) (P : Pack s T) (w : ℂ), |w.re| ≤ η →
      Bill P.J (fun f => ∑ n ∈ upto (cutoff η T w), atom (P.t f) w n)
        (C + target η T w) := by
  obtain ⟨C, h⟩ := atom_block s he small
  refine ⟨C-2*Real.log η, fun T P w hw => ?_⟩
  let H := cutoff η T w
  have ht' : T ≤ H := by
    unfold H cutoff; linarith [wind_nonneg w.im, mul_nonneg he.le P.nonneg]
  refine (blocks (P.nonneg.trans ht') _ (C + η*(2*T+2*H+wind w.im) + (H/2 + wind H))
    (fun L hl B => (h T L P B w hw).mono ?_)).mono ?_
  · linarith [weight_bound ht' B.nonneg hl, mul_le_mul_of_nonneg_left hl he.le]
  · have c := cost_cutoff he small P.nonneg w
    dsimp only at c
    unfold H
    linarith

lemma half_moment (he : 0 < η) (small : η ≤ 1/4) :
    ∃ C, ∀ (T : ℝ) (P : Pack s T) (w : ℂ), |w.re| ≤ η →
      Bill P.J (fun f => half (P.t f) w) (C + target η T w) := by
  obtain ⟨C, h⟩ := atom_cutoff s he small
  obtain ⟨D, g⟩ := truncation (scale s.N) 1 he
  refine ⟨Real.log 2 + max C D, fun T P w hw => ?_⟩
  have err := flat T P.height _ (fun f hf =>
    g (P.t f) w T (hw.trans small) P.nonneg (by rw [P.scale_eq f hf]; gcongr; exact P.height f hf))
  rw [add_assoc]
  refine ((err.mono ?_).add ((h T P w hw).mono ?_)).congr (fun f _ => (sub_add_cancel ..).symm)
  · unfold target
    linarith [le_max_right C D, wind_nonneg w.im, P.nonneg, mul_nonneg he.le P.nonneg]
  · linarith [le_max_left C D]

/-- Second moment bound, Bill notation (logarithmic bound for ℓ² norm).
Covers packets of primitive twists including f=1 and even without
local square assumptions at primes of M. -/
theorem second_moment (he : 0 < η) (small : η ≤ 1/4) :
    ∃ C, ∀ (T : ℝ) (P : Pack s T) (w : ℂ), w.re = η →
      Bill P.J (fun f => (P.t f).globe.std w)
        (C + target η T w) := by
  obtain ⟨C, h⟩ := half_moment s he small
  obtain ⟨D, g⟩ := back_tab
  let E := max 0 (D-2*η*scale s.N)
  refine ⟨Real.log 2 + (E+C), fun T P w hw => ?_⟩
  have v : |w.re| ≤ η := by rw [hw, abs_of_pos he]
  have b (f) (hf : f ∈ P.J) : Tab (back (P.t f) w) E := by
    refine (g _ _ (v.trans small)).mono (le_max_of_le_right ?_)
    rw [hw, P.scale_eq f hf]
    linarith [mul_nonneg he.le (ht_nonneg f), mul_nonneg he.le (wind_nonneg w.im)]
  have n := (h T P (-w) (by simpa)).scale b
  rw [show target η T (-w) = target η T w by simp [target]] at n
  rw [add_assoc, add_assoc]
  exact (((h T P w v).mono (le_add_of_nonneg_left (le_max_left ..))).add n).congr
    (fun _ _ => reflect _ (v.trans small))

end Large
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
