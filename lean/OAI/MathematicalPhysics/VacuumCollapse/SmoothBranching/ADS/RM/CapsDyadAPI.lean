module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsDyadLP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsBealsAPI

/-!
# Dyadic operator sums

Think of the series as indexed by scales `p = g ^ k` (`g > 1`). If
the term at `p` has order `r` at cost `p ^ (m-r)`, for every (standard)
`r`, then the whole series has order `m`.

* `Shift.dyad`, `Rough.dyad`, `Smooth.dyad`.
* `Principal.dyad`: same for principal symbols, when they are supported
  outside larger and larger balls.

For the `Rough`/`Smooth` results we commute through the sum: partial
sums are bounded at suitable weights, so we can multiply left and right
despite unbounded test operators.

Series convergence means `Summable` (internally) in matrix topology;
to get this conclusion use `ShiftSeries.dyad` and `ShiftSeries.summable`.

Part of the operator-analytic techniques used to implement the calculus of
ADS; compare the spatial spectral partitions for H (ADS L1690–1702).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra Filter
open scoped Topology

section
variable {I J : Type} {α : Hy Type} {b : Budget} {A : Hy ℝ} {m g : ℝ} {i j : Lane}
  [HPeriod] {T : [UIdx] → α → COp I J} {S : Hy (ℕ → COp I J)} {tan : Bool}

/-! ## Shift series -/

/-- Uniform shift estimates on partial sums. -/
@[expose] def ShiftSeries (b : Budget) (A : Hy ℝ) (m : ℝ) (i j : Lane)
    (T : [UIdx] → α → COp I J) : Prop :=
  ∀ s : ℝ, OMSeries b (i.wt (s+m)) (j.wt s) T A

namespace ShiftSeries

theorem summable (h : ShiftSeries b A m i j T) : Ev (Summable T) :=
  (h 0).summable

theorem sum (h : ShiftSeries b A m i j T) (s : [UIdx] → Finset α) :
    Shift b A m i j (∑ a ∈ s, T a) := ⟨fun t => (h t).sum s⟩

theorem tsum (h : ShiftSeries b A m i j T) :
    Shift b A m i j (∑' a, T a) := ⟨fun t => (h t).tsum⟩

theorem dyad (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Shift b (A * (g ^ k) ^ (m-r)) r i j (S k)) :
    ShiftSeries b A m i j S := by
  intro s
  simp only [Lane.wt_eq]
  refine RMSeries.dyad hg (fun k u _ v _ => ?_)
  let r := m + u - v
  have e : s + v + r = s + m + u := by dsimp [r]; ring
  have f : m - r = v - u := by dsimp [r]; ring
  simpa only [Lane.wt_eq, e, f] using (h k r).bound (s+v)

theorem weak (h : ShiftSeries b A m i j T) :
    OMSeries b (full (max m 0)) 1 T A := by
  have h0 := h 0
  simp only [zero_add, Lane.wt_zero] at h0
  refine h0.wmono_ev (.of_forall ?_) (.of_forall le_rfl)
  intro
  refine (i.wt_mono (le_max_left m 0)).trans ?_
  cases i
  · exact le_rfl
  · exact temp_le_full (le_max_right ..)

end ShiftSeries

theorem Shift.dyad (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Shift b (A * (g ^ k) ^ (m-r)) r i j (S k)) :
    Shift b A m i j (∑' k, S k) :=
  (ShiftSeries.dyad hg h).tsum

/-! ## Adic series -/

/-- Shift series estimates, also tested after commutators. -/
@[expose] def AdicSeries (tan : Bool) (b : Budget) (A : Hy ℝ) (m : ℝ) (i j : Lane)
    (T : [UIdx] → α → COp I J) : Prop :=
  ∀ ⦃c : Budget⦄, b ≤ c → ∀ l, (∀ p ∈ l, Probe.Valid tan c p) →
    ShiftSeries c A (m - gainWord l) i j (fun a => adWord l (T a))

namespace AdicSeries

theorem shift (h : AdicSeries tan b A m i j T) : ShiftSeries b A m i j T := by
  simpa using h le_rfl [] (by simp)

theorem sum (h : AdicSeries tan b A m i j T) (s : [UIdx] → Finset α) :
    Adic tan b A m i j (∑ a ∈ s, T a) := by
  refine ⟨fun hc l hl => ?_⟩
  simp only [adWord_sum]
  exact (h hc l hl).sum s

theorem dyad (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Adic tan b (A * (g ^ k) ^ (m-r)) r i j (S k)) :
    AdicSeries tan b A m i j S := by
  intro c hc l hl
  refine ShiftSeries.dyad hg fun k r => ?_
  have e : m - (r + gainWord l) = m - gainWord l - r := by ring
  simpa only [add_sub_cancel_right, e] using (h k (r + gainWord l)).test hc l hl

end AdicSeries

section

variable [RoughAPI] [Fintype I] [Fintype J]

theorem Probe.Valid.maps_full {p : Probe} (hp : p.Valid tan b) (s : ℝ) :
    Ev (MMaps (full (s+1)) (full s) (p.op (I := I))) := by
  cases p with
  | vector v => exact (hp.1.shift_momOp.bound s).maps
  | scalar f =>
    change Coeff b 1 f at hp
    exact ((hp.shift_scalarOp.order zero_le_one).bound s).maps
  | clock d =>
    have hc := coeff_clockFn (b := b) d
    exact ((hc.shift_scalarOp.order zero_le_one).bound s).maps

theorem ShiftSeries.hasSum_ad (h : ShiftSeries b A m i j T) {p : Probe} (hp : p.Valid tan b) :
    Ev (HasSum (fun a => p.ad (T a)) (p.ad (∑' a, T a))) := by
  obtain ⟨_, hm, _⟩ := h.weak
  have hl := hp.maps_full (I := J) (-1)
  simp only [neg_add_cancel, SobWt.zero] at hl
  filter_upwards [hm, hl, hp.maps_full (I := I) (max m 0)] with _ hm hl hr
  exact (hm.hasSum_const_mul hl).sub (hm.hasSum_mul hr)

namespace AdicSeries

theorem adWord_tsum (h : AdicSeries tan b A m i j T) {c : Budget} (hc : b ≤ c)
    (l) (hl : ∀ p ∈ l, Probe.Valid tan c p) :
    Ev (adWord l (∑' a, T a) = ∑' a, adWord l (T a)) := by
  induction l with
  | nil => exact .of_forall (by intro; simp only [adWord_nil])
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
    filter_upwards [ih hl, (h hc l hl).hasSum_ad hp] with _ ih g
    simp only [adWord_cons, ih]
    exact g.tsum_eq.symm

theorem tsum (h : AdicSeries tan b A m i j T) :
    Adic tan b A m i j (∑' a, T a) :=
  ⟨fun hc l hl => (h hc l hl).tsum.congr ((h.adWord_tsum hc l hl).mono fun e => e.symm)⟩

end AdicSeries

theorem Adic.dyad (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Adic tan b (A * (g ^ k) ^ (m-r)) r i j (S k)) :
    Adic tan b A m i j (∑' k, S k) :=
  (AdicSeries.dyad hg h).tsum

theorem Rough.dyad (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Rough b (A * (g ^ k) ^ (m-r)) r i j (S k)) :
    Rough b A m i j (∑' k, S k) :=
  Adic.dyad hg h

theorem Smooth.dyad (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Smooth b (A * (g ^ k) ^ (m-r)) r (S k)) :
    Smooth b A m (∑' k, S k) :=
  Adic.dyad hg h

end

/-! ## High tails -/

theorem Smooth.dyad_tail [RoughAPI] [Fintype I] [Fintype J] (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Smooth b (A * (g ^ k) ^ (m-r)) r (S k))
    (n : Hy ℕ) :
    Smooth b (A / g ^ n) (m+1) ((∑' k, S k) - ∑ k ∈ Finset.range n, S k) := by
  let s : Hy (Set ℕ) := (↑(Finset.range n) : Set ℕ)ᶜ
  have ht := (AdicSeries.dyad hg (show ∀ (k : Hy ℕ) (r : ℝ), Adic false b
      (A * (g ^ k) ^ (m-r)) r .F .F (S k) from h)).shift.summable
  have he : Ev ((∑' k, s.indicator S k) = (∑' k, S k) - ∑ k ∈ Finset.range n, S k) := by
    filter_upwards [ht] with _ ht
    rw [eq_sub_iff_add_eq, ← tsum_subtype, add_comm]
    exact ht.sum_add_tsum_compl
  refine Smooth.congr (Smooth.dyad hg ?_) he
  intro k r
  by_cases hk : Ev (k ∈ s)
  · refine Smooth.congr ((h k r).mono ?_) (hk.mono fun h => (Set.indicator_of_mem h S).symm)
    refine .of_abs_le ?_
    filter_upwards [hk] with _ hk
    have he : n ≤ k := not_lt.mp (fun h => hk (Finset.mem_range.mpr h))
    have gp (i : ℕ) : 0 < g ^ i := pow_pos (zero_lt_one.trans hg) _
    rw [show m+1-r = m-r+1 by ring, Real.rpow_add (gp k), Real.rpow_one,
      div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, abs_mul (A * _)]
    refine le_mul_of_one_le_right (abs_nonneg _) (le_trans ?_ (le_abs_self _))
    exact (one_le_div (gp n)).mpr (pow_le_pow_right₀ hg.le he)
  · exact Smooth.zero.congr ((ev_not.mpr hk).mono fun h => (Set.indicator_of_notMem h S).symm)

end

/-! ## Symbol estimates -/

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {b : Budget} {A : Hy ℝ} {m g : ℝ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Dyad

/-- A jet estimate for a hyperfinite sum, by the sum of the absolute costs. -/
theorem jet_sum {ι : Type} [Nonempty ι] {f : Hy (ι → E → F)} {D : Hy (ι → ℝ)} {x : Hy E}
    (h : ∀ i : Hy ι, AllJetAt b (D i) (f i) x) (s : Hy (Finset ι)) :
    AllJetAt b (∑ i ∈ s, |D i|) (fun y => ∑ i ∈ s, f i y) x := by
  intro k
  obtain ⟨C, hC, _, he⟩ := jetAt_uniform b (fun _ => True) (fun _ => k) D f (fun _ => x)
    (fun i _ => h i k)
  have hc := hC.mul (.refl (∑ i ∈ s, |D i|))
  simp only [one_mul] at hc
  apply JetAt.of_bound hc
  filter_upwards [he] with _ he
  refine ⟨ContDiffAt.sum fun i _ => (he i trivial).1, ?_⟩
  rw [Finset.mul_sum, show (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i from
    funext fun _ => (Finset.sum_apply ..).symm]
  exact (jnorm_sum (fun i _ => (he i trivial).1)).trans
    (Finset.sum_le_sum fun i _ => (he i trivial).2)

private theorem jet_geo {f : Hy (ℕ → E → F)} {x : Hy E} {q : Hy ℝ}
    (hq : Ev (0 < q)) (hg : 1 < g)
    (h : ∀ k : Hy ℕ, AllJetAt b (A * matchCost q (g^k)) (f k) x) (s : Hy (Finset ℕ)) :
    AllJetAt b A (fun y => ∑ i ∈ s, f i y) x := by
  have hc := (Budget.Bound.refl A).mul (b.of_bound (.const (geoCost g)))
  simp only [mul_one] at hc
  refine (jet_sum (D := fun k => A * matchCost q (g^k)) h s).mono
    (Budget.Bound.trans (.of_abs_le ?_) hc)
  filter_upwards [hq] with _ hq
  have hm (k : ℕ) := (matchCost_pos hq (pow_pos (zero_lt_one.trans hg) k))
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  simp only [abs_mul, abs_of_pos (geoCost_pos hg), abs_of_pos (hm _), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_matchCost_le hg hq _) (abs_nonneg _)

end Dyad

open Dyad

section

variable {n : ℕ} {x p : Hy (V n)}

theorem SymbolAt.dyad_sum {f : Hy (ℕ → PS n → E)} (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), SymbolAt b (A * (g ^ k) ^ (m-r)) r (f k) x p)
    (s : Hy (Finset ℕ)) :
    SymbolAt b A m (fun z => ∑ k ∈ s, f k z) x p := by
  unfold SymbolAt at *
  refine jet_geo (f := fun k (z : PS n) => f k (x + z.1, p + brk p • z.2))
    (.of_forall (brk_pos p)) hg (fun k => ?_) s
  have hm : Ev (matchCost (brk p) (g ^ k) = brk p / g ^ k ∨
      matchCost (brk p) (g ^ k) = g ^ k / brk p) := .of_forall (min_choice ..)
  rcases ev_or.mp hm with him | him
  · refine (h k (m+1)).mono (.of_abs_le ?_)
    filter_upwards [him] with _ he
    rw [he, show m - (m+1) = -1 by ring,
      Real.rpow_neg (pow_nonneg (zero_lt_one.trans hg).le _),
      Real.rpow_add (brk_pos _), Real.rpow_one, Real.rpow_one]
    exact le_of_eq (congrArg _ (by ring))
  · refine (h k (m-1)).mono (.of_abs_le ?_)
    filter_upwards [him] with _ he
    rw [he, show m - (m-1) = 1 by ring,
      Real.rpow_sub (brk_pos _), Real.rpow_one, Real.rpow_one]
    exact le_of_eq (congrArg _ (by ring))

private theorem sameAt {f f' : Hy (PS n → E)} (h : SymbolAt b A m f x p)
    (e : Ev (f' =ᶠ[𝓝 (x,p)] f)) :
    SymbolAt b A m f' x p := by
  unfold SymbolAt at h ⊢
  apply h.congr
  filter_upwards [e] with _ e
  have t : Tendsto (fun z : PS n => (x+z.1,p + brk p • z.2)) (𝓝 0) (𝓝 (x,p)) := by
    have g : Continuous (fun z : PS n => (x+z.1,p + brk p • z.2)) := by fun_prop
    simpa using g.tendsto 0
  exact t.eventually e

end

/-! ## Principal series -/

namespace Dyad

/-- Past some scale all symbol terms vanish identically for frequencies
in a neighborhood. -/
@[expose] def Clears {G : Type} [Zero G] (a : ℕ → ESU → V 4 → G) : Prop :=
  ∀ ξ : V 4, 1 < ‖ξ‖ → ∃ n : ℕ, ∀ᶠ ζ in 𝓝 ξ, ∀ k ≥ n, ∀ q, a k q ζ = 0

omit [NormedSpace ℝ E] in
private theorem Clears.head {a : ℕ → ESU → V 4 → E} (h : Clears a) (hg : 1 < g)
    {x : PS 4} (q : PS 4 → ESU) (p : PS 4 → V 4)
    (hp : Continuous p) (hi : 1 < ‖p x‖) (R : ℝ) :
    ∃ n : ℕ, R ≤ g ^ n ∧
      ∀ᶠ z in 𝓝 x, (∑' k, a k (q z) (p z)) = ∑ k ∈ Finset.range n, a k (q z) (p z) := by
  obtain ⟨k, hk⟩ := h _ hi
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt R hg
  refine ⟨max k l, hl.le.trans (pow_le_pow_right₀ hg.le (le_max_right ..)), ?_⟩
  filter_upwards [(hp.tendsto x).eventually hk] with z hz
  exact tsum_eq_sum (fun i hi =>
    hz _ ((le_max_left k l).trans (by simpa using hi)) _)

end Dyad

variable [HPeriod]

theorem Symbol.dyad {a : Hy (ℕ → ESU → V 4 → E)} (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Symbol b (A * (g ^ k) ^ (m-r)) r (a k))
    (hf : Ev (Clears a)) : Symbol b A m (fun q p => ∑' k, a k q p) where
  per := by
    have hp : Ev (∀ k p, 1 < ‖p‖ → Per (fun q => a k q p)) :=
      ev_forall.mpr fun k => (h k m).per
    filter_upwards [hp] with _ hp
    exact fun p hi q => tsum_congr fun k => hp k p hi q
  jet s x p hx hp := by
    have he : Ev (∃ n : ℕ, ∀ᶠ z in 𝓝 (x,p),
        (∑' k, a k (s.pt z.1) z.2) = ∑ k ∈ Finset.range n, a k (s.pt z.1) z.2) := by
      filter_upwards [hf, hp] with _ hf hp
      obtain ⟨n, _, e⟩ := hf.head hg (x := (x,p)) (fun z => s.pt z.1) Prod.snd continuous_snd hp 0
      exact ⟨n, e⟩
    obtain ⟨n, he⟩ := ev_exists.mp he
    have head := SymbolAt.dyad_sum (f := fun k z => a k (s.pt z.1) z.2) hg
      (fun k r => (h k r).jet s x p hx hp) (Finset.range n)
    exact sameAt head he

variable {I J : Type}

omit [HPeriod] in
private theorem probe_prefix [Period] (T : COp I J) (f : ℕ → COp I J) (l : Finset ℕ)
    (s : Patch) (z : PS 4) :
    s.probe meshCap (T - ∑ k ∈ l, f k) z =
      s.probe meshCap T z - ∑ k ∈ l, s.probe meshCap (f k) z := by
  ext j i
  simp only [Patch.probe, Matrix.of_apply, MatOp.sub_ap, MatOp.sum_ap,
    map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, Matrix.sub_apply, Matrix.sum_apply,
    mul_sub, Finset.mul_sum]

variable [Fintype I] [Fintype J] [RoughAPI] [BealsAPI] [LocalGeoAPI]

-- Split at a frequency high above the probe. Then even allowing the
-- usual order-`m+1` size on the tail gives the desired order-`m-1` bound.

private theorem tail_probe {S : Hy (ℕ → COp I J)}
    (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Smooth b (A * (g ^ k) ^ (m-r)) r (S k))
    (s : Hy Patch) (x ξ : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/8))
    (n : Hy ℕ) (hn : Ev (brk ξ ^ 2 ≤ g ^ n)) :
    SymbolAt b A (m-1)
      (s.probe meshCap ((∑' k, S k) - ∑ k ∈ Finset.range n, S k)) x ξ := by
  have ht := (Smooth.dyad_tail hg h n).probe (bump_meshCap b) s x ξ
    (r := 1/8) (by norm_num) hx
  unfold SymbolAt at ht ⊢
  refine ht.mono (.of_abs_le ?_)
  filter_upwards [hn] with _ hn
  have gp := pow_pos (zero_lt_one.trans hg) n
  rw [show m+1 = m-1+2 by ring, Real.rpow_add (brk_pos _), Real.rpow_two,
    div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, abs_mul (A * _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (by rw [abs_of_nonneg (div_nonneg (sq_nonneg _) gp.le)]; exact (div_le_one gp).mpr hn)

/-- Summing principal symbols and operators. We assume the symbols are
locally eventually zero at high dyadic indices (`Clears`). -/
theorem Principal.dyad {S : Hy (ℕ → COp I J)} {a : Hy (ℕ → FSym I J)} (hg : 1 < g)
    (h : ∀ (k : Hy ℕ) (r : ℝ), Principal b (A * (g ^ k) ^ (m-r)) r (S k) (a k))
    (hf : Ev (Clears a)) :
    Principal b A m (∑' k, S k) (fun q p => ∑' k, a k q p) where
  smooth := Smooth.dyad hg fun k r => (h k r).smooth
  symbol := Symbol.dyad hg (fun k r => (h k r).symbol) hf
  test s x ξ hx hi := by
    -- Choose a high cutoff index capturing all symbols at this frequency.
    have he : Ev (∃ n : ℕ, brk ξ ^ 2 ≤ g ^ n ∧ ∀ᶠ z in 𝓝 (x,ξ),
        s.inChart (fun q p => ∑' k, a k q p) z =
        ∑ k ∈ Finset.range n, s.inChart (a k) z) := by
      filter_upwards [hf, hi] with _ hf hi
      exact hf.head hg (x := (x,ξ)) (fun z => s.pt z.1) (fun z => s.freq z.1 *ᵥ z.2)
        ((s.contDiff_freq.continuous.comp continuous_fst).matrix_mulVec continuous_snd) hi _
    obtain ⟨n, he⟩ := ev_exists.mp he
    let tail : Hy (PS 4 → Matrix J I ℂ) :=
      s.probe meshCap ((∑' k, S k) - ∑ k ∈ Finset.range n, S k)
    let head : Hy (PS 4 → Matrix J I ℂ) :=
      fun z => ∑ k ∈ Finset.range n, (s.probe meshCap (S k) - s.inChart (a k)) z
    have ht : SymbolAt b A (m-1) tail x ξ :=
      tail_probe (S := S) hg (fun k r => (h k r).smooth) s x ξ hx n he.left
    have hh : SymbolAt b A (m-1) head x ξ := by
      refine SymbolAt.dyad_sum (f := fun k => s.probe meshCap (S k) - s.inChart (a k))
        hg (fun k r => ?_) (Finset.range n)
      simpa only [show m - (r + 1) = m - 1 - r by ring, add_sub_cancel_right]
        using (h k (r+1)).test s x ξ hx hi
    have hm : SymbolAt b A (m-1) (tail + head) x ξ := by
      unfold SymbolAt at ht hh ⊢
      exact ht.add hh
    refine sameAt hm ?_
    filter_upwards [he.right] with _ hloc
    filter_upwards [hloc] with z hz
    dsimp only [Pi.add_apply, Pi.sub_apply, tail, head]
    rw [hz, Finset.sum_sub_distrib, probe_prefix, ← add_sub_assoc, sub_add_cancel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
