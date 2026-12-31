module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Case
import Mathlib.Analysis.Complex.ExponentialBounds

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Buds

/-!
# Asymptotic sizes of ordinary exponents

`Trend` is measured in log units per n!, so the trend of the exact
rounded exponent times `exp u` is the duration itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open Filter Topology Digit

def Trend (o : OrdFrame) (p : Nat.Primes) (f : ℕ → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun n => f n * logP p / n.factorial) o.U.f (𝓝 r)

variable {o : OrdFrame} {p : Nat.Primes}
  {f g : ℕ → ℝ} {r s : ℝ}

theorem Trend.add (h : o.Trend p f r) (i : o.Trend p g s) :
    o.Trend p (fun n => f n + g n) (r+s) := by
  simpa only [Trend, add_mul, add_div] using Tendsto.add h i

theorem Trend.sub (h : o.Trend p f r) (i : o.Trend p g s) :
    o.Trend p (fun n => f n - g n) (r-s) := by
  simpa only [Trend, sub_mul, sub_div] using Tendsto.sub h i

theorem Trend.left (c : ℝ) (h : o.Trend p f r) :
    o.Trend p (fun n => c * f n) (c*r) := by
  simpa only [Trend, mul_assoc, mul_div_assoc] using Tendsto.const_mul c h

theorem Trend.right (h : o.Trend p f r) (c : ℝ) :
    o.Trend p (fun n => f n * c) (r*c) := by
  simpa only [mul_comm _ c] using h.left c

theorem Trend.congr (h : o.Trend p f r) (e : f =ᶠ[o.U.f] g) :
    o.Trend p g r :=
  Tendsto.congr' (eventuallyEq_of_mem e fun _ hx => by rw [hx]) h

theorem Trend.lt (h : o.Trend p f r) (i : o.Trend p g s) (hrs : r < s) :
    ∀ᶠ n in o.U.f, f n < g n := by
  filter_upwards [Tendsto.eventually_lt h i hrs] with n hn
  exact lt_of_mul_lt_mul_right (by
    exact (div_lt_div_iff_of_pos_right (by positivity)).mp hn) (logP_pos p).le

theorem Trend.nat_sub {a b : ℕ → ℕ}
    (h : o.Trend p (fun n => ↑(a n)) r) (i : o.Trend p (fun n => ↑(b n)) s)
    (hle : ∀ᶠ n in o.U.f, b n ≤ a n) :
    o.Trend p (fun n => ↑(a n - b n)) (r-s) := by
  refine (h.sub i).congr ?_
  filter_upwards [hle] with n hn
  rw [Nat.cast_sub hn]

variable (o p)

theorem tendsto_ceil {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => (⌈n.factorial*r⌉₊:ℝ) / n.factorial) o.U.f (𝓝 r) := by
  have h : Tendsto (fun n => r + 1/(n.factorial:ℝ)) o.U.f (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).add
      (tendsto_const_nhds.div_atTop o.tends (a := (1:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · intro n
    rw [le_div_iff₀' (by positivity)]
    exact Nat.le_ceil _
  · intro n
    rw [div_le_iff₀' (by positivity), mul_add, mul_one_div, div_self (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le

theorem trend_ceil {r : ℝ} (hr : 0 ≤ r) :
    o.Trend p (fun n => ⌈n.factorial*r⌉₊) (r * logP p) := by
  simpa only [Trend, div_mul_eq_mul_div] using (o.tendsto_ceil hr).mul_const (logP p)

theorem trend_ticks {r : ℝ} (hr : 0 ≤ r) :
    o.Trend p (fun n => ticks p r n) r := by
  simpa only [Trend, div_mul_eq_mul_div, max_eq_left hr, logPrime,
    div_mul_cancel₀ _ (logP_pos p).ne'] using
      ((tends_ticks p r).mono_left o.free).mul_const (logP p)

theorem trend_const (r : ℝ) : o.Trend p (fun _ => r) 0 :=
  tendsto_const_nhds.div_atTop o.tends

theorem trend_depth (H : ℝ) (u : ℕ → ℝ) :
    o.Trend p (fun n => Real.exp (u n) * roundDepth p n.factorial H (u n)) H := by
  have hr : Tendsto (fun n => Real.exp (u n) * ((roundRadius p n.factorial (u n):ℝ) * logP p))
      o.U.f (𝓝 1) := by
    have h : Tendsto (fun n => 1 + logP p / (n.factorial + 1)) o.U.f (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := logP p)).div_atTop (tendsto_atTop_add_const_right _ _ o.tends))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
    · intro n
      simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using mul_le_mul_of_nonneg_left
        (roundRadius_bounds p n.factorial (u n)).1.le (Real.exp_pos (u n)).le
    · intro n
      simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] using
        mul_le_mul_of_nonneg_left (roundRadius_bounds p n.factorial (u n)).2 (Real.exp_pos (u n)).le
  have ht := (tendsto_roundTemp H).comp <|
    tendsto_atTop_mono Nat.self_le_factorial (tendsto_id'.mpr o.free)
  have h := ht.mul hr
  rw [mul_one] at h
  apply h.congr
  intro n
  simp only [Function.comp_apply, roundDepth]
  push_cast
  rw [eq_div_iff (by positivity)]
  ring

theorem forall_ev {I : Type*} [Nonempty I] {P : ℕ → I → Prop}
    (h : ∀ u : ℕ → I, ∀ᶠ n in o.U.f, P n (u n)) :
    ∀ᶠ n in o.U.f, ∀ i, P n i := by
  classical
  filter_upwards [h (fun n => Classical.epsilon (fun i => ¬ P n i))] with n hn
  by_contra! hc
  exact Classical.epsilon_spec hc hn

variable {o p}

theorem Trend.depth_lt (h : o.Trend p f s) {H : ℝ} (hlt : H < s) :
    ∀ᶠ n in o.U.f, ∀ u,
      Real.exp u * roundDepth p n.factorial H u < f n :=
  o.forall_ev fun u => (o.trend_depth p H u).lt h hlt

theorem Trend.lt_depth (h : o.Trend p f s) {H : ℝ} (hlt : s < H) :
    ∀ᶠ n in o.U.f, ∀ u,
      f n < Real.exp u * roundDepth p n.factorial H u :=
  o.forall_ev fun u => h.lt (o.trend_depth p H u) hlt

theorem depth_lt {H I : ℝ} (hlt : H < I) :
    ∀ᶠ n in o.U.f, ∀ u,
      roundDepth p n.factorial H u < roundDepth p n.factorial I u := by
  refine o.forall_ev fun u => ?_
  filter_upwards [(o.trend_depth p H u).lt (o.trend_depth p I u) hlt] with n hn
  exact_mod_cast lt_of_mul_lt_mul_left hn (Real.exp_pos (u n)).le

theorem depth_le {H I : ℝ} (hle : H ≤ I) :
    ∀ᶠ n in o.U.f, ∀ u,
      roundDepth p n.factorial H u ≤ roundDepth p n.factorial I u := by
  rcases hle.eq_or_lt with rfl|h
  · exact Eventually.of_forall fun _ _ => le_rfl
  filter_upwards [depth_lt (o := o) (p := p) h] with _ hn
  exact fun _ => (hn _).le

theorem depth_nonneg {H : ℝ} (h : 0 ≤ H) :
    ∀ᶠ n in o.U.f, ∀ u, 0 ≤ roundDepth p n.factorial H u := by
  filter_upwards [depth_le (o := o) (p := p) h] with n hn u
  simpa [roundDepth] using hn u

theorem Width.Pure.exists_trend {W : Width o} (h : W.Pure p) :
    ∃ k : ℕ → ℕ, (∀ n, (W.L n : ℕ) = p.val ^ k n) ∧ o.Trend p (fun n => k n) W.w := by
  choose k hk using h
  refine ⟨k,hk,W.tends.congr ?_⟩
  intro n
  rw [hk, Nat.cast_pow, Real.log_pow]

theorem Width.Pure.eventually_dvd {W V : Width o} (hW : W.Pure p) (hV : V.Pure p)
    (hw : W.w < V.w) :
    ∀ᶠ n in o.U.f, (W.L n : ℕ) ∣ (V.L n : ℕ) := by
  obtain ⟨k,hk,kt⟩ := hW.exists_trend
  obtain ⟨l,hl,lt⟩ := hV.exists_trend
  filter_upwards [kt.lt lt hw] with n hn
  rw [hk, hl]
  exact pow_dvd_pow _ (by exact_mod_cast hn.le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

end

/-!
# Precision and comparisons of slots

A covering slab certifies activity at a width. We give the literal
p-power annihilation before length calculation. The bound is charge
`N h log p` plus requested depth at the left end; for a short bar
`N = 1`. E.g., this gives enough precision in realization:box,
without a hypothesis of being unramified.

We use `p : Nat.Primes` throughout the rest of the development.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Digit OrdFrame Filter

structure Cover (p : Nat.Primes) {F : GField} (X : Profile F.G) where
  x : ℝ
  y : ℝ
  h : ℝ
  N : ℕ
  nonneg : 0 ≤ h
  width : y - x ≤ N * logP p
  cover : X ≤ .slab x y h

variable {F : GField} {p : Nat.Primes} {X Y : Profile F.G}
  {o : OrdFrame}

namespace Cover
variable (C : Cover p X)

def charge : ℝ := C.N * (C.h * logP p)

theorem charge_nonneg : 0 ≤ C.charge :=
  mul_nonneg (by positivity) (mul_nonneg C.nonneg (logP_pos p).le)

def smaller (h : Y ≤ X) : Cover p Y := { C with cover := h.trans C.cover }

def short (x y : ℝ) {h : ℝ} (hh : 0 ≤ h) (hw : y - x ≤ logP p)
    (hX : X ≤ .slab x y h) : Cover p X :=
  ⟨x,y,h,1,hh,by simpa using hw,hX⟩

instance : Nonempty (Cover p X) := by
  obtain ⟨y,hy⟩ := X.exists_timeBound
  let x := -y - 1
  obtain ⟨A,hA⟩ := X.bdd
  obtain ⟨N,hN⟩ := exists_nat_gt ((y-x)/logP p)
  refine ⟨⟨x,y,max A 0,N,le_max_right ..,
    (div_le_iff₀ (logP_pos p)).mp hN.le, ?_⟩⟩
  intro z
  by_cases hz : X z = 0
  · rw [hz]
    exact Profile.nonneg_apply ..
  obtain ⟨hxz,hyz⟩ := abs_le.mp (hy z hz)
  rw [Profile.slab, Profile.bar_mem (z := z) MeasurableSet.univ _ ⟨⟨(sub_one_lt _).trans_le hxz, hyz⟩, trivial⟩]
  exact (((le_abs_self _).trans (hA z)).trans (le_max_left ..)).trans (le_max_left ..)

end Cover

namespace Bin
variable (b : Bin F) (p : Nat.Primes)

theorem length_bound : b.y - b.x ≤ logP p :=
  b.narrow.trans <| (le_trans (by norm_num) Real.log_two_gt_d9.le).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le))

def cover : Cover p b.profile :=
  .short _ _ b.h_pos.le (b.length_bound p) (by
    intro z
    simp only [profile, Profile.colored, Profile.slab, Profile.coe_bar, Set.indicator,
      TimeGroup.mem_rect, Set.mem_univ, and_true]
    split_ifs <;> simp_all)

theorem cover_charge : (b.cover p).charge = b.active p := by
  simp [cover, Cover.charge, Cover.short, active, logP]

end Bin

def Active (p : Nat.Primes) (X : Profile F.G) (w : ℝ) : Prop :=
  ∃ C : Cover p X, C.charge ≤ w

theorem Active.mono {w s : ℝ} (h : Active p X w) (hY : Y ≤ X) (hle : w ≤ s) :
    Active p Y s := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C.smaller hY, hC.trans hle⟩

theorem eventually_active (p : Nat.Primes) (X : Profile F.G) :
    ∀ᶠ w in atTop, Active p X w := by
  obtain ⟨C⟩ : Nonempty (Cover p X) := inferInstance
  filter_upwards [eventually_ge_atTop C.charge] with _ h
  exact ⟨C,h⟩

variable (ι : F →+* Cp p)
local notation "T" => AinfOrder p F

theorem Cover.horizontal [BoxBranchAPI] (C : Cover p X)
    {k : ℕ → ℕ} {w H : ℝ} (hk : o.Trend p (fun n => k n) w)
    (h : H < (w - C.charge) * Real.exp C.x) :
    ∀ᶠ n in o.U.f, ∀ u, (p.val : T) ^ k n ∈ slotIdeal ι X 0 H n u := by
  filter_upwards [((hk.sub ((o.trend_ceil p C.nonneg).left C.N)).right _).depth_lt h] with n hn u
  simp only [slotIdeal, Pi.zero_apply, pow_zero, one_mul]
  exact precision_word ι C.nonneg C.width C.cover _ _ (hn u).le


theorem Cover.preciseV [BoxBranchAPI] (C : Cover p X)
    {v : ℕ → ℕ} {s H : ℝ} (hv : o.Trend p (fun n => v n) s)
    {U : Width o} (hu : U.Pure p)
    (hH : 0 ≤ H) (h : H < (U.w - s - C.charge) * Real.exp C.x) :
    Precise U (slotIdeal ι X v H) := by
  obtain ⟨k,he,hk⟩ := hu.exists_trend
  have hw := pos_of_mul_pos_left (hH.trans_lt h) (Real.exp_pos _).le
  have hle : ∀ᶠ n in o.U.f, v n ≤ k n := by
    filter_upwards [hv.lt hk (by linarith [C.charge_nonneg])] with n hn
    exact_mod_cast hn.le
  filter_upwards [C.horizontal ι (hk.nat_sub hv hle) h, hle] with n hn hnk u _
  simp only [slotIdeal, Pi.zero_apply, pow_zero, one_mul] at hn
  rw [he, Nat.cast_pow, show k n = v n + (k n - v n) by omega, pow_add]
  exact boxPair_mul_mem _ (hn u)

theorem Cover.precise [BoxBranchAPI] (C : Cover p X)
    {U : Width o} (hu : U.Pure p)
    {H : ℝ} (h : H < (U.w - C.charge) * Real.exp C.x) :
    Precise U (slotIdeal ι X 0 H) := by
  obtain ⟨k,he,hk⟩ := hu.exists_trend
  filter_upwards [C.horizontal ι hk h] with n hn u _
  rw [he, Nat.cast_pow]
  exact hn u

theorem Bin.precise [BoxBranchAPI] (b : Bin F) {U : Width o} (hu : U.Pure p)
    {H : ℝ} (h : b.precision p H < U.w) :
    Precise U (slotIdeal ι b.profile 0 H) := by
  refine (b.cover p).precise ι hu ?_
  rw [b.cover_charge]
  change H < _ * Real.exp b.x
  rw [precision, Real.exp_neg, ← div_eq_mul_inv, ← lt_sub_iff_add_lt', div_lt_iff₀ (Real.exp_pos _)] at h
  exact h

/-- Cofinal filter of pure precisions. -/
def larger (o : OrdFrame) (p : Nat.Primes) : Filter (Width o) :=
  comap Width.w atTop ⊓ 𝓟 {W | W.Pure p}

lemma larger_tendsto : Tendsto Width.w (larger o p) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma larger_pure : ∀ᶠ U in larger o p, U.Pure p :=
  mem_inf_of_right (mem_principal_self _)

lemma larger_ppow : Tendsto (o.ppow p) atTop (larger o p) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · exact tendsto_atTop_mono (fun s => le_max_left s _) tendsto_id
  · exact Eventually.of_forall (ppow_pure p)

instance : (larger o p).NeBot := larger_ppow.neBot

variable (X) in
theorem larger_precise [BoxBranchAPI] (H : ℝ) :
    ∀ᶠ U in larger o p, Precise U (slotIdeal ι X 0 H) := by
  obtain ⟨C⟩ : Nonempty (Cover p X) := inferInstance
  filter_upwards [larger_pure, larger_tendsto.eventually (eventually_gt_atTop
    (H / Real.exp C.x + C.charge))] with U hu h
  exact C.precise ι hu ((div_lt_iff₀ (Real.exp_pos _)).mp ((lt_sub_iff_add_lt ..).mpr h))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
