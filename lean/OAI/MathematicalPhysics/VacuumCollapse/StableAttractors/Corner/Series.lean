module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Planet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.LogsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped EvRW Price

/-!
# Polyhomogeneous expansions

At a face, grade estimates by powers of the small parameter `w`
(radius or inverse radius to a quarter power). At order n we start
at power −n. For a truncation length j the remainder is bounded
in all conormal seminorms with weight `w^(j−n−ε)`.

`Rate` is the shorthand for conormal bounds here.

`Series` means an expansion with specified terms and the two types
of control we need: estimates to each fixed order, and eventual
internal validity to all orders.

We prove [V] K3 toolkit facts: algebra, estimation and uniqueness.
See `Rim` for more (including Borel).
-/

open Gauge Filter Topology

namespace Face

def w (f : Face) (x : Pt) : ℝ := rad x ^ f.slope

variable {h : Hub} {f : Face} {x : Pt}

theorem cone : f.rim h ⊆ h.cone := by
  cases f
  · exact h.punct_cone
  · exact fun _ hx => ⟨hx.1, lt_of_lt_of_le zero_lt_one hx.2⟩

theorem zone_of : f.rim h ⊆ f.zone h := by
  cases f
  · exact fun _ hx => hx
  · exact fun _ hx => hx.1

theorem open_zone : IsOpen (f.zone h) := by
  cases f
  · exact h.open_punct
  · exact h.open_cyl

theorem pos (hx : x ∈ f.rim h) : 0 < rad x := (cone hx).2

theorem w_pos (hx : x ∈ f.rim h) : 0 < f.w x := Real.rpow_pos_of_pos (pos hx) _

theorem w_le (hh : h.Good) (hx : x ∈ f.rim h) : f.w x ≤ 1 := by
  cases f
  · exact Real.rpow_le_one (pos hx).le (hh.rad_le hx) (by norm_num [slope])
  · exact Real.rpow_le_one_of_one_le_of_nonpos hx.2 (by norm_num [slope])

theorem w_pow (d : ℝ) : f.w x ^ d = rad x ^ (f.slope * d) :=
  (Real.rpow_mul (rad_nonneg x) _ _).symm

theorem slope_ne : f.slope ≠ 0 := by cases f <;> norm_num [slope]

end Face

/-! ### Rates -/

def Rate (G : Gauge) (h : Hub) (f : Face) (d : ℝ) (u : ℋ W) : Prop :=
  CN G (f.rim h) (fun x => f.w x ^ d) u

variable {G : Gauge} {h : Hub} {f : Face} {d e : ℝ} {u v : ℋ W} {n j k m : ℕ}

namespace Rate

theorem zero : Rate G h f d 0 := fun _ _ => Sym.zero

theorem congr (hu : Rate G h f d u)
    (eq : Ev (∀ x ∈ f.rim h, v =ᶠ[𝓝 x] u)) : Rate G h f d v :=
  fun x hx => (hu x hx).congr (by evt [eq, hx]; exact eq _ hx)

theorem congr_zone (hu : Rate G h f d u)
    (eq : Ev (Set.EqOn v u (f.zone h))) : Rate G h f d v :=
  hu.congr <| eq.mono fun e _ hx => e.eventuallyEq_of_mem
    (Face.open_zone.mem_nhds (Face.zone_of hx))

theorem add (hu : Rate G h f d u) (hv : Rate G h f d v) : Rate G h f d (u+v) :=
  fun x hx => (hu x hx).add (hv x hx)

theorem neg (hu : Rate G h f d u) : Rate G h f d (-u) := fun x hx => (hu x hx).neg

theorem sub (hu : Rate G h f d u) (hv : Rate G h f d v) : Rate G h f d (u-v) :=
  fun x hx => (hu x hx).sub (hv x hx)

theorem clm (hu : Rate G h f d u) (L : ℂ →L[ℝ] ℂ) :
    Rate G h f d (fun x => L (u x)) :=
  fun x hx => (hu x hx).clm L

theorem mono (hu : Rate G h f d u) (hh : h.Good) (he : e ≤ d) : Rate G h f e u := by
  intro x hx
  apply (hu x hx).mono
  apply Dom.of_le; evt [hx]
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (Face.w_pos hx) _)]
  exact Real.rpow_le_rpow_of_exponent_ge (Face.w_pos hx) (Face.w_le hh hx) he

theorem mul (hu : Rate G h f d u) (hv : Rate G h f e v) :
    Rate G h f (d+e) (u*v) := by
  intro x hx
  apply ((hu x hx).mul (hv x hx)).mono
  apply Dom.refl.congr_right
  evt [hx]
  rw [Real.rpow_add (Face.w_pos hx)]

theorem sum {ι : Type} (s : Finset ι) {g : ℋ (ι → W)}
    (hg : ∀ i ∈ s, Rate G h f d (g i)) : Rate G h f d (∑ i ∈ s, g i) := by
  simpa only [← Finset.sum_apply] using
    (show Rate G h f d (fun x => ∑ i ∈ s, g i x) from fun x hx =>
       Sym.sum s fun i hi => hg i hi x hx)

end Rate

@[ev_congr]
theorem Logs.swap (e : Ev (u = v)) : Logs G h d u ↔ Logs G h d v :=
  ⟨fun h => h.congr e, fun h => h.congr (e.mono fun p => p.symm)⟩

derive_ev Rate
derive_ev Allowed
derive_ev Expansion
derive_ev PH

namespace Allowed

theorem rate (hu : Allowed G h f n j u) (hh : h.Good) (he : e < j-(n:ℝ)) :
    Rate G h f e u := by
  intro x hx
  let r := e-(j-n)
  have hr : r < 0 := sub_neg.mpr he
  have hz := hu.logs.slack (hx.mono fun p => Face.cone p)
    (mul_ne_zero f.slope_ne hr.ne) (by
      evt [hx]
      rw [← Face.w_pow]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (Face.w_pos hx) (Face.w_le hh hx) hr.le)
  have : f.power n j + f.slope * r = f.slope * e := by
    unfold Face.power; dsimp [r]; ring
  simpa only [this, Face.w_pow] using hz

theorem zero : Allowed G h f n j 0 := ⟨Logs.zero, fun _ => Ev.all rfl⟩

theorem add (hu : Allowed G h f n j u) (hv : Allowed G h f n j v) :
    Allowed G h f n j (u+v) := by
  refine ⟨hu.logs.add hv.logs, fun p => ?_⟩
  evt [hu.parity p, hv.parity p] with u0 v0
  rw [u0, v0, add_zero]

theorem clm (hu : Allowed G h f n j u) (L : ℂ →L[ℝ] ℂ) :
    Allowed G h f n j (fun x => L (u x)) :=
  ⟨hu.logs.clm L, fun p => (hu.parity p).mono fun h => by funext; simp [h]⟩

theorem neg (hu : Allowed G h f n j u) : Allowed G h f n j (-u) :=
  hu.clm (-.id ℝ ℂ)

theorem mul (hu : Allowed G h f n j u) (hv : Allowed G h f m k v) :
    Allowed G h f (n+m) (j+k) (u*v) := by
  constructor
  · rw [show f.power (n+m) (j+k) = f.power n j + f.power m k by
      unfold Face.power; push_cast; ring]
    exact hu.logs.mul hv.logs
  · intro bad
    by_cases p : n ≡ j [MOD 4]
    · exact (hv.parity (fun q => bad (p.add q))).mono fun h => by rw [h, mul_zero]
    · exact (hu.parity p).mono fun h => by rw [h, zero_mul]

theorem sum {ι : Type} (s : Finset ι) {g : ℋ (ι → W)}
    (hg : ∀ i ∈ s, Allowed G h f n j (g i)) :
    Allowed G h f n j (∑ i ∈ s, g i) :=
  seq_sum_induction _ add zero hg

end Allowed

/-- Partial sum of length `j`, so `approx g j` is `below (j+1) g`. -/
def below (j : ℕ) (g : ℕ → W) := ∑ k ∈ Finset.range j, g k

@[simp] theorem below_zero (g : ℕ → W) : below 0 g = 0 := by simp [below]

theorem below_succ (g : ℕ → W) : below (j+1) g = below j g + g j :=
  Finset.sum_range_succ g j

namespace Expansion

variable {g l : ℋ (ℕ → W)}

theorem error_rate_iff :
    CN G (f.rim h) (fun x => rad x ^ (f.power n j + f.slope/2)) u ↔
      Rate G h f (j+1/2-(n:ℝ)) u := by
  unfold Rate
  rw [show f.power n j + f.slope / 2 = f.slope * (j + 1/2 - (n:ℝ)) by
    unfold Face.power; ring]
  simp only [Face.w_pow]

theorem error_rate (hu : Expansion G h f n u g) (j : ℕ) :
    Rate G h f (j+1/2-(n:ℝ)) (u - below (j+1) g) :=
  error_rate_iff.mp (hu.error j)

/-- The remainder estimate with arbitrary positive slack. -/
theorem tail (hu : Expansion G h f n u g) (hh : h.Good) (j : ℕ)
    (he : e < j - (n:ℝ)) :
    Rate G h f e (u - below j g) := by
  simpa only [below_succ, ← sub_sub, sub_add_cancel] using
    ((hu.error_rate j).mono hh (by price)).add ((hu.allowed j).rate hh he)

theorem rate (hu : Expansion G h f n u g) (hh : h.Good) (he : e < -(n:ℝ)) :
    Rate G h f e u := by
  simpa using (hu.tail hh 0 (by simpa using he))

theorem zero : Expansion G h f n 0 0 where
  smooth := Ev.all (fun _ _ => contDiffAt_const)
  core _ := Evenly.const (Dom.const _)
  allowed _ := .zero
  error j := by
    simp only [approx, Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    exact error_rate_iff.mpr .zero

theorem congr (hu : Expansion G h f n u g) (eq : Ev (Set.EqOn u v (f.zone h))) :
    Expansion G h f n v g where
  smooth := by
    evt [hu.smooth, eq] with hs e
    exact fun x hx => (hs x hx).congr_of_eventuallyEq
      (e.symm.eventuallyEq_of_mem <| Face.open_zone.mem_nhds hx)
  core hi := by
    subst f
    exact (hu.core rfl).locality <| eq.mono fun e _ hx =>
      e.symm.eventuallyEq_of_mem (Face.open_zone.mem_nhds hx.1)
  allowed := hu.allowed
  error j := error_rate_iff.mpr <| (hu.error_rate j).congr_zone <| eq.mono fun e x hx =>
    show v x - _ = u x - _ from congrArg (· - _) (e hx).symm

theorem add (hu : Expansion G h f n u g) (hv : Expansion G h f n v l) :
    Expansion G h f n (u+v) (g+l) where
  smooth := by evt [hu.smooth, hv.smooth] with a b; exact fun x h => (a x h).add (b x h)
  core h := (hu.core h).add (hv.core h)
  allowed j := (hu.allowed j).add (hv.allowed j)
  error j := by
    apply error_rate_iff.mpr
    simp only [approx, Pi.add_apply, Finset.sum_add_distrib, add_sub_add_comm]
    exact (hu.error_rate j).add (hv.error_rate j)

theorem clm (hu : Expansion G h f n u g) (L : ℂ →L[ℝ] ℂ) :
    Expansion G h f n (fun x => L (u x)) (fun j x => L (g j x)) where
  smooth := hu.smooth.mono fun a _ h => L.contDiff.contDiffAt.comp _ (a _ h)
  core h := (hu.core h).clm L
  allowed j := (hu.allowed j).clm L
  error j := by
    apply error_rate_iff.mpr
    apply ((hu.error_rate j).clm L).congr_zone
    evt []; intro x _
    simp [approx, below, Finset.sum_apply]

theorem neg (hu : Expansion G h f n u g) : Expansion G h f n (-u) (-g) :=
  hu.clm (-.id ℝ ℂ)

theorem sub (hu : Expansion G h f n u g) (hv : Expansion G h f n v l) :
    Expansion G h f n (u-v) (g-l) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

end Expansion

def convolve (g l : ℕ → W) (j : ℕ) : W :=
  ∑ p ∈ Finset.antidiagonal j, g p.1 * l p.2

private theorem below_convolve (g l : ℕ → W) (j : ℕ) :
    below j (convolve g l) = ∑ k ∈ Finset.range j, g k * below (j-k) l := by
  simp only [below, convolve,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => g a * l b), Finset.mul_sum]
  exact Finset.sum_range_diag_flip j (fun a b => g a * l b)

private theorem tail_convolve (u v : W) (g l : ℕ → W) (j : ℕ) :
    u*v - below j (convolve g l) =
      (u - below j g)*v + ∑ k ∈ Finset.range j, g k * (v - below (j-k) l) := by
  rw [below_convolve]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, below]
  ring

variable {g l : ℋ (ℕ → W)}

/-- Product expansion by convolution. Estimate each summand in
`tail_convolve`, allowing both factors 1/4 slack in `w`-order. -/
theorem Expansion.mul (hu : Expansion G h f n u g) (hv : Expansion G h f m v l)
    (hh : h.Good) :
    Expansion G h f (n+m) (u*v) (convolve g l) where
  smooth := by evt [hu.smooth, hv.smooth] with a b; exact fun x h => (a x h).mul (b x h)
  core h := (hu.core h).mul (hv.core h)
  allowed j := Allowed.sum _ fun p hp => by
    obtain rfl := (Finset.mem_antidiagonal.mp hp).symm
    exact (hu.allowed _).mul (hv.allowed _)
  error j := by
    apply Expansion.error_rate_iff.mpr
    change Rate _ _ _ _ (u*v - below (j+1) (convolve g l))
    simp only [tail_convolve]
    apply Rate.add
    · exact ((hu.tail hh (j+1) (e := j+3/4-n) (by price)).mul
        (hv.rate hh (e := -(m:ℝ)-1/4) (by price))).mono hh (by price)
    · apply Rate.sum
      intro k hk
      have := Finset.mem_range.mp hk
      exact (((hu.allowed k).rate hh (e := k-(n:ℝ)-1/4) (by price)).mul
        (hv.tail hh _ (e := j+3/4-k-m) (by price))).mono hh (by price)

/-! ### Uniqueness -/

namespace Face

def tip : Face → Filter ℝ
  | .outer => 𝓝[>] 0
  | .inner => atTop

instance : f.tip.NeBot := by cases f <;> unfold tip <;> infer_instance

theorem tip_pos : ∀ᶠ r in f.tip, 0 < r := by
  cases f
  · exact self_mem_nhdsWithin
  · exact eventually_gt_atTop _

variable {x : Pt}

/-- Spatial half-rays enter the domain near the end. -/
theorem eventually_rim (hx : x ∈ h.cone) :
    ∀ᶠ s in f.tip, dilate s x ∈ f.rim h := by
  have ht : |x 0 - h.t| < h.R := hx.1
  have hr := hx.2
  cases f with
  | outer =>
    let e := (h.R - |x 0 - h.t|) / (4 * rad x)
    have pe : 0 < e := by dsimp [e]; price
    filter_upwards [Ioo_mem_nhdsGT pe] with s hs
    show (|dilate s x 0 - h.t| + 4 * rad (dilate s x) < h.R) ∧ 0 < rad (dilate s x)
    rw [dilate_time, rad_dilate hs.1.le]; dsimp [e] at hs
    price +ideal
  | inner =>
    filter_upwards [eventually_ge_atTop (rad x)⁻¹] with s hs
    refine ⟨Hub.dilate_cyl.mpr hx.1, ?_⟩
    rw [rad_dilate (by price)]
    price

theorem tip_mul {c : ℝ} (hc : 0 < c) : Tendsto (fun s => s*c) f.tip f.tip := by
  cases f
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, tip_pos.mono fun _ h => mul_pos h hc⟩
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0) from tendsto_id).mul_const c)
  · exact tendsto_id.atTop_mul_const hc

theorem rad_tip (hx : 0 < rad x) : Tendsto (fun s => rad (dilate s x)) f.tip f.tip :=
  (tip_mul hx).congr' (tip_pos.mono fun _ h => (rad_dilate h.le).symm)

theorem large_log (b : ℝ) : ∀ᶠ r in f.tip, b ≤ |Real.log r| := by
  have t : Tendsto (fun r => |Real.log r|) f.tip atTop := by
    cases f
    · exact tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    · exact tendsto_abs_atTop_atTop.comp Real.tendsto_log_atTop
  exact t.eventually (eventually_ge_atTop b)

theorem small_pow (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ r in f.tip, r ^ (f.slope*d) < e := by
  cases f with
  | outer =>
    filter_upwards [Ioo_mem_nhdsGT (Real.rpow_pos_of_pos he (4/d))] with s hs
    dsimp [slope]; price +logs
  | inner =>
    filter_upwards [eventually_gt_atTop (e ^ (-4/d))] with s hs
    dsimp [slope]; price +logs

end Face

namespace Rate

theorem uniform_std {u : W} (hu : Rate ordinary h f d u) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ x ∈ f.rim h, ‖u x‖ ≤ c * f.w x ^ d := by
  obtain ⟨c, _, hc⟩ := Dom.uniform (G := ordinary) (x := u) (a := fun x => f.w x ^ d)
    (p := fun x => x ∈ f.rim h) fun x hx => (hu x hx).val
  apply Ev.const_iff.mp
  evt [hc]
  refine ⟨_, hc.1, fun x hx => ?_⟩
  simpa [abs_of_pos (Real.rpow_pos_of_pos (Face.w_pos hx) d)] using hc.2 x hx

theorem small_on_ray {u : W} (hu : Rate ordinary h f d u)
    {x : Pt} (hx : x ∈ h.cone) (he : e < d) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ s in f.tip, ‖u (dilate s x)‖ ≤ ε * rad (dilate s x) ^ (f.slope * e) := by
  obtain ⟨c, hc, b⟩ := hu.uniform_std
  filter_upwards [Face.eventually_rim hx, (Face.rad_tip hx.2).eventually
    (Face.small_pow (sub_pos.mpr he) (show 0 < ε/c by price))] with s hy hs
  refine (b _ hy).trans ?_
  rw [← Face.w_pow]
  rw [← Face.w_pow, Real.rpow_sub (Face.w_pos hy)] at hs
  have hz := Real.rpow_pos_of_pos (Face.w_pos hy) e
  exact ((div_lt_div_iff₀ hz (show 0 < c by price)).mp hs).le.trans' (by rw [mul_comm])

end Rate

namespace StdExpansion

variable {u : W} {g : ℕ → W} {x : Pt}

/-- Single step of term uniqueness, using only values on an approaching ray.

The previous partial sum vanishes there and both the field and (by expansion)
the remainder after terms 0 through `j` are little-o of the `j`-th power.
Hence the `j`-th term itself is little-o there; use uniqueness for a log polynomial. -/
theorem zero_of_low (hu : StdExpansion h f n u g) (hx : x ∈ h.cone)
    (low : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s in f.tip, ‖u (dilate s x)‖ ≤ ε * f.w (dilate s x) ^ (j - (n:ℝ)))
    (before : ∀ᶠ s in f.tip, below j g (dilate s x) = 0) :
    g j x = 0 := by
  apply ((Expansion.allowed hu j).logs.unique hx)
  intro ε pe b
  have L := (Face.rad_tip (f := f) hx.2).eventually (Face.large_log b)
  have E := (Expansion.error_rate hu j).small_on_ray hx
    (show j-(n:ℝ) < _ by price) (half_pos pe)
  obtain ⟨s, P, Q, Z, D, R⟩ := (Face.tip_pos.and (L.and (before.and
    ((low _ (half_pos pe)).and E)))).exists
  refine ⟨s, P, Q, ?_⟩
  rw [Face.w_pow] at D
  simp only [Pi.sub_apply, below_succ, Pi.add_apply, Z, zero_add] at R
  unfold Face.power
  exact (norm_le_norm_sub_add _ (u (dilate s x))).trans <| by
    rw [norm_sub_rev]
    exact (add_le_add R D).trans (by rw [← add_mul, add_halves])

theorem ray_flat (hu : StdExpansion h f n u g) (hx : x ∈ h.cone)
    (low : ∀ (j : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ s in f.tip, ‖u (dilate s x)‖ ≤ ε * f.w (dilate s x) ^ (j - (n:ℝ))) (j : ℕ) :
    g j x = 0 := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    apply hu.zero_of_low hx (low j)
    filter_upwards [Face.tip_pos] with s hs
    rw [below, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k hk =>
      ih k (Finset.mem_range.mp hk) ((Hub.dilate_cone hs).mpr hx) ?_
    intro r ε pe
    simpa only [← dilate_mul] using (Face.tip_mul hs).eventually (low r ε pe)

theorem ray_zero (hu : StdExpansion h f n u g) (hx : x ∈ h.cone)
    (hz : ∀ᶠ s in f.tip, u (dilate s x) = 0) (j : ℕ) :
    g j x = 0 := by
  refine hu.ray_flat hx ?_ j
  intro k ε pe
  filter_upwards [hz, Face.eventually_rim hx] with s hs hy
  rw [hs, norm_zero]
  exact (mul_pos pe (Real.rpow_pos_of_pos (Face.w_pos hy) _)).le

theorem zero_terms (hu : StdExpansion h f n u g)
    (hz : Set.EqOn u 0 (f.rim h)) (j : ℕ) : g j = 0 := by
  funext x
  by_cases hx : x ∈ h.cone
  · exact hu.ray_zero hx ((Face.eventually_rim hx).mono fun _ hs => hz hs) j
  · exact Ev.const_iff.mp (Expansion.allowed hu j).logs.outside _ hx

theorem unique {l : ℕ → W} (hu : StdExpansion h f n u g)
    (hv : StdExpansion h f n u l) : g = l := by
  have sub : StdExpansion h f n (u-u) (g-l) := Expansion.sub hu hv
  exact sub_eq_zero.mp <| funext <| sub.zero_terms (by intro; simp)

theorem term_eq (hu : StdExpansion h f n u g) : term h f n u = g :=
  unique (Classical.epsilon_spec ⟨_, hu⟩) hu

end StdExpansion

/-! ### Series (both layers) -/

structure Series (G : Gauge) (h : Hub) (f : Face) (n : ℕ)
    (u : ℋ W) (g : ℋ (ℕ → W)) : Prop extends Expansion G h f n u g where
  full : Ev (StdExpansion h f n u g)

derive_ev Series

theorem PH.series (hu : PH G h f n u) : Series G h f n u (term h f n u) :=
  ⟨hu.expansion, hu.full⟩

namespace Series

theorem terms (hu : Series G h f n u g) : Ev (term h f n u = g) :=
  hu.full.mono fun h => h.term_eq

theorem ph (hu : Series G h f n u g) : PH G h f n u := by
  have : Series G h f n u (term h f n u) := by evrw [hu.terms]; exact hu
  exact ⟨this.toExpansion, this.full⟩

theorem congr (hu : Series G h f n u g) (eq : Ev (Set.EqOn u v (f.zone h))) :
    Series G h f n v g :=
  ⟨hu.toExpansion.congr eq,
    (hu.full.and eq).mono fun h => Expansion.congr h.1 (Ev.const_iff.mpr h.2)⟩

theorem zero : Series G h f n 0 0 := ⟨.zero, Ev.const_iff.mpr Expansion.zero⟩

theorem add (hu : Series G h f n u g) (hv : Series G h f n v l) :
    Series G h f n (u+v) (g+l) :=
  ⟨hu.toExpansion.add hv.toExpansion, (hu.full.and hv.full).mono fun h => Expansion.add h.1 h.2⟩

theorem clm (hu : Series G h f n u g) (L : ℂ →L[ℝ] ℂ) :
    Series G h f n (fun x => L (u x)) (fun j x => L (g j x)) :=
  ⟨hu.toExpansion.clm L, hu.full.mono fun h => Expansion.clm h L⟩

theorem neg (hu : Series G h f n u g) : Series G h f n (-u) (-g) :=
  hu.clm (-.id ℝ ℂ)

theorem sub (hu : Series G h f n u g) (hv : Series G h f n v l) :
    Series G h f n (u-v) (g-l) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem mul (hu : Series G h f n u g) (hv : Series G h f m v l) (hh : h.Good) :
    Series G h f (n+m) (u*v) (convolve g l) :=
  ⟨hu.toExpansion.mul hv.toExpansion hh,
    (hu.full.and hv.full).mono fun h => Expansion.mul h.1 h.2 hh⟩

theorem sum {ι : Type} (s : Finset ι) {u : ℋ (ι → W)} {g : ℋ (ι → ℕ → W)}
    (hu : ∀ i ∈ s, Series G h f n (u i) (g i)) :
    Series G h f n (∑ i ∈ s, u i) (∑ i ∈ s, g i) := by
  rw [← Finset.sum_fn, ← Finset.sum_fn]
  exact sum_induction₂ _ add zero hu

end Series

@[simp] theorem term_zero (h : Hub) (f : Face) (n : ℕ) : term h f n 0 = 0 :=
  StdExpansion.term_eq Expansion.zero

/-! ### Truncations and shifts -/

/-- Body regularity requirements separated from asymptotics. -/
structure Base (G : Gauge) (h : Hub) (f : Face) (u : ℋ W) : Prop where
  smooth : Ev (COn ⊤ u (f.zone h))
  core : f = .inner → Evenly G {x ∈ h.cyl | rad x ≤ 1} u

theorem Expansion.base (hu : Expansion G h f n u g) : Base G h f u :=
  ⟨hu.smooth, hu.core⟩

/-- It suffices to check the error estimate at arbitrarily large truncation. -/
theorem Expansion.of_tail (hh : h.Good) (hu : Base G h f u)
    (hg : ∀ k : ℕ, Allowed G h f n k (g k))
    (err : ∀ j : ℕ, ∃ k ≥ j+1, Rate G h f (j+1/2-(n:ℝ)) (u - below k g)) :
    Expansion G h f n u g := by
  refine ⟨hu.smooth, hu.core, hg, fun j => error_rate_iff.mpr ?_⟩
  obtain ⟨k, hk, e⟩ := err j
  induction k, hk using Nat.le_induction with
  | base => exact e
  | succ k hk ih =>
    apply ih
    simpa only [below_succ, ← sub_sub, sub_add_cancel] using
      e.add ((hg k).rate hh (by price))

/-- Pad with zeros as we regard a field at higher order (weaker
remainder estimates for a given length). `Expansion.shift` shows this
is equivalent: can undelay if the first terms are zero. -/
def delay (k : ℕ) (g : ℕ → W) (j : ℕ) := if j < k then 0 else g (j-k)

@[simp] theorem delay_add (g : ℕ → W) : delay k g (j+k) = g j := by simp [delay]

theorem below_delay (g : ℕ → W) : below (j+k) (delay k g) = below j g := by
  induction j with
  | zero =>
    rw [zero_add, below_zero]
    exact Finset.sum_eq_zero fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  | succ j ih =>
    rw [Nat.succ_add, below_succ, ih, delay_add, below_succ]

theorem Allowed.shift :
    Allowed G h f (n+k) (j+k) u ↔ Allowed G h f n j u := by
  have p : f.power (n+k) (j+k) = f.power n j := by
    unfold Face.power; push_cast; ring
  have q : (n+k ≡ j+k [MOD 4]) ↔ n ≡ j [MOD 4] :=
    ⟨Nat.ModEq.add_right_cancel' _, fun h => h.add_right _⟩
  constructor
  · exact fun h => ⟨by simpa only [p] using h.logs, fun e => h.parity (q.not.mpr e)⟩
  · exact fun h => ⟨by simpa only [p] using h.logs, fun e => h.parity (q.not.mp e)⟩

theorem Expansion.shift (hh : h.Good) :
    Expansion G h f (n+k) u (delay k g) ↔ Expansion G h f n u g := by
  constructor
  · intro hu
    apply of_tail hh hu.base
    · intro j
      simpa only [delay_add, Allowed.shift] using hu.allowed (j+k)
    · intro j
      exact ⟨j+1, le_rfl, by simpa only [below_delay] using
        (hu.tail hh (j+1+k) (by price))⟩
  · intro hu
    apply of_tail hh hu.base
    · intro j
      obtain hj|hj := lt_or_ge j k
      · simp only [delay, ite_eq_left hj]
        exact .zero
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
        simp only [delay_add, Allowed.shift]; exact hu.allowed _
    · intro j
      refine ⟨j+1+k, by omega, ?_⟩
      simp only [below_delay]
      exact hu.tail hh (j+1) (by price)

theorem Series.delay (hu : Series G h f n u g) (hh : h.Good) (k : ℕ) :
    Series G h f (n+k) u (delay k g) :=
  ⟨(Expansion.shift hh).mpr hu.toExpansion, hu.full.mono fun h => (Expansion.shift hh).mpr h⟩

theorem Series.undelay (hh : h.Good) (hu : Series G h f (n+k) u g)
    (hz : Ev (∀ j < k, g j = 0)) :
    Series G h f n u (fun j => g (j+k)) := by
  have eq : Ev (g = Corner.delay k (fun j => g (j+k))) := by
    evt [hz]; funext j; unfold Corner.delay; split
    · exact hz _ ‹_›
    · simp only [Nat.sub_add_cancel (show k ≤ j by omega)]
  evrw [eq] at hu
  exact ⟨(Expansion.shift hh).mp hu.toExpansion, hu.full.mono fun h => (Expansion.shift hh).mp h⟩

/-- Strengthen single-term expansions with the ordinary layer. -/
theorem Logs.full (hu : Logs G h d u) :
    Ev ((fun v : W => Logs ordinary h d v) u) := by
  change @Logs G h d @u at hu
  induction hu with
  | mono k a ha =>
    exact ha.smooth.mono fun h => Logs.mono _ _ (h.regular)
  | add _ _ i j =>
    exact (i.and j).mono fun h => Logs.add h.1 h.2
  | congr _ e i => evrw [← e]; exact i

theorem Allowed.full (hu : Allowed G h f n j u) :
    Ev ((fun v : W => Allowed ordinary h f n j v) u) := by
  evt [hu.logs.full, Ev.imp_iff.mpr (fun p => hu.parity (Ev.const_iff.mp p))] with a b
  exact ⟨a, fun p => Ev.const_iff.mpr (b p)⟩

/-! ### Single terms -/

def single (j : ℕ) (u : W) : ℕ → W := fun k => if k=j then u else 0

theorem below_single {u : W} (h : j < k) : below k (single j u) = u := by
  simp [below, single, h]

theorem Expansion.single (hh : h.Good) (hu : Base G h f u)
    (hv : Allowed G h f n j v)
    (eq : Ev (∀ x ∈ f.rim h, u =ᶠ[𝓝 x] v)) :
    Expansion G h f n u (single j v) := by
  apply of_tail hh hu
  · intro k
    by_cases e : k=j
    · subst k; simpa [Corner.single] using hv
    · simp only [Corner.single, ite_eq_right e]; exact .zero
  intro i
  let k := max i j + 1
  refine ⟨k, by omega, Rate.zero.congr ?_⟩
  evt [eq]
  intro x hx
  rw [below_single (show j < k by omega)]
  simpa using (eq x hx).sub (Filter.EventuallyEq.refl _ v)

theorem Series.single (hh : h.Good) (hu : Ev (COn ⊤ u (f.zone h)))
    (co : f = .inner → Regular G {x ∈ h.cyl | rad x ≤ 1} u)
    (hv : Allowed G h f n j v)
    (eq : Ev (∀ x ∈ f.rim h, u =ᶠ[𝓝 x] v)) :
    Series G h f n u (single j v) := by
  refine ⟨.single hh ⟨hu, fun e => (co e).estimates⟩ hv eq, ?_⟩
  have ec : Ev (f = .inner → AllSmooth {x ∈ h.cyl | rad x ≤ 1} u) :=
    Ev.imp_iff.mpr fun e => (co (Ev.const_iff.mp e)).smooth
  evt [hu, ec, hv.full, eq] with hu ec hv eq
  exact Expansion.single hh ⟨Ev.const_iff.mpr hu, ec⟩ hv (Ev.const_iff.mpr eq)

theorem Logs.pure (a : ℋ W) (ha : Regular G h.unit a)
    (eq : Ev (∀ x ∈ h.cone, u x = rad x ^ d • a (hat x))) :
    Logs G h d (chop h u) := by
  refine (Logs.mono 0 a ha).congr ?_
  evt [eq]
  funext x
  by_cases e : x ∈ h.cone
  · rw [logMono, chop_mem e, chop_mem e, eq _ e]; simp
  · rw [logMono, chop_out e, chop_out e]

theorem Series.pure (hh : h.Good) (hu : Ev (COn ⊤ u (f.zone h)))
    (co : f = .inner → Regular G {x ∈ h.cyl | rad x ≤ 1} u)
    (he : Ev (∀ x ∈ f.rim h, u =ᶠ[𝓝 x] v))
    (a : ℋ W) (ha : Regular G h.unit a)
    (eq : Ev (∀ x ∈ h.cone, v x = rad x ^ (f.power n j) • a (hat x)))
    (p : n % 4 = j % 4) :
    Series G h f n u (Corner.single j (chop h v)) :=
  single hh hu co ⟨Logs.pure a ha eq, fun h => (h p).elim⟩ (he.mono fun e _ hx =>
    (e _ hx).trans (chop_germ (Face.cone hx)).symm)

theorem Series.const (hh : h.Good) (n : ℕ) {a : ℋ ℂ} (ha : G.Dom a 1) :
    Series G h f n (fun _ => a) (Corner.single n (chop h (fun _ => a))) :=
  pure hh (Ev.all fun _ _ => contDiffAt_const) (fun _ => .const ha)
    (Ev.all fun _ _ => .rfl) _ (.const ha) (by simp [Face.power]) rfl

/-! ### More bounds for consumers -/

namespace Expansion

theorem sharp_tail (hu : Expansion G h f n u g) (hh : h.Good) (j : ℕ)
    {x : ℋ Pt} (hx : Ev (x ∈ f.rim h))
    (hl : G.Dom (Real.log (rad x)) 1) :
    G.Sym ⊤ (u - below j g) x (cost x) (rad x ^ f.power n j) := by
  have h₁ := (hu.allowed j).logs.sharp (hx.mono fun p => Face.cone p) hl
  have h₂ := ((hu.error_rate j).mono hh (show j-(n:ℝ) ≤ _ by price)) x hx
  simp only [Face.w_pow, below_succ, ← sub_sub] at h₂
  simpa only [Pi.sub_apply, sub_add_cancel] using! h₂.add h₁

theorem outer_cn' (hu : Expansion G h .outer n u g) (hh : h.Good) (he : 0 < e) :
    CN G h.punct (fun x => rad x ^ (-(n:ℝ)/4-e)) u := by
  have := hu.rate hh (e := -(n:ℝ)-4*e) (by price)
  simp only [Rate, Face.w_pow, Face.slope] at this
  rwa [show -(n:ℝ)/4 - e = 1/4 * (-(n:ℝ)-4*e) by ring]

theorem away' (hu : Expansion G h .outer n u g) (hh : h.Good) (he : 0 < e) :
    Evenly G {x ∈ h.punct | e ≤ rad x} u := by
  intro x hx
  have h₁ := hu.outer_cn' hh zero_lt_one x (hx.mono fun h => h.1)
  let d : ℝ := -(n:ℝ)/4 - 1
  apply Sym.cost
  · apply h₁.mono
    apply (Dom.const (e^d)).mono_left
    evt [hx]
    have p : e ≤ rad x := hx.2
    dsimp [d]
    price +logs only [he, p]
  · intro i
    apply (Dom.const (max 1 e⁻¹)).mono_left
    evt [hx]
    have p : e ≤ rad x := hx.2
    simp only [cost, Real.norm_eq_abs]
    split <;> price only [he, p]

end Expansion

end

/-!
## Interface with term notation

For the predicate `PH`, terms are canonical (as opposed to `Series`, which
is more convenient if a specific formula for them is given). The purely
internal counterpart is `Plain`. In internal arguments with ordinary
bounds (`Plain`, `StdExpansion`), use `.series` to apply a rule for
`Series`, and `.std` to return from there.
-/

variable {G : Gauge} {h : Hub} {f : Face} {n j m : ℕ}

theorem Series.later {u : ℋ W} {g : ℋ (ℕ → W)} (hu : Series G h f 0 u g) (hh : h.Good) (k : ℕ) :
    Series G h f k u (Corner.delay k g) := by simpa using hu.delay hh k

/-- Internal polyhomogeneity. -/
def Plain (h : Hub) (f : Face) (n : ℕ) (u : W) :=
  StdExpansion h f n u (term h f n u)

namespace PH

variable {u v : ℋ W}

theorem plain (hu : PH G h f n u) : Ev (Plain h f n u) := hu.full

theorem congr (hu : PH G h f n u) (eq : Ev (Set.EqOn u v (f.zone h))) :
    PH G h f n v := (hu.series.congr eq).ph

theorem smooth (hu : PH G h f n u) : Ev (COn ⊤ u (f.zone h)) := hu.expansion.smooth

theorem allowed (hu : PH G h f n u) (j : ℕ) : Allowed G h f n j (term h f n u j) :=
  hu.expansion.allowed j

theorem zero : PH G h f n 0 := Series.zero.ph

theorem add (hu : PH G h f n u) (hv : PH G h f n v) : PH G h f n (u+v) :=
  (hu.series.add hv.series).ph

theorem sub (hu : PH G h f n u) (hv : PH G h f n v) : PH G h f n (u-v) :=
  (hu.series.sub hv.series).ph

theorem neg (hu : PH G h f n u) : PH G h f n (-u) := hu.series.neg.ph

theorem clm (hu : PH G h f n u) (L : ℂ →L[ℝ] ℂ) : PH G h f n (fun x => L (u x)) :=
  (hu.series.clm L).ph

theorem mul (hu : PH G h f n u) (hv : PH G h f m v) (hh : h.Good) :
    PH G h f (n+m) (u*v) := (hu.series.mul hv.series hh).ph

theorem sum {ι : Type} (s : Finset ι) {u : ℋ (ι → W)}
    (hu : ∀ i ∈ s, PH G h f n (u i)) : PH G h f n (∑ i ∈ s, u i) :=
  (Series.sum s (fun i hi => (hu i hi).series)).ph

theorem later (hu : PH G h f 0 u) (hh : h.Good) (n : ℕ) : PH G h f n u :=
  (hu.series.later hh n).ph

theorem early_series (hu : PH G h f n u) (hh : h.Good)
    (hz : Ev (∀ j < n, term h f n u j = 0)) :
    Series G h f 0 u (fun k => term h f n u (k+n)) :=
  .undelay hh (by simpa only [zero_add] using hu.series) hz

end PH

def StdAllowed (h : Hub) (f : Face) (n j : ℕ) (u : W) :=
  Allowed ordinary h f n j u

section

variable {u v : W} {g : ℕ → W}

theorem StdExpansion.plain (hu : StdExpansion h f n u g) : Plain h f n u := by
  unfold Plain; rwa [hu.term_eq]

theorem StdExpansion.series (hu : StdExpansion h f n u g) :
    Series ordinary h f n u g := ⟨hu, .all hu⟩

theorem Series.std (hu : Series ordinary h f n u g) : StdExpansion h f n u g :=
  hu.toExpansion

namespace Plain

theorem exp (hu : Plain h f n u) : StdExpansion h f n u (term h f n u) := hu

theorem series (hu : Plain h f n u) : Series ordinary h f n u (term h f n u) :=
  hu.exp.series

theorem zero : Plain h f n 0 := Series.zero.std.plain

theorem congr (hu : Plain h f n u) (eq : Set.EqOn u v (f.zone h)) :
    Plain h f n v :=
  (hu.series.congr (v := v) (Ev.const_iff.mpr eq)).std.plain

theorem term_congr (hu : Plain h f n u) (eq : Set.EqOn u v (f.zone h)) :
    term h f n v = term h f n u :=
  (hu.series.congr (v := v) (Ev.const_iff.mpr eq)).std.term_eq

theorem add (hu : Plain h f n u) (hv : Plain h f n v) :
    Plain h f n (u+v) :=
  (hu.series.add hv.series).std.plain

theorem term_add (hu : Plain h f n u) (hv : Plain h f n v) :
    term h f n (u+v) = term h f n u + term h f n v :=
  (hu.series.add hv.series).std.term_eq

theorem sub (hu : Plain h f n u) (hv : Plain h f n v) :
    Plain h f n (u-v) :=
  (hu.series.sub hv.series).std.plain

theorem term_sub (hu : Plain h f n u) (hv : Plain h f n v) :
    term h f n (u-v) = term h f n u - term h f n v :=
  (hu.series.sub hv.series).std.term_eq

theorem mul (hu : Plain h f n u) (hv : Plain h f m v) (hh : h.Good) :
    Plain h f (n+m) (u*v) :=
  (hu.series.mul hv.series hh).std.plain

theorem term_mul (hu : Plain h f n u) (hv : Plain h f m v) (hh : h.Good) :
    term h f (n+m) (u*v) = convolve (term h f n u) (term h f m v) :=
  (hu.series.mul hv.series hh).std.term_eq

theorem neg (hu : Plain h f n u) :
    Plain h f n (-u) :=
  (hu.series.neg).std.plain

theorem term_neg (hu : Plain h f n u) :
    term h f n (-u) = -term h f n u :=
  (hu.series.neg).std.term_eq

theorem clm (hu : Plain h f n u) (L : ℂ →L[ℝ] ℂ) :
    Plain h f n (fun x => L (u x)) :=
  (hu.series.clm L).std.plain

theorem term_clm (hu : Plain h f n u) (L : ℂ →L[ℝ] ℂ) :
    term h f n (fun x => L (u x)) = fun j x => L (term h f n u j x) :=
  (hu.series.clm L).std.term_eq

theorem smooth (hu : Plain h f n u) : COn ⊤ u (f.zone h) :=
  Ev.const_iff.mp hu.exp.smooth

theorem allowed (hu : Plain h f n u) (j : ℕ) : StdAllowed h f n j (term h f n u j) :=
  hu.exp.allowed j

theorem term_out (hu : Plain h f n u) {x : Pt} (hx : x ∉ h.cone) : term h f n u j x = 0 :=
  Ev.const_iff.mp (hu.exp.allowed j).logs.outside x hx

theorem sum {ι : Type} (s : Finset ι) {u : ι → W}
    (hu : ∀ i ∈ s, Plain h f n (u i)) : Plain h f n (∑ i ∈ s, u i) :=
  (Series.sum s (fun i hi => (hu i hi).series)).std.plain

theorem term_sum {ι : Type} (s : Finset ι) {u : ι → W}
    (hu : ∀ i ∈ s, Plain h f n (u i)) :
    term h f n (∑ i ∈ s, u i) = ∑ i ∈ s, term h f n (u i) :=
  (Series.sum s (fun i hi => (hu i hi).series)).std.term_eq

theorem term_later (hu : Plain h f 0 u) (hh : h.Good) (n : ℕ) :
    term h f n u = delay n (term h f 0 u) := (hu.series.later hh n).std.term_eq

theorem term_rim (hu : Plain h f n u) (hv : Plain h f n v)
    (eq : Set.EqOn u v (f.rim h)) : term h f n u = term h f n v :=
  sub_eq_zero.mp (funext ((hu.series.sub hv.series).std.zero_terms
    (fun _ hx => sub_eq_zero.mpr (eq hx))))

end Plain

end

variable {u : ℋ W}

theorem PH.term_zero (hu : PH G h f n u) (he : Ev (Set.EqOn u 0 (f.zone h))) :
    Ev (term h f n u = 0) := by
  evt [hu.plain, he] with p e
  rw [← p.term_congr e, Corner.term_zero]

theorem PH.term_of_const (hu : PH G h f n u) (hh : h.Good) {b : ℋ ℂ}
    (eq : Ev (∀ x ∈ f.rim h, u x = b)) (j : ℕ) (hj : j ≠ n) :
    Ev (term h f n u j = 0) := by
  evt [hu.plain, eq] with p eq
  rename_i i
  have q := Series.const (f := f) (G := ordinary) hh n (Gauge.Dom.const (@b i))
  rw [p.term_rim q.std.plain (fun x hx => eq x hx), q.std.term_eq]
  simp [single, hj]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
