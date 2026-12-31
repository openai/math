module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

/-!
# Active fields on the slice (Rh)

Deterministic estimates for periodic fields, at sharp and soft budgets.

* Algebra and interpolation.
* Sobolev embedding for a paid remainder.
* Wide fields (with active and pointwise bounds): a jet characterization,
  allowing for instance pointwise composition.

See `Rh.Basic` for the scales. The frequency `N` is nonstandard-large.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Stat Micro
open scoped FastInstances FastInstances.Normed

-- See performance tips for Micro.Moser

attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

local notation "N" => Freq.N

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget}
  {u : Stage E} {v : Stage F}
  {c d : Hy ℝ} {s t : ℝ}

/-! ## Sobolev estimates

We also use `GBound` lemmas (see `Micro.Moser`, e.g. `hu.tor_prod hv`);
some are aliased here to return `Sob`. -/

private theorem mix {s r t : ℝ} (h : s < r) (g : r < t) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, (1 - θ) * s + θ * t = r := by
  have hp : 0 < t - s := sub_pos.mpr (h.trans g)
  refine ⟨(r - s) / (t - s), ⟨div_pos (sub_pos.mpr h) hp,
    (div_lt_one hp).mpr (sub_lt_sub_right g _)⟩, ?_⟩
  linarith only [div_mul_cancel₀ (r - s) hp.ne']

/-- To check an additive property on a finite-dimensional field it suffices
to check it after applying each rank-one map. -/
theorem detect_field [FiniteDimensional ℝ E] (P : Stage E → Prop)
    (h0 : P 0) (hadd : ∀ {x y : Stage E}, P x → P y → P (x + y))
    (h : ∀ (L : E →L[ℝ] ℝ) (K : ℝ →L[ℝ] E), P (fun x => K (L (u x)))) : P u := by
  let b := Module.finBasis ℝ E
  have hs (s : Finset (Fin (Module.finrank ℝ E))) :
      P (fun x => ∑ i ∈ s, b.repr (u x) i • b i) := by
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact hadd (h (LinearMap.toContinuousLinearMap (b.coord i))
        (ContinuousLinearMap.toSpanSingleton ℝ (b i))) ih
  simpa only [b.sum_repr] using hs Finset.univ

namespace Sob

theorem lower (hu : Sob R s u c) (h : t ≤ s) : Sob R t u c :=
  hu.tor_of_le h

variable [hR : GRel R B]
include hR

theorem map (hu : Sob R s u c) (L : E →L[ℝ] F) :
    Sob R s (fun x => L (u x)) c :=
  hu.tor_clm L

theorem prod (hu : Sob R s u c) (hv : Sob R s v c) :
    Sob R s (fun x => (u x, v x)) c :=
  hu.tor_prod hv

theorem pd [FiniteDimensional ℝ E] [TorBoxAPI]
    (hu : Sob R s u c) (hc : Ev (ContDiff ℝ 1 u)) (i : Fin 3) :
    Sob R (s - 1) (pd i u) c :=
  hu.tor_pd hc i

theorem detect [FiniteDimensional ℝ E]
    (h : ∀ L : E →L[ℝ] ℝ, Sob R s (fun x => L (u x)) c) :
    Sob R s u c :=
  detect_field (fun x => Sob R s x c) .zero Sob.add (fun L K => (h L).map K)

theorem pi {ι : Type} [Fintype ι] {f : Stage (ι → E)}
    (h : ∀ i, Sob R s (fun x => f x i) c) : Sob R s f c := by
  classical
  have hs : Sob R s (∑ i, fun x => Pi.single i (f x i) : Stage (ι → E)) c :=
    Sob.sum fun i _ => (h i).map (ContinuousLinearMap.single ℝ (fun _ => E) i)
  exact hs.congr (.of_forall (funext fun x => by
    rw [Finset.sum_apply]
    exact Finset.univ_sum_single (f x)))

variable {θ r : ℝ}

/-- Interpolate powers of frequency. If the first bound has a little-oh gain,
so does the result. -/
theorem interp_pow [Freq] {a b : ℝ}
    (hs : Sob R s u (N ^ a * c)) (ht : Sob B.Bound t u (N ^ b * c))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Sob R ((1 - θ) * s + θ * t) u (N ^ ((1 - θ) * a + θ * b) * c) := by
  refine (hs.tor_interp ht hθ).trans (.of_abs_le ?_)
  have hp : 0 < 1 - θ := sub_pos.mpr hθ.2
  filter_upwards [Freq.huge.pos] with _ hn
  have hm (s : ℝ) : |N ^ s * c| = N ^ s * |c| := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn _)]
  rw [hm, hm, hm,
    Real.mul_rpow (Real.rpow_pos_of_pos hn _).le (abs_nonneg _),
    Real.mul_rpow (Real.rpow_pos_of_pos hn _).le (abs_nonneg _),
    mul_mul_mul_comm,
    ← Real.rpow_add_of_nonneg (abs_nonneg _) hp.le hθ.1.le, sub_add_cancel, Real.rpow_one,
    ← Real.rpow_mul hn.le, ← Real.rpow_mul hn.le,
    ← Real.rpow_add hn, mul_comm a, mul_comm b]
  exact (abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hn _).le (abs_nonneg _))).le

/-- Raising order when also bounded (at the same scale, without the possible
little-oh gain) at higher order. -/
theorem raise (hs : Sob R s u c) (ht : Sob B.Bound t u c) (hr : r < t) : Sob R r u c := by
  rcases le_or_gt r s with h | h
  · exact hs.lower h
  obtain ⟨θ, hθ, he⟩ := mix h hr
  rw [← he]
  refine (hs.tor_interp ht hθ).trans (.of_abs_le (.of_forall ?_))
  intro
  rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_pos.mpr hθ.2).le hθ.1.le,
    sub_add_cancel, Real.rpow_one, abs_abs]

end Sob

section Frequency
variable [Freq]

theorem soft_pow_le (h : s ≤ t) : N ^ s ≲ₛ N ^ t :=
  (Freq.huge.rpow_le_rpow (.const _) (.const _)).mpr (.of_forall h)

theorem soft_pow_lt (h : s < t) : N ^ s ≺ₛ N ^ t :=
  fun g => h.not_ge (ev_const.mp ((Freq.huge.rpow_le_rpow (.const _) (.const _)).mp g))

theorem soft_lim (h : ∀ ε : ℝ, 0 < ε → c ≲ₛ N ^ ε * d) : c ≲ₛ d := by
  refine bound_subpow_iff.mpr fun m => ?_
  have hp : 0 < ((m : ℝ) + 1)⁻¹ / 2 := by positivity
  filter_upwards [Freq.huge.pos, Freq.huge.bound_subpow_iff.mp (h _ hp) _
    (.const _) (.of_forall hp)] with _ hn hc
  rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn _), ← mul_assoc, ← Real.rpow_add hn,
    add_halves] at hc

theorem Sob.soft_lim (h : ∀ ε : ℝ, 0 < ε → Sob subpow.Bound s u (N ^ ε * c)) :
    Sob subpow.Bound s u c :=
  (torGauge_evValid _).iff.mpr
    ⟨(h 1 zero_lt_one).mem, Rh.soft_lim fun _ hp => (torGauge_evValid _).norm (h _ hp)⟩

omit [Freq] in
private theorem long_mix (hst : s < t) {ε : ℝ} (hp : 0 < ε) (m : ℝ) :
    ∃ (k : ℕ) (θ : ℝ), θ ∈ Set.Ioo 0 1 ∧ (1 - θ) * s + θ * k = t ∧ θ * m < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max t (s + (t - s) * m / ε))
  obtain ⟨hk1, hk2⟩ := max_lt_iff.mp hk
  have hk' : 0 < (k : ℝ) - s := sub_pos.mpr (hst.trans hk1)
  obtain ⟨θ, hθ, he⟩ := mix hst hk1
  refine ⟨k, θ, hθ, he, ?_⟩
  have he' : t - s = ((k : ℝ) - s) * θ := by linarith only [he]
  have hh := (div_lt_iff₀ hp).mp (lt_sub_iff_add_lt'.mpr hk2)
  rw [he', mul_assoc] at hh
  exact lt_of_mul_lt_mul_left hh hk'.le

/-- Better-than-active estimate at a low regularity induces correspondingly
better *soft* estimates all the way up. Indeed, interpolate with active control
at arbitrarily high order. -/
theorem Active.lift (hu : Active u c) (hst : s ≤ t)
    (hs : Sob subpow.Bound s u d) (hd : c ≲[poly] d) :
    Sob subpow.Bound t u (N ^ (t - s) * d) := by
  have low : Sob subpow.Bound s u (N ^ (0 : ℝ) * d) := by
    simpa only [Real.rpow_zero, one_mul]
  rcases hst.eq_or_lt with rfl | hlt
  · simpa only [sub_self]
  obtain ⟨m, hm⟩ := bound_poly_iff.mp hd
  refine Sob.soft_lim fun ε hp => ?_
  obtain ⟨k, θ, hθ, he, hm'⟩ := long_mix hlt hp (s + m)
  have high : Sob subpow.Bound k u (N ^ ((k : ℝ) + m) * d) := by
    refine (hu k).trans (.of_abs_le ?_)
    filter_upwards [Freq.huge.pos, hm] with _ hn hm
    rw [abs_mul, abs_mul, Real.rpow_add hn, Real.rpow_natCast, Real.rpow_natCast,
        abs_of_pos (pow_pos hn _), abs_of_pos (mul_pos (pow_pos hn _) (pow_pos hn _)), mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg hn.le _)
  have mid := low.interp_pow high hθ
  rw [he, mul_zero, zero_add] at mid
  refine mid.trans (.of_abs_le ?_)
  have he' : θ * (k + m) ≤ ε + (t - s) := by linarith only [he, hm']
  filter_upwards [Freq.huge.pos, Freq.huge.one_lt] with _ hn hn1
  rw [← mul_assoc, ← Real.rpow_add hn,
    abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn _),
    abs_of_pos (Real.rpow_pos_of_pos hn _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1.le he') (abs_nonneg _)

theorem Active.sob_zero (hu : Active u c) : Sob subpow.Bound 0 u c := by
  simpa only [Nat.cast_zero, pow_zero, one_mul] using hu 0

theorem Active.sob (hu : Active u c) (hs : 0 ≤ s) :
    Sob subpow.Bound s u (N ^ s * c) := by
  simpa only [sub_zero] using hu.lift hs hu.sob_zero (.refl _)

theorem Active.improve (hu : Active u c) (h : Sob subpow.Bound 0 u d)
    (hd : c ≲[poly] d) : Active u d := by
  intro k
  simpa only [sub_zero, Real.rpow_natCast] using hu.lift (Nat.cast_nonneg k) h hd

end Frequency

/-! ## Smooth and macro -/

theorem Smooth.cd_one (hu : Smooth u) : Ev (ContDiff ℝ 1 u) := by
  simpa only [Nat.cast_one] using hu.cd 1

private theorem embed_gap (k : ℕ) : (k : ℝ) + (3 : ℕ) / 2 < (↑(k + 2 : ℕ) : ℝ) := by
  push_cast
  linarith only

namespace Macro

theorem sob (hu : Macro u c) (s : ℝ) : Sob sharp.Bound s u c :=
  (hu ⌈s⌉₊).lower (Nat.le_ceil s)

theorem map (hu : Macro u c) (L : E →L[ℝ] F) : Macro (fun x => L (u x)) c :=
  fun k => (hu k).map L

theorem prod (hu : Macro u c) (hv : Macro v c) :
    Macro (fun x => (u x, v x)) c :=
  fun k => (hu k).prod (hv k)

theorem pi {ι : Type} [Fintype ι] {f : Stage (ι → E)}
    (h : ∀ i, Macro (fun x => f x i) c) : Macro f c :=
  fun k => Sob.pi (fun i => h i k)

theorem sum {ι : Type} {t : Finset ι} {f : Hy (ι → V 3 → E)}
    (h : ∀ i ∈ t, Macro (f i) c) : Macro (∑ i ∈ t, f i) c :=
  fun k => Sob.sum (fun i hi => h i hi k)

variable [FiniteDimensional ℝ E]

theorem detect (h : ∀ L : E →L[ℝ] ℝ, Macro (fun x => L (u x)) c) : Macro u c :=
  fun k => Sob.detect fun L => h L k

variable [TorBoxAPI]

theorem smooth (hu : Macro u c) : Smooth u :=
  ⟨(hu 0).tor_per, fun k => (hu (k + 2)).tor_cd (embed_gap k)⟩

theorem jet (hu : Macro u c) (x : Hy (V 3)) : AllJetAt sharp c u x :=
  fun k => (hu (k + 2)).tor_jetAt (embed_gap k) x

theorem of_jet (hp : Ev (TPer u)) (h : ∀ x : Hy (V 3), AllJetAt sharp c u x) :
    Macro u c :=
  fun k => GBound.tor_of_jetAt hp fun x => h x k

theorem const {v : Hy E} (h : ‖v‖ ≲[sharp] c) : Macro (fun _ => v) c :=
  fun _ => GBound.tor_const _ _ h

theorem bound (hu : Macro u c) (x : Hy (V 3)) : ‖u x‖ ≲[sharp] c :=
  (hu.jet x).val

theorem pd (hu : Macro u c) (i : Fin 3) : Macro (pd i u) c := by
  intro k
  simpa only [add_sub_cancel_right] using (hu.sob (k + 1)).pd hu.smooth.cd_one i

theorem comp [FiniteDimensional ℝ F]
    (hu : Macro u 1) {φ : Hy (E → F)}
    (h : ∀ x : Hy (V 3), AllJetAt sharp c φ (u x)) :
    Macro (fun x => φ (u x)) c :=
  of_jet (hu.smooth.per.mono (by intro _ hp x k; exact congrArg φ (hp x k)))
    (fun x => (hu.jet x).comp_left (h x))

theorem bilin [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hu : Macro u c) (hv : Macro v d) (L : E →L[ℝ] F →L[ℝ] G) :
    Macro (fun x => L (u x) (v x)) (c * d) :=
  of_jet (by
      filter_upwards [hu.smooth.per, hv.smooth.per] with _ hp hq x k using
        congrArg₂ (fun a b => L a b) (hp x k) (hq x k))
    (fun x => (hu.jet x).bilinear L (hv.jet x))

end Macro

theorem Sob.bilin_macro [TorBoxAPI] [hR : GRel R B]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hu : Sob R s u c) (hv : Macro v d) (L : E →L[ℝ] F →L[ℝ] G) (hb : sharp ≤ B) :
    Sob R s (fun x => L (u x) (v x)) (c * d) := by
  have h := le_max_left (2 : ℝ) |s|
  have hs := abs_le.mp (le_max_right (2 : ℝ) |s|)
  exact hu.tor_bilin ((hv.sob (max 2 |s|)).mono hb) L
    (.self_left (by push_cast; linarith only [h]) hs.1 hs.2)

namespace Smooth
open SmoothBranching.Extensions

theorem congr {v : Stage E} (hu : Smooth u) (e : Ev (u = v)) : Smooth v :=
  ⟨(hu.per.and e).mono (fun h => h.2 ▸ h.1),
   fun k => ((hu.cd k).and e).mono (fun h => h.2 ▸ h.1)⟩

theorem zero : Smooth (E := E) 0 :=
  ⟨.of_forall fun _ _ => rfl, fun _ => .of_forall contDiff_const⟩

theorem add {v : Stage E} (hu : Smooth u) (hv : Smooth v) : Smooth (u + v) :=
  ⟨(hu.per.and hv.per).mono fun h x k => congrArg₂ (· + ·) (h.1 x k) (h.2 x k),
   fun k => ((hu.cd k).and (hv.cd k)).mono fun h => h.1.add h.2⟩

theorem map (hu : Smooth u) (L : E →L[ℝ] F) : Smooth (fun x => L (u x)) :=
  ⟨hu.per.mono fun h x k => congrArg L (h x k),
   fun k => (hu.cd k).mono fun h => L.contDiff.comp h⟩

theorem detect [FiniteDimensional ℝ E]
    (h : ∀ L : E →L[ℝ] ℝ, Smooth (fun x => L (u x))) : Smooth u :=
  detect_field _ .zero add (fun L K => (h L).map K)

theorem prod (hu : Smooth u) (hv : Smooth v) : Smooth (fun x => (u x, v x)) :=
  ⟨(hu.per.and hv.per).mono (fun h x k => Prod.ext (h.1 x k) (h.2 x k)),
   fun k => ((hu.cd k).and (hv.cd k)).mono (fun h => h.1.prodMk h.2)⟩

theorem pi {ι : Type} [Fintype ι] {f : Stage (ι → E)}
    (h : ∀ i, Smooth (fun x => f x i)) : Smooth f := by
  have hp : Ev (∀ i, TPer (fun x => f x i)) := Filter.eventually_all.mpr fun i => (h i).per
  refine ⟨hp.mono (fun g x k => funext fun i => g i x k), fun k => ?_⟩
  simp only [contDiff_pi]
  exact Filter.eventually_all.mpr fun i => (h i).cd k

private def size (k : ℕ) (u : V 3 → E) : ℝ :=
  ⨆ x : V 3, jnorm k u x

private theorem le_size {k : ℕ} {u : V 3 → E} (hp : TPer u) (hc : ContDiff ℝ k u)
    (x : V 3) : jnorm k u x ≤ size k u := by
  refine le_ciSup ?_ x
  obtain ⟨r, hr⟩ := (isCompact_closedBall 0 (1 / 2)).bddAbove_image
    hc.continuous_jnorm.continuousOn
  refine ⟨r, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, ha⟩ := exists_norm_add_grid_le y
  refine hr ⟨y + grid a, by simpa using ha, ?_⟩
  have : (fun z => u (z + grid a)) = u := funext fun z => hp z a
  rw [← jnorm_comp_add_right, this]

variable [FiniteDimensional ℝ E] [TorBoxAPI]

private theorem macro_of_size (hu : Smooth u) (h : ∀ k : ℕ, size k u ≲[sharp] c) :
    Macro u c :=
  .of_jet hu.per fun x k => .of_bound (h k) (by
    filter_upwards [hu.per, hu.cd k] with _ hp hc using
      ⟨hc.contDiffAt, le_size hp hc x⟩)

theorem macro_one (hu : Smooth u) (h : Std 2 u) : Macro u 1 :=
  hu.macro_of_size fun k => (h.map (size k)).level_bound

theorem exists_macro (hu : Smooth u) : ∃ c : Hy ℝ, Macro u c := by
  refine ⟨∑ k ∈ Finset.Iic UIdx.index, |size k u|, hu.macro_of_size fun k =>
    .of_abs_le ?_⟩
  filter_upwards [ev_index k] with _ hk
  exact le_trans (Finset.single_le_sum
    (f := fun k => |size k u|) (fun _ _ => abs_nonneg _) (Finset.mem_Iic.mpr hk)) (le_abs_self _)

end Smooth

/-! ## Active fields -/

variable [Freq]

namespace Active

theorem map (hu : Active u c) (L : E →L[ℝ] F) : Active (fun x => L (u x)) c :=
  fun k => (hu k).map L

theorem prod (hu : Active u c) (hv : Active v c) :
    Active (fun x => (u x, v x)) c :=
  fun k => (hu k).prod (hv k)

theorem pi {ι : Type} [Fintype ι] {f : Stage (ι → E)}
    (h : ∀ i, Active (fun x => f x i) c) : Active f c :=
  fun k => Sob.pi (fun i => h i k)

theorem sum {ι : Type} {t : Finset ι} {f : Hy (ι → V 3 → E)}
    (h : ∀ i ∈ t, Active (f i) c) : Active (∑ i ∈ t, f i) c :=
  fun k => Sob.sum (fun i hi => h i hi k)

variable [FiniteDimensional ℝ E]

theorem detect (h : ∀ L : E →L[ℝ] ℝ, Active (fun x => L (u x)) c) : Active u c :=
  fun k => Sob.detect fun L => h L k

variable [TorBoxAPI]

theorem smooth (hu : Active u c) : Smooth u :=
  ⟨(hu 0).tor_per, fun k => (hu (k + 2)).tor_cd (embed_gap k)⟩

theorem pd (hu : Active u c) (i : Fin 3) : Active (pd i u) (N * c) := by
  intro k
  simpa only [Nat.cast_add, Nat.cast_one, pow_succ, add_sub_cancel_right, mul_assoc]
    using (hu (k + 1)).pd hu.smooth.cd_one i

theorem bilin_macro [Later] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hu : Active u c) (hv : Macro v d) (L : E →L[ℝ] F →L[ℝ] G) :
    Active (fun x => L (u x) (v x)) (c * d) := by
  intro k
  simpa only [mul_assoc] using (hu k).bilin_macro hv L sharp_le

end Active

theorem Smooth.exists_active [TorBoxAPI] [Later] [FiniteDimensional ℝ E]
    (hu : Smooth u) : ∃ c : Hy ℝ, Active u c :=
  hu.exists_macro.imp fun _ h => h.active

/-! ## Paid fields -/

namespace Paid

theorem map (hu : Paid s u) (L : E →L[ℝ] F) : Paid s (fun x => L (u x)) :=
  ⟨hu.active.map L, hu.bill.map L⟩

theorem prod (hu : Paid s u) (hv : Paid s v) :
    Paid s (fun x => (u x, v x)) :=
  ⟨hu.active.prod hv.active, hu.bill.prod hv.bill⟩

theorem pi {ι : Type} [Fintype ι] {f : Stage (ι → E)}
    (h : ∀ i, Paid s (fun x => f x i)) : Paid s f :=
  ⟨.pi (fun i => (h i).active), .pi (fun i => (h i).bill)⟩

theorem sum {ι : Type} {t : Finset ι} {f : Hy (ι → V 3 → E)}
    (h : ∀ i ∈ t, Paid s (f i)) : Paid s (∑ i ∈ t, f i) :=
  ⟨.sum (fun i hi => (h i hi).active), .sum (fun i hi => (h i hi).bill)⟩

theorem detect [FiniteDimensional ℝ E]
    (h : ∀ L : E →L[ℝ] ℝ, Paid s (fun x => L (u x))) : Paid s u :=
  ⟨.detect (fun L => (h L).active), .detect (fun L => (h L).bill)⟩

theorem lower (hu : Paid s u) (h : t ≤ s) : Paid t u :=
  ⟨hu.active, hu.bill.lower h⟩

variable [Later]

theorem small_active (hu : Paid s u) (hs : 0 ≤ s) : Active u N⁻¹ :=
  hu.active.improve ((hu.bill.lower hs).mono sharp_le) (Freq.tame.inv).2

theorem sob (hu : Paid s u) (hst : s ≤ t) :
    Sob subpow.Bound t u (N ^ (t - s) * N⁻¹) :=
  hu.active.lift hst (hu.bill.mono sharp_le) (Freq.tame.inv).2

variable [FiniteDimensional ℝ E] [TorBoxAPI]

theorem pd (hu : Paid s u) (hs : 0 ≤ s) (i : Fin 3) :
    Paid (s - 1) (pd i u) :=
  ⟨((hu.small_active hs).pd i).trans (by fgrow []), hu.bill.pd hu.active.smooth.cd_one i⟩

theorem small (hu : Paid s u) (hs : 1 / 2 < s)
    (x : Hy (V 3)) : ‖u x‖ ≺ₛ 1 := by
  obtain ⟨t, ht, ht'⟩ := exists_between
    (max_lt (show 3 / 2 < s + 1 by linarith only [hs]) (show s < s + 1 by linarith only))
  have h1 := (hu.sob (max_lt_iff.mp ht).2.le).tor_eval
    (by simpa using (max_lt_iff.mp ht).1) x
  have h2 := soft_pow_lt (show t - s < 1 by linarith only [ht'])
  simp only [Real.rpow_one] at h2
  fgrow [h1, h2]

theorem wide (hu : Paid s u) (hs : 1 / 2 < s) : Wide u 1 :=
  ⟨hu.active, fun x => (hu.small hs x).bound⟩

/-- Enough for example for a product involving two small-amplitude factors. -/
theorem of_bound (hu : Active u 1) (hs : s < 1)
    (hb : ∀ x : Hy (V 3), ‖u x‖ ≲ₛ N⁻¹ * N⁻¹) :
    Paid s u := by
  have hs' : max s 0 < 1 := max_lt hs zero_lt_one
  have ha := hu.improve (GBound.tor_of_eval hu.smooth.per hu.sob_zero.tor_continuous hb)
    ((Freq.tame.inv).mul Freq.tame.inv).2
  have gain : N ^ (max s 0) * (N⁻¹ * N⁻¹) ≺ₛ N⁻¹ := by
    have h := soft_pow_lt hs'
    simp only [Real.rpow_one] at h
    fgrow [h]
  have h : Sob subpow.Little s u N⁻¹ :=
    ((ha.sob (le_max_right s _)).lower (le_max_left ..)).trans_rel (.inr gain)
  exact ⟨hu, (h.little_mono sharp_le).bound⟩

theorem bilin_macro [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hu : Paid s u) (hv : Macro v 1) (L : E →L[ℝ] F →L[ℝ] G) :
    Paid s (fun x => L (u x) (v x)) :=
  ⟨by simpa only [mul_one] using hu.active.bilin_macro hv L,
   by simpa only [mul_one] using hu.bill.bilin_macro hv L le_rfl⟩

omit [Later] in
theorem of_bound_sharp (hu : Active u 1) (hs : s ≤ 0)
    (hb : ∀ x : Hy (V 3), ‖u x‖ ≲[sharp] N⁻¹) :
    Paid s u :=
  ⟨hu, Sob.lower (GBound.tor_of_eval hu.smooth.per hu.sob_zero.tor_continuous hb) hs⟩

end Paid

/-! ## Wide fields -/

namespace Wide

theorem congr {w : Stage E} (hu : Wide u c) (e : Ev (u = w)) : Wide w c :=
  ⟨hu.active.congr e, fun x =>
    (Budget.Bound.of_abs_le (e.mono (by intro _ h; rw [h]))).trans (hu.bound x)⟩

theorem trans (hu : Wide u c) (h : c ≲ₛ d) : Wide u d :=
  ⟨hu.active.trans h, fun x => (hu.bound x).trans h⟩

theorem zero : Wide (E := E) 0 c :=
  ⟨.zero, fun _ => by simp only [Pi.zero_apply, norm_zero]; fgrow []⟩

theorem add {w : Stage E} (hu : Wide u c) (hw : Wide w c) : Wide (u + w) c :=
  ⟨hu.active.add hw.active, fun x =>
    (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_add_le (u x) (w x)))).trans ((hu.bound x).add (hw.bound x))⟩

theorem neg (hu : Wide u c) : Wide (-u) c :=
  ⟨hu.active.neg, fun x => by simpa only [Pi.neg_apply, norm_neg] using hu.bound x⟩

theorem sub {w : Stage E} (hu : Wide u c) (hw : Wide w c) : Wide (u - w) c := by
  simp only [sub_eq_add_neg]; exact hu.add hw.neg

theorem sum {ι : Type} {t : Finset ι} {f : Hy (ι → V 3 → E)}
    (h : ∀ i ∈ t, Wide (f i) c) : Wide (∑ i ∈ t, f i) c := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! Wide bounds are precisely bounds for all jets at the frequency scale. -/

private theorem jet_of_iter {k : ℕ} {x : Hy (V 3)}
    (h : Ev (ContDiffAt ℝ k u x))
    (hi : ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j u x‖ ≲ₛ c) :
    JetAt subpow k c u x := by
  refine .of_iter h fun j hj => ?_
  obtain ⟨i, hi'⟩ := std_zero_iff.mp ((Std.const k).of_le hj)
  have hik : i ≤ k := ev_const.mp (by filter_upwards [hi', hj]; rintro _ e; rw [e]; exact id)
  refine Budget.Bound.trans ?_ (hi i hik)
  exact .of_abs_le (hi'.mono (by intro _ he; rw [he]))

omit [Freq] in
private theorem unscale_cd {k : ℕ} {f : V 3 → E} {x : V 3} {n : ℝ}
    (hn : 0 < n) (h : ContDiffAt ℝ k (fun y => f (x + n⁻¹ • y)) 0) :
    ContDiffAt ℝ k f x := by
  let a := fun y => n • (y - x)
  have ha : ContDiffAt ℝ k a x := contDiffAt_const.fun_smul (contDiffAt_id.sub contDiffAt_const)
  rw [← show a x = 0 by unfold a; rw [sub_self, smul_zero]] at h
  have := h.comp x ha
  simpa only [Function.comp_def, a, inv_smul_smul₀ hn.ne', add_sub_cancel] using this

private theorem scale {j : ℕ} (h : Ev (ContDiff ℝ j u)) (x : Hy (V 3)) :
    Ev (‖iteratedFDeriv ℝ j u x‖ =
      N ^ j * ‖iteratedFDeriv ℝ j (fun y => u (x + N⁻¹ • y)) 0‖) := by
  filter_upwards [h, Freq.huge.pos] with _ hu hn
  have hd : ContDiff ℝ j (fun z => u (x + z)) := hu.comp (contDiff_const.add contDiff_id)
  rw [iteratedFDeriv_comp_const_smul _ hd]
  dsimp only
  rw [smul_zero, iteratedFDeriv_comp_add_left, add_zero, norm_smul, inv_pow,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hn _)),
    mul_inv_cancel_left₀ (pow_pos hn _).ne']

variable [FiniteDimensional ℝ E] [TorBoxAPI]

/-- For every center, test the rescaled field at zero. -/
theorem of_jet (hp : Ev (TPer u))
    (h : ∀ x : Hy (V 3), AllJetAt subpow c (fun y => u (x + N⁻¹ • y)) 0) : Wide u c := by
  have hd (k : ℕ) : Ev (ContDiff ℝ k u) := by
    simp only [contDiff_iff_contDiffAt, ev_forall]
    intro x
    filter_upwards [Freq.huge.pos, (h x k).cd] with _ hn hu using unscale_cd hn hu
  have ha : Active u c := by
    intro k
    refine GBound.tor_of_jetAt hp fun x => jet_of_iter
      ((hd k).mono (fun hh => hh.contDiffAt)) fun j hj => ?_
    have hs := scale (hd j) x
    have hb := (h x k).iter (j := j) (.of_forall hj)
    have hpw : N ^ j ≲ₛ N ^ k := by
      simpa only [Real.rpow_natCast] using soft_pow_le (Nat.cast_le.mpr hj)
    fgrow [hs, hb, hpw]
  exact ⟨ha, fun x => by simpa only [smul_zero, add_zero] using (h x).val⟩

/-- The pointwise bound improves the Sobolev embedding cost for derivatives.
For a derivative of order `j`, use interpolation at length `N^(-1-δ)`,
going out above order `2/δ` to absorb the Sobolev loss. -/
theorem iter (hu : Wide u c) (x : Hy (V 3)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j u x‖ ≲ₛ N ^ j * c := by
  refine soft_lim fun ε hε => ?_
  let δ := ε / (j + 1)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (max (j : ℝ) (2 / δ))
  obtain ⟨hkj, hkδ⟩ := max_lt_iff.mp hk
  have hj : j ≤ k := Nat.cast_le.mp hkj.le
  let D : Hy ℝ := N ^ (-1 - δ)
  have hd : D ≲ₛ 1 := by
    simpa only [Real.rpow_zero] using soft_pow_le (show -1 - δ ≤ 0 by linarith only [hp])
  have split (m : ℕ) : Ev (N ^ (m * δ) * (N ^ m * D ^ m) = 1) := by
    filter_upwards [Freq.huge.pos] with _ hn
    unfold D
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_natCast N m,
      ← Real.rpow_add hn, ← Real.rpow_add hn,
      show m * δ + (m + (-1 - δ) * m) = 0 by ring, Real.rpow_zero]
  have cost : N ^ (k + 2) * c * D ^ k ≲ₛ c := by
    have h := soft_pow_le ((div_lt_iff₀ hp).mp hkδ).le
    simp only [Real.rpow_ofNat] at h
    simp only [pow_add]
    fgrow [h, split k]
  have hi : ‖iteratedFDeriv ℝ j u x‖ * D ^ j ≲ₛ c := by
    have big := (hu.active (k + 2)).tor_jetAt (k := k) (embed_gap k)
    exact iteratedFDeriv_interp (.const k) (fun y _ => hu.bound y)
      (fun y _ => big y) hd cost (.of_forall hj)
  have he : ((j : ℝ) + 1) * δ = ε := by
    exact mul_div_cancel₀ ε (by positivity)
  fgrow [hi, split j, soft_pow_le (show j * δ ≤ ε by linarith only [hp, he])]

theorem jet (hu : Wide u c) (x : Hy (V 3)) :
    AllJetAt subpow c (fun y => u (x + N⁻¹ • y)) 0 := by
  intro k
  have hd := hu.active.smooth.cd
  refine jet_of_iter ((hd k).mono ?_) ?_
  · intro _ hk
    have : ContDiff ℝ k (fun y => x + N⁻¹ • y) :=
      contDiff_const.add (contDiff_const.fun_smul contDiff_id)
    exact (hk.comp this).contDiffAt
  · intro j _
    have hn : Ev (N ^ j ≠ 0) := Freq.huge.pos.mono (fun a => (pow_pos a j).ne')
    fgrow [scale (hd j) x, hu.iter x j, hn]

theorem pd (hu : Wide u c) (i : Fin 3) : Wide (pd i u) (N * c) := by
  refine ⟨hu.active.pd i, fun x => ?_⟩
  have hi : ‖fderiv ℝ u x‖ ≲ₛ N * c := by
    simpa only [norm_iteratedFDeriv_one, pow_one] using hu.iter x 1
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_pd_le i u x))).trans hi

theorem map [FiniteDimensional ℝ F] (hu : Wide u c) (L : E →L[ℝ] F) :
    Wide (fun x => L (u x)) c :=
  of_jet ((hu.active.map L).smooth.per) (fun x => (hu.jet x).map L)

theorem prod [FiniteDimensional ℝ F] (hu : Wide u c) (hv : Wide v c) :
    Wide (fun x => (u x, v x)) c :=
  of_jet ((hu.active.prod hv.active).smooth.per) (fun x => (hu.jet x).prodMk (hv.jet x))

theorem detect (h : ∀ L : E →L[ℝ] ℝ, Wide (fun x => L (u x)) c) : Wide u c :=
  detect_field (fun u => Wide u c) .zero add (fun L K => (h L).map K)

theorem pi {ι : Type} [Fintype ι] {f : Stage (ι → E)}
    (h : ∀ i, Wide (fun x => f x i) c) : Wide f c :=
  of_jet ((Active.pi fun i => (h i).active).smooth.per)
    (fun x => .pi (fun i => (h i).jet x))

theorem bilin [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hu : Wide u c) (hv : Wide v d) (L : E →L[ℝ] F →L[ℝ] G) :
    Wide (fun x => L (u x) (v x)) (c * d) :=
  of_jet (by
      filter_upwards [hu.active.smooth.per, hv.active.smooth.per] with _ hp hq x k using
        congrArg₂ (fun a b => L a b) (hp x k) (hq x k))
    (fun x => (hu.jet x).bilinear L (hv.jet x))

theorem comp [FiniteDimensional ℝ F]
    (hu : Wide u 1) {φ : Hy (E → F)}
    (h : ∀ x : Hy (V 3), AllJetAt subpow c φ (u x)) :
    Wide (fun x => φ (u x)) c := by
  refine of_jet (hu.active.smooth.per.mono (by intro _ hp x k; exact congrArg φ (hp x k)))
    (fun x => (hu.jet x).comp_left ?_)
  simpa only [smul_zero, add_zero] using h x

end Wide

theorem Macro.wide [TorBoxAPI] [Later] [FiniteDimensional ℝ E] (hu : Macro u c) :
    Wide u c :=
  ⟨hu.active, fun x => (hu.bound x).mono sharp_le⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
