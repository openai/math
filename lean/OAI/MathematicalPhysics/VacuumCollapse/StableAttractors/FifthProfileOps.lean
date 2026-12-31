module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Profile estimate API

Algebra for the predicates of `Fifth.Profile`. Rapid bounds are stable
under improvement of the cap and cost as tested by *unweighted* band
bounds (or values only, for cost); see `Rapid.renew`, `.renew_band`. A
variant `rapid_of_compact` starts with exact support in a power-sized ball.

Convention `.smul` charges the power bound on the scalar against the
cost. Likewise `.hsum` charges the bound on the cardinality. Use
`.smul_zero`, `.hsum_zero` if that bound is zero.

Trace counterparts lift these operations harmonic by harmonic.
Same interface (`Pays`/`TrPays`, `Similar`/`TrSimilar`, etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section
open scoped Sat.Tactic

section
namespace Scale

open Fifth

-- Speed up TC search in the polymorphic (profile) API.

open scoped FastAdditive

variable {K : Scale} {a c c' d d' : ℝ} {E F ι : Type} [NormedAddCommGroup F]
variable {f g f' g' : ℋ (E → F)}
variable {m : PlotKind} {I : Type*} {s : ℋ (Finset I)}

variable {𝕜 : Type} [NormedField 𝕜] {r : ℋ 𝕜}
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Pays

theorem mono (hf : K.Pays c f) (h : c' ≤ c) : K.Pays c' f :=
  fun x => (hf x).mono (neg_le_neg h)

theorem close (h : ∀ b < c, K.Pays b f) : K.Pays c f :=
  fun x => .close fun _ hb => (h _ (neg_lt.mp hb) x).mono (neg_neg _).le

theorem congr (hf : K.Pays c f) (h : Ev (f = g)) : K.Pays c g :=
  fun x => (hf x).congr (h.mono fun h => congrFun h _)

theorem zero : K.Pays c (0 : ℋ (E → F)) := fun _ => .zero

theorem add (hf : K.Pays c f) (hg : K.Pays c g) : K.Pays c (f + g) :=
  fun x => (hf x).add (hg x)

theorem sub (hf : K.Pays c f) (hg : K.Pays c g) : K.Pays c (f - g) :=
  fun x => (hf x).sub (hg x)

theorem neg (hf : K.Pays c f) : K.Pays c (-f) := fun x => (hf x).neg

theorem smul [NormedSpace 𝕜 F] (hf : K.Pays c f) (hr : K.Bd a r) : K.Pays (c - a) (r • f) :=
  fun x => (hr.smul (hf x)).mono (by rw [neg_sub]; exact le_rfl)

theorem smul_zero [NormedSpace 𝕜 F] (hf : K.Pays c f) (hr : K.Bd 0 r) : K.Pays c (r • f) :=
  (hf.smul hr).mono (sub_zero _).ge

theorem star [StarAddMonoid F] [NormedStarGroup F] (hf : K.Pays c f) : K.Pays c (star f) :=
  fun x => (hf x).mono_left (Ev.all (norm_star _).le)

theorem sum (s : Finset I) {u : ℋ (I → E → F)} (h : ∀ i ∈ s, K.Pays c (u i)) :
    K.Pays c (∑ i ∈ s, u i) := fun x => by
  simp only [Finset.sum_apply]
  exact .sum _ fun i hi => h i hi x

theorem hsum {u : ℋ (I → E → F)} (hs : K.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Pays c (u i)) :
    K.Pays (c - a) (∑ i ∈ s, u i) := fun x => by
  simp only [Finset.sum_apply]
  rw [neg_sub, sub_eq_add_neg]
  exact .hsum hs fun i hi => h i hi x

theorem hsum_zero {u : ℋ (I → E → F)} (hs : K.Bd 0 (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Pays c (u i)) :
    K.Pays c (∑ i ∈ s, u i) :=
  (hsum hs h).mono (sub_zero _).ge

theorem pcoeff [NormedSpace ℝ F] {u : ℋ (ℝ → E → F)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.Pays c (u t)) (j : ℋ ℤ) :
    K.Pays c (K.pcoeff m u j) :=
  hsum_zero K.plotNodes_card fun t ht =>
    (h t (plotNodes_dom ht)).smul_zero (K.plotWeight_bd m j t)

theorem clm [NormedSpace ℝ F] (hf : K.Pays c f) (L : F →L[ℝ] G) :
    K.Pays c (fun x => L (f x)) := fun x => by
  exact (((K.const_bd ‖L‖).mul (hf x).norm).mono (zero_add _).le).mono_left
    (Ev.all ((L.le_opNorm _).trans (le_abs_self _)))

end Pays

namespace Vanish

theorem pays (hf : K.Vanish f) (c : ℝ) : K.Pays c f := fun x => hf x _

theorem of_pays (h : ∀ c, K.Pays c f) : K.Vanish f :=
  fun x b => (h (-b) x).mono (neg_neg _).le

theorem congr (hf : K.Vanish f) (h : Ev (f = g)) : K.Vanish g :=
  .of_pays fun c => (hf.pays c).congr h

theorem zero : K.Vanish (0 : ℋ (E → F)) := fun _ => .zero

theorem add (hf : K.Vanish f) (hg : K.Vanish g) : K.Vanish (f + g) :=
  fun x => (hf x).add (hg x)

theorem sub (hf : K.Vanish f) (hg : K.Vanish g) : K.Vanish (f - g) :=
  fun x => (hf x).sub (hg x)

theorem neg (hf : K.Vanish f) : K.Vanish (-f) := fun x => (hf x).neg

theorem smul [NormedSpace 𝕜 F] (hf : K.Vanish f) (hr : K.Modt r) : K.Vanish (r • f) := by
  obtain ⟨a, hr⟩ := hr
  exact .of_pays fun c => ((hf.pays (c+a)).smul hr).mono (add_sub_cancel_right ..).ge

theorem star [StarAddMonoid F] [NormedStarGroup F] (hf : K.Vanish f) : K.Vanish (star f) :=
  .of_pays fun c => (hf.pays c).star

theorem sum (s : Finset I) {u : ℋ (I → E → F)} (h : ∀ i ∈ s, K.Vanish (u i)) :
    K.Vanish (∑ i ∈ s, u i) :=
  .of_pays fun c => .sum _ fun i hi => (h i hi).pays c

theorem hsum {u : ℋ (I → E → F)} (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Vanish (u i)) :
    K.Vanish (∑ i ∈ s, u i) := fun x => by
  simp only [Finset.sum_apply]
  exact .hsum hs fun i hi => h i hi x

theorem pcoeff [NormedSpace ℝ F] {u : ℋ (ℝ → E → F)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.Vanish (u t)) (j : ℋ ℤ) :
    K.Vanish (K.pcoeff m u j) :=
  .of_pays fun c => .pcoeff (fun t ht => (h t ht).pays c) _

end Vanish

namespace Similar

theorem vanish (h : K.Similar f g) : K.Vanish (f - g) := h

theorem of_eq (h : Ev (f = g)) : K.Similar f g :=
  Vanish.zero.congr (h.mono fun h => (sub_eq_zero.mpr h).symm)

theorem congr (h : K.Similar f g) (hf : Ev (f = f')) (hg : Ev (g = g')) : K.Similar f' g' :=
  h.vanish.congr ((hf.and hg).mono fun h => congrArg₂ _ h.1 h.2)

theorem refl : K.Similar f f := of_eq (Ev.all rfl)

theorem symm (h : K.Similar f g) : K.Similar g f :=
  h.vanish.neg.congr (Ev.all (neg_sub ..))

theorem trans (h : K.Similar f g) (h' : K.Similar g f') : K.Similar f f' :=
  (h.vanish.add h').congr (Ev.all (sub_add_sub_cancel ..))

theorem add (h : K.Similar f f') (k : K.Similar g g') : K.Similar (f + g) (f' + g') :=
  (h.vanish.add k).congr (Ev.all (add_sub_add_comm ..).symm)

theorem sub (h : K.Similar f f') (k : K.Similar g g') : K.Similar (f - g) (f' - g') :=
  (h.vanish.sub k).congr (Ev.all (sub_sub_sub_comm ..))

theorem neg (h : K.Similar f g) : K.Similar (-f) (-g) :=
  h.symm.vanish.congr (Ev.all (neg_sub_neg ..).symm)

theorem smul [NormedSpace 𝕜 F] (h : K.Similar f g) (hr : K.Modt r) :
    K.Similar (r • f) (r • g) :=
  (h.vanish.smul hr).congr (Ev.all (smul_sub ..))

theorem star [StarAddMonoid F] [NormedStarGroup F] (h : K.Similar f g) :
    K.Similar (star f) (star g) :=
  h.vanish.star.congr (Ev.all (star_sub ..))

theorem sum (s : Finset I) {u v : ℋ (I → E → F)} (h : ∀ i ∈ s, K.Similar (u i) (v i)) :
    K.Similar (∑ i ∈ s, u i) (∑ i ∈ s, v i) :=
  (Vanish.sum s fun i hi => (h i hi).vanish).congr (Ev.all (Finset.sum_sub_distrib ..))

theorem hsum {u v : ℋ (I → E → F)} (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Similar (u i) (v i)) :
    K.Similar (∑ i ∈ s, u i) (∑ i ∈ s, v i) :=
  (Vanish.hsum (u := fun i => u i - v i) hs fun i hi => (h i hi).vanish).congr
    (Ev.all (Finset.sum_sub_distrib ..))

theorem pcoeff [NormedSpace ℝ F] {u v : ℋ (ℝ → E → F)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.Similar (u t) (v t)) (j : ℋ ℤ) :
    K.Similar (K.pcoeff m u j) (K.pcoeff m v j) := by
  simp only [Similar, ← pcoeff_sub]
  exact .pcoeff (u := fun t => u t - v t) (fun t ht => (h t ht).vanish) j

end Similar

theorem Pays.of_similar (hf : K.Pays c f) (h : K.Similar f g) : K.Pays c g :=
  (hf.sub (h.vanish.pays _)).congr (Ev.all (sub_sub_cancel ..))

theorem Vanish.of_similar (hf : K.Vanish f) (h : K.Similar f g) : K.Vanish g :=
  .of_pays fun c => (hf.pays c).of_similar h

theorem sat_pays (K : Scale) (c : ℝ) : Sat (K.Pays (E := E) (F := F) c) := by sati

theorem sat_vanish (K : Scale) : Sat (K.Vanish (E := E) (F := F)) := by sati

/-! ## Rapid bounds -/

section

variable [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

theorem Rapid.pays (hf : K.Rapid d c f) : K.Pays c f :=
  hf.band.bd.all_val

omit [NormedSpace ℝ E] [Axes E ι] in
theorem decayView_bd {n : ℕ} :
    (K.decayView E n).Bd a f ↔ ∀ x : ℋ E, K.Bd a ((1 + ‖x‖)^n • f x) := by
  constructor
  · intro h x
    refine Bd.of_dom ((Gauge.Dom.refl.smul (h x trivial)).congr_right (Ev.all ?_))
    intro
    exact mul_inv_cancel_left₀ (by positivity) _
  · intro h x _
    refine (Gauge.Dom.refl.smul (h x).dom).congr (Ev.all ?_)
    intro
    exact inv_smul_smul₀ (by positivity) _

omit [NormedSpace ℝ E] [Axes E ι] in
private theorem far_negl (h : ∀ n, (K.decayView E n).Bd a f)
    (x : ℋ E) (hx : ¬ K.Bd 0 x) (n : ℕ) : K.Negl ((1 + ‖x‖)^n • f x) := by
  obtain ⟨e, he, hx⟩ := not_bd_iff.mp hx
  have hbase : K.Lo e (1 + ‖x‖) := hx.mono_left (Ev.all <|
    (le_add_of_nonneg_left zero_le_one).trans (le_abs_self _))
  intro b
  obtain ⟨m, hm⟩ := exists_nat_gt ((a-b) / e)
  have hp := (hbase.pow m).inv.smul (decayView_bd.mp (h (m+n)) x)
  refine (hp.mono ?_).congr (Ev.all ?_)
  · exact neg_add_le_iff_le_add.mpr ((sub_lt_iff_lt_add).mp ((div_lt_iff₀' he).mp hm)).le
  · intro
    rw [pow_add, mul_smul, inv_smul_smul₀ (by positivity)]

/-- The weighted bounds suffice (even for support at subpower labels). -/
theorem Rapid.of_decay (h : ∀ n, (K.decayView E n).Band 0 d (-c) f) :
    K.Rapid d c f where
  band := by simpa only [decayView, pow_zero, inv_one, View.all] using h 0
  support x hx := by
    simpa only [pow_zero, one_smul] using far_negl (fun n => (h n).bd) x hx 0
  decay := h

/-- Off the subpower labels, all derivatives negligible even with weights. -/
theorem Rapid.far (hf : K.Rapid d c f) (x : ℋ E) (hx : ¬ K.Bd 0 x)
    (w : List ι) (n : ℕ) : K.Negl ((1 + ‖x‖)^n • pds w f x) :=
  far_negl (fun m => (hf.decay m).jet w) x hx n

/-- Conversely, `band` and `far` suffice. -/
theorem Rapid.of_far (h : (View.all K E).Band 0 d (-c) f)
    (h' : ∀ x : ℋ E, ¬ K.Bd 0 x → ∀ (w : List ι) (n : ℕ),
      K.Negl ((1 + ‖x‖)^n • pds w f x)) : K.Rapid d c f := by
  refine .of_decay fun n => .intro h.uc fun w => decayView_bd.mpr fun x => ?_
  by_cases hx : K.Bd 0 x
  · have hbase := ((K.const_bd 1).add hx.norm).pow n
    exact (hbase.smul ((h.jet w).all_val x)).mono (by rw [zero_mul, zero_add])
  · exact h' x hx w n _

open Filter Topology

/-- Construct rapid bounds from an unweighted band bound, the support
property, and exact vanishing beyond all powers. -/
theorem rapid_of_compact [Finite ι] (h : (View.all K E).Band 0 d (-c) f)
    (hs : ∀ x : ℋ E, ¬ K.Bd 0 x → K.Negl (f x))
    (hc : ∀ x : ℋ E, ¬ K.Modt x → Ev (f x = 0)) : K.Rapid d c f := by
  let v := (View.all K E).restrict fun x => ¬ K.Bd 0 x
  -- Far region regular (stable under subpower translations), hence jets negligible there.
  have hreg : v.Reg d := by
    intro x hx
    refine ⟨0, 1, .zero, Ev.all zero_lt_one, (K.const_mag one_ne_zero).lo,
      fun u hu r hr t ht _ => ⟨⟨trivial, fun he => hx.2 ?_⟩, .refl⟩⟩
    have hu' : K.Bd 0 u := .of_le (by simpa only [dist_zero_right, Real.rpow_zero] using hu)
    have hr' : -r ≤ 0 := neg_nonpos.mpr ((le_max_right _ _).trans hr.le)
    have hv := (ht.smul hu').mono ((add_zero _).le.trans hr')
    exact (he.sub hv).congr (Ev.all (add_sub_cancel_right ..))
  have hn : v.Null f := hreg.null (h.cap.restrict View.restrict_sub) fun b =>
    (View.bd_bare (d := v)).mpr fun x hx => hs x hx.2 b
  refine .of_far h fun x hx w n b => ?_
  -- Weights don't matter at moderate labels; farther out jets actually vanish.
  by_cases hm : K.Modt x
  · obtain ⟨a, hx'⟩ := (K.const_bd 1).modt.add hm.norm
    have hj := (hn w.length (b - a*n)).jet w le_rfl
    exact ((hx'.pow n).smul ((View.bd_bare (d := v)).mp hj x ⟨trivial, hx⟩)).mono
      (add_sub_cancel _ _).le
  · have he : Ev (∀ y, dist y x < 1 → f y = 0) := by
      refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
        hc y fun he => hm ?_
      have hxy : K.Bd 0 (y - x) := .of_le (hy.mono fun h => by
        rw [Real.rpow_zero, ← dist_eq_norm]; exact h.le)
      exact (he.sub hxy.modt).congr (Ev.all (sub_sub_cancel ..))
    apply Bd.zero.congr
    evt [he]
    have hg : f =ᶠ[𝓝 x] fun _ => 0 :=
      eventually_of_mem (Metric.ball_mem_nhds x zero_lt_one) he
    rw [pds_congr w hg, pds_zero, smul_zero]

namespace Rapid

/-- Renew parameters via unweighted estimates; `far` doesn't need updating. -/
theorem renew_band (hf : K.Rapid d c f) (h : (View.all K E).Band 0 d' (-c') f) :
    K.Rapid d' c' f :=
  of_far h hf.far

/-- Renew cost via sup bounds. -/
theorem renew [Finite ι] (hf : K.Rapid d c f) (h : K.Pays c' f) : K.Rapid d c' f :=
  hf.renew_band (View.all_reg.renew_bd hf.band.cap (View.bd_all.mpr h))

theorem renew_cap [Finite ι] (hf : K.Rapid d c f) (h : (View.all K E).Cap d' f) :
    K.Rapid d' c f :=
  hf.renew_band (View.all_reg.renew_bd h hf.band.bd)

theorem mono (hf : K.Rapid d c f) (hd : d ≤ d') (hc : c' ≤ c) : K.Rapid d' c' f :=
  hf.renew_band (hf.band.mono le_rfl hd (neg_le_neg hc))

theorem congr (hf : K.Rapid d c f) (h : Ev (f = g)) : K.Rapid d c g :=
  of_decay fun n => (hf.decay n).congr h

theorem zero : K.Rapid d c (0 : ℋ (E → F)) :=
  of_decay fun _ => .zero

theorem add (hf : K.Rapid d c f) (hg : K.Rapid d c g) : K.Rapid d c (f + g) :=
  of_decay fun n => (hf.decay n).add (hg.decay n)

theorem sub (hf : K.Rapid d c f) (hg : K.Rapid d c g) : K.Rapid d c (f - g) :=
  of_decay fun n => (hf.decay n).sub (hg.decay n)

theorem neg (hf : K.Rapid d c f) : K.Rapid d c (-f) :=
  of_decay fun n => (hf.decay n).neg

theorem smul [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (hf : K.Rapid d c f) (hr : K.Bd a r) :
    K.Rapid d (c - a) (r • f) := by
  let L : ℋ (F →L[ℝ] F) := r • ContinuousLinearMap.id ℝ F
  have hl : K.Bd a L := hr.mono_left (Ev.all <|
    L.opNorm_le_bound (norm_nonneg _) (fun x => norm_smul_le ..))
  refine of_decay fun n => ?_
  rw [neg_sub]
  exact (hf.decay n).map_var hl

theorem smul_zero [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (hf : K.Rapid d c f) (hr : K.Bd 0 r) :
    K.Rapid d c (r • f) :=
  (hf.smul hr).mono le_rfl (sub_zero _).ge

theorem star [StarAddMonoid F] [NormedStarGroup F] (hf : K.Rapid d c f) : K.Rapid d c (star f) :=
  of_decay fun n => (hf.decay n).map
    ((starAddEquiv (R := F)).toAddMonoidHom.toRealLinearMap continuous_star)

theorem sum (s : Finset I) {u : ℋ (I → E → F)} (h : ∀ i ∈ s, K.Rapid d c (u i)) :
    K.Rapid d c (∑ i ∈ s, u i) := by
  refine of_decay fun n => ?_
  have hj := View.Band.sum s fun i hi => (h i hi).decay n
  exact hj.congr (Ev.all (funext fun _ => (Finset.sum_apply ..).symm))

theorem hsum {u : ℋ (I → E → F)} (hs : K.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Rapid d c (u i)) :
    K.Rapid d (c - a) (∑ i ∈ s, u i) := by
  refine of_decay fun n => ?_
  rw [neg_sub', sub_neg_eq_add]
  exact (View.Band.hsum hs fun i hi => (h i hi).decay n).congr
    (Ev.all (funext fun _ => (Finset.sum_apply ..).symm))

theorem hsum_zero {u : ℋ (I → E → F)} (hs : K.Bd 0 (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Rapid d c (u i)) :
    K.Rapid d c (∑ i ∈ s, u i) :=
  (hsum hs h).mono le_rfl (sub_zero _).ge

theorem pcoeff {u : ℋ (ℝ → E → F)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid d c (u t)) (j : ℋ ℤ) :
    K.Rapid d c (K.pcoeff m u j) :=
  hsum_zero K.plotNodes_card fun t ht =>
    (h t (plotNodes_dom ht)).smul_zero (K.plotWeight_bd m j t)

theorem clm (hf : K.Rapid d c f) (L : F →L[ℝ] G) :
    K.Rapid d c (fun x => L (f x)) :=
  of_decay fun n => (hf.decay n).map L

theorem of_vanish [Finite ι] (hf : K.Rapid d c f) (h : K.Vanish f) : K.Rapid d' c' f :=
  hf.renew_band (View.all_reg.null hf.band.cap fun b =>
    View.bd_all.mpr fun x => h x b).band

theorem of_similar [Finite ι] (hf : K.Rapid d c f) (hg : K.Rapid d' c' g)
    (h : K.Similar f g) : K.Rapid d c g := by
  have hsub := (hf.mono (le_max_left ..) (min_le_left ..)).sub
    (hg.mono (le_max_right ..) (min_le_right ..))
  exact (hf.sub (hsub.of_vanish h)).congr (Ev.all (sub_sub_cancel ..))

end Rapid

theorem sat_rapid [Countable ι] (K : Scale) (d c : ℝ) : Sat (K.Rapid (E := E) (F := F) d c) :=
  (Sat.all fun _ => View.sat_band (by sati)).iff
    fun _ => ⟨Rapid.of_decay, Rapid.decay⟩

end

namespace Plots

variable [NormedSpace ℝ F] {u v : ℋ (ℝ → E → F)}

theorem of_similar (hu : K.Plots m u) (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.Similar (u t) (v t)) :
    K.Plots m v :=
  fun x => (hu x).congr_negl fun t ht => h t ht x

theorem congr (hu : K.Plots m u) (h : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (u t = v t)) :
    K.Plots m v := hu.of_similar fun t ht => .of_eq (h t ht)

theorem const (hf : K.Pays c f) : K.Plots m (fun _ => f) :=
  fun x => .const_bd (hf x)

theorem zero : K.Plots m (fun _ => (0 : E → F)) := const (c := 0) .zero

theorem add (hu : K.Plots m u) (hv : K.Plots m v) : K.Plots m (fun t => u t + v t) :=
  fun x => (hu x).add (hv x)

theorem sub (hu : K.Plots m u) (hv : K.Plots m v) : K.Plots m (fun t => u t - v t) :=
  fun x => (hu x).sub (hv x)

theorem neg (hu : K.Plots m u) : K.Plots m (fun t => -u t) :=
  fun x => (hu x).neg

theorem smul (hu : K.Plots m u) {w : ℋ (ℝ → ℝ)} (hw : K.Plot m w) :
    K.Plots m (fun t => w t • u t) :=
  fun x => hw.smul (hu x)

theorem star [StarAddMonoid F] [NormedStarGroup F] (hu : K.Plots m u) :
    K.Plots m (fun t => star (u t)) :=
  fun x => (hu x).map ((starAddEquiv (R := F)).toAddMonoidHom.toRealLinearMap continuous_star)

theorem sum (s : Finset I) {w : ℋ (I → ℝ → E → F)} (h : ∀ i ∈ s, K.Plots m (w i)) :
    K.Plots m (fun t => ∑ i ∈ s, w i t) :=
  fun x => by
    simp only [Finset.sum_apply]
    exact .sum _ fun i hi => h i hi x

theorem hsum {w : ℋ (I → ℝ → E → F)} (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Plots m (w i)) :
    K.Plots m (fun t => ∑ i ∈ s, w i t) :=
  fun x => by
    obtain ⟨_, hs⟩ := hs
    simp only [Finset.sum_apply]
    exact .hsum hs fun i hi => h i hi x

theorem pcoeff {l : PlotKind} {w : ℋ (ℝ → ℝ → E → F)}
    (h : ∀ x : ℋ ℝ, K.PlotDom l x → K.Plots m (fun t => w t x)) (j : ℋ ℤ) :
    K.Plots m (fun t => K.pcoeff l (w t) j) :=
  fun x => by
    simp only [pcoeff_apply]
    exact .pcoeff_right (fun t ht => h t ht x) j

theorem clm (hu : K.Plots m u) (L : F →L[ℝ] G) :
    K.Plots m (fun t x => L (u t x)) :=
  fun x => (hu x).map L

end Plots

/-! ## Trace estimates -/

end Scale
end

section
namespace Fifth.HTrace

variable (u v : HTrace)

theorem flip_flip : u.flip.flip = u := by
  funext n
  simp only [flip, neg_neg, star_star]

theorem flip_zero : (0 : HTrace).flip = 0 := funext fun _ => star_zero _

theorem flip_add : (u + v).flip = u.flip + v.flip := funext fun _ => star_add ..

theorem flip_sub : (u - v).flip = u.flip - v.flip := funext fun _ => star_sub ..

theorem flip_neg : (-u).flip = -u.flip := funext fun _ => star_neg _

theorem flip_star : (star u).flip = star u.flip := rfl

theorem flip_smul (r : ℝ) : (r • u).flip = r • u.flip := funext fun n => star_smul r (u (-n))

theorem flip_sum {I : Type*} (s : Finset I) (f : I → HTrace) :
    (∑ i ∈ s, f i).flip = ∑ i ∈ s, (f i).flip := by
  funext n
  simp only [flip, Finset.sum_apply, star_sum]

theorem flip_pcoeff (K : Scale) [Cur] (m : PlotKind) (f : ℝ → HTrace) (j : ℤ) :
    (K.pcoeff m f j).flip = K.pcoeff m (fun t => (f t).flip) j := by
  simp only [Scale.pcoeff, flip_sum, flip_smul]

end Fifth.HTrace
end

namespace Scale

open Fifth

variable {K : Scale} {a c c' : ℝ} {f g f' g' : ℋ HTrace}
variable {m : PlotKind} {I : Type*} {s : ℋ (Finset I)}
variable {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] {r : ℋ 𝕜}

namespace TrPays

theorem mono (hf : K.TrPays c f) (h : c' ≤ c) : K.TrPays c' f :=
  fun n => (hf n).mono h

theorem close (h : ∀ b < c, K.TrPays b f) : K.TrPays c f :=
  fun n => .close fun b hb => h b hb n

theorem congr (hf : K.TrPays c f) (h : Ev (f = g)) : K.TrPays c g :=
  fun x => (hf x).congr (h.mono fun h => congrFun h _)

theorem zero : K.TrPays c 0 := fun _ => .zero

theorem add (hf : K.TrPays c f) (hg : K.TrPays c g) : K.TrPays c (f + g) :=
  fun x => (hf x).add (hg x)

theorem sub (hf : K.TrPays c f) (hg : K.TrPays c g) : K.TrPays c (f - g) :=
  fun x => (hf x).sub (hg x)

theorem neg (hf : K.TrPays c f) : K.TrPays c (-f) := fun x => (hf x).neg

theorem smul (hf : K.TrPays c f) (hr : K.Bd a r) : K.TrPays (c - a) (r • f) :=
  fun n => by
    simp only [Pi.smul_apply]
    exact (hf n).smul hr

theorem smul_zero (hf : K.TrPays c f) (hr : K.Bd 0 r) : K.TrPays c (r • f) :=
  (hf.smul hr).mono (sub_zero _).ge

theorem star (hf : K.TrPays c f) : K.TrPays c (star f) :=
  fun n => (hf n).star

theorem sum (s : Finset I) {u : ℋ (I → HTrace)} (h : ∀ i ∈ s, K.TrPays c (u i)) :
    K.TrPays c (∑ i ∈ s, u i) := fun x => by
  simp only [Finset.sum_apply]
  exact .sum _ fun i hi => h i hi x

theorem hsum {u : ℋ (I → HTrace)} (hs : K.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.TrPays c (u i)) :
    K.TrPays (c - a) (∑ i ∈ s, u i) := fun n => by
  simp only [Finset.sum_apply]
  exact .hsum hs fun i hi => h i hi n

theorem hsum_zero {u : ℋ (I → HTrace)} (hs : K.Bd 0 (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.TrPays c (u i)) :
    K.TrPays c (∑ i ∈ s, u i) :=
  (hsum hs h).mono (sub_zero _).ge

theorem pcoeff {u : ℋ (ℝ → HTrace)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.TrPays c (u t)) (j : ℋ ℤ) :
    K.TrPays c (K.pcoeff m u j) := fun n => by
  simp only [pcoeff_apply]
  exact Pays.pcoeff (u := fun t => u t n) (fun t ht => h t ht n) j

end TrPays

namespace TrVanish

theorem pays (hf : K.TrVanish f) (c : ℝ) : K.TrPays c f := fun n => (hf n).pays c

theorem of_pays (h : ∀ c, K.TrPays c f) : K.TrVanish f :=
  fun n => .of_pays fun c => h c n

theorem congr (hf : K.TrVanish f) (h : Ev (f = g)) : K.TrVanish g :=
  .of_pays fun c => (hf.pays c).congr h

theorem zero : K.TrVanish 0 := fun _ => .zero

theorem add (hf : K.TrVanish f) (hg : K.TrVanish g) : K.TrVanish (f + g) :=
  fun x => (hf x).add (hg x)

theorem sub (hf : K.TrVanish f) (hg : K.TrVanish g) : K.TrVanish (f - g) :=
  fun x => (hf x).sub (hg x)

theorem neg (hf : K.TrVanish f) : K.TrVanish (-f) := fun x => (hf x).neg

theorem smul (hf : K.TrVanish f) (hr : K.Modt r) : K.TrVanish (r • f) := by
  obtain ⟨a, hr⟩ := hr
  exact .of_pays fun c => ((hf.pays (c+a)).smul hr).mono (add_sub_cancel_right ..).ge

theorem star (hf : K.TrVanish f) : K.TrVanish (star f) :=
  .of_pays fun c => (hf.pays c).star

theorem sum (s : Finset I) {u : ℋ (I → HTrace)} (h : ∀ i ∈ s, K.TrVanish (u i)) :
    K.TrVanish (∑ i ∈ s, u i) :=
  .of_pays fun c => .sum _ fun i hi => (h i hi).pays c

theorem hsum {u : ℋ (I → HTrace)} (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.TrVanish (u i)) :
    K.TrVanish (∑ i ∈ s, u i) := fun n => by
  simp only [Finset.sum_apply]
  exact .hsum hs fun i hi => h i hi n

theorem pcoeff {u : ℋ (ℝ → HTrace)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.TrVanish (u t)) (j : ℋ ℤ) :
    K.TrVanish (K.pcoeff m u j) :=
  .of_pays fun c => .pcoeff (fun t ht => (h t ht).pays c) _

end TrVanish

namespace TrSimilar

theorem vanish (h : K.TrSimilar f g) : K.TrVanish (f - g) := h

theorem of_eq (h : Ev (f = g)) : K.TrSimilar f g :=
  TrVanish.zero.congr (h.mono fun h => (sub_eq_zero.mpr h).symm)

theorem congr (h : K.TrSimilar f g) (hf : Ev (f = f')) (hg : Ev (g = g')) : K.TrSimilar f' g' :=
  h.vanish.congr ((hf.and hg).mono fun h => congrArg₂ _ h.1 h.2)

theorem refl : K.TrSimilar f f := of_eq (Ev.all rfl)

theorem symm (h : K.TrSimilar f g) : K.TrSimilar g f :=
  h.vanish.neg.congr (Ev.all (neg_sub ..))

theorem trans (h : K.TrSimilar f g) (h' : K.TrSimilar g f') : K.TrSimilar f f' :=
  (h.vanish.add h').congr (Ev.all (sub_add_sub_cancel ..))

theorem add (h : K.TrSimilar f f') (k : K.TrSimilar g g') : K.TrSimilar (f + g) (f' + g') :=
  (h.vanish.add k).congr (Ev.all (add_sub_add_comm ..).symm)

theorem sub (h : K.TrSimilar f f') (k : K.TrSimilar g g') : K.TrSimilar (f - g) (f' - g') :=
  (h.vanish.sub k).congr (Ev.all (sub_sub_sub_comm ..))

theorem neg (h : K.TrSimilar f g) : K.TrSimilar (-f) (-g) :=
  h.symm.vanish.congr (Ev.all (neg_sub_neg ..).symm)

theorem smul (h : K.TrSimilar f g) (hr : K.Modt r) :
    K.TrSimilar (r • f) (r • g) :=
  (h.vanish.smul hr).congr (Ev.all (smul_sub ..))

theorem star (h : K.TrSimilar f g) :
    K.TrSimilar (star f) (star g) :=
  h.vanish.star.congr (Ev.all (star_sub ..))

theorem sum (s : Finset I) {u v : ℋ (I → HTrace)} (h : ∀ i ∈ s, K.TrSimilar (u i) (v i)) :
    K.TrSimilar (∑ i ∈ s, u i) (∑ i ∈ s, v i) :=
  (TrVanish.sum s fun i hi => (h i hi).vanish).congr (Ev.all (Finset.sum_sub_distrib ..))

theorem hsum {u v : ℋ (I → HTrace)} (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.TrSimilar (u i) (v i)) :
    K.TrSimilar (∑ i ∈ s, u i) (∑ i ∈ s, v i) :=
  (TrVanish.hsum (u := fun i => u i - v i) hs fun i hi => (h i hi).vanish).congr
    (Ev.all (Finset.sum_sub_distrib ..))

theorem pcoeff {u v : ℋ (ℝ → HTrace)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.TrSimilar (u t) (v t)) (j : ℋ ℤ) :
    K.TrSimilar (K.pcoeff m u j) (K.pcoeff m v j) := by
  simp only [TrSimilar, ← pcoeff_sub]
  exact .pcoeff (u := fun t => u t - v t) (fun t ht => (h t ht).vanish) j

end TrSimilar

theorem TrPays.of_similar (hf : K.TrPays c f) (h : K.TrSimilar f g) : K.TrPays c g :=
  (hf.sub (h.vanish.pays _)).congr (Ev.all (sub_sub_cancel ..))

theorem TrVanish.of_similar (hf : K.TrVanish f) (h : K.TrSimilar f g) : K.TrVanish g :=
  .of_pays fun c => (hf.pays c).of_similar h

theorem TrSimilar.similar (h : K.TrSimilar f g) (n : ℋ ℤ) : K.Similar (f n) (g n) := h n

theorem TrPays.flip (hf : K.TrPays c f) : K.TrPays c f.flip :=
  fun n => (hf (-n)).star

theorem TrVanish.flip (hf : K.TrVanish f) : K.TrVanish f.flip :=
  fun n => (hf (-n)).star

theorem TrSimilar.flip (h : K.TrSimilar f g) : K.TrSimilar f.flip g.flip :=
  fun n => (h.similar (-n)).star

namespace TrReal

theorem similar (hf : K.TrReal f) : K.TrSimilar f f.flip := hf

theorem of_eq (h : Ev (f = f.flip)) : K.TrReal f := TrSimilar.of_eq h

theorem of_similar (hf : K.TrReal f) (h : K.TrSimilar f g) : K.TrReal g :=
  h.symm.trans (hf.similar.trans h.flip)

theorem congr (hf : K.TrReal f) (h : Ev (f = g)) : K.TrReal g :=
  hf.of_similar (.of_eq h)

theorem zero : K.TrReal 0 := of_eq (Ev.all HTrace.flip_zero.symm)

theorem add (hf : K.TrReal f) (hg : K.TrReal g) : K.TrReal (f + g) := by
  simp only [TrReal, HTrace.flip_add]
  exact hf.similar.add hg

theorem sub (hf : K.TrReal f) (hg : K.TrReal g) : K.TrReal (f - g) := by
  simp only [TrReal, HTrace.flip_sub]
  exact hf.similar.sub hg

theorem neg (hf : K.TrReal f) : K.TrReal (-f) := by
  simp only [TrReal, HTrace.flip_neg]
  exact hf.similar.neg

theorem smul {r : ℋ ℝ} (hf : K.TrReal f) (hr : K.Modt r) : K.TrReal (r • f) := by
  simp only [TrReal, HTrace.flip_smul]
  exact hf.similar.smul hr

theorem star (hf : K.TrReal f) : K.TrReal (star f) := hf.similar.star

theorem sum (s : Finset I) {u : ℋ (I → HTrace)} (h : ∀ i ∈ s, K.TrReal (u i)) :
    K.TrReal (∑ i ∈ s, u i) := by
  simp only [TrReal, HTrace.flip_sum]
  exact .sum _ h

theorem hsum {u : ℋ (I → HTrace)} (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.TrReal (u i)) :
    K.TrReal (∑ i ∈ s, u i) := by
  simp only [TrReal, HTrace.flip_sum]
  exact .hsum hs h

theorem pcoeff {u : ℋ (ℝ → HTrace)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.TrReal (u t)) (j : ℋ ℤ) :
    K.TrReal (K.pcoeff m u j) := by
  simp only [TrReal, HTrace.flip_pcoeff]
  exact .pcoeff (u := u) (v := fun t => (u t).flip) h _

theorem flip (hf : K.TrReal f) : K.TrReal f.flip := hf.similar.flip

end TrReal

theorem sat_trPays (K : Scale) (c : ℝ) : Sat (K.TrPays c) := by sati

theorem sat_trVanish (K : Scale) : Sat K.TrVanish := by sati

theorem sat_trReal (K : Scale) : Sat K.TrReal := by sati

namespace TrPlots

variable {u v : ℋ (ℝ → HTrace)}

theorem of_similar (hu : K.TrPlots m u) (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.TrSimilar (u t) (v t)) :
    K.TrPlots m v :=
  fun n => (hu n).of_similar fun t ht => (h t ht).similar n

theorem congr (hu : K.TrPlots m u) (h : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (u t = v t)) :
    K.TrPlots m v := hu.of_similar fun t ht => .of_eq (h t ht)

theorem const (hf : K.TrPays c f) : K.TrPlots m (fun _ => f) := fun n => .const (hf n)

theorem zero : K.TrPlots m (fun _ => 0) := const (c := 0) .zero

theorem add (hu : K.TrPlots m u) (hv : K.TrPlots m v) : K.TrPlots m (fun t => u t + v t) :=
  fun n => (hu n).add (hv n)

theorem sub (hu : K.TrPlots m u) (hv : K.TrPlots m v) : K.TrPlots m (fun t => u t - v t) :=
  fun n => (hu n).sub (hv n)

theorem neg (hu : K.TrPlots m u) : K.TrPlots m (fun t => -u t) := fun n => (hu n).neg

theorem smul (hu : K.TrPlots m u) {w : ℋ (ℝ → ℝ)} (hw : K.Plot m w) :
    K.TrPlots m (fun t => w t • u t) :=
  fun n => (hu n).smul hw

theorem star (hu : K.TrPlots m u) :
    K.TrPlots m (fun t => star (u t)) :=
  fun n => (hu n).star

theorem sum (s : Finset I) {w : ℋ (I → ℝ → HTrace)} (h : ∀ i ∈ s, K.TrPlots m (w i)) :
    K.TrPlots m (fun t => ∑ i ∈ s, w i t) := fun n => by
  simp only [Finset.sum_apply]
  exact .sum _ fun i hi => h i hi n

theorem hsum {w : ℋ (I → ℝ → HTrace)} (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.TrPlots m (w i)) :
    K.TrPlots m (fun t => ∑ i ∈ s, w i t) := fun n => by
  simp only [Finset.sum_apply]
  exact .hsum hs fun i hi => h i hi n

theorem pcoeff {l : PlotKind} {w : ℋ (ℝ → ℝ → HTrace)}
    (h : ∀ x : ℋ ℝ, K.PlotDom l x → K.TrPlots m (fun t => w t x)) (j : ℋ ℤ) :
    K.TrPlots m (fun t => K.pcoeff l (w t) j) := fun n => by
  simp only [pcoeff_apply]
  exact Plots.pcoeff (w := fun t x => w t x n) (fun x hx => h x hx n) j

theorem flip (hu : K.TrPlots m u) : K.TrPlots m (fun t => (u t).flip) :=
  fun n => (hu (-n)).star

end TrPlots

/-! ## Single pulses -/

variable {u v : ℋ Profile}

theorem pulse_cases (n i : ℋ ℤ) :
    (Ev (i = n) ∧ Ev (∀ z, pulse n z i = z)) ∨ Ev (∀ z, pulse n z i = 0) := by
  rw [← Ev.and_iff, ← Ev.or_iff]
  evt []
  by_cases h : i = n
  · exact .inl ⟨h, fun _ => ite_eq_left h⟩
  · exact .inr fun _ => ite_eq_right h

theorem Pays.pulse (h : K.Pays c u) (n : ℋ ℤ) : K.TrPays c (pulse n u) := by
  intro i
  rcases pulse_cases n i with ⟨_, e⟩ | e
  · exact h.congr (e.mono fun e => (e _).symm)
  · exact zero.congr (e.mono fun e => (e _).symm)

theorem Vanish.pulse (h : K.Vanish u) (n : ℋ ℤ) : K.TrVanish (pulse n u) :=
  .of_pays fun c => (h.pays c).pulse n

theorem Similar.pulse (h : K.Similar u v) (n : ℋ ℤ) : K.TrSimilar (pulse n u) (pulse n v) := by
  intro i
  rcases pulse_cases n i with ⟨_, e⟩ | e
  · exact h.congr (e.mono fun e => (e _).symm) (e.mono fun e => (e _).symm)
  · exact Similar.of_eq (e.mono fun e => (e _).trans (e _).symm)

theorem Plots.pulse {u : ℋ (ℝ → Profile)} (h : K.Plots m u) (n : ℋ ℤ) :
    K.TrPlots m (fun t => pulse n (u t)) := by
  intro i
  rcases pulse_cases n i with ⟨_, e⟩ | e
  · exact h.congr fun _ _ => e.mono fun e => (e _).symm
  · exact zero.congr fun _ _ => e.mono fun e => (e _).symm

end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
