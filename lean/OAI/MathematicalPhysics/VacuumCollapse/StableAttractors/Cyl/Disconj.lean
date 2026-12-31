module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Disconjugacy via monotone comparison

Take a ray, a Lagrangian reference plane of variations, and
a contact variation v transverse (not in the plane). Over any
interval along which the reference plane projects with full rank,
fix for each time t a reference variation `r(t)` matching v in
position there; after fixing scaling component this choice is unique.
Then q(t) = ω(v, r(t)) is strictly increasing. Indeed, write
q(t')−q(t) = ω(v−r(t'), v−r(t)), at time t'. The first argument
is vertical there; this is its momentum paired against position of
v−r(t) at t', whose first order behavior is easy to compute as that
variation is vertical at time t. Derivative of q is thus the
Hamiltonian momentum Hessian on the residual momentum,
strictly positive. If v vertical both at start and end this contradicts
vanishing at both ends.

Reference representatives are always taken in the
starting slice, momentum-gauged with `level`.

Also: isolated focal times, by isotropy directly testing a vertical
variation at one focal time against a vertical variation at another.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Disconj

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Function Filter Topology Ray

variable {g : GField} {z v : Phase 3} {a t : ℝ} {L : Plane}

lemma vertical_pos (hg : Ray.Good g 0 t z) (hv : v.1 = 0) (hne : v ∉ axial z) :
    0 < v.2 ⬝ᵥ (fderiv ℝ (rhs g 0 t) z v).1 := by
  have hd : DifferentiableAt ℝ (rhs g 0 t) z := hg.reg_rhs.diff1.comp z
    ((differentiableAt_const t).prodMk differentiableAt_id)
  have h : (fun p => (rhs g 0 t (z.1, p)).1) =ᶠ[𝓝 z.2] speed (g (event t z)) 0 := by
    have ht : Tendsto (fun p => (t, z.1, p)) (𝓝 z.2) (𝓝 (t, z)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    filter_upwards [ht.eventually hg.eventually] with p hp using hp.rhs_fst
  have he := fst_slice hd v.2
  rw [show (0, v.2) = v from Prod.ext hv.symm rfl, h.fderiv_eq] at he
  rw [← he]
  exact speed_pos hg.metric.eventually_temporal.self_of_nhds hg.snd_ne fun c hc =>
    hne (mem_axial.mpr ⟨c, Prod.ext ((smul_zero c).trans hv.symm) hc.symm⟩)

def rateAt (g : GField) (a : ℝ) (z v : Phase 3) (t : ℝ) : ℝ :=
  let w := rayJac g a t z v
  w.2 ⬝ᵥ (fderiv ℝ (rhs g 0 t) (flow g 0 a t z) w).1

lemma rate_pos (seg : Flows g 0 a t z) (hv : (rayJac g a t z v).1 = 0) (hne : v ∉ axial z) :
    0 < rateAt g a z v t :=
  vertical_pos seg.good hv (mt (rayJac_can seg).axial_iff.mp hne)

lemma rayJac_cv (seg : Flows g 0 a t z) {b : ℋ ℝ} {w : ℋ (Phase 3)}
    (hb : Cv b t) (hw : Cv w v) : Cv (rayJac g a b z w) (rayJac g a t z v) :=
  cv_eval (hb.post seg.deriv_fderiv.continuousAt) hw

/-- Compare two nearby vertical crossings by conserved pairing. -/
lemma crossing_slope (seg : Flows g 0 a t z) (hv : (rayJac g a t z v).1 = 0)
    {b : ℋ ℝ} {w : ℋ (Phase 3)} (hb : Follows b (𝓝[≠] t)) (hw : Cv w v)
    (he : Ev ((rayJac g a b z w).1 = 0)) :
    Cv ((b-t)⁻¹ * omega w v) (rateAt g a z v t) := by
  have ht : Cv b t := hb.mono_right nhdsWithin_le_nhds
  have hf := ht.ev (isOpen_flows.eventually_mem seg)
  have hd := (seg.deriv_fderiv_apply v).tendsto_slope.comp hb
  refine Cv.congr_ev (cv_dot (rayJac_cv seg ht hw).snd_nhds hd.fst_nhds) ?_
  evt [he, hf]
  change _ ⬝ᵥ (slope (fun r => rayJac g a r z v) t b).1 = _
  rw [← (rayJac_can hf).omega, omega, taut, taut, he, dotProduct_zero, sub_zero,
    slope_def_module, Prod.smul_fst, Prod.fst_sub, hv, sub_zero,
    dotProduct_smul, smul_eq_mul]

lemma recover (h : IsLag z L) (seg : Flows g 0 a t z) :
    ∀ᶠ b in 𝓝[≠] t, Projects 2 (prop g a b z L) := by
  refine eventually_of_follows fun b hb => ?_
  have ht : Cv b t := hb.mono_right nhdsWithin_le_nhds
  by_contra hp
  have hh : Ev (∃ w, w ∈ L ∧ w ∈ level z ∧ ‖w‖ = 1 ∧ (rayJac g a b z w).1 = 0) := by
    evt [Ev.not_iff.mpr hp, ht.ev (isOpen_flows.eventually_mem seg)] with hp seg'
    exact (rayJac_can seg').witness h seg.start.snd_ne hp
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp hh
  obtain ⟨v, hv, hne⟩ := cvUnit (x := w) (hw.mono (·.2.2.1))
  have hvL := cv_space hv (hw.mono (·.1))
  have hvz := cv_space hv (hw.mono (·.2.1))
  have he := hw.mono (·.2.2.2)
  have h0 := cvEqK (rayJac_cv seg ht hv).fst_nhds he
  apply (rate_pos seg h0 (fun ha => hne (axial_zero ha hvz))).ne'
  refine cvEqK (crossing_slope seg h0 hb hv he) ?_
  evt [hw]
  rw [h.isotropic _ hw.1 _ hvL, mul_zero]

/-! ## The comparison functional

Its reference variation is uniquely determined by a splitting:
w in L and level z; v−w propagates to a vertical vector at t.
-/

def vertical (g : GField) (a : ℝ) (z : Phase 3) (t : ℝ) : Plane :=
  vertPlane.comap (rayJac g a t z).toLinearMap

lemma mem_vertical : v ∈ vertical g a z t ↔ (rayJac g a t z v).1 = 0 := Iff.rfl

def rep (g : GField) (a : ℝ) (z : Phase 3) (L : Plane) (v : Phase 3) (t : ℝ) : Phase 3 :=
  Classical.epsilon fun w => w ∈ L ⊓ level z ∧ v-w ∈ vertical g a z t

def value (g : GField) (a : ℝ) (z : Phase 3) (L : Plane) (v : Phase 3) (t : ℝ) : ℝ :=
  omega v (rep g a z L v t)

structure Ref (g : GField) (a : ℝ) (z : Phase 3) (L : Plane) (t : ℝ) : Prop where
  lag : IsLag z L
  seg : Flows g 0 a t z
  rank : Projects 2 (prop g a t z L)

namespace Ref

variable (r : Ref g a z L t)
include r

lemma bot : (L ⊓ level z) ⊓ vertical g a z t ≤ ⊥ :=
  fun _ h => axial_zero ((prop_iff r.seg r.lag).mp r.rank _ h.1.1 h.2) h.1.2

lemma split (hv : taut z v = 0) :
    rep g a z L v t ∈ L ⊓ level z ∧ v - rep g a z L v t ∈ vertical g a z t := by
  apply Classical.epsilon_spec
    (p := fun w => w ∈ L ⊓ level z ∧ v-w ∈ vertical g a z t)
  have hb : (rayJac g a t z v).1 ∈ baseSpace (prop g a t z L) := by
    rw [(lag_prop r.seg r.lag).baseSpace_eq r.seg.good.snd_ne r.rank]
    exact (r.seg.contact v).trans hv
  obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := hb
  obtain ⟨w, hw, hx⟩ := exists_level r.seg.start.snd_ne u
  have h₁ := (L.sub_mem_iff_right hu).mp (r.lag.contains hx)
  have h₂ := axial_fst ((rayJac_can r.seg).axial_iff.mpr hx)
  refine ⟨w, ⟨h₁, hw⟩, mem_vertical.mpr ?_⟩
  rw [map_sub, Prod.fst_sub] at h₂ ⊢
  exact (sub_eq_zero.mpr (he.symm.trans (sub_eq_zero.mp h₂)))

lemma zero (hv : taut z v = 0) (he : v ∈ vertical g a z t) :
    value g a z L v t = 0 := by
  have h := ((vertical g a z t).sub_mem_iff_right he).mp (r.split hv).2
  have h0 : rep g a z L v t = 0 := r.bot ⟨(r.split hv).1, h⟩
  rw [value, h0, omega_zero_R]

end Ref

/-- Limit transfer via pulled vertical spaces; also used for the
limit of the functional at infinite times. -/
lemma rep_cv_of {K : Plane} {b : ℋ ℝ}
    (bot : (L ⊓ level z) ⊓ K ≤ ⊥)
    (refs : Ev (Ref g a z L b))
    (kernel : ∀ (x : ℋ (Phase 3)) x₀,
      Cv x x₀ → Ev (x ∈ vertical g a z b) → x₀ ∈ K)
    (hv : taut z v = 0) {u : Phase 3} (hu : u ∈ L ⊓ level z) (he : v-u ∈ K) :
    Cv (rep g a z L v b) u := by
  refine cvLin fun c d w hc hw => sub_eq_zero.mp (bot ⟨?_, ?_⟩)
  · let L₀ := L ⊓ level z
    refine L₀.sub_mem (cv_space hw ?_) (L₀.smul_mem d hu)
    evt [refs]
    exact L₀.smul_mem c (refs.split hv).1
  · have h₁ := K.smul_mem d he
    have h₂ : d • v - w ∈ K := by
      refine kernel _ _ ((hc.smul (cvK v)).sub hw) ?_
      evt [refs]
      rw [← smul_sub]
      exact Submodule.smul_mem _ _ (refs.split hv).2
    rw [smul_sub] at h₁
    change w - d • u ∈ K
    simpa only [sub_sub_sub_cancel_left] using K.sub_mem h₁ h₂

namespace Ref
variable (r : Ref g a z L t)
include r

lemma rep_cv {b : ℋ ℝ} (hb : Cv b t) (refs : Ev (Ref g a z L b))
    (hv : taut z v = 0) : Cv (rep g a z L v b) (rep g a z L v t) :=
  rep_cv_of r.bot refs (fun _ _ hx he => cvEqK (rayJac_cv r.seg hb hx).fst_nhds he)
    hv (r.split hv).1 (r.split hv).2

lemma sub {s : ℝ} (rs : Ref g a z L s) (hv : taut z v = 0) :
    value g a z L v s - value g a z L v t =
      omega (v - rep g a z L v s) (v - rep g a z L v t) := by
  have e := r.lag.isotropic _ (rs.split hv).1.1 _ (r.split hv).1.1
  rw [omega_sub_L, omega_sub_R, omega_sub_R, omega_self, e, omega_flip _ v]
  unfold value
  abel

lemma positive (hv : taut z v = 0) (hne : v ∉ L) {I : Set ℝ}
    (h : ∀ s ∈ I, Ref g a z L s) :
    ∃ d > 0, HasDerivWithinAt (value g a z L v) d I t := by
  obtain ⟨h₁, h₂⟩ := r.split hv
  have hn : v - rep g a z L v t ∉ axial z :=
    fun hh => hne ((L.sub_mem_iff_left h₁.1).mp (r.lag.contains hh))
  refine ⟨_, rate_pos r.seg h₂ hn,
    hasDerivWithinAt_iff_tendsto_slope.mpr (tendsto_of_follows fun b hb => ?_)⟩
  have hp := hb.mono_right (nhdsWithin_mono _ (sdiff_subset_compl ..))
  have refs : Ev (Ref g a z L b) :=
    hb.ev (eventually_mem_nhdsWithin.mono fun s hs => h s hs.1)
  have hc := r.rep_cv (hb.mono_right nhdsWithin_le_nhds) refs hv
  refine Cv.congr_ev (crossing_slope r.seg h₂ hp ((cvK v).sub hc)
    (refs.mono fun rs => (rs.split hv).2)) ?_
  evt [refs]
  rw [slope_def_module, r.sub refs hv, smul_eq_mul]

end Ref

/-- The comparison value is strictly increasing. -/
lemma strict {I : Set ℝ} (hI : Convex ℝ I) (h : ∀ t ∈ I, Ref g a z L t)
    (hv : taut z v = 0) (hne : v ∉ L) :
    StrictMonoOn (value g a z L v) I := by
  refine strictMonoOn_of_deriv_pos hI ?_ ?_
  · intro t ht
    obtain ⟨_, _, hd⟩ := (h t ht).positive hv hne h
    exact hd.continuousWithinAt
  · intro t ht
    obtain ⟨_, hp, hd⟩ := (h t (interior_subset ht)).positive hv hne h
    exact hp.trans_eq ((hd.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv.symm)

lemma disjoint (hab : a ≠ t) (h : ∀ s ∈ uIcc a t, Ref g a z L s) :
    Projects 2 (prop g a t z vertPlane) := by
  have r := h a left_mem_uIcc
  have s := h t right_mem_uIcc
  refine (prop_iff s.seg (lag_vert z)).mpr fun v hv he => ?_
  have h0 : (rayJac g a a z v).1 = 0 := (rayJac_self_apply v).symm ▸ hv
  suffices v ∈ L from (prop_iff r.seg r.lag).mp r.rank v this h0
  by_contra hn
  have hv' := (lag_vert z).contact v hv
  exact hab ((strict (convex_uIcc ..) h hv' hn).injOn left_mem_uIcc right_mem_uIcc
    ((r.zero hv' h0).trans (s.zero hv' he).symm))

lemma cv_omega {x y : ℋ (Phase 3)} {u v : Phase 3} (hx : Cv x u) (hy : Cv y v) :
    Cv (omega x y) (omega u v) :=
  (cv_dot hx.snd_nhds hy.fst_nhds).sub (cv_dot hy.snd_nhds hx.fst_nhds)

/-- If pulled vertical spaces late on the ray can tend only to
vectors of K, and K and L meet only axially, then K also cannot
contain a vertical except axial, provided reference validity over
the segment up to b and some **standard** t ≠ a intervening. -/
lemma late {K : Plane} {b : ℋ ℝ}
    (h : Ev (∀ s ∈ uIcc a b, Ref g a z L s))
    (disj : L ⊓ K ≤ axial z)
    (ht : a ≠ t) (htb : Ev (t ∈ uIcc a b))
    (kernel : ∀ (x : ℋ (Phase 3)) x₀, Cv x x₀ → Ev (x ∈ vertical g a z b) → x₀ ∈ K) :
    K ⊓ vertPlane ≤ axial z := by
  rintro v ⟨hv, hv0⟩
  have hu := (lag_vert z).contact v hv0
  have hr := rep_cv_of
    (L := L) (K := K)
    (fun _ h => axial_zero (disj ⟨h.1.1, h.2⟩) h.1.2)
    (h.mono fun h => h b right_mem_uIcc) kernel hu (Submodule.zero_mem _) (by rwa [sub_zero])
  have hx : Cv (value g a z L v b) 0 := by
    simpa only [value, omega_zero_R] using cv_omega (cvK v) hr
  suffices v ∈ L from disj ⟨this, hv⟩
  by_contra hn
  let q := value g a z L v
  have bound : Ev (0 < dist 0 (q t) ∧ dist 0 (q t) ≤ dist 0 (q b)) := by
    evt [h, htb]
    have h₀ : q a = 0 := (h a left_mem_uIcc).zero hu (by rwa [mem_vertical, rayJac_self_apply])
    have m : StrictMonoOn q (uIcc a b) := strict (convex_uIcc ..) h hu hn
    simpa only [h₀] using And.intro
      (dist_pos.mpr (mt (m.injOn left_mem_uIcc htb) ht))
      (Real.dist_left_le_of_mem_uIcc (m.monotoneOn.mapsTo_uIcc htb))
  obtain ⟨lo, hi⟩ := Ev.and_iff.mp bound
  apply (Ev.const_iff.mp lo).not_ge
  exact (ge_of_tendsto ((cvK 0).dist hx) hi).trans_eq (dist_self _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Disconj
