module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Encounter
import OAI.MathematicalPhysics.NewtonianGravity.Three.RayCut.Ray
import OAI.MathematicalPhysics.NewtonianGravity.Three.Buffers
import OAI.MathematicalPhysics.NewtonianGravity.Three.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Pass
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section map conclusion in the encounter theorem

In stating results on section maps in the programmable encounter theorem,
we address the passage time only existentially. Here we additionally read off
analytic passage times. In particular, one has a section map which is regular
along the trajectory, not just symplectic and taking each input to some point
along its orbit.

The trick: we can use as clock a component of velocity of an extremal body.
Along an encounter passage the exterior bodies remain well separated and
move little, so we can guarantee a strict sign on the acceleration. This
gives analytic dependence of times without having to track it through all
the compositions in the encounter construction.

See `Installation.Regular` below for this local guarantee, valid

* throughout processor success (`domain`), in ordinary coordinates,
  for the full circuit and for its nonempty prefixes;
* throughout each terminal patch in the theorem, in the parameters
  (base, labels).

Section maps at fixed masses and energy.

We also make explicit that the digital pad (in particular the region of
digital guarantees) has chart coverage, and is within the buffered reading
hypotheses of the decoder.
-/

noncomputable section

/-! ## Recovering smooth passage times -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Set Filter
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} [Fintype ι] {d : ℕ}

@[expose] public section

def signOK (fwd : Bool) (t : ℝ) : Prop := if fwd then 0 < t else t < 0

/-- First time of the given sign. Also requires that 0 itself doesn't work. -/
structure First (p : ℝ → Prop) (fwd : Bool) (t : ℝ) : Prop where
  sign : signOK fwd t
  spec : p t
  only {s : ℝ} : s ∈ uIcc 0 t → p s → s = t

end

variable {s t : ℝ} {fwd : Bool}

private theorem signOK.eventually (h : signOK fwd t) : ∀ᶠ u in 𝓝 t, signOK fwd u := by
  cases fwd
  · exact gt_mem_nhds h
  · exact lt_mem_nhds h

private theorem signOK.compare (h : signOK fwd t) (h' : signOK fwd s) :
    s ∈ uIcc 0 t ∨ t ∈ uIcc 0 s := by
  cases fwd
  · change t < 0 at h
    change s < 0 at h'
    rw [uIcc_of_ge h.le, uIcc_of_ge h'.le]
    exact (le_total t s).imp (⟨·, h'.le⟩) (⟨·, h.le⟩)
  · change 0 < t at h
    change 0 < s at h'
    rw [uIcc_of_le h.le, uIcc_of_le h'.le]
    exact (le_total s t).imp (⟨h'.le, ·⟩) (⟨h.le, ·⟩)

public theorem First.unique {p} (h : First p fwd t) (h' : First p fwd s) : t = s :=
  (h.sign.compare h'.sign).elim (fun hs => (h.only hs h'.spec).symm)
    (fun ht => h'.only ht h.spec)

open Classical in
/-- Time of a passage, given system, orientation and ordinary endpoints,
by a convention that will apply throughout the encounter theorem. -/
public def flightTime (m : Mass ι) (fwd : Bool) (x y : Phase ι d) : ℝ :=
  if h : ∃ t, First (fun s => m.Pass s x y) fwd t then h.choose else 0

public theorem First.flightTime_eq {m : Mass ι} {x y : Phase ι d}
    (h : First (fun s => m.Pass s x y) fwd t) :
    flightTime m fwd x y = t := by
  have e : ∃ t, First (fun s => m.Pass s x y) fwd t := Exists.intro t h
  rw [flightTime, dite_eq_left e]
  exact e.choose_spec.unique h

/-! ### General argument for regularized passes -/

private theorem increasing {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hc : ContinuousOn f I)
    (hd : ∀ t ∈ I, ∀ᶠ u in 𝓝 t, u ∈ I → u ≠ t → 0 < deriv f u) :
    StrictMonoOn f I := by
  intro a ha b hb hab
  have sub := hI.out ha hb
  have inc {x} (hx : a ≤ x) (hx' : x < b) : ∃ y ∈ Icc a b, f x < f y := by
    obtain ⟨z, hz, hd'⟩ := exists_Ico_subset_of_mem_nhds (hd x (sub ⟨hx, hx'.le⟩)) ⟨_, hx'⟩
    let y := min z b
    have hxy := lt_min hz hx'
    have hi : Icc x y ⊆ I := (Icc_subset_Icc hx (min_le_right z b)).trans sub
    have hm : StrictMonoOn f (Icc x y) :=
      strictMonoOn_of_deriv_pos (convex_Icc ..) (hc.mono hi) (by
        rw [interior_Icc]
        intro t ht
        exact hd' ⟨ht.1.le, lt_of_lt_of_le ht.2 (min_le_left ..)⟩
          (hi ⟨ht.1.le, ht.2.le⟩) ht.1.ne')
    exact ⟨_, ⟨hx.trans hxy.le, min_le_right ..⟩, hm ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy⟩
  obtain ⟨y, hy, lt⟩ := inc le_rfl hab
  obtain ⟨x, hx, mx⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hy⟩ (hc.mono sub)
  rcases hx.2.eq_or_lt with rfl | hb
  · exact lt.trans_le (mx hy)
  · obtain ⟨z, hz, lt⟩ := inc hx.1 hb
    exact (lt.not_ge (mx hz)).elim

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private def feasible (R : RegSys ι d Z) := {x | ∃ h, R.Good h x}

-- Data for using a (linear) scalar observable as a clock on part of phase space.
private structure Clock (R : RegSys ι d Z) where
  valid : R.Valid
  obs : Z →L[ℝ] ℝ
  ok : Set Z
  persists {x} : x ∈ feasible R → R.phys x ∈ ok →
    ∀ᶠ y in 𝓝[feasible R] x, R.phys y ∈ ok
  continuous {x} : x ∈ feasible R → R.phys x ∈ ok →
    ContinuousWithinAt (obs ∘ R.phys) (feasible R) x
  positive {z} : z ∈ R.ordinary → z ∈ ok → 0 < obs (R.vec z)

variable {R : RegSys ι d Z} {z w : Z}

-- Regularized flow from an ordinary initial condition.
private def path (R : RegSys ι d Z) (z : Z) (s : ℝ) :=
  R.flow (R.H z) s (R.ofOrd z)

private def Clock.Clear (c : Clock R) (z : Z) (t : ℝ) :=
  ∀ s ∈ uIcc 0 t, R.phys (path R z s) ∈ c.ok

variable [FiniteDimensional ℝ Z]

private theorem tendsto_path (hr : R.Valid) (hp : R.PassOrd z w t) (hs : s ∈ uIcc 0 t)
    {X : Type} {l : Filter X} {f : X → Z} {g : X → ℝ}
    (hf : Tendsto f l (𝓝 z)) (hg : Tendsto g l (𝓝 s)) :
    Tendsto (fun x => path R (f x) (g x)) l (𝓝[feasible R] path R z s) := by
  have ht := RegSys.uIcc_subset_times hp.pass.mem_times hs
  have he := hf.eventually (hr.isOpen_ordinary.eventually_mem hp.left_mem)
  have hc := ((hr.analyticAt_H hp.left_mem).continuousAt.tendsto.comp hf).prodMk_nhds
    (hg.prodMk_nhds ((hr.analyticAt_ofOrd hp.left_mem).continuousAt.tendsto.comp hf))
  refine tendsto_nhdsWithin_iff.mpr ⟨(hr.continuousWithinAt_flow ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc, he.mono (fun _ => RegSys.good_ofOrd)⟩), ?_⟩
  exact (he.and (hc.eventually (hr.eventually_times ht))).mono fun _ h =>
    ⟨_, (R.pass_flow (h.2 (RegSys.good_ofOrd h.1))).good_right⟩

omit [FiniteDimensional ℝ Z] in
private theorem feasible_path (hp : R.PassOrd z w t) (hs : s ∈ uIcc 0 t) :
    path R z s ∈ feasible R :=
  ⟨_, (R.pass_flow (RegSys.uIcc_subset_times hp.pass.mem_times hs)).good_right⟩

private theorem iso_path (hr : R.Valid) (hp : R.PassOrd z w t) (hs : s ∈ uIcc 0 t) :
    ∀ᶠ u in 𝓝 s, u ≠ s → (path R z u).Ordinary := by
  have ht := RegSys.uIcc_subset_times hp.pass.mem_times hs
  rw [← (hr.isOpen_times _ _).nhdsWithin_eq ht]
  exact (hr.arc_flow _ _).isolated ht

omit [FiniteDimensional ℝ Z] in
private theorem ord_path (hr : R.Valid) (hp : R.PassOrd z w t) (hs : s ∈ uIcc 0 t)
    (ho : (path R z s).Ordinary) :
    R.PassOrd z (R.phys (path R z s)) s := by
  have ha := R.pass_flow (RegSys.uIcc_subset_times hp.pass.mem_times hs)
  rw [R.phys_of_ordinary ho]
  exact ⟨hp.left_mem, ha.good_right.mem_ordinary hr ho, by
    rw [path, ha.good_right.ofOrd_read hr ho]
    exact ha⟩

private theorem phys_path (hr : R.Valid) (hp : R.PassOrd z w t) :
    R.phys (path R z t) = w := by
  rw [path, hp.pass.flow hr]
  exact RegSys.phys_ofOrd hp.right_mem

namespace Clock

variable {c : Clock R}

private theorem Clear.eventually (hc : c.Clear z t) (hp : R.PassOrd z w t) :
    ∀ᶠ p in 𝓝 (t, z), c.Clear p.2 p.1 := by
  have eqn (x : ℝ) : uIcc 0 x = (fun y => y * x) '' Icc 0 1 := by
    rw [← segment_eq_uIcc, segment_eq_image]
    simp only [mul_zero, zero_add, smul_eq_mul]
  simp only [Clear, eqn, forall_mem_image] at hc ⊢
  refine isCompact_Icc.eventually_forall_of_forall_eventually (fun y hy => ?_)
  have hm : y * t ∈ uIcc 0 t := (eqn t).symm ▸ mem_image_of_mem _ hy
  exact (tendsto_path c.valid hp hm (continuous_fst.snd.tendsto _)
    ((continuous_snd.mul continuous_fst.fst).tendsto _)).eventually
      (c.persists (feasible_path hp hm) (hc hy))

private theorem Clear.strictMono (hc : c.Clear z t) (hp : R.PassOrd z w t) :
    StrictMonoOn (fun u => c.obs (R.phys (path R z u))) (uIcc 0 t) := by
  refine increasing ordConnected_uIcc (fun s hs => ?_) (fun s hs => ?_)
  · have h := c.continuous (feasible_path hp hs) (hc _ hs)
    exact h.tendsto.comp (tendsto_path c.valid hp hs tendsto_const_nhds
      nhdsWithin_le_nhds)
  · refine (iso_path c.valid hp hs).mono fun u ho hu hne => ?_
    have hp' := ord_path c.valid hp hu (ho hne)
    have hd : HasDerivAt (fun v => R.phys (path R z v)) (R.vec (R.phys (path R z u))) u :=
      (c.valid.hasDerivAt_flowOrd hp').congr_of_eventuallyEq
        (((continuous_id.prodMk continuous_const).tendsto u).eventually
          (c.valid.eventually_passOrd hp') |>.mono (fun _ => phys_path c.valid))
    exact (c.positive hp'.right_mem (hc _ hu)).trans_eq
      (c.obs.hasFDerivAt.comp_hasDerivAt u hd).deriv.symm

private theorem Clear.only (hc : c.Clear z t) (hp : R.PassOrd z w t) {w'}
    (hs : s ∈ uIcc 0 t) (hp' : R.PassOrd z w' s) (he : c.obs w' = c.obs w) : s = t :=
  (hc.strictMono hp).injOn hs right_mem_uIcc (by
    rw [phys_path c.valid hp', phys_path c.valid hp]
    exact he)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- Analyticity of the passage time between two analytic sections: solve for
-- an arrival time using just one scalar equation. The real passage cannot
-- be longer than this solved time: it too has the same final observable value.
-- Nor can it be shorter, as strictness of the clock persists for the solved
-- passage as well.
private theorem analytic {f g : E → Z} {T : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hp : ∀ᶠ y in 𝓝 x, R.PassOrd (f y) (g y) (T y) ∧ signOK fwd (T y) ∧
      c.Clear (f y) (T y)) :
    AnalyticAt ℝ T x := by
  obtain ⟨h, hs, hc⟩ := hp.self_of_nhds
  let F (p : E × ℝ) := c.obs (R.flowOrd p.2 (f p.1)) - c.obs (g p.1)
  have hF : ContDiffAt ℝ ⊤ F (x, T x) :=
    (c.obs.contDiff.contDiffAt.comp _
      ((c.valid.analyticAt_flowOrd h).contDiffAt.comp
        (f := fun p : E × ℝ => (p.2, f p.1)) (x, T x)
        (contDiffAt_snd.prodMk (hf.contDiffAt.comp (f := Prod.fst) (x, T x) contDiffAt_fst)))).sub
      ((c.obs.contDiff.contDiffAt.comp _ hg.contDiffAt).comp
        (f := Prod.fst) (x, T x) contDiffAt_fst)
  have hz : F (x, T x) = 0 := sub_eq_zero.mpr (congrArg _ (h.flowOrd c.valid))
  have hd : HasDerivAt (fun t => F (x, t)) (c.obs (R.vec (g x))) (T x) :=
    (c.obs.hasFDerivAt.comp_hasDerivAt _ (c.valid.hasDerivAt_flowOrd h)).sub_const (c.obs (g x))
  have pos := c.positive h.right_mem (phys_path c.valid h ▸ hc _ right_mem_uIcc)
  obtain ⟨S, e, hS, hsol, -⟩ := exists_implicit hF (by decide) hz
    (fderiv_isInvertible_real (hd.deriv.symm ▸ pos.ne'))
  have ht : Tendsto S (𝓝 x) (𝓝 (T x)) := e ▸ hS.continuousAt
  have ht' := ht.prodMk_nhds hf.continuousAt
  refine hS.analyticAt.congr ?_
  filter_upwards [hp, ht'.eventually (c.valid.eventually_passOrd h), hsol,
    ht.eventually hs.eventually, ht'.eventually (hc.eventually h)]
    with y ⟨hy, hys, hyc⟩ hp' he hs' hc'
  rcases hys.compare hs' with hle | hle
  · exact hyc.only hy hle hp' (sub_eq_zero.mp he)
  · exact (hc'.only hp' hle hy (sub_eq_zero.mp he).symm).symm

end Clock

-- Extend scalar lower bound to contacts along the path.
private theorem extend_lower (hr : R.Valid) (hp : R.PassOrd z w t) (hs : s ∈ uIcc 0 t)
    {f : Z → ℝ} (hc : ContinuousOn (f ∘ R.phys) (feasible R)) {δ : ℝ}
    (h : ∀ u ∈ uIcc 0 t, ∀ y, R.PassOrd z y u → δ ≤ f y) :
    δ ≤ f (R.phys (path R z s)) := by
  by_cases h0 : s = 0
  · subst s
    have hq := RegSys.PassOrd.refl hp.left_mem
    rw [phys_path hr hq]; exact h _ hs _ hq
  by_cases h1 : s = t
  · subst s; rw [phys_path hr hp]; exact h _ hs _ hp
  have hu : uIcc 0 t ∈ 𝓝 s := by
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs ⊢
      exact Icc_mem_nhds (hs.1.lt_of_ne (Ne.symm h0)) (hs.2.lt_of_ne h1)
    · rw [uIcc_of_ge ht] at hs ⊢
      exact Icc_mem_nhds (hs.1.lt_of_ne (Ne.symm h1)) (hs.2.lt_of_ne h0)
  have hi : Tendsto id (𝓝[≠] s) (𝓝 s) := nhdsWithin_le_nhds
  refine ge_of_tendsto ((hc _ (feasible_path hp hs)).tendsto.comp
    (tendsto_path hr hp hs tendsto_const_nhds hi)) ?_
  filter_upwards [hi.eventually hu, hi.eventually (iso_path hr hp hs), self_mem_nhdsWithin]
    with u hu ho hne
  exact h u hu _ (ord_path hr hp hu (ho hne))

-- Continuity criterion for a component of physical state on feasible points:
-- it suffices locally to check continuity after the relevant inversion.
omit [FiniteDimensional ℝ Z] in
private theorem cont_phys {Y : Type} [TopologicalSpace Y] (hr : R.Valid)
    {x} (hx : x ∈ feasible R) {f : Z → Y} (hc : Continuous f)
    (hi : ∀ i, x.Contact i → Continuous (f ∘ R.invert i)) :
    ContinuousWithinAt (f ∘ R.phys) (feasible R) x := by
  obtain ⟨_, hg⟩ := hx
  rcases hg.ordinary_or_contact hr with ho | ⟨i, hi'⟩
  · refine ContinuousAt.continuousWithinAt ((hc.continuousAt.comp
      (RegPoint.analyticAt_read (c := none) ho).continuousAt).congr ?_)
    exact (RegPoint.isOpen_ordinary.eventually_mem ho).mono (fun _ hy =>
      congrArg f (R.phys_of_ordinary hy).symm)
  · refine ((hi _ hi').continuousAt.comp
      (RegPoint.analyticAt_read hi'.1).continuousAt).continuousWithinAt.congr_of_eventuallyEq
        ?_ (congrArg f (hg.phys_of_has hr hi'.1))
    apply eventually_nhdsWithin_iff.mpr
    refine ((RegPoint.isOpen_has _).eventually_mem hi'.1).mono (fun y hy h => ?_)
    obtain ⟨_, hg'⟩ := h
    exact congrArg f (hg'.phys_of_has hr hy)

/-! ### Extreme body clock -/

variable {m : Mass ι}

section
variable (i : ι) (u : V d)

private def obs : Phase ι d →L[ℝ] ℝ :=
  (innerSL ℝ u).comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ..))

private def gap (j : ι) (z : Phase ι d) : ℝ := ⟪u, z.1 j - z.1 i⟫

private def ahead : Set (Phase ι d) := {z | ∀ j, j ≠ i → 0 < gap i u j z}

private theorem cont_gap (hm : m.Pos) (j : ι) :
    ContinuousOn (gap i u j ∘ (m.reg d).phys) (feasible (m.reg d)) := by
  have hc : Continuous (gap i u j) :=
    continuous_const.inner (((continuous_apply _).comp continuous_fst).sub
      ((continuous_apply _).comp continuous_fst))
  refine fun _ hx => cont_phys (hm.reg_valid _) hx hc (fun p _ => ?_)
  -- Positions given just as well by base.
  change Continuous (gap i u j ∘ (m.reg d).base p)
  exact hc.comp (continuous_iff_continuousAt.mpr
    (fun z => ((m.reg d).analyticAt_base p z).continuousAt))

omit [Fintype ι] in
private theorem gap_ne {j} {z : Phase ι d} (h : 0 < gap i u j z) :
    z.1 j ≠ z.1 i := by
  intro e
  rw [gap, e, sub_self, inner_zero_right] at h
  exact (lt_irrefl _ h).elim

private theorem accel_pos [Nontrivial ι] (hm : m.Pos) {z : Phase ι d} (hz : z ∈ ahead i u) :
    0 < obs i u ((m.vf d).vec z) := by
  change 0 < ⟪u, m.accel z.1 i⟫
  have h {j} (hj : j ≠ i) : 0 < ⟪u, m j • grav (z.1 j - z.1 i)⟫ := by
    rw [real_inner_smul_right, grav, real_inner_smul_right]
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (gap_ne i u (hz j hj)))
    exact mul_pos (hm _) (mul_pos (inv_pos.mpr (pow_pos hp _)) (hz j hj))
  obtain ⟨j, hj⟩ := exists_ne i
  rw [Mass.accel, inner_sum]
  refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ _, h hj⟩
  by_cases hk : k = i
  · rw [hk, sub_self, grav, smul_zero, smul_zero, inner_zero_right]
  · exact (h hk).le

-- A contact pair's positions coincide.
private theorem pos_contact (hm : m.Pos) {p : LabelPair ι} {x}
    (hx : x ∈ feasible (m.reg d)) (hp : x.Contact p) :
    ((m.reg d).phys x).1 p.right = ((m.reg d).phys x).1 p.left := by
  obtain ⟨_, hg⟩ := hx
  have h := (hg.contact_iff (hm.reg_valid d)).mp hp
  change p.mode.read m ((m.reg d).phys x).1 = 0 at h
  rw [LabelPair.mode, Mode.read_pair hm] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left
    (Real.sqrt_pos.mpr (p.mode.red_pos hm)).ne')

private theorem cont_obs (hm : m.Pos) {x}
    (hx : x ∈ feasible (m.reg d)) (hz : (m.reg d).phys x ∈ ahead i u) :
    ContinuousWithinAt (obs i u ∘ (m.reg d).phys) (feasible (m.reg d)) x := by
  classical
  refine cont_phys (hm.reg_valid _) hx (obs i u).continuous fun p hp => ?_
  -- Pair injection doesn't change this velocity.
  have hi : i ∉ p.mode.support := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have he : i = p.left := Finset.mem_singleton.mp h
      subst i
      exact gap_ne _ u (hz _ p.ne.symm) (pos_contact hm hx hp)
    · have he : i = p.right := Finset.mem_singleton.mp h
      subst i
      exact gap_ne _ u (hz _ p.ne) (pos_contact hm hx hp).symm
  have zero (v) : obs i u ((m.reg d).inj p v) = 0 := by
    change ⟪u, p.mode.coeff m i • v.2⟫ = 0
    rw [p.mode.coeff_of_notMem m hi, zero_smul, inner_zero_right]
  refine (obs i u).continuous.congr (fun z => ?_)
  rw [Function.comp_apply, RegSys.invert, RegSys.put, map_add, zero, add_zero,
    RegSys.rest, map_sub, zero, sub_zero]

variable [Nontrivial ι]

private def extreme (hm : m.Pos) : Clock (m.reg d) where
  valid := hm.reg_valid d
  obs := obs i u
  ok := ahead i u
  persists hx hz := eventually_all.mpr fun j =>
    eventually_all.mpr fun hj => (cont_gap i u hm j _ hx).tendsto.eventually
      (lt_mem_nhds (hz j hj))
  continuous := cont_obs i u hm
  positive hz ha := by
    rw [hm.reg_ordinary] at hz
    rw [hm.reg_vec hz]
    exact accel_pos i u hm ha

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If a family of passages each has a positive margin on extremality
of a designated body throughout the passage (tested at ordinary points),
then `flightTime` gives analytic continuation between the given endpoints.
It's the unique time realizing the given predicate `P`, and is the first passage time. -/
public theorem analytic_flightTime (hm : m.Pos) {x : E} {f g : E → Phase ι d}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (P : E → ℝ → Prop)
    (h : ∀ᶠ y in 𝓝 x, (∃ t, P y t) ∧
      ∀ t, P y t → signOK fwd t ∧ m.Pass t (f y) (g y) ∧
        ∃ δ > 0, ∀ s ∈ uIcc 0 t, ∀ z, m.Pass s (f y) z →
          ∀ j, j ≠ i → δ ≤ ⟪u, z.1 j - z.1 i⟫) :
    let T y := flightTime m fwd (f y) (g y)
    AnalyticAt ℝ T x ∧
      ∀ᶠ y in 𝓝 x, First (fun s => m.Pass s (f y) (g y)) fwd (T y) ∧
        ∀ t, P y t ↔ t = T y := by
  intro T
  have e : ∀ᶠ y in 𝓝 x,
      (First (fun s => m.Pass s (f y) (g y)) fwd (T y) ∧ ∀ t, P y t ↔ t = T y) ∧
      (extreme i u hm).Clear (f y) (T y) := by
    filter_upwards [h] with y hy
    have aux {t} (ht : P y t) :
        First (fun s => m.Pass s (f y) (g y)) fwd t ∧ (extreme i u hm).Clear (f y) t := by
      obtain ⟨hsign, hp, δ, pos, margin⟩ := hy.2 t ht
      have clear : (extreme i u hm).Clear (f y) t := by
        intro s hs j hj
        exact pos.trans_le (extend_lower (hm.reg_valid _) hp hs (cont_gap i u hm j)
          (fun s hs z hz => margin s hs z hz j hj))
      exact ⟨⟨hsign, hp, fun hs hp' => clear.only hp hs hp' rfl⟩, clear⟩
    obtain ⟨t, ht⟩ := hy.1
    obtain ⟨first, clear⟩ := aux ht
    rw [show T y = t from first.flightTime_eq]
    exact ⟨⟨first, fun s => ⟨fun hs => (aux hs).1.unique first, (· ▸ ht)⟩⟩, clear⟩
  exact ⟨Clock.analytic hf hg (e.mono fun _ hy => ⟨hy.1.1.spec, hy.1.1.sign, hy.2⟩),
    e.mono fun _ => And.left⟩

end

/-- For covariance under Newtonian similarities. -/
public theorem First.scale {p q} (h : First p fwd t)
    {a : ℝ} (ha : 0 < a) (e : ∀ s, q (a * s) ↔ p s) :
    First q fwd (a * t) := by
  refine ⟨?_, (e _).mpr h.spec, ?_⟩
  · cases fwd
    · exact mul_neg_of_pos_of_neg ha h.sign
    · exact mul_pos ha h.sign
  · intro s hs hq
    have mono : Monotone (a⁻¹ * ·) := fun _ _ he => mul_le_mul_of_nonneg_left he (inv_pos.mpr ha).le
    have ht := mono.mapsTo_uIcc hs
    rw [mul_zero, inv_mul_cancel_left₀ ha.ne'] at ht
    have eqn := mul_inv_cancel_left₀ ha.ne' s
    rw [← h.only ht ((e _).mp (eqn.symm ▸ hq)), eqn]

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-! ## Regularity criterion at processor charts -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Set Filter Symp Dim
open scoped RealInnerProductSpace Topology

variable {D : Dim}

@[expose] public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A regular section chart locally. -/
structure TransversalAt (m : Mass D.Body) (e : ℝ) (f : E → D.State) (x : E) : Prop where
  analytic : AnalyticAt ℝ f x
  ordinary : f x ∈ OAI.MathematicalPhysics.NewtonianGravity.ordinary
  energy : ∀ᶠ y in 𝓝 x, m.H (f y) = e
  centered : ∀ᶠ y in 𝓝 x, m.com (f y) = 0
  symp : IsSymp (pull (ofPairing m.pairing) (fderiv ℝ f x))
  transverse : Function.Injective (fderiv ℝ f x) ∧
    (m.vf D.d).vec (f x) ∉ range (fderiv ℝ f x)

/-- Two regular section parametrizations and a regular local Poincaré map,
using parameters `y` near `x` (in either chart). -/
structure RegularLink (I : D.Idx) (m : Mass D.Body) (e lam cost : ℝ) (fwd : Bool)
    (f g : E → D.State) (x : E) : Prop where
  dim : Module.finrank ℝ E = 2 * D.d * (D.N - 1) - 2
  left : TransversalAt m e f x
  right : TransversalAt m e g x
  pull_eq : ∀ᶠ y in 𝓝 x, pull (ofPairing m.pairing) (fderiv ℝ g y) =
    pull (ofPairing m.pairing) (fderiv ℝ f y)
  analytic : AnalyticAt ℝ (fun y => flightTime m fwd (f y) (g y)) x
  pass : ∀ᶠ y in 𝓝 x,
    let t := flightTime m fwd (f y) (g y)
    First (fun s => m.Pass s (f y) (g y)) fwd t ∧
    ∀ s, D.SinglePass I m lam cost fwd (f y) (g y) s ↔ s = t
  equivariant (s : D.Symmetry) :
    flightTime m fwd (s.state (f x)) (s.state (g x)) =
      s.time * flightTime m fwd (f x) (g x)

/-- Criteria for regularity based at a processor chart. -/
structure RegularChartAt (I : D.Idx) (m : Mass D.Body) (e lam cost : ℝ)
    (F : D.Box → D.State) (x : D.Box) : Prop where
  analytic : AnalyticAt ℝ F x
  link {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {fwd : Bool} {u : E → D.Box} {g : E → D.State} {y : E}
    (he : u y = x)
    (hu : AnalyticAt ℝ u y)
    (hu' : Function.Bijective (fderiv ℝ u y))
    (hg : AnalyticAt ℝ g y)
    (hp : ∀ᶠ z in 𝓝 y, D.Pass I m lam cost fwd (F (u z)) (g z)) :
    RegularLink I m e lam cost fwd (F ∘ u) g y

end

/-! ### Extreme body margin -/

variable (I : D.Idx)

private abbrev Shadow (D : Dim) := D.Stick × Config (Fin 3) D.d

-- Positions in flight units relative to triple center
private def pos (i : D.Body) (p : Shadow D) : V D.d :=
  I.bodies p.2 (Y.relPos I.visit p.1) i

private theorem continuous_pos : ∀ i : D.Body, Continuous (pos I i) := by
  refine (I.forall_iff _).mpr ⟨fun a => ?_, fun j => ?_⟩
  · unfold pos
    simp only [I.bodies_body]
    exact (continuous_apply _).comp continuous_snd
  · unfold pos
    simp only [I.bodies_ext]
    exact (continuous_apply _).comp ((Y.relPos I.visit).continuous.comp continuous_fst)

private def shadow (m : Mass D.Body) (lam : ℝ) (x : D.State) : Shadow D :=
  (D.sticking I m lam x, lam • D.internalPos I m x)

private theorem pos_shadow (m : Mass D.Body) (lam : ℝ) (x : D.State) :
    ∀ i, pos I i (shadow I m lam x) = lam • (x.1 i - (I.triple m).cm (I.sub x.1)) := by
  refine (I.forall_iff _).mpr ⟨fun a => ?_, fun j => ?_⟩
  · rw [pos, I.bodies_body]
    rfl
  · simp only [pos, I.bodies_ext, shadow, sticking, I.read_apply, Y.relPos_ofPhase]
    rw [← I.station_some, Pi.smul_apply, Pi.smul_apply, I.lump_station, I.lump_visit, smul_sub]

private theorem max_dot {x y : V D.d} (h : y ≠ x) (h' : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2) :
    0 < ⟪-x, y - x⟫ := by
  have e := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)) 2
  rw [norm_sub_sq_real] at e
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith only [e, h']

private def aheadOf (a : D.Body × V D.d) : Set (Shadow D × ℝ) :=
  {q | ∀ j, j ≠ a.1 → q.2 < ⟪a.2, pos I j q.1 - pos I a.1 q.1⟫}

private theorem aheadOpen (a) : IsOpen (aheadOf I a) := by
  simp only [aheadOf, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_snd (continuous_const.inner
      (((continuous_pos I j).sub (continuous_pos I _)).comp continuous_fst))

private theorem aheadCover (y : D.Stick) (hy : y ∈ Y.dom _ _) :
    ((y, 0), 0) ∈ ⋃ a, aheadOf I a := by
  obtain ⟨hj, h0⟩ := (Y.mem_dom_iff_relPos I.visit).mp hy
  obtain ⟨j, hj'⟩ := Finite.exists_max fun j => ‖Y.relPos I.visit y j‖ ^ 2
  refine mem_iUnion.mpr ⟨(I.ext j, -Y.relPos I.visit y j), ?_⟩
  refine (I.forall_iff _).mpr ⟨fun a _ => ?_, fun k hk => ?_⟩
  · simp only [pos, I.bodies_ext, I.bodies_body, Pi.zero_apply]
    exact max_dot (h0 j).symm (by rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _)
  · simp only [pos, I.bodies_ext]
    exact max_dot (hj.ne (fun e => hk (congrArg _ e))) (hj' _)

-- On the compact environmental range, get a robust margin of extremality
-- for some body.
private def Guard (y : D.Stick) (r : ℝ) : Prop :=
  ∃ i u, ∀ m lam z, dist (shadow I m lam z) (y, 0) < r →
    ∀ j, j ≠ i → r / 2 ≤ ⟪u, lam • (z.1 j - z.1 i)⟫

private theorem guards {K} (hK : Bounded I K) :
    ∃ r > 0, ∀ x ∈ K, Guard I x.2.1 r := by
  let f (x : D.Inputs × D.Base) : Shadow D × ℝ := ((x.2.1, 0), 0)
  have cf : Continuous f := (continuous_snd.fst.prodMk continuous_const).prodMk continuous_const
  obtain ⟨r, hr, sub⟩ := lebesgue_number_lemma_of_metric (hK.compact.image cf)
    (aheadOpen I) (by rintro _ ⟨x, hx, rfl⟩; exact aheadCover I _ (hK.good x hx).dom)
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := sub _ (mem_image_of_mem _ hx)
  refine ⟨a.1, a.2, fun m lam z hz j hj => ?_⟩
  have hd : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr
  have h := @ha (shadow I m lam z, r / 2) (max_lt hz hd) j hj
  rw [pos_shadow, pos_shadow, ← smul_sub, sub_sub_sub_cancel_right] at h
  exact h.le

local instance (D : Dim) : Nontrivial D.Body := by
  unfold Body
  rw [D.size]; infer_instance

variable {I} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {x : E} {m : Mass D.Body} {e lam cost r : ℝ}
  {f g : E → D.State} {fwd : Bool} {ref : D.Stick}

private theorem link (hr : 0 < r) (guard : Guard I ref r) (small : lam * cost < r / 2)
    (hd : Module.finrank ℝ E = Module.finrank ℝ D.Box)
    (hl : TransversalAt m e f x)
    (hg : AnalyticAt ℝ g x)
    (close : dist (D.sticking I m lam (f x)) ref < r / 2)
    (hp : ∀ᶠ z in 𝓝 x, D.Pass I m lam cost fwd (f z) (g z)) :
    RegularLink I m e lam cost fwd f g x := by
  obtain ⟨_, h⟩ := hp.self_of_nhds
  have hm := h.pos
  -- Pull equality.
  have eqn : ∀ᶠ y in 𝓝 x, pull (ofPairing m.pairing) (fderiv ℝ g y) =
      pull (ofPairing m.pairing) (fderiv ℝ f y) := by
    filter_upwards [hl.analytic.eventually_analyticAt, hg.eventually_analyticAt,
      eventually_eventually_nhds.mpr hl.energy, eventually_eventually_nhds.mpr hp]
      with y hf hg' he hyp
    refine geometryTheorem.pull hm hf.contDiffAt hg'.contDiffAt he (hyp.mono fun _ hz => ?_)
    obtain ⟨_, h⟩ := hz
    exact ⟨_, h.pass⟩

  -- Smooth time.
  obtain ⟨i, u, margin⟩ := guard
  have hc : Continuous (D.sticking I m lam) := (I.read _ m lam).continuous.snd
  have close' : ∀ᶠ z in 𝓝 x, dist (D.sticking I m lam (f z)) ref < r / 2 :=
    ((hc.continuousAt.comp hl.analytic.continuousAt).dist continuousAt_const).eventually
      (gt_mem_nhds close)
  have smooth := analytic_flightTime (fwd := fwd) i (lam • u) hm hl.analytic hg
    (fun z => D.SinglePass I m lam cost fwd (f z) (g z)) (by
      filter_upwards [hp, close'] with z hz refz
      refine ⟨hz, fun t p =>
        ⟨p.sign, p.pass, _, half_pos hr, fun s hs w hw j hj => ?_⟩⟩
      obtain ⟨hb, hsw, -⟩ := p.bounds hs hw
      rw [real_inner_smul_left, ← real_inner_smul_right]
      refine margin m lam w (max_lt ?_ ?_) j hj
      · refine (dist_triangle ..).trans_lt ((add_lt_add (hsw.trans_lt small)
          refz).trans_eq (add_halves r))
      · change dist (lam • D.internalPos I m w) 0 < r
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg p.lam_pos.le]
        exact (mul_le_mul_of_nonneg_left hb p.lam_pos.le).trans_lt (small.trans (half_lt_self hr)))

  refine ⟨hd.trans (geometryTheorem.dim D), hl, ?_, eqn, smooth.1, smooth.2, ?_⟩
  · -- Right section data.
    have os := h.pass.right_mem hm
    have sym := eqn.self_of_nhds.symm ▸ hl.symp
    have he : ∀ᶠ y in 𝓝 x, m.H (g y) = e :=
      (smooth.2.and hl.energy).mono fun _ hy => (hy.1.1.spec.energy hm).trans hy.2
    refine ⟨hg, os, he, ?_, sym, transverse_of_isSymp hm os he hg.differentiableAt sym⟩
    filter_upwards [smooth.2, hl.centered] with y hy h0
    rw [hy.1.spec.com hm, h0, Prod.snd_zero, smul_zero, add_zero]
    rfl
  · -- Equivariance of time.
    intro s
    refine First.flightTime_eq ((smooth.2.self_of_nhds.1).scale s.time_pos (fun u =>
      (hm.pass_scale_iff s.action_pos.ne').trans (hm.pass_rotate_iff s.rot.norm_map)))

private theorem regular {F : D.Box → D.State} {S} {x}
    (h : ChartAt lam m e S F x)
    (hr : 0 < r) (guard : Guard I ref r) (small : lam * cost < r / 2)
    (close : dist (D.sticking I m lam (F x)) ref < r / 2) :
    RegularChartAt I m e lam cost F x where
  analytic := h.analytic
  link := by
    rintro E _ _ _ fwd u g y rfl hu hu' hg hp
    have hd := (LinearEquiv.ofBijective (fderiv ℝ u y).toLinearMap hu').finrank_eq
    refine link hr guard small hd ?_ hg close hp
    obtain ⟨_, p⟩ := hp.self_of_nhds
    have hs := geometryTheorem.isSymp p.lam_pos.ne' h.pos h.analytic_S.differentiableAt
    have sym : IsSymp (pull (ofPairing m.pairing) (fderiv ℝ (F ∘ u) y)) := by
      rw [fderiv_comp y h.analytic.differentiableAt hu.differentiableAt,
        pull_comp, h.preserves.pull_eq]
      exact hs.pull hu'
    have an := h.analytic.comp hu
    have he := hu.continuousAt.eventually h.energy
    exact ⟨an, h.ordinary, he, hu.continuousAt.eventually h.centered, sym,
      transverse_of_isSymp p.pos h.ordinary he an.differentiableAt sym⟩

private theorem ev_small (hr : 0 < r) {c : ℝ} (hc : c < 1) :
    ∀ᶠ n in atTop, scaleL n ^ (-1 + c) < r / 2 :=
  (scaleL.tendsto_zero (by linarith only [hc])).eventually (gt_mem_nhds (half_pos hr))

variable {S : Setup D} {k : Knobs} {j : ℝ} {mc : ℕ}
  {ch : ℕ → Setting D → D.Charts}

/-- Upgrade to regularity for any analytic family of encounter passages from
a processor chart with locally fixed masses and energy. -/
public theorem ChartsSpec.regular (h : ChartsSpec S k j mc ch) (ha : 1000 * k.A < 1)
    {K} (hK : Bounded S.idx K) (B : ℝ) {c : ℝ} (hc : c < 1) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k mc n →
      ∀ cp w e (x : D.Box), S.Near j K n (k.chartWidth n) w e x.1 → ‖x.2‖ ≤ B →
        RegularChartAt S.idx (w.mass S.idx) e (scaleL n)⁻¹ (scaleL n ^ c)
          ((ch n s).stop cp w e) x := by
  obtain ⟨r, hr, guard⟩ := guards _ hK
  filter_upwards [h.specOn _ hK B, h.bounds _ hK B, ev_small hr ha, ev_small hr hc]
    with n spec bound close small
  intro s ready cp w e x near box
  rw [Real.rpow_add (by positivity), Real.rpow_neg_one] at small
  exact Three.regular ((spec s ready).chartAt cp ⟨near, box⟩)
    hr (guard _ near.mem) small
    ((le_max_left ..).trans_lt ((bound s ready cp w e x near box).1.trans_lt close))

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Dim Filter
open scoped Topology

variable {D : Dim}

/-! ## Terminal regularity criterion -/

namespace Terminal

open Two Final Function

/-- Differentiability with injective derivative. -/
public structure RegularAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop where
  diff : DifferentiableAt ℝ f x
  inj : Injective (fderiv ℝ f x)

/-- Cut readings at fixed weights and energy. -/
@[expose] public def reading (t : Terminal D) (a : Access D.d) (n : ℕ) (s : Setting D)
    (p : D.Weights × ℝ) (x : D.Base × HyperLabel D.d) : RayCut.Pt D :=
  (t.cut a n s (p, x)).2

/-- Full section map conclusion. Also: buffer coverage and regularity in cut readings. -/
public structure SectionAt (t : Terminal D) (S : Setup D) (k : Knobs) (a : Access D.d)
    (n : ℕ) (s : Setting D) (K : D.Env) (x : Args D) : Prop where
  near : S.Near t.j K n (k.chartWidth n) x.1.1 x.1.2 x.2.1
  small : ‖(t.term a n s x).1‖ ≤ 1
  link : RegularLink S.idx (x.1.1.mass S.idx) x.1.2 (scaleL n)⁻¹ (scaleL n ^ (100 * k.A)) a.out
    (fun z => t.processor a n s (x.1, z)) (fun z => t.state S a n s (x.1, z)) x.2
  regular : RegularAt (t.reading a n s x.1) x.2
  report : AnalyticAt ℝ (t.report S a n s) x

variable {t : Terminal D} {S : Setup D} {k : Knobs}
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem bijective_triangular
    {f : E × F → G} {x : E × F} (h : DifferentiableAt ℝ f x)
    (hz : Bijective (fderiv ℝ (fun y => f (x.1, y)) x.2)) :
    Bijective (fderiv ℝ (fun y => (y.1, f y)) x) := by
  rw [(hasFDerivAt_fst.prodMk h.hasFDerivAt).fderiv]
  let L := fderiv ℝ f x
  have h' := (h.hasFDerivAt.comp (f := (x.1, ·)) x.2 (hasFDerivAt_prodMk_right x.1 x.2)).fderiv
  have b : Bijective (fun y => L (0, y)) := (congrArg (fun A : F →L[ℝ] G => Bijective A) h').mp hz
  rw [bijective_iff_existsUnique]
  rintro ⟨u, v⟩
  have e (y) : L (0, y) = v - L (u, 0) ↔ L (u, y) = v := by
    rw [eq_sub_iff_add_eq, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  obtain ⟨y, hy, huniq⟩ := b.existsUnique (v - L (u, 0))
  refine ⟨(u, y), Prod.ext rfl ((e y).mp hy), ?_⟩
  rintro ⟨_, z⟩ h
  obtain ⟨rfl, hz⟩ := Prod.mk.inj h
  exact Prod.ext rfl (huniq z ((e z).mpr hz))

private theorem lift_injective
    {f : E → F} {g : F → G} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (h : Injective (fderiv ℝ (g ∘ f) x)) :
    RegularAt f x := by
  rw [fderiv_comp _ hg hf] at h
  exact ⟨hf, fun _ _ he => h (congrArg (fderiv ℝ g (f x)) he)⟩

/-- Full section map conclusion throughout any terminal branch satisfying the estimates.
Use arbitrary fixed factor `R` on Near width for buffered domains. -/
public theorem eventually_sectionAt (cross : CrossingAPI)
    (ch : ChartsSpec S k t.j t.microcode t.charts)
    (ha : 1000 * k.A < 1)
    {K} (hK : Bounded S.idx K) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ {s}, t.Configured S k n s →
      ∀ {x : Args D},
        S.Near t.j K n (R * scaleL n ^ (-6.99 * k.A)) x.1.1 x.1.2 x.2.1 →
        ∀ {a B}, t.GoodAt S k a n s B x → t.SectionAt S k a n s K x := by
  have hA : 0 < k.A := k.lo_pos _
  have h : -6.99 * k.A < -6.5 * k.A := mul_lt_mul_of_pos_right (by norm_num) hA
  have hc : 100 * k.A < 1 := by linarith only [ha]
  filter_upwards [ch.regular ha hK 1 hc, scaleL.eventually_mul_le h R] with n charts hw s hs
  rintro ⟨p, x⟩ hnear a B hx
  have near := hnear.mono (Set.Subset.refl K) hw
  have small := (hx.z.norm_le (Real.rpow_pos_of_pos (scaleL.pos n) _)).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (scaleL.one_le n)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) (by norm_num)))
  have chart := charts s hs (.hatch a.out) _ _ (t.box a n s (p, x)) near small

  -- Cut analyticity and nonsingular processor parameter change.
  have ha : AnalyticAt ℝ (fun z => (p, z)) x := analyticAt_const.prod analyticAt_id
  have ht := hx.estimate.analyticAt (Real.rpow_pos_of_pos (scaleL.pos n) _)
  have hz := analyticAt_fst.fun_comp (ht.fun_comp ha)
  have hb : AnalyticAt ℝ (fun y => t.box a n s (p, y)) x := analyticAt_fst.prod hz
  have hr₀ : AnalyticAt ℝ (fun z => (t.cut a n s z).2) (p, x) :=
    let hu := analyticAt_snd.fun_comp ht
    (analyticAt_fst.fun_comp hu).prod
      ((analyticAt_fst.fun_comp (analyticAt_snd.fun_comp analyticAt_snd)).prod
        (analyticAt_snd.fun_comp hu))
  have hr : AnalyticAt ℝ (reading t a n s p) x := hr₀.comp ha
  have cut : AnalyticAt ℝ (t.cut a n s) (p, x) := (analyticAt_const.prod analyticAt_fst).prod hr₀
  have hg₀ := RayCut.analyticAt_state (x := t.cut a n s (p, x))
    cross ⟨inv_pos.mpr (scaleL.pos _), rfl⟩ hx.realizes.self_of_nhds.cut
  have hg : AnalyticAt ℝ (fun r => RayCut.state S.idx a.chart (D.physical n p.1 p.2, r))
      (reading t a n s p x) :=
    hg₀.fun_comp (f := (D.physical n p.1 p.2, ·)) (analyticAt_const.prod analyticAt_id)
  have pass := (ha.continuousAt.eventually hx.realizes).mono fun _ h => h.pass
  have lk := chart.link (u := fun y => t.box a n s (p, y)) rfl hb
    (bijective_triangular hz.differentiableAt hx.bij) (hg.comp hr) pass
  exact ⟨near, small, lk,
    lift_injective hr.differentiableAt hg.differentiableAt lk.right.transverse.1,
    ht.prod (hg₀.comp cut)⟩

end Terminal

/-! ## Supplement to the encounter theorem -/

namespace Installation

open Two.Final

@[expose] public section

/-- Inclusion of pad in chart and decoder ranges. Use further conclusions
there with the indicated enlarged K and geometry constant. -/
def Pads (t : Installation D) (S : Setup D) (k : Knobs) (V : Virtual D) : Prop :=
  ∀ K, Bounded S.idx K → ∀ G, 1 ≤ G →
    ∃ K' B, Bounded S.idx K' ∧
      ∀ᶠ n in atTop, ∀ s w e,
        let q := t.goal S k V K G w n s
        (∀ b ∈ q.pad e,
          S.Near t.j K' n (k.chartWidth n) w e b ∧
          S.Near t.j K' n (k.decodeWidth n) w e b ∧
          ∃ o, (S.cf w n e b).Geometry (2 * G) (scaleL n ^ (-1.1 * k.η)) o) ∧
        ∀ z ∈ q.grid.box, ‖z‖ ≤ B

/-- Regularity of all processor and terminal passages. -/
structure Regular (t : Installation D) (S : Setup D) (k : Knobs) (V : Virtual D) : Prop where
  pads : t.Pads S k V
  processor (K : D.Env) (hK : Bounded S.idx K) (G : ℝ) (hG : 1 ≤ G) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k t.microcode n →
      ∀ w e, ∀ {p c tgt F}, Digital.Motion (t.goal S k V K G w n s) p c tgt F →
        ∀ x ∈ p.domain (k.board S.sidePow n) e,
          RegularLink S.idx (w.mass S.idx) e (scaleL n)⁻¹ (scaleL n ^ (1000 * k.A)) true
            ((t.charts n s).emb false w e)
            ((t.charts n s).stop tgt w e ∘ F e) x
  terminal (a : Access D.d) (ha : a.Valid t.plant) (K : D.Env) (hK : Bounded S.idx K) :
    ∀ᶠ n in atTop, ∀ s, ∀ x ∈ t.dom S k a n s K,
      t.SectionAt S k a n s K x

end

variable {t : Installation D} {S : Setup D} {k : Knobs} {V : Virtual D}

private theorem decode_le_chart (n) : k.decodeWidth n ≤ k.chartWidth n :=
  Real.rpow_le_rpow_of_exponent_le (scaleL.one_le n)
    (mul_le_mul_of_nonneg_right (by norm_num) (k.lo_pos _).le)

private theorem pads (ha : 1000 * k.A < 1) : t.Pads S k V := by
  intro K hK G hG
  obtain ⟨δ, hδ, hK'⟩ := hK.cthickening
  have hn := Setup.near_buffer hK hδ Set.Subset.rfl
    (show -6.98 * k.A < -6.95 * k.A from mul_lt_mul_of_pos_right (by norm_num) (k.lo_pos _))
    (show -1.5 < _ by linarith only [ha]) (by norm_num)
  have hp : 0 < k.η := k.lo_pos _
  have hg := hK.geometry_pow_buffer hG (show -1.1 * k.η < -k.η by linarith only [hp])
    (show -1.5 < _ by linarith only [show k.η ≤ 1 from k.lo_le_one _])
    (neg_nonpos.mpr hp.le)
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i => (2 : ℝ) ^ S.sidePow i / 2)).bddAbove
  refine ⟨_, max B 0, hK', ?_⟩
  filter_upwards [hn, hg, k.eventually_valid_board S.sidePow,
    scaleL.eventually_mul_le (show (-2 : ℝ) < -1.5 by norm_num) 2]
    with n near geom valid small
  rw [Real.rpow_neg (scaleL.pos _).le, Real.rpow_two, ← inv_pow] at small
  intro s w e
  constructor
  · intro b hb
    obtain ⟨b₀, ⟨h₀, o, ho⟩, hd⟩ := Metric.mem_thickening_iff.mp hb
    have d {X : Type} [PseudoMetricSpace X] (x : X) :
        dist (x, b) (x, b₀) ≤ scaleL n ^ (-1.5 : ℝ) := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hd.le.trans small
    have h := near h₀ (d _)
    refine ⟨h.mono Set.Subset.rfl (decode_le_chart _), h, o, ?_⟩
    unfold Setup.cf at ho ⊢
    exact geom (D.physical n w e, b₀) h₀.mem o ho (D.physical n w e, b) (d _)
  · refine fun z hz => (k.board S.sidePow n).norm_le_of_mem_box hz (le_max_right ..) (fun i => ?_)
    rw [Knobs.board, Grid.side_ofSides valid]
    exact le_max_of_le_left (hB (Set.mem_range_self _))

-- Use chart coverage of the buffer at both ends.
private theorem procLink {q : Digital.Goal D} {p c tgt F} (h : Digital.Motion q p c tgt F)
    {I : D.Idx} {m : Mass D.Body} {e lam cost : ℝ}
    {f g : D.Box → D.State}
    (left : ∀ x ∈ q.buffer e, RegularChartAt I m e lam cost f x)
    (right : ∀ x ∈ q.buffer e, RegularChartAt I m e lam cost g x)
    (pass : ∀ x y, q.leg e q.budget (.hatch false) x tgt y → D.Pass I m lam cost true (f x) (g y))
    (x) (hx : x ∈ p.domain q.grid e) :
    RegularLink I m e lam cost true f (g ∘ F e) x := by
  refine (left x (h.domain_subset e hx)).link (u := id) rfl analyticAt_id ?_
    ((right _ (h.passage_in e hx)).analytic.comp (h.passage_analytic e x hx)) ?_
  · rw [fderiv_id]
    exact Function.bijective_id
  · exact ((h.domain_open e).eventually_mem hx).mono fun y hy => pass _ _ (h.passed _ y hy)

private theorem regular (cross : CrossingAPI)
    {speeds} (h : t.Spec S k speeds V)
    (ha : 1000 * k.A < 1) :
    t.Regular S k V where
  pads := pads ha
  processor K hK G hG := by
    obtain ⟨K', B, hK', pad⟩ := (pads ha : t.Pads S k V) K hK G hG
    filter_upwards [h.charts.regular ha hK' B ha, pad] with n charts pad'
    intro s ready w e p c tgt F motion
    obtain ⟨near, bound⟩ := pad' s w e
    exact procLink motion
      (fun x hx => charts s ready _ w e x (near _ hx.1).1 (bound _ hx.2))
      (fun x hx => charts s ready _ w e x (near _ hx.1).1 (bound _ hx.2))
      (fun _ _ => id)
  terminal a hvalid K hK := by
    obtain ⟨B, -, J, -, -, branch⟩ := (h.terminal.works a hvalid K hK).branch
    filter_upwards [branch,
      Terminal.eventually_sectionAt cross h.charts ha hK 1] with n br sec s x hx
    have hh := (br s).point x hx
    obtain ⟨_, hx⟩ := hx
    exact sec hx.config hx.near hh

end Installation

/-- Supplement on regularity in the encounter theorem. -/
@[expose] public def EncounterRegularity : Prop :=
  ∀ D : Dim, ∀ᶠ k in hierarchy,
    ∀ (t : Installation D) S speeds V,
      t.Spec S k speeds V → t.Regular S k V

public theorem encounterRegularity_of (cross : CrossingAPI) : EncounterRegularity := by
  intro D
  filter_upwards [Knobs.eventually_strong] with k hk t S speeds V spec
  exact Installation.regular cross spec (by linarith only [Knobs.Strong.small (k := k) 1000])

end OAI.MathematicalPhysics.NewtonianGravity.Three
