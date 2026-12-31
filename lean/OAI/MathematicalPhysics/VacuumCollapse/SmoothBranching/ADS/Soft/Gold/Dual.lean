module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold.Boost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Boosting a packet tested against a wave

In duality we want to commute many boosts onto the sheet density
or response kernel. Use the joint boost IBP. This file gives
the argument abstractly, for both slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow Ultra.JGrow

open RM Micro Ultra MeasureTheory Filter Topology
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

attribute [local instance_reducible] Lane.dom Lane.wt

/-! ## Paths -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Standard smooth formula, with a parameter ranging over a compact set. -/
theorem compact_path {m : ℕ} {M : Mfd m} (hM : Reg M ∞)
    {b : Budget} {K : Set M} (hk : IsCompact K)
    (F : ℝ × M → E) (hf : Cm (line ×ᵐ M) ∞ F)
    {x : Hy M} (hx : Ev (x ∈ K)) :
    SmoothJetAt b 1 (fun s => F (s,x)) 0 := by
  refine ⟨?_, fun _ => .of_forall ?_⟩
  · obtain ⟨y, _, h⟩ := hk.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr hx)
    change Ultra.Near (𝓝 y) x at h
    let e := M.chart y
    have he := M.mem y
    have hne : Ultra.Near (𝓝 (e y)) (e x) := h.map (e.continuousAt he)
    let G := F ∘ Prod.map (id : ℝ → ℝ) e.symm
    have hg : ContDiffAt ℝ ∞ G (0,e y) :=
      (cmAt_iff_contDiffAt (line ×ᵐ flat m)).mp <|
        (hf _).comp _ (CdAt.prodMap _ (reg_line _) (cdAt_chart_symm (hM _) he))
    have hp : Ultra.Near (𝓝 ((0 : ℝ), e y)) ((0,e x)) :=
      tendsto_const_nhds.prodMk_nhds hne.tendsto
    have gj : AllJetAt b 1 G (0,e x) := .of_near hg hp
    have hval := (AllJetAt.of_near (b := b) contDiffAt_id hne).val
    dsimp only [id] at hval
    have gc : AllJetAt b 1 (fun s => G (s,e x)) 0 := by
      jgrow [gj, hval]
    apply gc.congr
    filter_upwards [h.ev (e.open_source.mem_nhds he)] with _ he
    filter_upwards with s
    simp [G, e.left_inv he]
  · intro
    exact (cmAt_iff_contDiffAt line).mp ((hf _).slice_left reg_line)

variable (i : Fin 3) (north : Bool)

/-- Which slot is being tested. -/
inductive Look where
  | source
  | view

def see (slot : Look) (x : Joint) : ESU :=
  match slot with
  | .source => ray north x.1
  | .view => x.2

variable (slot : Look)

theorem cd_see {k : ℕ∞ω} : Cd Joint ESU k (see north slot) := by
  cases slot
  · exact fun x => cd_ray north (isFrame.reg x).fst
  · exact fun x => (isFrame.reg x).snd

theorem see_motion (s : ℝ) (x : Joint) :
    see north slot (motion i north s x) = boost i s (see north slot x) := by
  cases slot
  · exact (boost_ray ..).symm
  · rfl

theorem motion_cd {k : ℕ∞ω} :
    Cd (line ×ᵐ Joint) Joint k (Function.uncurry (motion i north)) := by
  intro z
  have h : CdAt (line ×ᵐ Joint) Joint k Prod.snd z := cd_snd isFrame.reg z
  have ht : CmAt (line ×ᵐ Joint) k Prod.fst z := (cd_fst reg_line).cm z
  exact (cd_ride i north ht h.fst).prodMk (cd_boost i ht h.snd).1

theorem box_path {b : Budget} (F : ℝ × Joint → E) (hf : Cm (line ×ᵐ Joint) ∞ F)
    {j : Hy ℕ} {x : Hy Joint} (hx : Ev (x ∈ box (date j))) :
    SmoothJetAt b 1 (fun s => F (s,
      (BCyl.shift (-date j) x.1, ESU.shift (-date j) x.2))) 0 := by
  apply compact_path isFrame.reg (compact_box 0) F hf
  filter_upwards [hx] with _ hx
  change ((_ ∧ _) ∧ (_ ∧ _)) at hx ⊢
  refine ⟨⟨?_,trivial⟩, ⟨?_,trivial⟩⟩
  · obtain ⟨h₁,h₂⟩ := hx.1.1
    change x.1.1 + -date j ∈ times 0
    constructor <;> linarith
  · obtain ⟨h₁,h₂⟩ := hx.2.1
    change x.2.1 + -date j ∈ times 0
    constructor <;> linarith

/-- Correction of divergence when transferring momentum. -/
def rebate (x : Joint) := motionDiv i x - vfDiv (Z i) (see north slot x) / 2

theorem cm_rebate {k : ℕ∞ω} : Cm Joint k (rebate i north slot) := by
  have h : Cm ESU k (vfDiv (Z i)) :=
    Cm.sum fun j _ => ((cm_Z i).apply j).frD ESU.isDFrame j le_rfl
  exact (cm_motionDiv i).sub
    ((h.comp (cd_see north slot)).div cm_const (fun _ => two_ne_zero))

open scoped Real in
theorem rebate_shift (m : ℤ) (x : Joint) :
    rebate i north slot (BCyl.shift (m*(2*π)) x.1, ESU.shift (m*(2*π)) x.2)
      = rebate i north slot x := by
  have hw (a) : wind i (BCyl.shift (m*(2*π)) a) = wind i a := by
    simp [wind, BCyl.shift, prodTimeShift]
  have hz (p) : Z i (ESU.shift (m*(2*π)) p) = Z i p := by
    simp [Z, Leak.Z, ESU.shift]
    rfl
  have hs : see north slot (BCyl.shift (m*(2*π)) x.1, ESU.shift (m*(2*π)) x.2)
      = ESU.shift (m*(2*π)) (see north slot x) := by
    cases slot
    · exact ray_shift ..
    · rfl
  simp only [rebate, motionDiv_eq, vfDiv, hs, ← Bderiv_shift, ← Ederiv_shift, hw, hz]

theorem rebate_path {b : Budget} {j : Hy ℕ} {x : Hy Joint} (hx : Ev (x ∈ box (date j))) :
    SmoothJetAt b 1 (fun s => rebate i north slot (motion i north s x)) 0 := by
  apply (box_path (b := b) _ ((cm_rebate i north slot).comp (motion_cd i north)) hx).congr
  filter_upwards with _
  filter_upwards with s
  rw [Function.comp_apply, Function.uncurry_apply_pair]
  have ht : -date j = ((-(j:ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; unfold date; ring
  rw [ht, motion, motion, ride_shift, boost_shift]
  exact (rebate_shift ..).symm

/-! ## The weight condition -/

def pass (A : Joint → ℂ) (x : Joint) :=
  Complex.I * (motionDer i A x + (rebate i north slot x : ℂ) * A x)

def Shy (j : ℕ) (A : Joint → ℂ) : Prop := ∀ x ∈ face (date j), A =ᶠ[𝓝 x] 0

/-- The only weight estimates needed are along the motion. -/
structure Weight (i : Fin 3) (north : Bool) (b : Budget) (R : Hy ℝ) (j : Hy ℕ)
    (A : Hy (Joint → ℂ)) : Prop where
  cm (n : ℕ) : Ev (Cm Joint n A)
  shy : Ev (Shy j A)
  path (x : Hy Joint) : Ev (x ∈ box (date j)) →
    AllJetAt b R (fun s => A (motion i north s x)) 0

variable {i north} {b : Budget} {R : Hy ℝ} {j : Hy ℕ} {A : Hy (Joint → ℂ)}

theorem Weight.cm_one (h : Weight i north b R j A) : Ev (Cm Joint 1 A) := h.cm 1

theorem Weight.bound (h : Weight i north b R j A) (x : Hy Joint)
    (hx : Ev (x ∈ box (date j))) : ‖A x‖ ≲[b] R := by
  simpa only [motion_zero] using (h.path x hx).val

theorem Weight.transfer (h : Weight i north b R j A) :
    Weight i north b R j (pass i north slot A) where
  cm n := by
    filter_upwards [h.cm n, h.cm (n+1)] with _ h1 h2
    have hr := cm_rebate (k := n) i north slot
    rw [Nat.cast_add, Nat.cast_one] at h2
    exact cm_const.mul ((cm_motionDer i h2).add ((hr.postcomp Complex.ofRealCLM.contDiff).mul h1))
  shy := by
    filter_upwards [h.shy] with _ h x hx
    filter_upwards [(h x hx).eventuallyEq_nhds] with y hy
    have hd : motionDer i A y = 0 := by
      unfold motionDer
      apply Finset.sum_eq_zero
      intro j _
      rw [stepDer, frD_congr (M := Joint) (f' := fun _ => 0) frame j hy, frD_const, smul_zero]
    simp [pass, hy.eq_of_nhds, hd]
  path x hx := by
    have hp := h.path x hx
    have hd : AllJetAt b R (fun s => motionDer i A (motion i north s x)) 0 := by
      apply (hp.fderiv.map (ContinuousLinearMap.apply ℝ ℂ 1)).congr
      filter_upwards [h.cm_one] with _ hc
      filter_upwards with s
      exact (motion_deriv i s north x (hc _)).deriv.symm
    have hr : AllJetAt b 1 (fun s => (rebate i north slot (motion i north s x) : ℂ)) 0 :=
      (rebate_path i north slot hx).jet.map Complex.ofRealCLM
    unfold pass
    have hi : ‖Complex.I‖ ≲[b] 1 := by simp; ugrow []
    jgrow [hp, hd, hr, hi]

/-! ## Momentum in integral testing -/

variable {I : Type} [Fintype I]

section
variable [Period] (i north)

/-- Integral testing the array on the sheet (source)
or integrated against the view variable. -/
def listen (j : ℕ) (A : Joint → ℂ) (p : I) (g : CField I) :=
  ∫ x, A x * toFn g (see north slot x) p ∂boxVol (date j)

variable [BaseAPI] [RoughAPI]

theorem mom_eval (hz : Per (Z i)) {g : CField I}
    (hg : Fits 1 g) (hc : Cm ESU 1 (toFn g)) :
    toFn (momOp (Z i) g) = vfMom (Z i) (toFn g) := by
  have h := momOp_coeff hz (cm_Z i) (toFn_per g) hc
  rw [coeff_toFn hg] at h
  rw [h]
  have hd (l : Fin 4) : Per (Ederiv l fun x => Z i x l) :=
    Per.ederiv (fun p => congrFun (hz p) l) ((cm_Z i).apply l) l
  apply toFn_coeff
  · intro p
    simp only [vfMom, vfDer, vfDiv, (toFn_per g).ederiv hc _ p, toFn_per _ p, hz p, hd _ p]
  · have hv : Continuous (vfDer (Z i) (toFn g)) := continuous_finsetSum _ fun l _ =>
      ((cm_Z i (k := 0)).apply l).continuous.smul
        (hc.frD ESU.isDFrame l (r := 0) (by simp)).continuous
    have hv' : Continuous (vfDiv (Z i)) := continuous_finsetSum _ fun l _ =>
      (((cm_Z i (k := 1)).apply l).frD ESU.isDFrame l (r := 0) (by simp)).continuous
    exact (continuous_const (y := -Complex.I)).smul (hv.add ((hv'.div_const 2).smul hc.continuous))

theorem listen_transfer (hz : Per (Z i)) {g : CField I}
    (hg : Fits 1 g) (hc : Cm ESU 1 (toFn g)) (hm : Continuous (toFn (momOp (Z i) g)))
    {A : Joint → ℂ} (ha : Cm Joint 1 A) {j : ℕ} (hs : Shy j A)
    (hp : Continuous (pass i north slot A)) (p : I) :
    listen north slot j A p (momOp (Z i) g) = listen north slot j (pass i north slot A) p g := by
  let h := toFn g
  let f x := A x * h (see north slot x) p
  have hf : Cm Joint 1 f := ha.mul ((hc.comp (cd_see north slot)).apply p)
  rw [eq_comm, ← sub_eq_zero, listen, listen, ← integral_sub]
  swap
  · exact integrable_box _ (hp.mul ((hc.comp (cd_see north slot)).apply p).continuous)
  swap
  · exact integrable_box _ (ha.continuous.mul
      ((continuous_apply p).comp (hm.comp (cd_see (k := 0) north slot).continuous)))
  rw [mom_eval i hz hg hc]
  have hi := motionDer_integral i (date j) hf fun x hx => by
    simp [f, (hs _ hx).eq_of_nhds]
  replace hi := congrArg (Complex.I * ·) hi
  rw [← integral_const_mul, mul_zero] at hi
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans hi

  have dh : HasDerivAt (fun s => h (see north slot (motion i north s x)))
      (vfDer (Z i) h (see north slot x)) 0 := by
    simp_rw [see_motion]
    have hh := boost_deriv i 0 (see north slot x) (hc _)
    rw [boost_zero] at hh
    exact hh
  have d := (motion_deriv i 0 north x (hf _)).unique
    ((motion_deriv i 0 north x (ha _)).mul (hasDerivAt_pi.mp dh p))
  rw [motion_zero] at d
  rw [d, pass, rebate]
  simp only [vfMom, Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul, f, h]
  push_cast
  ring

end

/-- Integration cost on an internal set of fixed mass (here the box). -/
theorem bound_integral {α : Type} [Nonempty α] [MeasurableSpace α]
    (μ : Hy (Measure α)) [∀ [UIdx], IsFiniteMeasure μ]
    (F : Hy (α → E))
    (hm : μ.real Set.univ ≲[b] 1)
    {p : Hy (α → Prop)} (ha : Ev (∀ᵐ x ∂μ, p x))
    (hf : ∀ x : Hy α, Ev (p x) → ‖F x‖ ≲[b] R) :
    ‖∫ x, F x ∂μ‖ ≲[b] R := by
  obtain ⟨C, hc, -, h⟩ := b.uniform p (fun x => ‖F x‖) (fun _ => R) hf
  have hu : Ev (‖∫ x, F x ∂μ‖ ≤ C * |R| * μ.real Set.univ) := by
    filter_upwards [h, ha] with _ h ha
    exact norm_integral_le_of_norm_le_const (ha.mono fun x hx =>
      (le_abs_self _).trans (h x hx))
  apply (Budget.Bound.of_le (.of_forall (norm_nonneg _)) hu).trans
  ugrow [b.bound_one.mpr hc, hm]

/-! ## Boosts in duality -/

/-- A power of one momentum. -/
def spin [Period] (i : Fin 3) (n : ℕ) (g : CField I) : CField I :=
  (momOp (Z i)).run^[n] g

omit [Fintype I] in
theorem spin_succ [Period] (i : Fin 3) (n : ℕ) (g : CField I) :
    spin i (n+1) g = momOp (Z i) (spin i n g) :=
  Function.iterate_succ_apply' ..

section
variable [HPeriod] [BaseAPI] {S : Hy ℝ}

theorem Weight.listen_bound (h : Weight i north b R j A)
    {g : Hy (CField I)} (hg : OBall b (full 3) g S) (p : I) :
    ‖listen north slot j A p g‖ ≲[b] R * S := by
  unfold listen
  apply bound_integral _ _ _ (.of_forall (ae_box _))
  · intro x hx
    simp only [norm_mul]
    apply (h.bound x hx).mul
    have hu : Ev (‖toFn g (see north slot x) p‖ ≤ 16 * wnorm (full 3) g) :=
      hg.fits.mono fun hg => (norm_le_pi_norm _ _).trans (norm_toFn_le hg _)
    apply (Budget.Bound.of_le (.of_forall (norm_nonneg _)) hu).trans
    ugrow [hg.norm]
  · apply Budget.Bound.trans _ (.const ((boxVol 0).real Set.univ))
    apply Budget.Bound.of_le (.of_forall measureReal_nonneg)
    filter_upwards with _
    exact (congrArg ENNReal.toReal (mass _)).le

variable {g : Hy (CField I)}

omit [Fintype I] [BaseAPI] in
theorem full_ball (hg : Full g) : Ev (Fits 1 g) := by
  simpa only [SobWt.zero] using hg 0

theorem full_cm (hg : Full g) : Ev (Cm ESU 1 (toFn g)) :=
  (hg _).mono fun h => cm_toFn (n := 1) h

theorem Weight.listen_sub (h : Weight i north b R j A)
    {g' : Hy (CField I)} (hg : Full g) (hg' : Full g') (p : I) :
    Ev (listen north slot j A p (g-g') =
      listen north slot j A p g - listen north slot j A p g') := by
  filter_upwards [h.cm_one, full_cm hg, full_cm hg'] with _ ha hg hg'
  unfold listen
  simp only [map_sub, Pi.sub_apply, mul_sub]
  exact integral_sub
    (integrable_box _ (ha.mul ((hg.comp (cd_see _ _)).apply p)).continuous)
    (integrable_box _ (ha.mul ((hg'.comp (cd_see _ _)).apply p)).continuous)

variable [RoughAPI]

omit [BaseAPI] in
theorem full_mom (hz : Coeff b 1 (Z i)) (hg : Full g) :
    Full (momOp (Z i) g) :=
  hz.smooth_momOp.ready.ap hg

omit [BaseAPI] in
theorem full_spin (hz : Coeff b 1 (Z i)) (hg : Full g) (n : ℕ) : Full (spin i n g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
      simp only [spin_succ]
      exact full_mom hz ih

theorem Weight.transfer_mom (h : Weight i north b R j A) (hz : Coeff b 1 (Z i))
    (hg : Full g) (p : I) :
    Ev (listen north slot j A p (momOp (Z i) g) =
      listen north slot j (pass i north slot A) p g) := by
  filter_upwards [hz.per, full_ball hg, full_cm hg, full_cm (full_mom hz hg),
    h.cm_one, h.shy, (h.transfer slot).cm_one] with _ hz hg hc hm ha hs ht
  exact listen_transfer i north slot hz hg hc hm.continuous ha hs ht.continuous p

variable {L : Type} [Fintype L] {X : Hy (COp L I)} {q : Hy (CField L)}

/-- The cost is uniform in the power, in the sense of having the same
scale for all standard powers (constants can depend on power). -/
theorem Weight.boost_test (h : Weight i north b R j A) (hz : Coeff b 1 (Z i))
    (hx : Smooth b S (-3) X)
    (hq : Full q) (hcost : OBall b 1 q 1) (p : I) (n : ℕ) :
    ‖listen north slot j A p (X (spin i n q))‖ ≲[b] R * S := by
  induction n generalizing A X with
  | zero =>
    apply h.listen_bound
    have h := hx.shift.bound 3
    simp only [add_neg_cancel, Lane.wt_F, SobWt.zero] at h
    have hp := h.ap hcost
    simp only [mul_one] at hp
    exact hp
  | succ n ih =>
    let Y : Hy (COp L I) := momOp (Z i) ⊚ X - X ⊚ momOp (Z i)
    have hv : Probe.Valid false b (.vector (Z i)) := ⟨hz, by simp⟩
    have hy : Smooth b S (-3) Y := by
      have ha := hx.ad hv
      simp only [Probe.gain, sub_zero] at ha
      exact ha
    let u : Hy (CField I) := X (spin i n q)
    let v : Hy (CField I) := Y (spin i n q)
    have hu : Full u := hx.ready.ap (full_spin hz hq n)
    have hv : Full v := hy.ready.ap (full_spin hz hq n)
    have he : Ev (X (spin i (n+1) q) = momOp (Z i) u - v) := by
      filter_upwards [
        hz.smooth_momOp.ready.mul_ap hx.ready (full_spin hz hq n),
        hx.ready.mul_ap hz.smooth_momOp.ready (full_spin hz hq n)] with _ ha hb
      dsimp only [u,v,Y]
      rw [spin_succ, MatOp.sub_ap, ha, hb, sub_sub_cancel]
    have ha := ih (h.transfer slot) hx
    have hb := ih h hy
    apply Budget.Bound.trans _ (ha.add hb)
    apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [he, h.listen_sub slot (full_mom hz hu) hv p, h.transfer_mom slot hz hu p]
      with _ he hs ht
    rw [he, hs, ht]
    exact norm_sub_le ..

end

/-! ## Log convexity -/

variable [HPeriod] [RoughAPI] {x y : Hy (CField I)}

theorem spin_pair (hz : Coeff b 1 (Z i)) (hx : Full x) (hy : Full y) (n : ℕ) :
    Ev (pair (spin i n x) y = pair x (spin i n y)) := by
  induction n generalizing y with
  | zero => exact .of_forall rfl
  | succ n ih =>
    have h := hz.smooth_momOp.ready.law (full_spin hz hx n) hy
    filter_upwards [h, ih (full_mom hz hy)] with _ h ih
    rw [spin_succ, h, dag_momOp, ih]
    rfl

theorem spin_log (hz : Coeff b 1 (Z i)) (hx : Full x) (n : ℕ) :
    Ev (wnorm 1 (spin i n x) ^ 2 ≤ wnorm 1 x * wnorm 1 (spin i (n+n) x)) := by
  have hn := full_spin hz hx n
  filter_upwards [spin_pair hz hx hn n, full_ball hn, full_ball hx,
    full_ball (full_spin hz hn n)] with _ he hn hx hnn
  have hi := hx.self.pair_le_one hnn.self
  rw [← he, hn.pair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hi
  rw [spin, spin, Function.iterate_add_apply]
  exact hi

theorem mom_log (hz : Coeff b 1 (Z i)) (hx : Full x) (r : ℕ) :
    Ev (wnorm 1 (momOp (Z i) x) ^ (2^r : ℕ) ≤
      wnorm 1 x ^ (2^r - 1 : ℕ) * wnorm 1 (spin i (2^r) x)) := by
  induction r with
  | zero =>
    filter_upwards with _
    simp only [pow_zero, pow_one, Nat.sub_self, one_mul]
    exact le_rfl
  | succ r ih =>
    filter_upwards [ih, spin_log hz hx (2^r)] with _ ih h
    have hn : 1 ≤ 2^r := one_le_pow₀ (by decide)
    rw [pow_succ, pow_mul]
    apply (pow_le_pow_left₀ (pow_nonneg (wnorm_nonneg _ _) _) ih 2).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
    rw [← mul_assoc, ← pow_mul, ← pow_succ,
      show (2^r - 1)*2 + 1 = (2^r*2 - 1 : ℕ) from by omega, mul_two]

/-- Interpolating one boost. -/
theorem interpolate_mom {k : Hy ℝ} (hk : Ev (1 ≤ k))
    (hz : Coeff b 1 (Z i)) (hx : Full x)
    (h : OBall b 1 x (k ^ (-0.1 : ℝ)))
    (hh : ∀ n, OBall b 1 (spin i n x) (k ^ (8 : ℝ))) :
    OBall b 1 (momOp (Z i) x) (k ^ (-0.06 : ℝ)) := by
  refine RBall.iff.mpr ⟨full_ball (full_mom hz hx), ?_⟩
  have hi : Ev (wnorm 1 (momOp (Z i) x) ^ 256 ≤
      wnorm 1 x ^ 255 * wnorm 1 (spin i 256 x)) := mom_log hz hx 8
  have hu := Budget.Bound.of_le (b := b)
    (.of_forall (pow_nonneg (wnorm_nonneg _ _) _)) hi
  ugrow [hu, hk, h.norm, (hh 256).norm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold
