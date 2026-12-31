module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ.DZBase

/-!
# Gauge kernel exclusion

See `CapAPI` for the contract, `DZWeak` and `DZGlobal` for the local
and global arguments.

Here we interface with cylinder fields and verify hypotheses for
the three regimes:

1. close to references in each window, in the compact-open sense,
   controlled through two derivatives;
2. rough perturbation, perturbation size times derivative size small,
   in uniform norms;
3. critical perturbation, derivative small in L⁴.

There is a common coercivity estimate (`Setup.estimate`) also used
to solve the gauge equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open WDZ Energy Energy.Size EAlg EAlg.Weak Ultra Cyl _root_.Matrix MeasureTheory _root_.Set Metric _root_.Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed
open scoped FastInstances.Elementwise Topology ENNReal

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ
local notation "U" => Mat 4 10
local notation "vol" s:max => volume.restrict s

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x : T}

theorem physicalZ (hx : x ≠ 0) (b : BlockField) {y : VField}
    (hy : DifferentiableAt ℝ y x) :
    gaugeZ b (fun z => rad z • y z) x =
      rad x ^ 2 • (B b x *ᵥ strain b y x) := by
  rw [gaugeZ, puncture_eq _ hx, Gravity.zJet, B, strain, k, C, ← mulVec_smul,
    ← sub_eq_add_neg, smul_sub, Finset.smul_sum, rj1_fst]
  congr 2
  · rw [mulVec_smul, smul_mulVec, sq, mul_smul, smul_inv_smul₀ (rad_pos_iff.mpr hx).ne']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_smul]
  congr 1
  change rad x • pd i ((rad : T → ℝ) • y) x - dir x i • (rad x • y x) =
    rad x ^ 2 • pd i y x
  rw [pd_smul (differentiableAt_rad hx) hy, pd_rad _ hx]
  module

theorem rewrap (l : ℕ) {f : T → E} (h : f 0 = 0) :
    (fun x => rad x ^ l • unwrap l f x) = f := by
  funext y
  by_cases hy : y = 0
  · simp [hy, unwrap, h]
  exact smul_inv_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr hy).ne') _

theorem frameZ (hx : x ≠ 0) (p : ℕ) (b : BlockField) {u : VField}
    (hu : IsCd 3 u) (i : ℤ) :
    frame p 2 (gaugeZ b u) i x =
      B (scroll (i*p) b) x *ᵥ strain (scroll (i*p) b) (frame p 1 u i) x := by
  have e := physicalZ hx (scroll (i*p) b)
    ((frame_reg (p := p) (l := 1) hu i x hx).differentiableAt (by decide))
  have e1 := rewrap 1 (f := scroll (i*p) u) (hu.recenter _).at_zero
  simp only [pow_one] at e1
  unfold frame at e ⊢
  rw [e1, scroll, scroll, gaugeZ_dilate (by positivity)] at e
  rw [unwrap, scroll, e, inv_smul_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')]
  rfl

theorem physicalD (hx : x ≠ 0) (g : Tensor) (w : VField) {s : Tensor}
    (hs : DifferentiableAt ℝ s x) :
    WDZ.D g w (fun y => rad y ^ 2 • s y) x =
      rad x ^ 3 • divOp (inflation g w) s x := by
  rw [WDZ.D, Pi.add_apply, puncture_eq _ hx, divert_physical hx g hs, divOp, inflation,
    add_mulVec, mulVec_smul, smul_mulVec, add_right_comm (_ *ᵥ s x), smul_add]
  congr 1
  rw [← mul_smul, pow_succ _ 2, mul_inv_cancel_right₀ (rad_pos_iff.mpr hx).ne']

theorem frameD (hx : x ≠ 0) (p : ℕ) (g : Tensor) (w : VField) {s : Tensor}
    (hs : IsCd 1 s) (i : ℤ) :
    frame p 3 (WDZ.D g w s) i x =
      divOp (inflation (scroll (i*p) g) (scroll (i*p) w)) (frame p 2 s i) x := by
  have e := physicalD hx (scroll (i*p) g) (scroll (i*p) w)
    ((frame_reg (p := p) (l := 2) hs i x hx).differentiableAt one_ne_zero)
  have e1 := rewrap 2 (f := scroll (i*p) s) (hs.recenter _).at_zero
  unfold frame at e ⊢
  rw [e1, scroll, scroll, D_dilate (by positivity)] at e
  rw [unwrap, scroll, e, inv_smul_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')]
  rfl

variable {p : ℕ} {δ : Hy ℝ} {f₀ : T → E} {f : Hy (T → E)}

theorem Soft.map (h : Soft δ f₀ f) (L : E →L[ℝ] F) : Soft δ (L ∘ f₀) (L ∘ f) where
  limit := L.continuous.comp_continuousOn h.limit
  diff := (h.diff.map L).congr (.of_forall fun _ _ => (map_sub ..).symm)
  reg := h.reg.mono fun hf x hx => L.contDiff.comp_contDiffAt x (hf x hx)
  der i := ((h.der i).map L).congr (h.reg.mono fun hf x hx => by
    rw [Function.comp_def, pd_clm_comp L ((hf x hx).differentiableAt one_ne_zero), map_smul])

theorem Soft.weight (h : Soft δ f₀ f) (hd : Cost tiny δ)
    {r : T → ℝ} (hr : Weak.Reg 1 X r) : Soft δ (r • f₀) (r • f) where
  limit _ hx := (hr _ hx).continuousAt.continuousWithinAt.smul (h.limit _ hx)
  diff := ((LL.reg ∞ hr).smul h.diff).congr (.of_forall fun x _ => (smul_sub (r x) _ _).symm)
  reg := h.reg.mono fun c _ hx => (hr _ hx).smul (c _ hx)
  der i := by
    have ci : Weak.Reg 0 X (pd i r) := fun _ hx => (hr _ hx).pd i (by decide)
    refine (((LL.reg ∞ ci).smul (h.bound.scale hd)).add
      ((LL.reg ∞ hr).smul (h.der i))).congr ?_
    filter_upwards [h.reg] with j c x hx
    rw [pd_smul ((hr x hx).differentiableAt one_ne_zero)
      ((c x hx).differentiableAt one_ne_zero)]
    module

structure Setup (p : ℕ) (δ : Hy ℝ) (g : Hy Tensor) (w : Hy VField)
    (b : Hy BlockField) : Prop where
  positive : 0 < p
  small : Cost tiny δ
  reg : Ev (IsCd 1 b)
  every (i : Hy ℤ) : ∃ g₀ b₀, Basis p g₀ b₀ ∧
    Mild δ g₀ (inflation (scroll (i*p) g) (scroll (i*p) w)) ∧ Soft δ b₀ (scroll (i*p) b)

def dz (g : Tensor) (w : VField) (b : BlockField) (u : VField) : VField := WDZ.D g w (gaugeZ b u)

theorem dz_smul (g : Tensor) (w : VField) (b : BlockField) (u : VField) (c : ℝ) :
    dz g w b (c • u) = c • dz g w b u := by
  rw [dz, (gaugeZ_linear b).smul, (D_linear g w).smul, dz]

variable {g : Hy Tensor} {w : Hy VField} {b : Hy BlockField} {u : Hy VField}

namespace Setup
variable (h : Setup p δ g w b)
include h

theorem improve_level (hu : Ev (IsCd 3 u)) (hb : Level p big δ u)
    (he : ∀ i : Hy ℤ, LL tiny 2 (frame p 3 (dz g w b u) i)) :
    Level p tiny δ u := by
  apply improve (v := gaugeZ b u) h.positive
  intro i
  obtain ⟨_, _, hr, hm, hs⟩ := h.every i
  refine ⟨_, _, hr, _, _, {
    small := h.small
    block := hs.map Block.bMap
    metric := hm
    bounds := hb i
    lower := (hs.map (transposeL.comp Block.gammaMap)).weight h.small
      (r := fun x => (rad x)⁻¹) (fun _ hx => (contDiffAt_rad hx).inv
        (rad_pos_iff.mpr hx).ne')
    reg := hu.mono fun hu => frame_reg hu _
    law := hu.mono fun hu _ hx => frameZ hx _ _ hu _
    res := (he i).congr ?_
  }⟩
  filter_upwards [h.reg, hu] with j hcb hu x hx
  exact (frameD hx _ _ _ (gaugeZ_isCd hcb (hu.of_le (by decide))) _).symm

theorem estimate (hu : Ev ((cdGauge 3).mem u))
    (he : ∀ i : Hy ℤ, LL tiny 2 (frame p 3 (dz g w b u) i)) :
    Level p tiny δ u := by
  refine bootstrap h.positive (base h.small.bound hu _) fun c hc hb => ?_
  refine h.improve_level (hu.mono fun ⟨_, h⟩ => (CdBall.isCd h).const_smul c) hb (fun i => ?_)
  simp_rw [dz_smul, frame_smul]
  exact (he i).scale hc

theorem trivial : Ev (∀ ⦃u⦄, (cdGauge 3).mem u → dz g w b u = 0 → u = 0) := by
  simp only [ev_forall, ev_imp]
  intro u hu hd
  refine separate (δ := δ) h.positive (hu.mono fun ⟨_, h⟩ => CdBall.isCd h)
    fun c => h.estimate (hu.mono fun ⟨_, h⟩ => ⟨_, (cdGauge_valid _).smul _ h⟩) ?_
  intro i K _ _
  apply LP.zero.congr
  filter_upwards [hd] with j hd
  rw [dz_smul, hd, smul_zero, frame, map_zero]
  funext x
  simp [unwrap]

end Setup

theorem Setup.triker (h : Setup p δ g 0 b) : Ev (Triker g b) := by
  simpa only [Triker, dz, D_zero] using h.trivial

theorem Setup.wtriker (h : Setup p δ g w (tilt (-w) b)) : Ev (Trivial g w b) := by
  simpa only [Trivial, WDZ.Z, dz] using h.trivial

variable {g₀ : Tensor} {w₀ : VField} {b₀ : BlockField} {a : Size} {q' : ℝ≥0∞}

omit [NormedSpace ℝ E] in
theorem LL.zero : LL a q' (fun _ => (0 : E)) := fun _ _ _ => LP.zero

theorem LL.apply {s : Size} {r t : ℝ≥0∞} [q'.HolderTriple r t] {L : Hy (T → E →L[ℝ] F)}
    (h : LL a q' L) (hf : LL s r f) : LL (a.mul s) t (fun x => L x (f x)) :=
  fun _ hk hs => (h _ hk hs).clm (hf _ hk hs)

theorem Converge.soft_zero (h : Converge 0 f₀ f) (hc : Ev (IsCd 1 f)) :
    Soft 0 f₀ f where
  limit := (TendsCOn.contDiffOn h).continuousOn
  diff := h.diff
  reg := hc.mono fun h _ hx => h.contDiffAt hx
  der i := by simp only [zero_smul]; exact LL.zero

theorem Converge.soft (h : Converge 1 f₀ f) (hc : Ev (IsCd 1 f)) (hd : Cost tiny δ) :
    Soft δ f₀ f where
  limit := (TendsCOn.contDiffOn h).continuousOn
  diff := h.diff
  reg := hc.mono fun h _ hx => h.contDiffAt hx
  der i := (h.pd_right i (m := 0) (by decide)).bound.scale hd

theorem healthy (hr : Perfect p g₀ w₀ b₀) : Healthy 50 X g₀ :=
  ⟨fun _ hx => hr.cg.contDiffAt hx, fun _ hx => det_ne_of_good hr.good hx⟩

theorem grad_bound (hr : Perfect p g₀ w₀ b₀) (q') : LL big q' (grad g₀) :=
  .pi fun i => LL.reg _ (k := 0) fun _ hx => (hr.cg.contDiffAt hx).pd i (by decide)

theorem gamma_cv (hr : Perfect p g₀ w₀ b₀) (hg : Converge 0 g₀ g) :
    Converge 0 (fun x => gamma (g₀ x)) (fun x => gamma (g x)) :=
  fun x hx => (hg x hx).post (gamma_cd ((healthy hr).2 x hx))

theorem residual (hr : Perfect p g₀ w₀ b₀) (hg : Converge 0 g₀ g)
    {z : Hy (T → Ix → G)}
    (hd : LL tiny 4 (fun x => grad g x - grad g₀ x - z x)) :
    LL tiny 4 (fun x => conn g x - conn g₀ x - gamma (g x) (z x)) := by
  refine (((gamma_cv hr hg).bound.apply hd).add
    ((gamma_cv hr hg).diff.apply (grad_bound hr 4))).congr ?_
  refine .of_forall fun x _ => ?_
  rw [conn_eq, conn_eq, map_sub, map_sub, _root_.sub_apply]
  abel

theorem mild_zero (hr : Perfect p g₀ w₀ b₀) (hg : Converge 0 g₀ g)
    (hd : LL tiny 4 (fun x => grad g x - grad g₀ x)) :
    Mild 0 (conn g₀) (conn g) := by
  constructor

  · simp only [zero_smul]
    exact LL.zero
  · refine ⟨fun _ _ => 0, fun _ => .of_forall (fun _ _ => contDiffAt_const),
      fun _ => LL.zero, ?_⟩
    simpa using residual hr hg (z := fun _ => 0) (by simpa using hd)

theorem Converge.lower (h : Converge 1 f₀ f) : Converge 0 f₀ f :=
  TendsCOn.of_le h zero_le_one

theorem Converge.grad (h : Converge 1 f₀ f) :
    LL tiny 4 (fun x => grad f x - grad f₀ x) :=
  .pi fun i => (h.pd_right i (m := 0) (by decide)).diff.lower le_top

theorem Mild.inflate (h : Mild δ (conn g₀) (conn g))
    (hd : Cost tiny δ) (hw : Converge 0 w₀ w) :
    Mild δ (inflation g₀ w₀) (inflation g w) := by
  have t : Converge 0 (fun x => (rad x)⁻¹ • lump (w₀ x)) (fun x => (rad x)⁻¹ • lump (w x)) :=
    fun x hx => ((contDiffAt_rad hx).inv (rad_pos_iff.mpr hx).ne').tendsCAt.smul
      ((hw x hx).post lumpL.contDiff.contDiffAt)
  change Mild δ (fun x => conn g₀ x + _) (fun x => conn g x + _)
  obtain ⟨P, c, b, e⟩ := h.split
  exact ⟨by simpa only [smul_add] using h.scaleDown.add (t.bound.scale hd), P, c, b,
    (e.add (t.diff.lower le_top)).congr (.of_forall fun _ _ => by abel)⟩

structure Runs (p : ℕ) (g : Hy Tensor) (w : Hy VField) (b : Hy BlockField) : Prop where
  positive : 0 < p
  cg : Ev (IsCd 1 g)
  cb : Ev (IsCd 1 b)
  limits (i : Hy ℤ) : ∃ g₀ w₀ b₀, Perfect p g₀ w₀ b₀ ∧
    Converge 1 g₀ (scroll (i*p) g) ∧
    Converge 0 w₀ (scroll (i*p) w) ∧
    Converge 1 b₀ (scroll (i*p) b)

theorem Runs.setup (h : Runs p g w b) : Setup p 0 g w b := by
  refine ⟨h.positive, Cost.zero, h.cb, fun i => ?_⟩
  obtain ⟨_, _, _, hr, c, d, e⟩ := h.limits i
  exact ⟨_, _, hr.basis, (mild_zero hr c.lower c.grad).inflate Cost.zero d,
    e.lower.soft_zero (h.cb.mono fun h => h.recenter _)⟩
/-! ## Near references -/

theorem Converge.ascoli [FiniteDimensional ℝ E] (hf : f ≲g[cdGauge 2] 1)
    {j : Hy ℤ} (h : ∀ x, ‖scroll j f x - f₀ x‖ ≺ 1) :
    Converge 1 f₀ (scroll j f) := by
  obtain ⟨C, _, he⟩ := (EvValid.bound_iff (.of_forall (cdGauge_valid _))).mp hf
  refine cd_ascoli (k := 1) ?_ (he.mono fun h => CdBall.recenter h _)
  refine tendsto_pi_nhds.mpr fun x => Metric.tendsto_nhds.mpr fun ε hp => ?_
  simpa [Ev, dist_eq_norm] using (h x).lt_mul hp

variable {ε : Hy ℝ}

theorem cv_cd {k : ℕ} (hc : IsCd k f₀) (he : Cost tiny ε)
    (h : Ev (CdBall k (f - f₀) ε)) : Converge k f₀ f := by
  apply of_cdGauge_tendsto hc
  intro r hr
  filter_upwards [h, he.strict.lt_mul hr] with i h he
  rw [abs_one, mul_one] at he
  exact h.mono ((le_abs_self _).trans he.le)

/-! ## Critical case -/

theorem tight {f : T → E} (hp : 0 < p) (hl₀ : Loops p f₀) (hc₀ : IsCd 1 f₀)
    (hl : Loops p f) (hc : IsCd 1 f) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ window p, ‖f x - f₀ x‖ ≤ r) :
    CdBall 0 (f - f₀) r := by
  refine ⟨(hc.sub hc₀).of_le zero_le_one, hr, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := into hp hx
  have he : ‖scroll (n*p) f x - scroll (n*p) f₀ x‖ ≤ r :=
    h _ (interior_subset hn)
  rw [hl.scroll_mul, hl₀.scroll_mul] at he
  rw [cnorm_zero]
  exact he

theorem critical_grad (hp : 0 < p) (hl₀ : Loops p f₀) (hc₀ : IsCd 1 f₀)
    (hl : Ev (Loops p f)) (hc : Ev (IsCd 1 f))
    (h : Cost tiny (∫ x in window p, ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ ^ 4)) :
    LL tiny 4 (fun x => grad f x - grad f₀ x) := by
  have fd {a} (ca : IsCd 1 (a : T → E)) :
      ContinuousOn (fderiv ℝ a) (window p) :=
    fun _ hx => ((ca.contDiffAt (window_sub hx)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  have hd : LP tiny (vol (window p)) 4 (fun x => fderiv ℝ f x - fderiv ℝ f₀ x) :=
    .four (hc.mono fun ca => ev_const.mp
      (LP.compact window_compact ((fd ca).sub (fd hc₀)) 4).mem) h
  refine .pi fun i => ?_
  change LL tiny 4 (fun x => pd i f x - pd i f₀ x)
  refine LL.pulled hp 1 fun j => (hd.eval (Pi.single i 1)).congr ?_
  filter_upwards [hl] with m hl
  change pull _ _ (pd i f - pd i f₀) = pd i f - pd i f₀
  rw [pull, map_sub, pow_one, smul_sub, ← pd_scroll, ← pd_scroll,
    hl.scroll_mul, hl₀.scroll_mul]

theorem tight_cv (hp : 0 < p) (hl₀ : Loops p f₀) (hc₀ : IsCd 1 f₀)
    (hl : Ev (Loops p f)) (hc : Ev (IsCd 1 f)) (he : Cost tiny ε)
    (pe : Ev (0 ≤ ε)) (h : Ev (∀ x ∈ window p, ‖f x - f₀ x‖ ≤ ε))
    (i : Hy ℤ) :
    Converge 0 f₀ (scroll (i*p) f) := by
  refine cv_cd (k := 0) (hc₀.of_le zero_le_one) he ?_
  filter_upwards [hl, hc, h, pe] with j hl hc h pe
  rw [hl.scroll_mul]
  exact tight hp hl₀ hc₀ hl hc pe h

/-! ## Rough perturbations -/

theorem rough_mild {z : Hy Tensor}
    (hr : Perfect p g₀ w₀ b₀) (hg : Converge 0 g₀ g)
    (cg : Ev (Healthy 1 X g))
    (cz : Ev (IsCd 1 z)) (hz : LL big ∞ z)
    (hd : LL tiny ∞ (fun x => δ • grad g x))
    (he : LL tiny 4 (fun x => grad g x - grad g₀ x - δ • grad z x)) :
    Mild δ (conn g₀) (conn g) := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Ix => G)
  have hb := (gamma_cv hr hg).bound
  constructor
  · exact (hb.apply hd).congr (.of_forall fun x _ => by rw [conn_eq, map_smul])
  refine ⟨fun i => fun x => (gamma ∘ g) x (L i (z x)), ?_, fun i => hb.apply (hz.map (L i)), ?_⟩
  · intro i
    filter_upwards [cg, cz] with j cg cz x hx
    exact ((gamma_cd (cg.2 x hx)).comp x (cg.1 x hx)).clm_apply
      ((L i).contDiff.contDiffAt.comp x (cz.contDiffAt hx))
  have hf : Converge 0 (fun x => fderiv ℝ gamma (g₀ x)) (fun x => fderiv ℝ gamma (g x)) :=
    fun x hx => (hg x hx).post ((gamma_cd ((healthy hr).2 x hx)).fderiv_right le_rfl)
  have hs : LL tiny ∞ (fun x => ∑ i,
      fderiv ℝ gamma (g x) (δ • pd i g x) (L i (z x))) :=
    .sum fun i => (hf.bound.apply (t := ∞) (hd.app i)).apply (hz.map (L i))
  refine ((residual hr hg he).sub (hs.lower le_top)).congr ?_
  filter_upwards [cg, cz] with j cg cz x hx
  have dg := (cg.1 x hx).differentiableAt one_ne_zero
  have da := (gamma_cd (cg.2 x hx)).differentiableAt one_ne_zero
  have dz := (cz.contDiffAt hx).differentiableAt one_ne_zero
  rw [sub_sub _ (gamma (g x) _), add_comm (gamma (g x) _), map_smul,
    show grad z x = ∑ i, L i (pd i z x) from (Finset.univ_sum_single (grad z x)).symm,
    map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pd_clm_apply (da.comp x dg) (show DifferentiableAt ℝ (fun x => L i (z x)) x from
      (L i).differentiableAt.comp x dz), pd_clm_comp _ dz, pd_comp da dg, map_smul,
    smul_add, _root_.smul_apply]
  rfl

theorem Converge.eval {n : WithTop ℕ∞} (hf : Converge n f₀ f) {z : Hy T}
    (hx : x ≠ 0) (hz : Near (𝓝 x) z) : Near (𝓝 (f₀ x)) (f z) := by
  have s := (hf x hx).tendsto.comp (tendsto_id.prodMk hz)
  exact s

theorem cv_nondeg (hp : 0 < p)
    (h : ∀ i : Hy ℤ, ∃ g₀, Good g₀ ∧ Converge 0 g₀ (scroll (i*p) g)) :
    Ev (∀ x ∈ X, (mat (g x)).det ≠ 0) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨i, hi⟩ := ev_exists.mp (hx.mono fun hx => into hp hx)
  let z : Hy T := dy (i*p) x
  obtain ⟨t, ht, hz⟩ := (window_compact (p := p)).ultrafilter_le_nhds
    (ultra.map @z) (le_principal_iff.mpr (hi.mono fun h => interior_subset h))
  have tz : Tendsto @z uf (𝓝 t) := hz
  obtain ⟨g₀, hg, cv⟩ := h (-i)
  have r : Near (𝓝 (g₀ t)) (scroll (-i*p) g z) :=
    cv.eval (window_sub ht) tz
  simp_rw [scroll_apply, neg_mul, z, dy_neg_dy] at r
  exact ((mat.continuous.matrix_det.tendsto _).comp r).eventually
    (eventually_ne_nhds (det_ne_of_good hg (window_sub ht)))

theorem cd_one {f : T → E} {r : ℝ} (hc : IsCd 1 f₀)
    (h : CdBall 1 (f - f₀) r) : IsCd 1 f := by
  simpa using h.isCd.add hc

theorem normalize (hc : Ev (CdBall 0 f δ)) :
    LL big ∞ (δ⁻¹ • f) ∧ Ev (δ • (δ⁻¹ • f) = f) := by
  constructor
  · intro K hk hs
    apply LP.sup (Cost.const 1)
    · exact hc.mono fun h => ev_const.mp
        (LP.compact hk (fun _ hx => ((h.isCd.const_smul _).continuousAt (hs hx)).continuousWithinAt) ∞).meas
    · filter_upwards [hc] with i h
      refine .of_forall fun x => ?_
      rcases h.nonneg.eq_or_lt with e|e
      · simp [← e]
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr e),
        inv_mul_le_iff₀ e, mul_one]
      exact h.eval x
  · filter_upwards [hc] with i h
    by_cases e : δ = 0
    · funext x
      have hx := h.eval x
      rw [e, norm_le_zero_iff] at hx
      rw [e, zero_smul, hx]; rfl
    · exact smul_inv_smul₀ e _

variable {h : Hy Tensor} {m : Hy ℝ}

theorem rough_cv (cv : Converge 1 g₀ g) (hd : Cost tiny δ)
    (hh : Ev (CdBall 0 h δ)) :
    Converge 0 g₀ (g+h) := by
  have ch : Converge 0 0 h :=
    cv_cd (k := 0) .zero hd (by simpa using hh)
  simpa using! TendsCOn.add cv.lower ch

theorem rough_add
    (hr : Perfect p g₀ w₀ b₀) (hd : Cost tiny δ) (hm : Cost tiny (δ*m))
    (cg : Ev (IsCd 1 g)) (cv : Converge 1 g₀ g)
    (hh : Ev (CdBall 0 h δ)) (ch : Ev (CdBall 1 h m))
    (nd : Ev (Healthy 1 X (g+h))) :
    Mild δ (conn g₀) (conn (g+h)) := by
  obtain ⟨hn, eq⟩ := normalize hh
  refine rough_mild hr (rough_cv cv hd hh) nd
    (ch.mono fun h => h.isCd.const_smul _) hn ?_ ?_
  · have cvh : Converge 1 0 (δ • h) := by
      refine cv_cd (k := 1) .zero hm ?_
      filter_upwards [hh, ch] with i hh ch
      change cdGauge 1 _ _
      simpa [abs_of_nonneg hh.nonneg] using (cdGauge_valid 1).smul δ ch
    apply LL.pi
    intro i
    refine (((cv.pd_right i (m := 0) (by decide)).bound.scale hd).add
      (cvh.pd_right i (m := 0) (by decide)).diff).congr ?_
    filter_upwards [cg, ch] with j cg ch x hx
    change δ • pd i (g+h) x = _
    rw [pd_add (cg.differentiableAt hx one_ne_zero)
      (ch.isCd.differentiableAt hx one_ne_zero), pd_const_smul]
    rw [smul_add, show pd i (0 : Tensor) x = 0 from pd_const _, sub_zero]

  · refine cv.grad.congr ?_
    filter_upwards [eq, cg, ch] with j e cg ch x hx
    funext i
    change pd i (g+h) x - pd i g₀ x - δ • pd i (δ⁻¹ • h) x =
      pd i g x - pd i g₀ x
    rw [pd_add (cg.differentiableAt hx one_ne_zero)
      (ch.isCd.differentiableAt hx one_ne_zero),
      ← pd_const_smul, e]
    abel

theorem Runs.rough (r : Runs p g w b) (he : Cost tiny ε)
    (hd : Ev (cdGauge 0 h δ)) (hm : Ev (cdGauge 1 h m))
    (d : Ev (δ ≤ ε)) (e : Ev (δ*m ≤ ε)) :
    Setup p δ (g+h) w b := by
  have nd := hd.mono fun h => CdBall.nonneg h
  have td := he.down (.of_le nd d)
  have tm := he.down (.of_le ((nd.and hm).mono fun ⟨d, m⟩ =>
    mul_nonneg d (CdBall.nonneg m)) e)
  have ndg : Ev (∀ x ∈ X, (mat ((g+h) x)).det ≠ 0) := by
    refine cv_nondeg r.positive fun i => ?_
    obtain ⟨_, _, _, hr, cg, -⟩ := r.limits i
    simp_rw [map_add]
    exact ⟨_, hr.good, rough_cv cg td (hd.mono fun h => CdBall.recenter h _)⟩
  refine ⟨r.positive, td, r.cb, fun i => ?_⟩
  obtain ⟨_, _, _, hr, cg, cw, cb⟩ := r.limits i
  simp_rw [map_add]
  refine ⟨_, _, hr.basis, Mild.inflate (rough_add hr td tm
    (r.cg.mono fun h => h.recenter _) cg (hd.mono fun h => CdBall.recenter h _)
    (hm.mono fun h => CdBall.recenter h _) ?_) td cw,
    cb.soft (r.cb.mono fun h => h.recenter _) td⟩
  filter_upwards [ndg, r.cg, hm] with j h cg hm
  rw [← map_add]
  exact ⟨fun _ hx => ((cg.add (CdBall.isCd hm)).recenter _).contDiffAt hx,
    fun _ hx => h _ ((dy_eq_zero _).not.mpr hx)⟩

theorem threshold {P : ℝ → Prop}
    (h : ∀ ε : Hy ℝ, Cost tiny ε → Ev (0 ≤ ε) → Ev (P ε)) :
    ∃ ε > 0, P ε := by
  obtain ⟨ε, he, pe, -⟩ := small (fun _ => True) (fun _ _ => .of_forall trivial)
  exact ev_const.mp ((pe.and (h ε he (pe.mono fun p => p.1.le))).mono
    fun ⟨p, a⟩ => ⟨_, p.1, a⟩)

theorem scroll_diff (hl : Loops p f₀) (h : Ev (CdBall 1 (f - f₀) ε))
    (i : Hy ℤ) : Ev (CdBall 1 (scroll (i*p) f - f₀) ε) := by
  filter_upwards [h] with j h
  rw [← hl.scroll_mul i, ← map_sub]
  exact h.recenter _

theorem zero_scroll (i : Hy ℤ) : Converge 0 0 (scroll i (0 : VField)) := by
  simp_rw [map_zero]
  exact fun _ _ => contDiffAt_const.tendsCAt

theorem cg2 (h : f ≲g[cdGauge 2] 1) : Ev (IsCd 1 f) :=
  h.mem.mono fun h => (cd h).of_le (by decide)

/-! ## Unweighted API -/

section

variable [Tube.API] [Damping.HamAPI] [Coord.KillingAPI] {α : ℝ}

theorem ref_runs (hp : 0 < p) (hr : Reference α p g₀ b₀)
    (he : Cost tiny ε) (hg : Ev (CdBall 1 (g-g₀) ε)) (hb : Ev (CdBall 1 (b-b₀) ε)) :
    Runs p g 0 b := by
  have cg₀ : IsCd 1 g₀ := hr.cg.of_le (by decide)
  have cb₀ : IsCd 1 b₀ := hr.cb.of_le (by decide)
  exact ⟨hp, hg.mono (fun h => cd_one cg₀ h), hb.mono (fun h => cd_one cb₀ h),
    fun i => ⟨_, _, _, of_reference hp hr,
      cv_cd (k := 1) cg₀ he (scroll_diff hr.loop_g hg i),
      zero_scroll _, cv_cd (k := 1) cb₀ he (scroll_diff hr.loop_b hb i)⟩⟩

theorem setup_exact (hp : 0 < p) (hr : Reference α p g₀ b₀) :
    Setup p 0 g₀ 0 b₀ := by
  refine (ref_runs hp hr Cost.zero ?_ ?_).setup
  all_goals simp_rw [sub_self]; exact .of_forall (cdGauge_valid 1).zero

theorem critical {p : ℕ} (hp : 0 < p) {g₀ : Tensor} {b₀ : BlockField}
    (hr : Reference α p g₀ b₀) :
    ∃ K : Set T, IsCompact K ∧ K ⊆ X ∧ ∃ ε > 0, ∀ ⦃g : Tensor⦄ ⦃b : BlockField⦄,
      Loops p g → Loops p b → IsCd 1 g → IsCd 1 b →
      (∀ x ∈ K, ‖g x - g₀ x‖ ≤ ε) →
      (∀ x ∈ K, ‖b x - b₀ x‖ ≤ ε) →
      (∫ x in K, ‖fderiv ℝ g x - fderiv ℝ g₀ x‖ ^ 4) ≤ ε →
      Triker g b := by
  refine ⟨window p, window_compact, window_sub, threshold ?_⟩
  intro ε he pe
  -- Do not distribute Ev across the window hypotheses.
  refine ev_forall.mpr fun g => ev_forall.mpr fun b => ev_imp.mpr fun lg =>
    ev_imp.mpr fun lb => ev_imp.mpr fun cg => ev_imp.mpr fun cb =>
    ev_imp.mpr fun hg => ev_imp.mpr fun hb => ev_imp.mpr fun h => ?_
  have cg₀ : IsCd 1 g₀ := hr.cg.of_le (by decide)
  have cb₀ : IsCd 1 b₀ := hr.cb.of_le (by decide)
  have pf := of_reference hp hr
  refine Setup.triker (δ := 0) ⟨hp, Cost.zero, cb, fun i =>
    ⟨_, _, pf.basis,
      (mild_zero pf (tight_cv hp hr.loop_g cg₀ lg cg he pe hg i) ?_).inflate Cost.zero (zero_scroll _),
      (tight_cv hp hr.loop_b cb₀ lb cb he pe hb i).soft_zero
        (cb.mono fun h => h.recenter _)⟩⟩
  have grad := critical_grad hp hr.loop_g cg₀ lg cg
    (he.down (.of_le (.of_forall (integral_nonneg fun _ => by positivity)) h))
  exact grad.congr (lg.mono fun h x _ => by rw [h.scroll_mul])

theorem proved : DZAPI where
  near {α p} hp {g b} hg hb h := by
    refine (Runs.setup ⟨hp, cg2 hg, cg2 hb, ?_⟩).triker
    intro i
    obtain ⟨_, _, hr, cv, cw⟩ := h i
    exact ⟨_, _, _, of_reference hp hr, Converge.ascoli hg cv,
      zero_scroll _, Converge.ascoli hb cw⟩
  rough hp _ _ hr := by
    apply threshold
    intro ε he _
    simp only [ev_forall, ev_imp]
    intro g h b δ m hg hb hd hm d e
    exact ((ref_runs hp hr he hg hb).rough he hd hm d e).triker
  critical hp _ _ hr := DZ.critical hp hr

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Cap.DZ.proved

end

/-! ## Weighted API -/

omit [NormedSpace ℝ E] in
theorem near_iff (z : Hy E) (a : E) : Near (𝓝 a) z ↔ ‖z - a‖ ≺ 1 := by
  rw [Near, Metric.tendsto_nhds]
  constructor
  · intro h
    refine Little.strict ?_ (.of_forall one_ne_zero)
    intro C hc
    simpa [Ev, dist_eq_norm] using (h C hc).mono (fun _ h => h.le)
  · intro h C hc
    simpa [Ev, dist_eq_norm] using h.lt_mul hc

theorem canonical_limit (hg : Good g₀) (cv : Converge 1 g₀ g) (x : T) :
    Near (𝓝 (canonical g₀ x)) (canonical g x) := by
  by_cases hx : x = 0
  · simp [hx, Near]
  have hd : Near (𝓝 (grad g₀ x)) (grad g x) :=
    tendsto_pi_nhds.mpr fun i => (cv.pd_right i (m := 0) (by decide)).eval hx tendsto_const_nhds
  have cj : Near (𝓝 (rj1 g₀ x)) (rj1 g x) :=
    Tendsto.prodMk_nhds (cv.eval hx tendsto_const_nhds)
      (tendsto_const_nhds.smul hd)
  have cc : ContDiffAt ℝ 0 chr (rj1 g₀ x) :=
    chr_cd contDiffAt_id (det_ne_of_good hg hx)
  simp_rw [canonical, puncture_eq _ hx]
  exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    (cc.continuousAt.tendsto.comp cj))

theorem b_converge {j : Hy ℤ} (cb : b ≲g[cdGauge 2] 1)
    (hb : ∀ x : Hy T, ‖b x - block g w x‖ ≺ 1) (hg : Good g₀)
    (cv : Converge 1 g₀ (scroll j g))
    (cw : ∀ x, ‖scroll j w x - w₀ x‖ ≺ 1) :
    Converge 1 (block g₀ w₀) (scroll j b) := by
  refine Converge.ascoli cb fun x => (near_iff ..).mp ?_
  have bn : Near (𝓝 (block g₀ w₀ x)) (scroll j (block g w) x) := by
    simp_rw [← block_scroll, block_eq, Pi.add_apply, Pi.smul_apply, Function.comp_apply]
    exact Tendsto.add (canonical_limit hg cv x) (tendsto_const_nhds.smul
      (WDZ.pack.continuous.tendsto _ |>.comp ((near_iff ..).mpr (cw x))))
  have dn : Near (𝓝 0) (scroll j b x - scroll j (block g w) x) :=
    (near_iff ..).mpr (by simp_rw [sub_zero]; exact hb _)
  simpa [Near] using! Tendsto.add dn bn

theorem wnear_runs [Tube.API] (cg : g ≲g[cdGauge 2] 1) (cw : w ≲g[cdGauge 2] 1)
    (cb : b ≲g[cdGauge 2] 1) (h : WDZ.Modeled g w)
    (hb : ∀ x : Hy T, ‖b x - block g w x‖ ≺ 1) :
    Runs 1 g w (tilt (-w) b) := by
  refine ⟨zero_lt_one, cg2 cg, ?_, fun i => ?_⟩
  · filter_upwards [cg2 cw, cg2 cb] with j cw cb
    exact tilt_isCd cw.neg cb
  obtain ⟨g₀, w₀, hr, hg, hw⟩ := h (i*1)
  have cv := Converge.ascoli cg hg
  have cvb := b_converge cb hb hr.robust.good cv hw
  have cvw := Converge.ascoli cw hw
  refine ⟨_, _, _, of_model zero_lt_one hr, cv, cvw.lower, fun x hx => ?_⟩
  exact (cvb x hx).add ((cvw x hx).post
    (show ContDiffAt ℝ 1 (fun t => WDZ.pack (-t)) _ from by fun_prop))

theorem cbnd {f : T → E} (h : (cdGauge 2).mem f) : f ≲g[cdGauge 2] 1 := by
  obtain ⟨C, hc⟩ := h
  exact (EvValid.bound_iff (.of_forall (cdGauge_valid _))).mpr
    ⟨C+1, by linarith [CdBall.nonneg hc], .of_forall (CdBall.mono hc (by simp))⟩

variable [Tube.API]

theorem wexact (cg : (cdGauge 3).mem g₀) (cw : (cdGauge 2).mem w₀)
    (hr : Robust g₀) (h : WDZ.Modeled g₀ w₀) :
    Runs 1 g₀ w₀ (natural g₀ w₀) :=
  wnear_runs (cbnd (reduce cg (by decide))) (cbnd cw) (cbnd (block_mem hr cg cw)) h
    (fun _ => by
      simp only [sub_self]
      simpa using ((near_iff 0 (0 : Block)).mp tendsto_const_nhds))

/-- Weighted rough kernel exclusion. -/
theorem wrough (cg : (cdGauge 3).mem g₀) (cw : (cdGauge 2).mem w₀)
    (hr : Robust g₀) (h : WDZ.Modeled g₀ w₀) :
    ∃ ε > 0, ∀ ⦃e : Tensor⦄ ⦃δ m : ℝ⦄,
      cdGauge 0 e δ → cdGauge 1 e m → δ ≤ ε → δ * m ≤ ε →
      Trivial (g₀+e) w₀ (block g₀ w₀) := by
  apply threshold
  intro ε he _
  simp only [ev_forall, ev_imp]
  intro e δ m hd hm d em
  exact ((wexact cg cw hr h).rough he hd hm d em).wtriker

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ
