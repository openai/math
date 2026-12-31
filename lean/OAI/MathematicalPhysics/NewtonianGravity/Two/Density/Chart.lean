module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Density.Dense
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Filter Frm Pair Submodule
open scoped Topology FrameCache

/-! ### Augmentation -/

open Module (finrank)
local instance : FiniteDimensional ℝ Frm := inferInstance

@[expose] public section

/-- Extra directions, for adjusting determinants. -/
def scalar : Pair →L[ℝ] Frm :=
  let L : ℝ →L[ℝ] End := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 1
  ContinuousLinearMap.prod 0 (L.prodMap L)

/-- Independent scalings (near identity). -/
def dilate (s : Pair) : Frm :=
  neutral + scalar s

theorem scalar_apply (s : Pair) :
    scalar s = (0, s.1 • (1 : End), s.2 • (1 : End)) := rfl

theorem dilate_zero : dilate 0 = neutral := by
  rw [dilate, map_zero, add_zero]

theorem dilate_cancel {s : Pair} (hs : ‖s‖ < 1) (hg : (dilate s).Good) : s = 0 := by
  have h {x : ℝ} (hx : ‖x‖ < 1) (h : ((1 : End) + x • (1 : End)).det = 1) : x = 0 := by
    rw [Real.norm_eq_abs, abs_lt] at hx
    have e : (1 + x) ^ 2 = 1 := by
      simpa only [add_smul, one_smul, h, det_one, mul_one] using (det_smul 1 (1 + x)).symm
    rcases sq_eq_one_iff.mp e with hh | hh
    · exact add_eq_left.mp hh
    · linarith only [hx.1, hh]
  rw [Prod.norm_def, max_lt_iff] at hs
  exact Prod.ext (h hs.1 hg.1) (h hs.2 hg.2)

end

lemma dim_plane : finrank ℝ Pair = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

lemma dim_mat : finrank ℝ End = 4 := by
  rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap, dim_plane]

lemma dim_frame : finrank ℝ Frm = 10 := by
  rw [Module.finrank_prod, dim_plane, Module.finrank_prod, dim_mat]

lemma dim_scalar : finrank ℝ scalar.range = 2 := by
  refine (LinearMap.finrank_range_of_inj (f := scalar.toLinearMap) ?_).trans dim_plane
  intro x y eq
  have inj := smul_left_injective ℝ (one_ne_zero (α := End))
  exact Prod.ext (inj (congrArg (fun z : Frm => z.2.1) eq))
    (inj (congrArg (fun z : Frm => z.2.2) eq))

/-! ### Escape from a proper subspace -/

lemma conjug_normal (A B : End) (z : Pair) :
    conjug (normal (adj B)) (z, A, A) = (z, A, B * A * adj B) := by
  rw [conjug_apply]
  change (adj 1 (z + A 0), adj 1 * (A * 1), adj (adj B) * (A * adj B)) = _
  rw [adj_one, adj_adj, map_zero, add_zero, mul_one, one_mul, mul_assoc]
  rfl

lemma split_trace (A : End) :
    ∃ X a, tr X = 0 ∧ A = X + (a : ℝ) • (1 : End) := by
  refine ⟨A - (tr A / 2) • (1 : End), _, ?_, (sub_add_cancel _ _).symm⟩
  rw [map_sub, map_smul, tr_one, smul_eq_mul, div_mul_cancel₀ _ (by norm_num), sub_self]

/-- We can arrange for a conjugated diagonal response to escape. -/
lemma escape {V : Submodule ℝ Frm} (hv : V ≠ ⊤) (hs : scalar.range ≤ V) :
    ∃ (g : Frm) (z : Pair) (X : End), g.Good ∧ tr X = 0 ∧ conjug g (z, X, X) ∉ V := by
  by_contra! h
  have diag (z : Pair) {X : End} (hx : tr X = 0) : (z, X, X) ∈ V := by
    rw [← conjug_neutral (z, X, X)]
    exact h _ _ _ good_neutral hx
  have pure {X : End} (hx : tr X = 0) : (0, 0, X) ∈ V := by
    refine gen_trace_zero (fun X => (0, 0, X) ∈ V) ?_ ?_ hx
    · intro a b ha hb
      simpa only [Prod.mk_add_mk, add_zero] using V.add_mem ha hb
    · intro B A hb ha
      have hg := good_normal ((det_adj _).trans hb)
      simpa only [conjug_normal, Prod.mk_sub_mk, sub_self] using
        V.sub_mem (h _ 0 _ hg ha) (diag 0 ha)
  apply hv
  apply top_unique
  rintro ⟨z, A, B⟩ -
  obtain ⟨X, a, hx, rfl⟩ := split_trace A
  obtain ⟨Y, b, hy, rfl⟩ := split_trace B
  have diff : tr (Y - X) = 0 := by rw [map_sub, hx, hy, sub_self]
  have hsc : scalar (a, b) ∈ V := hs ⟨_, rfl⟩
  simpa only [scalar_apply, Prod.mk_add_mk, add_zero, add_sub_cancel] using
    V.add_mem (V.add_mem (diag z hx) (pure diff)) hsc

variable {S : Station} {σs : ℕ → ℝ} (R : Input S σs)
variable {V : Submodule ℝ Frm}

/-! ### Strings -/

variable {k : ℕ}

@[expose] public section

abbrev Dials (k : ℕ) := Fin k → ℝ
abbrev Linkage (k : ℕ) := Dials k → Shape

/-- Nominal binding (the wind formula on the axis through zero). -/
def nominal (S : Station) (d : ℝ) : ℝ := Wind.wb S.par (d, 0) 0

/-- Add a dial leading on to a new shape. -/
def step (S : Station) (G : Linkage k) (f : Shape) : Linkage (k + 1) :=
  fun d y =>
    let b := nominal S (d 0)
    f (y.1, b, y.2.2) ⊚ G (Fin.tail d) (y.1, y.2.1, b)

/-- Strings built from available shapes. -/
inductive Built (S : Station) (σs : ℕ → ℝ) : ∀ {k}, Linkage k → Prop
  | start {f : Shape} (hf : Available S σs f) : Built S σs (k := 0) (fun _ => f)
  | extend {k : ℕ} {G : Linkage k} {f : Shape} (hG : Built S σs G) (hf : Available S σs f) :
      Built S σs (step S G f)

theorem nominal_zero (S : Station) : nominal S 0 = 0 :=
  Wind.wb_zero S.par 0

theorem step_zero (S : Station) (G : Linkage k) (f : Shape) :
    step S G f 0 = join (G 0) f := by
  funext z
  simp only [step, Pi.zero_apply, nominal_zero]
  rfl

end

variable {G : Linkage k}

include R in
public theorem Built.available (h : Built S σs G) : Available S σs (G 0) := by
  induction h with
  | start hf => exact hf
  | extend _ hf ih => rw [step_zero]; exact ih.join hf R.good

/-! ### Dial columns -/

/-- Attainable velocity (no need to specify particular coordinate dials). -/
def Column (G : Linkage k) (v : Frm) : Prop :=
  ∃ p : ℝ → Dials k, p 0 = 0 ∧ DifferentiableAt ℝ p 0 ∧
    Drift (fun t => G (p t) (1, 0)) v

lemma Column.step_of (f : Shape) (v : Frm) {e : ℝ → ℝ} {p : ℝ → Dials k}
    (ez : e 0 = 0) (ed : DifferentiableAt ℝ e 0) (pz : p 0 = 0)
    (pd : DifferentiableAt ℝ p 0)
    (d : Drift (fun t =>
      f (1, nominal S (e t), 0) ⊚ G (p t) (1, 0, nominal S (e t))) v) :
    Column (step S G f) v := by
  refine ⟨fun t => Fin.cons (e t) (p t), ?_, ?_, ?_⟩
  · simp only [ez, pz]
    funext i
    cases i using Fin.cases <;> rfl
  · apply differentiableAt_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact ed
    | succ i => simpa only [Fin.cons_succ] using differentiableAt_pi.mp pd i
  · simp only [step, Fin.tail_cons, Fin.cons_zero]
    exact d

lemma Column.kept {v : Frm} (h : Column G v) (S : Station) (f : Shape) :
    Column (step S G f) v := by
  obtain ⟨p, pz, pd, d⟩ := h
  apply Column.step_of f v (e := fun _ => 0) rfl (differentiableAt_const _) pz pd
  rw [nominal_zero]
  exact d.const_after _

public theorem nominal_deriv (hs : S.Good) :
    ∃ κ ≠ 0, HasDerivAt (nominal S) κ 0 := by
  have reg := hs.par_pos.regular_zero
  have df := ((Wind.contDiffAt_factor (x := (0 : ℝ)) (a := id)
    contDiffAt_const contDiffAt_id contDiffAt_const reg).differentiableAt one_ne_zero).hasDerivAt
  have d := (hasDerivAt_id' (0 : ℝ)).mul df
  simp only [one_mul, zero_mul, add_zero] at d
  refine ⟨_, reg.factor_pos.ne', ?_⟩
  unfold nominal Wind.wb
  simp only [zero_mul]
  exact d

lemma Column.fresh (hs : S.Good) {f : Shape} {v : Frm}
    (d : Drift (fun t => f (1, t, 0) ⊚ G 0 (1, 0, t)) v) :
    Column (step S G f) v := by
  obtain ⟨κ, ne, dκ⟩ := nominal_deriv hs
  let e (t : ℝ) := t / κ
  have ez : e 0 = 0 := zero_div _
  have ed : HasDerivAt e (1 / κ) 0 := (hasDerivAt_id' (0 : ℝ)).div_const κ
  apply Column.step_of f v ez ed.differentiableAt (p := fun _ => 0) rfl (differentiableAt_const _)
  have nz : nominal S (e 0) = 0 := by rw [ez, nominal_zero]
  have nd := dκ.comp_of_eq 0 ed ez.symm
  rw [mul_one_div_cancel ne] at nd
  have hd := HasDerivAt.scomp_of_eq 0 d nd nz.symm
  rw [one_smul] at hd
  rw [Drift, nz]
  exact hd

def space (G : Linkage k) : Submodule ℝ Frm :=
  scalar.range ⊔ span ℝ {v | Column G v}

lemma space_step (S : Station) (G : Linkage k) (f : Shape) :
    space G ≤ space (step S G f) :=
  sup_le_sup le_rfl (span_mono (fun _ hv => Column.kept hv S f))

/-! ### Growing rank -/

/-- We can hit an arbitrary neighborhood while spanning V. -/
def Coverage (S : Station) (σs : ℕ → ℝ) (k : ℕ) (V : Submodule ℝ Frm) : Prop :=
  ∀ (g : Frm), g.Good → ∀ {P : Frm → Prop}, (∀ᶠ y in 𝓝 g, P y) →
    ∃ G : Linkage k, Built S σs G ∧ P (G 0 (1, 0)) ∧ V ≤ space G

include R

/-- One more column, by steering the base-point to enable a fresh velocity. -/
lemma Coverage.step_up (cov : Coverage S σs k V) (hv : V ≠ ⊤) (hs : scalar.range ≤ V) :
    ∃ v ∉ V, Coverage S σs (k + 1) (V ⊔ ℝ ∙ v) := by
  obtain ⟨g, z, X, hg, hx, he⟩ := escape hv hs
  have ev : ∀ᶠ y in 𝓝 g, conjug y (z, X, X) ∉ V :=
    (continuous_conjug _).continuousAt.tendsto.eventually
      (V.closed_of_finiteDimensional.isOpen_compl.mem_nhds he)
  obtain ⟨G, hG, avoid, hV⟩ := cov g hg ev
  obtain ⟨f, v, hf, -, d, notin⟩ := R.fresh (hG.available R) hx avoid
  refine ⟨v, notin, ?_⟩

  -- Arbitrary target via suffix: does not affect body velocity.
  intro p good P hp
  obtain ⟨h, hh, hit⟩ := R.suffix p good _
    (hf.base.after (hG.available R).base) hp
  refine ⟨_, hG.extend (hf.join hh R.good), ?_, ?_⟩
  · rw [step_zero, join, join, after_assoc]
    exact hit
  · refine sup_le (hV.trans (space_step ..))
      ((span_singleton_le_iff_mem ..).mpr (mem_sup_right (subset_span ?_)))
    refine Column.fresh R.good ?_
    simp only [join, after_assoc]
    exact d.const_after _

lemma Input.coverage (hk : k ≤ 8) :
    ∃ V : Submodule ℝ Frm, scalar.range ≤ V ∧ finrank ℝ V = 2 + k ∧ Coverage S σs k V := by
  induction k with
  | zero =>
    refine ⟨_, le_rfl, dim_scalar, ?_⟩
    intro g good P hp
    obtain ⟨f, hf, hit⟩ := R.hit g good hp
    exact ⟨_, .start hf, hit, le_sup_left⟩
  | succ k ih =>
    obtain ⟨V, hs, dim, cov⟩ := ih (Nat.le_of_succ_le hk)
    have hv : V ≠ ⊤ := by
      intro h
      rw [h, finrank_top, dim_frame] at dim
      omega
    obtain ⟨v, h, cov'⟩ := cov.step_up R hv hs
    exact ⟨_, hs.trans le_sup_left, by rw [finrank_sup_span_singleton h, dim, add_assoc], cov'⟩

lemma Input.full : Coverage S σs 8 ⊤ := by
  obtain ⟨V, _, dim, cov⟩ := R.coverage le_rfl
  rwa [← eq_top_of_finrank_eq (dim.trans dim_frame.symm)]

omit R

/-! ### Rank in implicit-function form -/

/-- Map augmented by scalings. -/
@[expose] public def augmented (G : Linkage k) (v : Dials k × Pair) : Frm :=
  G v.1 (1, 0) ⊚ dilate v.2

/-- Criterion: differentiability supplied at use site. -/
@[expose] public def Rank (G : Linkage k) : Prop :=
  ∀ {D : (Dials k × Pair) →L[ℝ] Frm}, HasFDerivAt (augmented G) D 0 → D.IsInvertible

lemma covers_space {D} (hd : HasFDerivAt (augmented G) D 0) :
    space G ≤ D.range.comap (carry (G 0 (1, 0))).toLinearMap := by
  refine sup_le ?_ (span_le.mpr ?_)
  · rintro _ ⟨s, rfl⟩
    have dd : HasFDerivAt dilate scalar 0 := scalar.hasFDerivAt.const_add neutral
    have d := (hasFDeriv_after (G 0 (1, 0)) _).comp 0 dd
    have d' := hd.comp (f := ContinuousLinearMap.inr ℝ (Dials k) Pair) 0
      (ContinuousLinearMap.hasFDerivAt _)
    exact ⟨(0, s), DFunLike.congr_fun (d'.unique d) s⟩
  · rintro _ ⟨p, pz, pd, d⟩
    have dp := hd.comp_hasDerivAt_of_eq 0
      (pd.hasDerivAt.prodMk (hasDerivAt_const _ (0 : Pair))) (Prod.ext pz.symm rfl)
    simp only [Function.comp_def, augmented, dilate_zero, after_neutral] at dp
    rw [Drift, pz] at d
    exact ⟨_, dp.unique d⟩

lemma rank_full {G : Linkage 8} (good : (G 0 (1, 0)).Good) (full : ⊤ ≤ space G) :
    Rank G := by
  intro D hd
  have surj : Function.Surjective D.toLinearMap := by
    intro y
    obtain ⟨x, rfl⟩ := good.carry_invertible.surjective y
    exact covers_space hd (full (mem_top (x := x)))
  have dim : finrank ℝ (Dials 8 × Pair) = finrank ℝ Frm := by
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, dim_plane, dim_frame]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj
  exact ⟨(LinearEquiv.ofBijective _ ⟨inj, surj⟩).toContinuousLinearEquiv, rfl⟩

include R in
/-- Eight effective dials, hitting an arbitrary neighborhood in the frame group. -/
public theorem Input.eight (g : Frm) (hg : g.Good)
    {P : Frm → Prop} (hp : ∀ᶠ y in 𝓝 g, P y) :
    ∃ G : Linkage 8, Built S σs G ∧ P (G 0 (1, 0)) ∧ Rank G := by
  obtain ⟨G, hG, hP, full⟩ := R.full g hg hp
  exact ⟨G, hG, hP, rank_full (hG.available R).base full⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Cross Wind Filter
open scoped Topology ContDiff FastNormed Pair PortCache FrameCache
open Function (uncurry)

variable {S : Station} {σs : ℕ → ℝ}

/-! ### Regularity, symplecticity and transmission -/

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

structure Licensed (α : ℝ) (F : P → Cross 3) (w : P → ℝ)
    (τ : P × Port 3 → ℝ) (z : P × Port 3) : Prop where
  symp : (F z.1).SympAt α z.2
  planar : (F z.1).PlanarAt z.2
  transit : (F z.1).transit z.2 = w z.1 * τ z
  nonzero : τ z ≠ 0
  cont : ContinuousAt τ z

/-- General join invariant; does not concern genuine wind mesh yet. -/
structure Blend (σs : ℕ → ℝ) (z : P × Port 3)
    (F' : ℕ → P → Cross 3) (F : P → Cross 3) (w : P → ℝ) : Prop where
  conv : CConv ∞ atTop z (fun n => uncurry (F' n)) (uncurry F)
  licensed : ∃ τ : ℕ → P × Port 3 → ℝ,
    ∀ᶠ y in atTop ×ˢ 𝓝 z, Licensed (σs y.1) (F' y.1) w (τ y.1) y.2

section
variable {F' G' : ℕ → P → Cross 3} {F G : P → Cross 3}
  {z : P × Port 3} {w v : P → ℝ}

theorem Shadow.blend {j} (h : Shadow S σs j atTop z F' F) :
    Blend σs z F' F (fun _ => 1) := by
  refine ⟨h.conv, fun n x => (F' n x.1).transit x.2, ?_⟩
  filter_upwards [h.genuine, (h.conv.crossTransit (k' := ∞) (by simp)).eventually_contDiffAt]
    with _ hr hd
  have hp := hr.passes
  exact ⟨hp.sympAt, hp.planarAt, (one_mul _).symm, hp.transit_ne, hd.continuousAt⟩

theorem Blend.param [FiniteDimensional ℝ Q] {x : Q × Port 3} {a : Q → P}
    (h : Blend σs (a x.1, x.2) F' F w) (ha : ContDiff ℝ ∞ a) :
    Blend σs x (fun n => F' n ∘ a) (F ∘ a) (w ∘ a) := by
  obtain ⟨τ, lic⟩ := h.licensed
  let b (y : Q × Port 3) := (a y.1, y.2)
  have hb : ContDiff ℝ ∞ b := (ha.comp contDiff_fst).prodMk contDiff_snd
  have cv := cConv_fixed (x := x) (l := (atTop : Filter ℕ))
    (.of_forall fun _ => hb.contDiffAt)
  refine ⟨(cv.post h.conv :), fun n => τ n ∘ b, ?_⟩
  filter_upwards [(tendsto_fst.prodMk cv.tendsto).eventually lic] with y hy
  exact ⟨hy.symp, hy.planar, hy.transit, hy.nonzero, hy.cont.comp hb.continuous.continuousAt⟩

omit [NormedSpace ℝ P] in
theorem Licensed.join {α : ℝ} {p η} {τ ρ}
    (hf : Licensed α F w τ (linkLFam F G p η z))
    (hg : Licensed α G v ρ (linkRFam F G p η z))
    (hl : ContinuousAt (linkLFam F G p η) z)
    (hr : ContinuousAt (linkRFam F G p η) z)
    (hq : ContinuousAt (ratioFam F G p η) z)
    (reg : (F z.1).RegularAt (G z.1) (p z.1) (η z.1) z.2) :
    Licensed α (joinFam F G p η) (fun u => ((η u).1 * (η u).2) * (w u * v u))
      (fun y => ratioFam F G p η y *
        (τ (linkLFam F G p η y) * ρ (linkRFam F G p η y))) z := by
  refine ⟨reg.sympAt hf.symp hg.symp, ?_, ?_, ?_, ?_⟩
  · exact hf.planar.via hg.planar hf.symp.diff.continuousAt reg.diff.continuousAt
  · refine (reg.transit hf.symp.diff hg.symp.diff).trans ?_
    refine (congrArg (_ * ·) (congrArg₂ (· * ·) hf.transit hg.transit)).trans ?_
    change (_ * (ratioFam F G p η z)) *
      ((w z.1 * τ _) * (v z.1 * ρ _)) = _
    ac_rfl
  · exact mul_ne_zero reg.ratio_pos.ne' (mul_ne_zero hf.nonzero hg.nonzero)
  · exact (hq.mul ((hf.cont.comp hl).mul (hg.cont.comp hr)) :)

theorem Blend.join [FiniteDimensional ℝ P] {p : Pair} {η : P → Pair}
    (hf : Blend σs (toLeft z 0) F' F w)
    (hg : Blend σs (toRight F z 0) G' G v)
    (hp : Pos p) (hd : ContDiff ℝ ∞ η) (hz : η z.1 = 0) :
    Blend σs z
      (fun n => joinFam (F' n) (G' n) (fun _ => p) η)
      (joinFam F G (fun _ => p) η)
      (fun u => ((η u).1 * (η u).2) * (w u * v u)) := by
  have c := joinConv (by simp) hf.conv hg.conv (cConv_const tendsto_const_nhds)
    (cConv_fixed (.of_forall fun _ => hd.contDiffAt)) hp hz
  obtain ⟨τ, hl⟩ := hf.licensed
  obtain ⟨ρ, hr⟩ := hg.licensed
  let p₀ (_ : P) := p
  refine ⟨c.join, fun n y => ratioFam (F' n) (G' n) p₀ η y *
    (τ n (linkLFam (F' n) (G' n) p₀ η y) * ρ n (linkRFam (F' n) (G' n) p₀ η y)), ?_⟩
  filter_upwards [(tendsto_fst.prodMk c.tendsto_left).eventually hl,
    (tendsto_fst.prodMk c.tendsto_right).eventually hr,
    c.left.eventually_contDiffAt, c.right.eventually_contDiffAt,
    (c.ratio (j := ∞) (by simp)).eventually_contDiffAt, c.regular]
    with y hy hz l r q reg
  exact hy.join hz l.continuousAt r.continuousAt q.continuousAt reg

end

/-! ### Wind knobs and mesh -/

variable {k : ℕ}

abbrev Knobs (k : ℕ) := Fin k → Pair

def axis (e : Dials k) : Knobs k :=
  fun i => (e i, 0)

def weight (η : Knobs k) : ℝ :=
  ∏ i, (η i).1 * (η i).2

def grid (k : ℕ) : Set (Knobs k) :=
  {η | ∀ i, IsMesh (η i)}

theorem smooth_axis : ContDiff ℝ ∞ (axis (k := k)) :=
  contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).prodMk contDiff_const

theorem weight_empty (η : Knobs 0) : weight η = 1 :=
  Fin.prod_univ_zero _

theorem weight_step (η : Knobs (k + 1)) :
    weight η = ((η 0).1 * (η 0).2) * weight (Fin.tail η) :=
  Fin.prod_univ_succ _

theorem smooth_tail : ContDiff ℝ ∞ (fun η : Fin (k + 1) → P => Fin.tail η) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ P i.succ

theorem grid_tail :
    Tendsto (fun η => Fin.tail η) (𝓝[grid (k + 1)] 0) (𝓝[grid k] 0) :=
  (smooth_tail.continuous.continuousWithinAt).tendsto_nhdsWithin (fun _ h i => h i.succ)

abbrev Panel (k : ℕ) := Knobs k × ℝ → Cross 3

/-- Restrict to fixed knobs. -/
def slice (F : Panel k) (η : Knobs k) : ℝ → Cross 3 :=
  fun u => F (η, u)

/-! ### Chart construction -/

/-- Interpolating families for a linkage. -/
structure Chart (S : Station) (σs : ℕ → ℝ) (G : Linkage k) (x : Center 3)
    (F' : ℕ → Panel k) (F : Panel k) : Prop where
  blend : Blend σs ((0, 1), x, 0) F' F (fun z => weight z.1)
  affine : Affine (fun z => F (axis z.1, z.2)) (fun w => G w.1.1 (w.1.2, w.2)) ((0, 1), x, 0)
  shadow : Shadow S (fun i => σs i.1) (fun i => (S.setup (σs i.1) 0).spin)
    (atTop ×ˢ 𝓝[grid k] 0) (1, x, 0) (fun i => slice (F' i.1) i.2) (slice F 0)

theorem Available.chart {f : Shape} (h : Available S σs f) (x : Center 3) :
    ∃ F' F, Chart S σs (k := 0) (fun _ => f) x F' F := by
  obtain ⟨F', F, sh, a⟩ := h.shadow x
  refine ⟨fun n z => F' n z.2, fun z => F z.2, ?_, ?_, sh.reindex tendsto_fst⟩
  · simp only [weight_empty]
    exact (sh.blend.param (x := (((0 : Knobs 0), 1), x, 0)) contDiff_snd :)
  · exact (a.param (z := (((0 : Dials 0), 1), x, 0)) continuousAt_snd :)

namespace Chart

def append (S : Station) (F : Panel k) (H : ℝ → Cross 3) : Panel (k + 1) :=
  fun z => (F (Fin.tail z.1, z.2)).join (H z.2) S.par (z.1 0)

theorem append_axis (S : Station) (F : Panel k) (H : ℝ → Cross 3) (e : Dials (k + 1)) (u : ℝ) :
    append S F H (axis e, u) =
      (F (axis (Fin.tail e), u)).dial (H u) (nominal S (e 0)) :=
  join_const _ _ _ _ rfl

theorem slice_append (S : Station) (F : Panel k) (H : ℝ → Cross 3) :
    slice (append S F H) 0 = fun u => (slice F 0 u).dial (H u) 0 :=
  funext fun _ => join_zero _ _ S.par

variable {G : Linkage k} {x : Center 3} {F' : ℕ → Panel k} {F : Panel k}
    (h : Chart S σs G x F' F) (good : S.Good)
    {H' : ℕ → ℝ → Cross 3} {H : ℝ → Cross 3}
    (sh : LetterShadow S σs (1, (F (0, 1) (x, 0)).1, 0) H' H)

include h good

theorem affine_append {f : Shape} (a : Affine H f (1, (F (0, 1) (x, 0)).1, 0)) :
    Affine (fun z => append S F H (axis z.1, z.2))
      (fun w => step S G f w.1.1 (w.1.2, w.2)) ((0, 1), x, 0) := by
  simp only [append_axis]
  let u : Dials (k + 1) × ℝ := (0, 1)
  have tail : ContinuousAt (fun z => Fin.tail z.1) u :=
    smooth_tail.continuous.continuousAt.comp continuousAt_fst
  have left := h.affine.param (z := (u, x, 0)) (tail.prodMk continuousAt_snd)
  have right := a.param (z := (u, (F (0, 1) (x, 0)).1, 0)) continuousAt_snd
  obtain ⟨_, _, d⟩ := nominal_deriv good
  have cb : ContinuousAt (fun z => nominal S (z.1 0)) u :=
    d.continuousAt.tendsto.comp (((continuous_apply 0).comp continuous_fst).tendsto u)
  refine (left.dial right ?_ cb (nominal_zero _) :)
  have lim := (smooth_axis.continuous.continuousAt.comp tail).prodMk continuousAt_snd
  have cs := (lim.tendsto.comp (continuous_fst.tendsto (u, x, (0 : Pair)))).prodMk_nhds
    continuousAt_snd
  exact (h.blend.conv.contDiffAt.continuousAt.tendsto.comp cs :)

include sh in
theorem extend {f : Shape} (a : Affine H f (1, (F (0, 1) (x, 0)).1, 0)) :
    Chart S σs (step S G f) x (fun n => append S (F' n) (H' n)) (append S F H) := by
  refine ⟨?_, h.affine_append good a, ?_⟩
  · let u : Knobs (k + 1) × ℝ := (0, 1)
    have left := h.blend.param (x := (u, x, 0))
      ((smooth_tail.comp contDiff_fst).prodMk contDiff_snd)
    have right := sh.blend.param (x := (u, (F (0, 1) (x, 0)).1, 0)) contDiff_snd
    have both := left.join (z := (u, x, 0)) right good.par_pos
      ((contDiff_apply ℝ Pair 0).comp contDiff_fst) rfl
    simp only [Function.comp_def, mul_one] at both
    simp only [weight_step]
    exact both
  · rw [slice_append]
    let l := (atTop : Filter ℕ) ×ˢ 𝓝[grid (k + 1)] 0
    have lim : Tendsto (fun i => i.2 0) l (𝓝 0) :=
      ((continuous_apply _).continuousWithinAt.tendsto).comp tendsto_snd
    refine ((h.shadow.reindex (tendsto_fst.prodMk (grid_tail.comp tendsto_snd))).join
      (sh.reindex tendsto_fst) good lim ?_ :)
    have ev : ∀ᶠ i in l, i.2 ∈ grid (k + 1) := tendsto_snd.eventually eventually_mem_nhdsWithin
    exact ev.mono fun _ hi => hi 0

end Chart

/-- Every built linkage has an interpolating chart near any specified center. -/
theorem Built.chart {G : Linkage k} (h : Built S σs G) (good : S.Good) (x : Center 3) :
    ∃ F' F, Chart S σs G x F' F := by
  induction h with
  | start hf => exact hf.chart x
  | extend _ hf ih =>
    obtain ⟨F', F, c⟩ := ih
    obtain ⟨_, _, sh, a⟩ := hf.shadow (F (0, 1) (x, 0)).1
    exact ⟨_, _, c.extend good sh a⟩

/-! ### The curve containing the positive wind mesh -/

def curve (e : Dials k) : Knobs k :=
  fun i => (e i, e i ^ (3 / 2 : ℝ))

theorem curve_zero : curve (0 : Dials k) = 0 :=
  funext fun _ => Prod.ext rfl (Real.zero_rpow (by norm_num))

theorem smooth_curve : ContDiff ℝ 1 (curve (k := k)) := by
  have pw := Real.contDiff_rpow_const_of_le (n := 1) (p := 3 / 2) (by norm_num)
  rw [Nat.cast_one] at pw
  exact contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).prodMk (pw.comp (contDiff_apply ℝ ℝ i))

theorem tangent : ∃ D : Dials k →L[ℝ] Knobs k,
    HasFDerivAt curve D 0 ∧ HasFDerivAt axis D 0 := by
  have d := Real.hasDerivAt_rpow_const (x := 0) (p := 3 / 2) (.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num), mul_zero] at d
  let π (i : Fin k) : Dials k →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have q := ((hasDerivAt_id' (0 : ℝ)).prodMk d).hasFDerivAt
  have q' := ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ (0 : ℝ))).hasFDerivAt
  refine ⟨_, (hasFDerivAt_pi.mpr (fun i => q.comp (0 : Dials k) (π i).hasFDerivAt) :), ?_⟩
  exact (hasFDerivAt_pi.mpr (fun i => q'.comp (0 : Dials k) (π i).hasFDerivAt) :)

/-! ### Calibration -/

open Frm

/-- Dial-to-output map with wind parameters along curve. -/
abbrev Shot (k : ℕ) := ℝ × Frm × Dials k → Frm

def shoot (F : Panel k) : Shot k :=
  fun z => (slice F (curve z.2.2) z.1).push z.2.1 0

/-- Extra scaling directions after undoing a frame. -/
def pad (r : Frm) (z : Frm × Pair) : Frm :=
  z.1 ⊚ r.undo ⊚ dilate z.2

theorem smooth_pad (r : Frm) : ContDiff ℝ 1 (pad r) :=
  smooth_after.comp ((smooth_after.comp (contDiff_fst.prodMk contDiff_const)).prodMk
    (contDiff_const.add (scalar.contDiff.comp contDiff_snd)))

/-- Strict bounds in `Frm.ballSet`. -/
def Inside (R : ℝ) (p : Frm) : Prop :=
  ‖p.1‖ < R ∧ ‖p.2‖ < 2

/-- A limiting solution, nondegenerate both in input frame and in dials
(after augmentation). -/
structure Calibration (R : ℝ) (r q : Frm) (J' : ℕ → Shot k) (J : Shot k) : Prop where
  good : r.Good
  inside : Inside R r
  hit : J (1, r, 0) = q
  conv : CConv 1 atTop (1, r, 0) J' J
  iff : ∀ᶠ z in atTop ×ˢ 𝓝 (1, r, 0), (J' z.1 z.2).Good ↔ z.2.2.1.Good
  input : (fderiv ℝ (fun p => J (1, p, 0)) r).IsInvertible
  dial : (fderiv ℝ (fun z : Dials k × Pair => pad r (J (1, r, z.1), z.2)) 0).IsInvertible

namespace Chart

def fire (F : Panel k) (z : ℝ × Frm × Knobs k) : Frm :=
  (F (z.2.2, z.1)).push z.2.1 0

theorem shoot_zero (F : Panel k) (u : ℝ) (p : Frm) :
    shoot F (u, p, 0) = fire F (u, p, 0) := by
  simp only [shoot, curve_zero]
  rfl

variable {G : Linkage k} {r : Frm} {F' : ℕ → Panel k} {F : Panel k}
    (h : Chart S σs G (r.1, 0) F' F)

include h

theorem fire_conv : CConv 1 atTop (1, r, 0) (fun n => fire (F' n)) (fire F) := by
  have i := cConv_id (l := (atTop : Filter ℕ)) (k := 1)
    (x := ((1 : ℝ), r, (0 : Knobs k)))
  exact (h.blend.conv.crossPush (i.snd.snd.prodMk i.fst) i.snd.fst cConv_zero (by decide) :)

theorem shoot_conv : CConv 1 atTop (1, r, 0) (fun n => shoot (F' n)) (shoot F) := by
  have d : ContDiff ℝ 1 (fun z : ℝ × Frm × Dials k => (z.1, z.2.1, curve z.2.2)) :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk (smooth_curve.comp contDiff_snd.snd))
  have cv := h.fire_conv
  rw [← curve_zero] at cv
  exact ((cConv_fixed (x := (1, r, 0)) (.of_forall fun _ => d.contDiffAt)).post cv :)

theorem shoot_good (sm : SmallSpin σs) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (1, r, 0), (shoot (F' z.1) z.2).Good ↔ z.2.2.1.Good := by
  obtain ⟨τ, ev⟩ := h.blend.licensed
  have lim : Tendsto (fun z : ℝ × Frm × Dials k => ((curve z.2.2, z.1), z.2.1.pt 0))
      (𝓝 (1, r, 0)) (𝓝 ((0, 1), r.pt 0)) := by
    rw [← curve_zero]
    exact (((smooth_curve.continuous.comp continuous_snd.snd).prodMk continuous_fst).prodMk
      ((continuous_snd.fst.fst.prodMk continuous_const).prodMk continuous_const)).tendsto _
  filter_upwards [(tendsto_fst.prodMk (lim.comp tendsto_snd)).eventually ev] with z hz
  have good := (hz.symp.diag (sm.pos _).ne' hz.planar rfl).2
  suffices ∀ {A B : FrmLin}, A.Good → ((A * B).Good ↔ B.Good) from this good
  intro A B hA
  refine ⟨fun hAB => ?_, hA.mul⟩
  simpa only [← mul_assoc, hA.adj_mul, one_mul] using hA.adj.mul hAB

/-- Limiting action on axis. -/
theorem fire_axis :
    ∀ᶠ z in 𝓝 (r, 0), fire F (1, z.1, axis z.2) = G z.2 (1, 0) ⊚ z.1 := by
  let l := 𝓝 (r, (0 : Dials k))
  have d : Tendsto Prod.snd l (𝓝 0) := continuousAt_snd
  have port : Tendsto (fun z => z.1.pt 0) l (𝓝 (r.pt 0)) :=
    (continuousAt_fst.fst.prodMk continuousAt_const).prodMk continuousAt_const
  have param := ((smooth_axis.continuous.tendsto 0).comp d).prodMk_nhds
    (tendsto_const_nhds (x := (1 : ℝ)))
  filter_upwards [((d.prodMk_nhds tendsto_const_nhds).prodMk_nhds port).eventually
      h.affine.eventually_nhds,
    (param.prodMk_nhds port).eventually h.blend.conv.eventually] with z eq cv
  have df := cv.contDiffAt.differentiableAt (by simp)
  exact push_affine
    (df.comp (f := fun y => ((axis z.2, 1), y)) (z.1.pt 0)
      ((differentiableAt_const _).prodMk differentiableAt_id) :)
    (affine_center (G := fun w : Dials k × ℝ => F (axis w.1, w.2))
      (f := fun w => G w.1.1 (w.1.2, w.2)) eq :)

theorem shoot_base :
    ∀ᶠ p in 𝓝 r, shoot F (1, p, 0) = G 0 (1, 0) ⊚ p := by
  simp only [shoot_zero]
  exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.fire_axis

theorem dial_rank (hr : r.Good) (rank : Rank G) :
    (fderiv ℝ (fun z : Dials k × Pair => pad r (shoot F (1, r, z.1), z.2)) 0).IsInvertible := by
  let test (y : Knobs k × Pair) := pad r (fire F (1, r, y.1), y.2)
  have d₀ : DifferentiableAt ℝ (fun y : Knobs k × Pair => ((1 : ℝ), r, y.1)) 0 :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_fst)
  have df := (h.fire_conv.contDiffAt.differentiableAt one_ne_zero).comp
    (f := fun y : Knobs k × Pair => ((1 : ℝ), r, y.1)) 0 d₀
  have dt : DifferentiableAt ℝ test 0 :=
    ((smooth_pad r).differentiable one_ne_zero _).comp 0
      (df.prodMk differentiableAt_snd)
  obtain ⟨D, dc, da⟩ := tangent (k := k)
  have p := dt.hasFDerivAt.comp (f := Prod.map axis id) 0
    (da.prodMap (0 : Dials k × Pair) (hasFDerivAt_id _))
  have dz : HasFDerivAt test (fderiv ℝ test 0) (Prod.map curve id 0) := by
    rw [show Prod.map (curve (k := k)) (id : Pair → Pair) 0 = 0 from Prod.ext curve_zero rfl]
    exact dt.hasFDerivAt
  have q := dz.comp 0 (dc.prodMap (0 : Dials k × Pair) (hasFDerivAt_id _))
  change (fderiv ℝ (test ∘ Prod.map curve id) 0).IsInvertible
  rw [q.fderiv]
  refine rank (p.congr_of_eventuallyEq ?_)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds continuousAt_fst).eventually h.fire_axis]
    with z e
  simp only [Function.comp, test, Prod.map, id, pad, augmented]
  rw [e, after_assoc (G _ _) r, hr.after_undo, after_neutral]

end Chart

variable {R : ℝ} {q : Frm}

theorem Inside.eventually (h : Inside R q) :
    ∀ᶠ p in 𝓝 q, Inside R p :=
  (continuousAt_fst.norm.eventually (gt_mem_nhds h.1)).and
    (continuousAt_snd.norm.eventually (gt_mem_nhds h.2))

theorem Inside.neutral (hr : 0 < R) : Inside R neutral := by
  rw [Inside, Frm.neutral, norm_zero, norm_one]
  exact ⟨hr, by norm_num⟩

theorem Inside.mem (h : Inside R q) (good : q.Good) : q ∈ ballSet R 2 :=
  ⟨good, h.1.le, h.2.le⟩

/-- Calibration for any target with an interior input frame. -/
theorem Input.calibrate (h : Input S σs) (hR : 0 < R) (hq : q.Good) :
    ∃ (r : Frm) (G : Linkage 8) (F' : ℕ → Panel 8) (F : Panel 8),
      Chart S σs G (r.1, 0) F' F ∧
      Calibration R r q (fun n => shoot (F' n)) (shoot F) := by
  have lim := Filter.Tendsto.frmAfter (continuous_undo.tendsto q) (tendsto_const_nhds (x := q))
  rw [hq.undo_after] at lim
  obtain ⟨G, b, inside, rank⟩ := h.eight q hq (lim.eventually (Inside.neutral hR).eventually)
  let g := G 0 (1, 0)
  let r := g.undo ⊚ q
  have hg : g.Good := (b.available h).base
  have hr : r.Good := hg.undo.after hq
  obtain ⟨F', F, c⟩ := b.chart h.good (r.1, 0)
  refine ⟨r, G, F', F, c, hr, inside, ?_, c.shoot_conv, c.shoot_good h.small, ?_,
    c.dial_rank hr rank⟩
  · refine c.shoot_base.self_of_nhds.trans ?_
    change g ⊚ (g.undo ⊚ q) = q
    rw [← after_assoc, hg.after_undo, neutral_after]
  · rw [((hasFDeriv_after g r).congr_of_eventuallyEq c.shoot_base).fderiv]
    exact hg.carry_invertible

/-! ### Mesh rounding -/

variable {a : ℝ}

/-- Reference dial vector; the factor 1/2 simplifies constants in estimates. -/
def middle (a : ℝ) : Dials 8 :=
  fun _ => a / 2

theorem middle_limit : Tendsto middle (𝓝 0) (𝓝 0) :=
  tendsto_pi_nhds.mpr fun _ => by
    simpa only [middle, Pi.zero_apply, id, zero_div] using
      (continuous_id.tendsto (0 : ℝ)).div_const 2

def snap (e : Dials 8) : Dials 8 :=
  fun i => (rounded (e i)).1

theorem weight_const (ha : 0 < a) :
    weight (curve (fun _ : Fin 8 => a)) = a ^ 20 := by
  simp only [weight, curve, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : a * a ^ (3 / 2 : ℝ) = a ^ (1 + 3 / 2 : ℝ) := by rw [Real.rpow_add ha, Real.rpow_one]
  rw [e, ← Real.rpow_mul_natCast ha.le, ← Real.rpow_natCast]
  norm_num

theorem weight_mono {e d : Dials k} (he : 0 ≤ e) (h : e ≤ d) :
    weight (curve e) ≤ weight (curve d) :=
  Finset.prod_le_prod₀ (fun i _ => mul_nonneg (he i) (Real.rpow_nonneg (he i) _)) fun i _ =>
    mul_le_mul (h i) (Real.rpow_le_rpow (he i) (h i) (by norm_num))
      (Real.rpow_nonneg (he i) _) ((he i).trans (h i))

def floorWeight : ℝ := (1 / 4) ^ 20

theorem floorWeight_pos : 0 < floorWeight := by unfold floorWeight; positivity

def RightWeight (a : ℝ) (η : Knobs 8) : Prop :=
  weight η ∈ Set.Icc (floorWeight * a ^ 20) (a ^ 20)

theorem rightWeight_curve (ha : 0 < a) {e : Dials 8} (he : dist e (middle a) ≤ a / 4) :
    RightWeight a (curve e) := by
  have b (i) : (1 / 4) * a ≤ e i ∧ e i ≤ a := by
    have h : |e i - a / 2| ≤ a / 4 := (dist_le_pi_dist _ _ i).trans he
    rw [abs_le] at h
    constructor <;> linarith only [ha, h]
  have lo : 0 < (1 / 4) * a := by positivity
  constructor
  · rw [floorWeight, ← mul_pow, ← weight_const lo]
    exact weight_mono (fun _ => lo.le) fun i => (b i).1
  · rw [← weight_const ha]
    exact weight_mono (fun i => lo.le.trans (b i).1) fun i => (b i).2

theorem snap_grid {e : Dials 8} (he : ∀ i, 0 < e i) :
    curve (snap e) ∈ grid 8 := by
  intro i
  have m := rounded_mesh (he i)
  simp only [curve, snap, ← m.snd_eq]
  exact m

theorem eventually_round_cost {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ (5 / 2 : ℝ) < c * a := by
  have p : Tendsto (fun a : ℝ => a ^ (3 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    nth_rw 2 [← Real.zero_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)]
    exact (continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).tendsto 0
  filter_upwards [self_mem_nhdsWithin, p.mono_left nhdsWithin_le_nhds (gt_mem_nhds hc)]
    with a (ha : 0 < a) h
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add ha, Real.rpow_one]
  exact mul_lt_mul_of_pos_right h ha

/-- Rounding near prescribed positive settings gives the right attenuation. -/
theorem snap_success :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ e, dist e (middle a) ≤ 1 / 8 * a →
      dist (snap e) e ≤ a ^ (5 / 2 : ℝ) ∧
      curve (snap e) ∈ grid 8 ∧ RightWeight a (curve (snap e)) := by
  filter_upwards [self_mem_nhdsWithin, eventually_round_cost (show (0 : ℝ) < 1 / 8 by norm_num)]
    with a (ha : 0 < a) h e he
  have b (i) : 0 < e i ∧ e i ≤ a := by
    have h : |e i - a / 2| ≤ 1 / 8 * a := (dist_le_pi_dist _ _ i).trans he
    rw [abs_le] at h
    constructor <;> linarith only [ha, h]
  have ds : dist (snap e) e ≤ a ^ (5 / 2 : ℝ) :=
    (dist_pi_le_iff (Real.rpow_nonneg ha.le _)).mpr fun i =>
      (rounded_est (b i).1).1.trans (Real.rpow_le_rpow (b i).1.le (b i).2 (by norm_num))
  refine ⟨ds, snap_grid (fun i => (b i).1), rightWeight_curve ha ?_⟩
  calc
    _ ≤ 1 / 8 * a + 1 / 8 * a :=
      (dist_triangle _ e _).trans (add_le_add (ds.trans h.le) he)
    _ = _ := by ring

/-! ### Compactness and costs -/

variable {ι X : Type*} [TopologicalSpace X]

theorem eventual_compact {K : Set X} (hc : IsCompact K) {l : Filter ι}
    {P : ι → X → Prop} (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  have ev : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z.1 z.2 := hc.mem_prod_nhdsSet_of_forall h
  exact ev.curry.mono fun _ hi => hi.self_of_nhdsSet

/-- A table of costs indexed by spin index and derivative order. -/
abbrev Costs := ℕ → ℕ → ℝ

theorem costs_exist [LocallyCompactSpace X] {x : X}
    {P : ℕ → X → ℕ → ℝ → Prop}
    (h : ∀ᶠ z in atTop ×ˢ 𝓝 x, ∀ j, ∀ᶠ w in atTop ×ˢ 𝓝 z.2, P z.1 w.2 j w.1) :
    ∃ κ : Costs, ∀ᶠ z in atTop ×ˢ 𝓝 x, ∀ j, ∀ B ≥ κ z.1 j, P z.1 z.2 j B := by
  obtain ⟨a, ha, _, hb, near⟩ := eventually_prod_iff.mp h
  obtain ⟨K, ⟨hk, hc⟩, sub⟩ := (compact_basis_nhds x).mem_iff.mp hb
  have aux (n j : ℕ) : ∃ C, ∀ B ≥ C, ∀ y ∈ K, a n → P n y j B := by
    apply eventually_atTop.mp
    refine eventual_compact hc ?_
    intro y hy
    by_cases hn : a n
    · exact (near hn (sub hy) j).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hn h).elim
  choose κ hκ using aux
  refine ⟨κ, eventually_prod_iff.mpr ⟨_, ha, (· ∈ K), hk, ?_⟩⟩
  exact fun {_} hn {_} hy j B hB => hκ _ j B hB _ hy hn

theorem RightWeight.bounds {η} (h : RightWeight a η) {B t : ℝ}
    (lo : B⁻¹ ≤ floorWeight * |t|) (hi : |t| ≤ B) :
    |weight η * t| ∈ Set.Icc (B⁻¹ * a ^ 20) (B * a ^ 20) := by
  have hw : 0 ≤ weight η := (mul_nonneg floorWeight_pos.le (by positivity)).trans h.1
  rw [abs_mul, abs_of_nonneg hw]
  constructor
  · calc
      _ ≤ floorWeight * |t| * a ^ 20 := mul_le_mul_of_nonneg_right lo (by positivity)
      _ = floorWeight * a ^ 20 * |t| := mul_right_comm ..
      _ ≤ _ := mul_le_mul_of_nonneg_right h.1 (abs_nonneg _)
  · rw [mul_comm B]
    exact mul_le_mul h.2 hi (abs_nonneg _) (by positivity)

theorem local_bounds {t : X → ℝ} {x : X} (h : ContinuousAt t x) (ne : t x ≠ 0) :
    ∀ᶠ w in atTop ×ˢ 𝓝 x, w.1⁻¹ ≤ floorWeight * |t w.2| ∧ |t w.2| ≤ w.1 := by
  obtain ⟨C, hC⟩ := exists_gt |t x|
  have lim := h.abs.tendsto.comp (@tendsto_snd _ _ (atTop : Filter ℝ) _)
  filter_upwards [(tendsto_inv_atTop_zero.comp tendsto_fst).eventually_lt
      (tendsto_const_nhds.mul lim) (mul_pos floorWeight_pos (abs_pos.mpr ne)),
    lim.eventually (gt_mem_nhds hC), tendsto_fst.eventually (eventually_ge_atTop C)]
    with w lo hi hw
  exact ⟨lo.le, le_trans (le_of_lt hi) hw⟩

theorem around {x : X} {l : Filter ι} {P : ι × X → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 z.2, P (z.1, y) := by
  obtain ⟨_, ha, _, hb, h⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr ⟨_, ha, _, hb.eventually_nhds,
    fun {_} hi {_} hy => hy.mono fun _ hy => h hi hy⟩

theorem local_slice_bound {F : Panel k} {z : Knobs k × ℝ × Port 3}
    (h : CAt ∞ (fun x => slice F x.1 x.2.1 x.2.2) z) (j : ℕ) :
    ∀ᶠ w in atTop ×ˢ 𝓝 z, CBound j (uncurry (slice F w.2.1)) w.2.2 w.1 := by
  obtain ⟨B, _, bd⟩ := (cConv_param h tendsto_id).eventually_bound j (WithTop.coe_le_coe.mpr le_top)
  rw [← nhds_prod_eq] at bd
  filter_upwards [tendsto_snd.eventually bd, tendsto_fst.eventually (eventually_ge_atTop B)]
    with w hw hB
  exact ⟨hw.contDiffAt, fun j hj => (hw.bound j hj).trans hB⟩

def Reserve (F : ℝ → Cross 3) (z : ℝ × Port 3) (a : ℝ) (j : ℕ) (B : ℝ) : Prop :=
  CBound j (uncurry F) z B ∧ |(F z.1).transit z.2| ∈ Set.Icc (B⁻¹ * a ^ 20) (B * a ^ 20)

variable {G : Linkage 8} {x : Center 3} {F' : ℕ → Panel 8} {F : Panel 8}

theorem Chart.costs (h : Chart S σs G x F' F) :
    ∃ κ : Costs, ∀ᶠ z in atTop ×ˢ 𝓝 (0, 1, x, 0), ∀ j, ∀ B ≥ κ z.1 j,
      ∀ a, RightWeight a z.2.1 → Reserve (slice (F' z.1) z.2.1) z.2.2 a j B := by
  let s (z : Knobs 8 × ℝ × Port 3) := ((z.1, z.2.1), z.2.2)
  have d : ContDiff ℝ ∞ s :=
    (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  obtain ⟨τ, lic⟩ := h.blend.licensed
  have lim := d.continuous.tendsto (0, 1, x, 0)
  refine costs_exist (P := fun n (y : Knobs 8 × ℝ × Port 3) j B =>
    ∀ a, RightWeight a y.1 → Reserve (slice (F' n) y.1) y.2 a j B) ?_
  filter_upwards [around ((tendsto_fst.prodMk (lim.comp tendsto_snd)).eventually
    (lic.and h.blend.conv.eventually_contDiffAt))] with z hz j
  have l := hz.self_of_nhds.1
  have cont : ContinuousAt (τ z.1 ∘ s) z.2 :=
    l.cont.comp (x := z.2) (f := s) d.continuous.continuousAt
  have bd := local_slice_bound (F := F' z.1) (hz.mono fun y hy => hy.2.comp y d.contDiffAt) j
  filter_upwards [local_bounds cont l.nonzero, bd, tendsto_snd.eventually hz] with w hw bw nw a ha
  refine ⟨bw, ?_⟩
  exact (congrArg abs nw.1.transit).symm ▸ ha.bounds hw.1 hw.2

/-! ### Output on shrinking balls -/

open Metric

variable {l : Filter ι} {δ : ι → ℝ}

lemma shrinking {Y : Type*} [PseudoMetricSpace Y] {z : ι → Y} {y : Y}
    (hz : Tendsto z l (𝓝 y)) (hd : Tendsto δ l (𝓝 0))
    {A : Set Y} (ha : A ∈ 𝓝 y) :
    ∀ᶠ i in l, closedBall (z i) (δ i) ⊆ A := by
  obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp ha
  have lt : 0 + dist y y < ε := by simpa only [dist_self, add_zero] using he
  filter_upwards [(hd.add (hz.dist tendsto_const_nhds)).eventually (gt_mem_nhds lt)]
    with i hi using (closedBall_subset_ball' hi).trans sub

/-- Payload besides the actual targeting. -/
structure Supply (T : Setup) (cost : ℕ → ℝ) (δ a : ℝ)
    (z : ℝ × Port 3) (F : ℝ → Cross 3) : Prop where
  scaled : T.Scaled F (𝓝ˢ (closedBall z δ))
  reserve : ∀ y ∈ closedBall z δ, ∀ j, ∀ B ≥ cost j, Reserve F y a j B

theorem Chart.supply (h : Chart S σs G x F' F)
    {n : ι → ℕ} {η : ι → Knobs 8} {z : ι → ℝ × Port 3} {a : ι → ℝ} {κ : ι → Costs}
    (hn : Tendsto n l atTop) (he : Tendsto η l (𝓝 0))
    (hz : Tendsto z l (𝓝 (1, x, 0))) (hd : Tendsto δ l (𝓝 0))
    (mesh : ∀ᶠ i in l, η i ∈ grid 8)
    (wt : ∀ᶠ i in l, RightWeight (a i) (η i))
    (cost : Tendsto κ l atTop) :
    ∀ᶠ i in l,
      Supply (S.setup (σs (n i)) R) (κ i (n i)) (δ i) (a i) (z i) (slice (F' (n i)) (η i)) := by
  obtain ⟨s, hs, ev⟩ := h.shadow.patch_nhds
  have real := (hn.prodMk (tendsto_nhdsWithin_iff.mpr ⟨he, mesh⟩)).eventually ev
  obtain ⟨C, hC⟩ := h.costs
  obtain ⟨_, ha, _, hb, ok⟩ := eventually_prod_iff.mp hC
  rw [nhds_prod_eq] at hb
  obtain ⟨_, hb₁, _, hb₂, b⟩ := eventually_prod_iff.mp hb
  filter_upwards [real, shrinking hz hd hs, wt, cost.eventually (eventually_ge_atTop C),
    hn.eventually ha, he.eventually hb₁, shrinking hz hd hb₂]
    with i gen sub wt big n_ok e_ok z_ok
  refine ⟨gen.mono (nhdsSet_mono sub), fun y hy j B hB => ?_⟩
  exact ok n_ok (b e_ok (z_ok hy)) j B ((big _ _).trans hB) _ wt

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density
