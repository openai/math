module

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweeps.SweepConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Coefficients for the axisymmetric solver

We develop the sweep in material coordinate `Y = z + a`; thus `w`, its
velocity, satisfies `adv w a = -w`. On the exterior assume good control
of the outgoing speed. Even in the core, this forces closeness to p on
scale p+Ω. We exploit this below using a boost (observe in a frame
traveling at speed -Ω).

We also perform a temporary solve on a relaxed tile, and develop
the exterior geometry of the characteristics.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.AxialSweep

open AsymptoticField TrigonometricField InverseSweeps HarmonicTransfer.Frame Set Filter Topology
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

/-! ## Raw solve

Inverting axial transport in given material coordinates.
The material change of variables does not in general respect the tile
frequency cap — in particular, time derivatives can be very large.
Here we work **temporarily** on a tile with the same domain and
frequency cap relaxed in non-axial directions.
-/

section

/-- Pass to a smaller set of cap directions (relax derivative constraints). -/
structure Flex (b : Tile X) where
  c : Tile X
  same : c.dom = b.dom
  smaller : c.cap ⊆ b.cap

namespace Flex
variable (e : Flex b)

def push : TrigonometricField b →ₐ[𝓡] TrigonometricField e.c :=
  AlgHom.ofLinearMap
    (((TrigonometricField.restrict e.same.subset e.smaller).restrictScalars 𝓡).toLinearMap)
    rfl (fun _ _ => rfl)

theorem push_apply (f) {x} (h : x ∈ e.c.dom) : e.push f x = f x :=
  restrict_apply e.same.subset e.smaller _ h

@[simp] theorem norm_push (f) : ‖e.push f‖ = ‖f‖ :=
  (norm_restrict_le e.same.subset e.smaller f).antisymm (TrigonometricField.norm_le fun _ hx =>
    (congrArg norm (e.push_apply _ (e.same.symm.subset hx))).symm.trans_le
      (TrigonometricField.norm_apply_le ..))

theorem injective : Function.Injective e.push :=
  (injective_iff_map_eq_zero _).mpr fun _ h => by rw [← norm_eq_zero, ← e.norm_push, h, norm_zero]

theorem pd_push (v) (f) : pd v (e.push f) = e.push (pd v f) :=
  pd_restrict e.same.subset e.smaller f v

variable [Frame X]

theorem dz_push (f) : dz (e.push f) = e.push (dz f) := e.pd_push ..

theorem adv_push (w f) : adv (e.push w) (e.push f) = e.push (adv w f) := by
  rw [adv_eq, adv_eq, dz_push, dt, pd_push, map_add, map_mul]

theorem pre {f} : TrigonometricField.Silent (e.push f) ↔ TrigonometricField.Silent f :=
  ⟨fun h _ hx he => (e.push_apply _ (e.same.symm.subset hx)).symm.trans
    (h _ (e.same.symm.subset hx) he),
   fun h _ hx he => (e.push_apply _ hx).trans (h _ (e.same.subset hx) he)⟩

end Flex

variable [Frame X]

/-- Allow shifts of the z coordinate by a (real, axial derivative norm < 1),
by imposing an extra constraint on cap directions. Include the constraint on
time component too, to allow adjusting the time coordinate for integration. -/
def loosen (a : TrigonometricField b) : Flex b where
  c := { b with
    cap := b.cap ∩ {v | ‖pd v a‖ ≤ ‖K‖⁻¹ ∧ ‖t v‖ * ‖dt a‖ ≤ ‖K‖⁻¹}
    cap_mem := by
      let := b.finite
      let L : X →ₗ[𝓡] TrigonometricField b := {
        toFun := fun v => pd v a
        map_add' := fun _ _ => pd_add_dir ..
        map_smul' := fun _ _ => pd_smul_dir .. }
      have h : Continuous (fun v => max ‖L v‖ (‖t v‖ * ‖dt a‖)) :=
        L.continuous_of_finiteDimensional.norm.max (t.continuous.norm.mul continuous_const)
      refine inter_mem b.cap_mem ?_
      have hp : max ‖L 0‖ (‖t (0 : X)‖ * ‖dt a‖) < ‖K‖⁻¹ := by simp; trop
      exact (h.continuousAt.eventually (gt_mem_nhds hp)).mono fun _ he => max_le_iff.mp he.le
    step := fun _ _ hx hv => b.step hx hv.1 }
  same := rfl
  smaller := inter_subset_left

theorem loose_shift {a : TrigonometricField b} (ha : star a = a) : Shift ((loosen a).push a) :=
  ⟨show (loosen a).push (star a) = _ from congrArg _ ha,
    fun v hv => by rw [Flex.pd_push, Flex.norm_push]; exact hv.2.1⟩

section
variable [Panel b]

theorem loose_axial {a : TrigonometricField b} (hj : ‖dz a‖ < 1) : Axial (loosen a).c where
  line hx := Panel.step_ez_mem (b := b) hx
  cap {v s} hv hs := by
    refine ⟨add_ez_cap hv.1 hs, ?_, ?_⟩
    · rw [pd_add_dir, pd_smul_dir, ← dz]
      trop [hj, hv.2.1, hs]
    · simpa using hv.2.2

variable (b) in
def timeAxis : Axis b where
  coord := t
  dir := et
  span := timeTile.dom
  coord_dir := by simp
  ordConnected := Time.ordConnected
  bounded := ⟨_, fun _ => Time.norm_le⟩
  coord_mem _ hx := Panel.t_dom (b := b) hx
  dom _ hx _ hs := Panel.setT_dom (b := b) hx hs
  cap _ hv _ hs := Panel.setT_cap hv (by trop [Panel.t_cap hv, hs])

def clock (a : TrigonometricField b) : Axis (loosen a).c :=
  { timeAxis b with
    coord := t
    dir := et
    cap v hv s hs := by
      refine ⟨(timeAxis b).cap hv.1 hs, ?_, ?_⟩
      · rw [pd_add_dir, pd_smul_dir, ← dt]
        trop [hv.2.1, hv.2.2, hs]
      · simp
        trop [hv.2.2, hs] }
end

/-- Same label and parameters as x. -/
def Related (a : TrigonometricField b) (x y : X) : Prop :=
  move a y = setT (move a x) (t y)

def Blank (g : TrigonometricField b) : Prop := ∀ x ∈ b.dom, t x ≤ Time.start → g x = 0

structure Raw (a w : TrigonometricField b) : Prop where
  solve {f} : TrigonometricField.Silent f → ∃ g, TrigonometricField.Silent g ∧ adv w g = f
  point {g} (hg : Blank g) {x} (hx : x ∈ b.dom) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y ∈ b.dom, t y ≤ t x → Related a x y → ‖adv w g y‖ ≤ M) :
    ‖g x‖ ≤ ‖emissionTimescale‖ * M

theorem blank {g : TrigonometricField b} (h : TrigonometricField.Silent g) : Blank g :=
  fun x hx he => h x hx (early_start.mono he)

theorem Raw.bound {a w g : TrigonometricField b} (h : Raw a w) (hg : TrigonometricField.Silent g) :
    ‖g‖ ≤ ‖emissionTimescale‖ * ‖adv w g‖ :=
  TrigonometricField.norm_le fun _ hx => h.point (blank hg) hx (norm_nonneg _)
    (fun _ _ _ _ => TrigonometricField.norm_apply_le ..)

/-! Raw solve at zero speed, then transfer by a shift. -/

theorem move_zero (x) : move (0 : TrigonometricField b) x = x := by simp [move]

variable {a w : TrigonometricField b}

private theorem raw_zero [Panel b] (a : TrigonometricField b) :
    Raw (0 : TrigonometricField (loosen a).c) 0 where
  solve {f} hf := by
    let r := clock a
    refine ⟨r.prim Time.start f, ?_, ?_⟩
    · intro x hx he
      rw [r.prim_apply Time.start_mem _ hx]
      have hk := r.ordConnected.uIcc_subset (show Time.start ∈ r.span from Time.start_mem)
        (r.coord_mem hx)
      have hz : EqOn (fun s => f (r.set x s)) (fun _ => 0) (uIcc Time.start (t x)) := by
        refine fun s hs => hf _ (r.set_mem hx (hk hs)) ?_
        change Early (r.coord _)
        rw [r.coord_set]
        exact (le_max_iff.mp hs.2).elim early_start.mono he.mono
      simpa using! intervalIntegral_congr hz
    · rw [adv_eq, zero_mul, add_zero]
      exact r.pd_prim Time.start_mem f
  point {g} hg {x} hx {M} hM h := by
    rcases le_total (t x) Time.start with he | he
    · rw [hg x hx he, norm_zero]; positivity
    let r := clock a
    have hk := r.ordConnected.uIcc_subset (show Time.start ∈ r.span from Time.start_mem)
      (r.coord_mem hx)
    have m (s) (hs : s ∈ uIcc Time.start (r.coord x)) :
        ‖pd r.dir g (r.set x s)‖ ≤ M := by
      specialize h _ (r.set_mem hx (hk hs))
      have es : t (r.set x s) = s := r.coord_set ..
      rw [Related, move_zero, move_zero, es, adv_eq, zero_mul, add_zero] at h
      rw [uIcc_of_le (show Time.start ≤ r.coord x from he)] at hs
      exact h hs.2 rfl
    have e := ((r.ni_set g hx).mono hk).norm_sub_le' (fun _ hs =>
      (r.hasDerivAt_set g hx (hk hs)).hasDerivWithinAt) m
    rw [r.set_coord, hg _ (r.set_mem hx Time.start_mem)
      (show t (r.set x Time.start) = _ from r.coord_set ..).le, sub_zero] at e
    have ht : r.coord x ∈ timeTile.dom := r.coord_mem hx
    trop [e, hM, Time.norm_le ht, Time.norm_start]

private theorem raw_shift [Axial b] (hz : Raw (0 : TrigonometricField b) 0)
    (ha : Shift a) (hj : ‖dz a‖ < 1) (hw : adv w a = -w) : Raw a w := by
  obtain ⟨d, h⟩ := ha.inverse hj
  have ha0 : adv w a = h.forth.act 0 - w := by rw [hw, map_zero, zero_sub]
  constructor
  · intro f hf
    obtain ⟨g, hg, e⟩ := hz.solve (h.back.pre_act hf)
    refine ⟨_, h.forth.pre_act hg, ?_⟩
    rw [h.forth.adv_act ha0, e, h.forth_back_act]
  intro g hg x hx M hM hp
  have blank : Blank (h.back.act g) := fun y hy he =>
    (h.back.app g hy).trans (hg _ (move_mem d hy) (by rwa [t_move]))
  rw [← h.forth_back_act g, h.forth.app _ hx]
  refine hz.point blank (move_mem a hx) hM fun y hy ht hr => ?_
  rw [h.adv_back ha0, h.back.app _ hy]
  refine hp _ (move_mem d hy) (by simpa using ht) ?_
  rw [Related, h.forth_back _ hy, t_move]
  simpa only [Related, move_zero] using hr

end

/-! ## Wide symbols -/

variable [Frame X]

/-- Wide symbol at zero carrier. -/
structure Symbol (f : TrigonometricField b) : Prop where
  time : Rate et (fun _ => ‖Om‖) f
  space : Rate ez (fun x => zRate .wide (z x)) f

/-- Ball of wide symbols. -/
structure Ball (A : ℝ) (f : TrigonometricField b) : Prop extends Symbol f where
  norm_le : ‖f‖ ≤ A

variable {f g : TrigonometricField b}

theorem Symbol.mul (hf : Symbol f) (hg : Symbol g) : Symbol (f * g) :=
  ⟨hf.time.mul hg.time, hf.space.mul hg.space⟩
theorem Symbol.neg (hf : Symbol f) : Symbol (-f) := ⟨hf.time.neg, hf.space.neg⟩
theorem Symbol.add (hf : Symbol f) (hg : Symbol g) : Symbol (f + g) :=
  ⟨hf.time.add hg.time, hf.space.add hg.space⟩
theorem Symbol.sub (hf : Symbol f) (hg : Symbol g) : Symbol (f - g) :=
  ⟨hf.time.sub hg.time, hf.space.sub hg.space⟩

theorem Symbol.static (ht : dt f = 0) (hz : dz f = 0) : Symbol f :=
  ⟨.of_pd_eq_zero (fun _ _ => norm_nonneg _) ht,
    .of_pd_eq_zero (fun _ _ => (zRate_pos ..).le) hz⟩

theorem Symbol.const (r : 𝓒) : Symbol (const r : TrigonometricField b) :=
  .static (pd_const ..) (pd_const ..)
theorem Symbol.one : Symbol (1 : TrigonometricField b) := .const _

variable [Panel b]

lemma rateOm : b.RateOK et (fun _ => ‖Om‖) := Panel.rate_tRate .wide

theorem Symbol.pd (hf : Symbol f) (v : X) : Symbol (pd v f) :=
  ⟨hf.time.pd rateOm _, hf.space.pd (Panel.rate_zRate .wide) _⟩

/-- Normalized direction at fixed boosted coordinate z + Ωt. -/
def boost : X := Om⁻¹ • et + (-1 : 𝓡) • ez

theorem Symbol.dz_le (hf : Symbol f) : ‖dz f‖ ≤ ‖f‖ := by
  refine TrigonometricField.norm_le fun x hx => ?_
  exact (hf.space.rateAt (Panel.rate_zRate .wide) hx).pd.val.trans
    (mul_le_of_le_one_right (norm_nonneg _) (zRate_le .wide _))

theorem Symbol.boost_le (hf : Symbol f) : ‖TrigonometricField.pd boost f‖ ≤ ‖f‖ := by
  have h : ‖dt f‖ ≤ ‖f‖ * ‖Om‖ :=
    TrigonometricField.norm_le fun _ hx => (hf.time.rateAt rateOm hx).pd.val
  rw [boost, pd_add_dir, pd_smul_dir, pd_smul_dir, ← dt, ← dz]
  trop [hf.dz_le, h]

structure UnitPair (f g : TrigonometricField b) : Prop where
  cancel : f * g = 1
  left : Ball 1 f
  right : Ball 1 g

theorem Symbol.inverse (hf : Symbol f) (h : ∀ x ∈ b.dom, ‖f x‖ = 1) :
    UnitPair f (Ring.inverse f) := by
  have hn : ‖f‖ ≤ 1 := TrigonometricField.norm_le fun _ hx => (h _ hx).le
  have hu := isUnit_of_pd zero_lt_one (fun _ hx => (h _ hx).ge)
    (fun _ hv => (pd_bound hv f).trans hn)

  have hm (x) (hx : x ∈ b.dom) (y) (hy : y ∈ b.dom) : ‖f y‖ ≤ ‖f x‖ :=
    by rw [h _ hx, h _ hy]
  exact ⟨Ring.mul_inverse_cancel _ hu, ⟨hf, hn⟩,
    ⟨hf.time.inverse rateOm hu (fun _ hx _ _ => hm _ hx _),
      hf.space.inverse (Panel.rate_zRate .wide) hu (fun _ hx _ _ => hm _ hx _)⟩,
    TrigonometricField.norm_le fun _ hx => by rw [inverse_apply hu, norm_inv, h _ hx, inv_one]⟩

/-! ## Coefficients with the boosted derivative -/

theorem axial_bound {x} (hx : x ∈ b.dom) (f : TrigonometricField b) (s : 𝓡) :
    ‖f x - f (x + s • ez)‖ ≤ ‖s‖ * ‖dz f‖ := by
  simpa using (line_bound f x ez (a := s) (b' := 0) (fun _ _ => Panel.step_ez_mem hx _))

/-- One coordinate of displacement at zero frequency. -/
structure Slide (b : Tile X) where
  a : TrigonometricField b
  real : star a = a
  jac : ‖dz a‖ < 1
  time : Rate et (fun _ => ‖sig‖) a
  space : Rate ez (fun x => zRate .narrow (z x)) a
  transverse : ∀ v ∈ b.cap, t v = 0 → z v = 0 → ‖pd v a‖ ≤ 1

omit [Panel b] in
theorem Slide.symbol (s : Slide b) : Symbol s.a :=
  ⟨s.time.mono (fun _ _ => norm_nonneg _) (fun _ _ => by trop),
    s.space.mono (fun _ _ => (zRate_pos ..).le) (fun _ _ => le_zRate ..)⟩

/-- The axial displacement and approximate speed. -/
structure Surface (b : Tile X) extends Slide b where
  p : TrigonometricField b
  speed : Speed p
  exterior : ∀ x ∈ b.dom, ‖B‖ < ‖z x‖ →
    ‖dt a x + p x‖ < max ‖p x‖ (min ‖Om‖ (‖z x‖ / ‖emissionTimescale‖))

namespace Surface

variable (s : Surface b)

/-- Axial Jacobian of the material coordinate. -/
def J := 1 + dz s.a
def j := Ring.inverse s.J
def w := -(dt s.a * s.j)

def Ω : TrigonometricField b := algebraMap 𝓡 _ Om
def r := s.p + Ω
def ri := Ring.inverse s.r

/-- Speed boost normalized. -/
def n := (s.w + Ω) * s.ri
def h := Ring.inverse s.n

omit [Panel b] in
theorem norm_J (x) : ‖s.J x‖ = 1 := by
  have h : ‖dz s.a x‖ < 1 := (norm_apply_le ..).trans_lt s.jac
  rw [J, TrigonometricField.add_apply, TrigonometricField.one_apply]
  exact (um_add_eq_left (h.trans_eq norm_one.symm)).trans norm_one

theorem Jj : UnitPair s.J s.j :=
  Symbol.inverse (Symbol.one.add (s.symbol.pd _)) (fun _ _ => s.norm_J _)

theorem flow : adv s.w s.a = -s.w := by
  rw [adv_eq, ← add_eq_zero_iff_eq_neg, w]
  have h := s.Jj.cancel; rw [J] at h
  linear_combination -dt s.a * h

theorem symbol_w : Symbol s.w :=
  ((s.symbol.pd _).mul s.Jj.right.toSymbol).neg

section
omit [Panel b]

omit [Frame X] in
theorem pd_Ω (v) : pd v (Ω : TrigonometricField b) = 0 :=
  pd_const _ (Om : 𝓒)

theorem norm_r {x} (hx : x ∈ b.dom) :
    ‖s.r x‖ = max ‖s.p x‖ ‖Om‖ := by
  rw [r, TrigonometricField.add_apply]
  change ‖_ + (Om : 𝓒)‖ = _
  rw [← TrigonometricField.ofReal_cre_apply s.speed.real x, ← map_add,
    norm_algebraMap', norm_algebraMap']
  exact um_add_nonneg (s.speed.nonneg _ hx) (cpowN_pos _).le

theorem unit_r : IsUnit s.r := by
  refine isUnit_of_pd (show 0 < ‖Om‖ by trop)
    (fun x hx => (s.norm_r hx).symm ▸ le_max_right ..) ?_
  intro v hv
  rw [r, map_add, pd_Ω, add_zero]
  trop [s.speed.small v hv]

theorem norm_ri (x) : ‖s.ri x‖ = (‖s.r x‖)⁻¹ := by
  rw [ri, inverse_apply s.unit_r, norm_inv]

theorem dz_r : dz s.r = 0 := by rw [r, map_add, s.speed.dz, pd_Ω, add_zero]
theorem dt_r : dt s.r = 0 := by rw [r, map_add, s.speed.dt, pd_Ω, add_zero]

theorem dz_ri : dz s.ri = 0 := by
  rw [ri, pd_inverse s.unit_r, s.dz_r, mul_zero, neg_zero]
theorem dt_ri : dt s.ri = 0 := by
  rw [ri, pd_inverse s.unit_r, s.dt_r, mul_zero, neg_zero]

theorem r_ri : s.r * s.ri = 1 := Ring.mul_inverse_cancel _ s.unit_r
end

private theorem dt_close {x} (hx : x ∈ b.dom) :
    ‖dt s.a x + s.p x‖ < max ‖s.p x‖ ‖Om‖ := by
  have ext (y) (hy : y ∈ b.dom) (hz : ‖B‖ < ‖z y‖) :=
    (s.exterior y hy hz).trans_le (max_le_max le_rfl (min_le_left ..))
  rcases lt_or_ge ‖B‖ ‖z x‖ with hz | hz
  · exact ext _ hx hz
  have h := ext (setZ x Bs) (Panel.setZ_dom hx) (by rw [z_setZ]; trop)
  rw [setZ, s.speed.add_ez hx] at h
  have c : ‖dz (dt s.a)‖ ≤ ‖sig‖ := by
    rw [pd_comm]
    exact TrigonometricField.norm_le fun _ hy =>
      ((s.time.pd Panel.rate_sig ez).rateAt Panel.rate_sig hy).pd.val.trans
        (mul_le_of_le_one_left (norm_nonneg _) s.jac.le)
  have k := axial_bound hx (dt s.a) (Bs - z x)
  rw [← sub_add_cancel (dt s.a x) (dt s.a (x + (Bs - z x) • ez)), add_assoc]
  trop [k, h, c, hz]

private theorem norm_n {x} (hx : x ∈ b.dom) : ‖s.n x‖ = 1 := by
  let q := (s.w + Ω) * s.J
  have eq : q - s.r = -(dt s.a + s.p) + dz s.a * Ω := by
    dsimp only [q, r, J]
    have h := s.flow
    rw [adv_eq] at h
    linear_combination h
  have lt : ‖q x - s.r x‖ < ‖s.r x‖ := by
    rw [← TrigonometricField.sub_apply, eq, s.norm_r hx,
      TrigonometricField.add_apply, TrigonometricField.mul_apply,
      TrigonometricField.neg_apply, TrigonometricField.add_apply]
    change ‖_ + _ * (Om : 𝓒)‖ < _
    trop [s.dt_close hx, (norm_apply_le (dz s.a) x).trans_lt s.jac]
  have same := um_eq_of_near lt
  dsimp only [q] at same
  rw [TrigonometricField.mul_apply, norm_mul, s.norm_J, mul_one] at same
  rw [n, TrigonometricField.mul_apply, norm_mul, same, s.norm_ri]
  trop [lt]

theorem nh : UnitPair s.n s.h :=
  Symbol.inverse ((s.symbol_w.add (.static (pd_Ω _) (pd_Ω _))).mul
    (.static s.dt_ri s.dz_ri)) (fun _ => s.norm_n)

theorem boosted : (s.w + Ω) * s.h = s.r := by
  have t := s.nh.cancel
  rw [n] at t
  linear_combination s.r * t - (s.w + Ω) * s.h * s.r_ri

/-! ## Raw solve and exterior geometry -/

theorem raw :
    Raw ((loosen s.a).push s.a) ((loosen s.a).push s.w) :=
  letI := loose_axial s.jac
  raw_shift (raw_zero _) (loose_shift s.real) (by rw [Flex.dz_push, Flex.norm_push]; exact s.jac)
    (by rw [Flex.adv_push, s.flow, map_neg])

theorem point {g} (hg : Blank g)
    {x} (hx : x ∈ b.dom) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y ∈ b.dom, t y ≤ t x → Related s.a x y → ‖adv s.w g y‖ ≤ M) :
    ‖g x‖ ≤ ‖emissionTimescale‖ * M := by
  let e := loosen s.a
  rw [← e.push_apply _ hx]
  refine s.raw.point (fun _ hy he => (e.push_apply _ hy).trans (hg _ hy he)) hx hM
    fun y hy ht hr => ?_
  rw [Flex.adv_push, Flex.push_apply _ _ hy]
  refine h _ hy ht ?_
  rwa [Related, move, move, e.push_apply _ hy, e.push_apply _ hx] at hr

private theorem secant {x} (hx : x ∈ b.dom) (a : TrigonometricField b)
    {s} (hs : s ∈ timeTile.dom) (ht : s ≤ t x) :
    ∃ r ∈ timeTile.dom, cre (a x) - cre (a (setT x s)) =
      (t x - s) * cre (dt a (setT x r)) := by
  let c := timeAxis b
  have hs' : s ∈ c.span := hs
  have hi := c.ordConnected.out hs' (c.coord_mem hx)
  obtain ⟨r, hr, e⟩ := ((c.ni_set a hx).cre.mono hi).mvt_Icc ht (fun t ht =>
    cre.hasFDerivAt.comp_hasDerivAt t (c.hasDerivAt_set a hx (hi ht)))
  rw [c.set_coord, mul_comm] at e
  exact ⟨r, hi hr, e⟩

variable {x y : X}

/-- Looking back on a characteristic from x on the exterior: either
axial position has moved very little compared with the distance to
the core, or `p` is large enough to account for such a distance, and
we have moved upstream. -/
theorem follows (hx : x ∈ b.dom) (hy : y ∈ b.dom)
    (ht : t y ≤ t x) (hr : Related s.a x y) (hz : ‖B‖ < ‖z x‖) :
    ‖z y - z x‖ < ‖z x‖ ∨ (‖z x‖ ≤ ‖emissionTimescale‖ * ‖s.p x‖ ∧ z y ≤ z x) := by
  let u := setT x (t y)
  have hd : z y - z x = cre (s.a x) - cre (s.a y) := by
    rw [sub_eq_sub_iff_add_eq_add]
    have e := congrArg z hr
    simpa [move, add_comm] using e
  have e : u + (z y - z x) • ez = y := by
    rw [hd, sub_smul, ← add_sub_assoc, sub_eq_iff_eq_add]
    rw [← move, hr, setT, t_move, move]
    rw [add_right_comm]; rfl

  rcases lt_or_ge ‖z y - z x‖ ‖z x‖ with lt | h
  · exact .inl lt
  right
  -- Compare s.a(x) to s.a(y): first move back in time, then axially.
  let d := z y - z x
  let τ := t x - t y
  obtain ⟨r, hr', e'⟩ := secant hx s.a (Panel.t_dom hy) ht
  have ext := s.exterior _ (Panel.setT_dom hx hr') (by simpa using hz)
  have ep : s.p (setT x r) = s.p x := s.speed.add_et hx (Panel.setT_dom hx hr')
  rw [ep, z_setT, ← norm_cre_eq s.speed.real] at ext
  have hτ : ‖τ‖ ≤ ‖emissionTimescale‖ :=
    um_sub (Time.norm_le (Panel.t_dom hx)) (Time.norm_le (Panel.t_dom hy))
  let l := τ * cre (s.p x)
  have lt : ‖d + l‖ < max ‖d‖ ‖l‖ := by
    have eq : d + l = cre (s.a u - s.a y) + τ * cre (dt s.a (setT x r) + s.p x) := by
      unfold d l τ u; rw [map_sub, map_add, mul_add, ← e', hd]; abel
    have hy' := axial_bound (Panel.setT_dom hx (Panel.t_dom hy)) s.a d
    rw [e] at hy'
    rw [eq]
    apply um_add_lt
    · apply (norm_cre_le _).trans_lt
      trop [h, hy', hz, s.jac]
    · have k := (norm_cre_le _).trans_lt ext
      dsimp only [l]
      trop [h, hz, hτ, k]
  constructor
  · have le : ‖d‖ ≤ ‖l‖ := le_of_not_gt fun h => by
      rw [um_add_eq_left h, max_eq_left h.le] at lt; exact lt.false
    exact (h.trans le).trans ((norm_mul ..).trans_le (mul_le_mul hτ (norm_cre_le _)
      (norm_nonneg _) (norm_nonneg _)))
  · exact le_of_not_gt fun gt => lt.ne (um_add_nonneg (sub_nonneg.mpr gt.le)
      (mul_nonneg (sub_nonneg.mpr ht) (s.speed.nonneg _ hx)))

theorem upstream (hx : x ∈ b.dom) (hy : y ∈ b.dom)
    (ht : t y ≤ t x) (hr : Related s.a x y) (hz : ‖B‖ < ‖z x‖)
    (hneg : z x < 0) : ‖z x‖ ≤ ‖z y‖ ∧ z y < 0 := by
  rcases s.follows hx hy ht hr hz with lt | ⟨-, le⟩
  · constructor
    · exact (um_eq_of_near lt).ge
    · refine lt_of_not_ge fun he => lt.not_ge ?_
      rw [← norm_neg (z x)]
      exact AsymptoticField.norm_mono (neg_nonneg.mpr hneg.le) (by simpa [sub_eq_add_neg])
  · refine ⟨?_, le.trans_lt hneg⟩
    simpa using AsymptoticField.norm_mono (neg_nonneg.mpr hneg.le) (neg_le_neg le)

/-- Either positive speed gain or the whole earlier characteristic
stayed in a region of at least as much axial gain. -/
theorem dichotomy (hx : x ∈ b.dom) :
    1 ≤ ‖s.p x‖ * zRate .wide (z x) ∨
    ∀ y ∈ b.dom, t y ≤ t x → Related s.a x y → zRate .wide (z y) ≤ zRate .wide (z x) := by
  rcases lt_or_ge (zRate .wide (z x)) 1 with hr | hr
  swap
  · exact .inr fun _ _ _ _ => (min_le_left _ _).trans hr
  have hz : ‖B‖ < ‖z x‖ := lt_of_not_ge fun h => hr.ne (zRate_eq_B .wide h)
  by_cases hn : z x < 0
  · right
    intro y hy ht hh
    obtain ⟨h, hn'⟩ := s.upstream hx hy ht hh hz hn
    simp only [zRate, Width.zNum, Width.zMax, Width.zFar, ite_eq_left hn, ite_eq_left hn']
    trop [h]
  rcases le_or_gt ‖z x‖ (‖emissionTimescale‖ * ‖s.p x‖) with h | h
  · left
    simp only [zRate, Width.zNum, Width.zMax, Width.zFar, ite_eq_right hn] at hr ⊢
    trop [h, hz, hr]
  · right
    intro y hy ht hh
    have lt := (s.follows hx hy ht hh hz).resolve_right (fun hr => h.not_ge hr.1)
    rw [zRate, zRate, um_eq_of_near lt]
    apply min_le_min le_rfl (div_le_div_of_nonneg_right _
      (le_min Width.wide.zFar_pos.le (by positivity)))
    exact (Width.wide.zNum_le _).trans_eq (by simp only [Width.zNum, ite_eq_right hn])

end Surface

section
omit [Panel b]
open Surface (Ω pd_Ω)

/-! ## Transport algebra

The identities will also be used on auxiliary tiles. In material coordinates,
`axial` and `lateral` are just commutation with coordinate derivatives.
`drive` comes from another commutation in the boosted frame, in coordinates
Y and z+Ωt. -/

/-- Properties of coefficients needed for transport identities, also on relaxed tile. -/
structure Rules (a J j w h r : TrigonometricField b) : Prop where
  flow : adv w a = -w
  jac : J = 1 + dz a
  inv : J * j = 1
  boost_eq : (w + Ω) * h = r
  rt : dt r = 0
  rz : dz r = 0

theorem boost_def (f : TrigonometricField b) :
    Ω * pd boost f = dt f - Ω * dz f := by
  rw [boost, pd_add_dir, pd_smul_dir, pd_smul_dir, mul_add, neg_one_smul, mul_neg,
      Surface.Ω, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ (cpowN_pos _).ne', one_smul]
  rfl

theorem adv_boost_eq (w f : TrigonometricField b) :
    adv w f = Ω * pd boost f + (w + Ω) * dz f := by
  rw [boost_def, adv_eq]; ring

namespace Rules
variable {a J j w h r : TrigonometricField b} (k : Rules a J j w h r)

include k

theorem adv_deriv (v) :
    adv w (pd v a) = -pd v w * J := by
  rw [adv_pd, k.flow, map_neg, k.jac]
  ring

theorem adv_j : adv w j = dz w * j := by
  have d := congrArg (adv w) k.inv
  have u : adv w 1 = 0 := by
    change pd et (const 1) + w * pd ez (const 1) = 0
    rw [pd_const, pd_const, mul_zero, zero_add]
  have dh : adv w J = -dz w * J := by
    conv_lhs => rw [k.jac, map_add, u, zero_add, k.adv_deriv]
  rw [adv_mul, dh, u] at d
  linear_combination j * d - (adv w j - dz w * j) * k.inv

theorem axial (g) : adv w (j * dz g) = j * dz (adv w g) := by
  rw [adv_mul, k.adv_j, adv_pd]; ring

theorem lateral (g) (v) :
    adv w (pd v g - pd v a * (j * dz g)) =
    pd v (adv w g) - pd v a * (j * dz (adv w g)) := by
  rw [map_sub, adv_pd, adv_mul, k.axial, k.adv_deriv]
  linear_combination (pd v w * dz g) * k.inv

theorem drive (g) :
    adv w (j * (h * pd boost g)) = j * pd boost (h * adv w g) := by
  have hz := congrArg dz k.boost_eq
  have ht := congrArg (pd boost) k.boost_eq
  have tr : pd boost r = 0 := by
    rw [boost, pd_add_dir, pd_smul_dir, pd_smul_dir, k.rt, k.rz, smul_zero, smul_zero, zero_add]
  rw [pd_mul, map_add, pd_Ω, add_zero, k.rz] at hz
  rw [pd_mul, map_add, pd_Ω, add_zero, tr] at ht
  have s : adv w (j * h) = j * (Ω * pd boost h) := by
    rw [adv_mul, k.adv_j, adv_boost_eq]
    linear_combination j * hz
  rw [← mul_assoc, adv_mul, s, adv_pd, pd_mul]
  linear_combination -j * dz g * ht - j * pd boost h * (adv_boost_eq w g)

theorem push (e : Flex b) :
    Rules (e.push a) (e.push J) (e.push j) (e.push w) (e.push h) (e.push r) where
  flow := by rw [Flex.adv_push, k.flow, map_neg]
  jac := by rw [k.jac, map_add, map_one, Flex.dz_push]
  inv := by rw [← map_mul, k.inv, map_one]
  boost_eq := by rw [← k.boost_eq, map_mul, map_add, Surface.Ω, Surface.Ω, AlgHom.commutes]
  rt := by rw [Flex.pd_push, k.rt, map_zero]
  rz := by rw [Flex.dz_push, k.rz, map_zero]

end Rules
end

theorem Surface.rules (s : Surface b) : Rules s.a s.J s.j s.w s.h s.r :=
  ⟨s.flow, rfl, s.Jj.cancel, s.boosted, s.dt_r, s.dz_r⟩

end HarmonicTransfer.AxialSweep

end

end OAI.MathematicalPhysics.NavierStokes
