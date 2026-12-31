module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge.Global
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.LocalSlide

/-!
# Local metric operations in a private disk

We work in D units: arguments rescaled, metric components unchanged.
This file connects the profile operations with EE, including
the relative gauge, and gives scaling and reflection lemmas.

We also provide a regularity transfer lemma: on the core,
sharp conormal regularity transfers from sources to solutions,
without involving the nonlinear solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false -- keep internal lemmas in assembly context

@[expose] public section
noncomputable section

open ZoomCalc

open Ell Ell.Mer Filter Cal EE.Spot
open scoped Matrix

variable [Request] [Design] [Block] [Ridge] [Ridge.Valid] [Atlas.Geometry]
variable [CupTheory] [LogTheory] [IntegrationTheory] [ArcTheory] [GenericTheory] [ElemTheory]
variable [EE.Theory] [GaugeTheory] [Cal.ZoomTheory] [KCartDiff] [KerrK.Theory]
variable [PatchTheory] [Socket] [KRespond] [Mer.Theory] [LightTheory]

section
variable {z : Zone} {g b : MField} {v : VField} {x : V4} {y : Plane}
  {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R]

/-! ## Slot formulas -/

abbrev I := Fin 4

def partialAt (i : I) (f : Plane → A) : Plane → A :=
  vec4 0 0 (dx 0 f) (dx 1 f) i

def pd (f : Plane → A) (y : Plane) (i : I) := partialAt i f y

def pdd (f : Plane → A) (y : Plane) (i j : I) := partialAt i (partialAt j f) y

def state (f : Plane → A) (y : Plane) : Reduced.State I A :=
  (f y, pd f y, pdd f y)

def bottom : V4 →ₗ[K] Plane where
  toFun := bot2
  map_add' _ _ := ext2 rfl rfl
  map_smul' _ _ := ext2 rfl rfl

lemma bot_hol (x : V4) : HolAt bot2 x := HolAt.id.linear bottom

lemma bot_has (x v : V4) : HasDifZ bot2 x v (bot2 v) := HasDifZ.id.linear bottom

lemma bot_zone (hx : bot2 x ∈ z.set) : ∀ᶠ a in nhdsZ x, bot2 a ∈ z.set :=
  (disc_mem_nhdsZ z.w).mono (fun _ hy => z.wide hx (bot_disc x _ hy))

lemma bot_hood (hx : bot2 x ∈ z.set) : ∀ᶠ a in hood x, bot2 a ∈ z.set := by
  rw [hood_zoom]; exact bot_zone hx

section
variable {f : Plane → A}

lemma hol_left (h : HolAt f (bot2 x)) : HolAt (f ∘ bot2) x := h.comp (bot_hol x)

lemma D_left (h : HolAt f (bot2 x)) (i) : D i (f ∘ bot2) x = pd f (bot2 x) i := by
  refine ((bot_has x _).comp h).difZ.trans ?_
  have e (j : I) : bot2 (Pi.single j (1 : K)) = vec4 0 0 (unit 0) (unit 1) j := by
    fin_cases j <;> exact ext2 rfl rfl
  rw [e]
  fin_cases i
  · exact difZ_dir_zero ..
  · exact difZ_dir_zero ..
  · rfl
  · rfl

lemma partial_hol (h : HolAt f y) (i) : HolAt (partialAt i f) y := by
  fin_cases i
  · exact HolAt.const 0
  · exact HolAt.const 0
  · exact dx_hol h 0
  · exact dx_hol h 1

lemma lap_state (f : Plane → A) (y) : Reduced.tr eta (pdd f y) = lap2 f y := by
  simp only [Reduced.tr, eta_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.sum_univ_four, lap_eq]
  change (0 : A) + 0 + _ + _ = _
  rw [zero_add, zero_add]
  rfl

variable {k : ℕ} {p : ℝ} {a : K → Plane → A}

lemma Track.pdAt (h : Track z (k + 1) p a) (i) : Track z k p (fun t => partialAt i (a t)) := by
  fin_cases i
  · exact zero
  · exact zero
  · exact h.der 0
  · exact h.der 1

lemma Track.toPd (h : Track z (k + 1) p a) : Track z k p (fun t => pd (a t)) :=
  pi (fun _ => h.pdAt _)

lemma Track.toPdd (h : Track z (k + 2) p a) : Track z k p (fun t => pdd (a t)) :=
  pi (fun _ => pi (fun _ => (h.pdAt _).pdAt _))

/-- Allow the constant part to be larger. -/
lemma Track.der_shift {c : K → A} (h : Track z (k + 1) p (fun t x => a t x - c t)) (i) :
    Track z k p (fun t => partialAt i (a t)) := by
  have step j : Track z k p (fun t => dx j (a t)) := by
    apply (h.der j).congr
    intro t ht x hx
    have e := dx_add ((h.each ht).hol hx) (.const (c t)) j
    simpa only [sub_add_cancel, dx_const, add_zero] using e.symm
  fin_cases i
  · exact zero
  · exact zero
  · exact step 0
  · exact step 1
end

lemma hol_spread (h : HolAt g (bot2 x)) : HolAt (spread g) x := hol_left h

lemma nice_spread (h : HolAt g (bot2 x)) : niceM (spread g) x :=
  niceM_zoom.mpr (hol_spread h)

lemma dm_spread (h : HolAt g (bot2 x)) : dm (spread g) x = pd g (bot2 x) :=
  funext (fun i => (dm_eq (hol_spread h) i).trans (D_left h i))

lemma ms_spread (h : z.Reg g) (hx : bot2 x ∈ z.set) :
    Reduced.ms (spread g) x = state g (bot2 x) := by
  have u := Zone.at_pt h hx
  refine Prod.ext rfl (Prod.ext (dm_spread u) ?_)
  funext i j
  have e : spread (partialAt j g) =ᶠ[hood x] fun a => dm (spread g) a j :=
    (bot_hood hx).mono (fun _ ha => congrFun (dm_spread (Zone.at_pt h ha)).symm j)
  have l := partial_hol u j
  exact congrFun ((dm_congr (nice_spread l) e).symm.trans (dm_spread l)) i

lemma dv_spread (h : HolAt v (bot2 x)) : dv (v ∘ bot2) x = pd v (bot2 x) :=
  funext (fun i => (dv_eq (hol_left h) i).trans (D_left h i))

lemma vs_spread (h : z.Reg v) (hx : bot2 x ∈ z.set) :
    Reduced.vs (v ∘ bot2) x = state v (bot2 x) := by
  have u := Zone.at_pt h hx
  refine Prod.ext rfl (Prod.ext (dv_spread u) ?_)
  funext i j
  have e : (partialAt j v ∘ bot2) =ᶠ[hood x] fun a => dv (v ∘ bot2) a j :=
    (bot_hood hx).mono (fun _ ha => congrFun (dv_spread (Zone.at_pt h ha)).symm j)
  have l := partial_hol u j
  exact congrFun ((dv_congr (niceV_zoom.mpr (hol_left l)) e).symm.trans (dv_spread l)) i

lemma gauge_flat (Γ) (d : I → M4) (i) :
    Reduced.gauge eta Γ 0 d i =
      d 0 1 i + d 1 0 i + d 2 2 i + d 3 3 i - flatTrace (d i) / 2 := by
  simp only [Reduced.gauge, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
    eta_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_four]
  change (d 0 1 i - EE.half * d i 0 1) + (d 1 0 i - EE.half * d i 1 0)
    + (d 2 2 i - EE.half * d i 2 2) + (d 3 3 i - EE.half * d i 3 3) = _
  rw [flatTrace, show (EE.half : K) = 2⁻¹ by simp [EE.half]]
  ring

lemma gauge_bill (g : MField) (Γ) (y) :
    Reduced.gauge eta Γ 0 (pd g y) = bill g y := by
  funext i
  rw [gauge_flat, bill, Pi.add_apply, beltRow_apply, beltRow_apply]
  change 0 + 0 + dx 0 g y 2 i + dx 1 g y 3 i - _ = _
  rw [add_zero, zero_add, sub_add_sub_comm]
  congr 1
  fin_cases i <;> simp [mer, flatTrace, pd, partialAt]

abbrev MS := Reduced.MS I K

def redSlot (m b : MS) :=
  (2 * rt m.1.det) • EE.raise m.1⁻¹ (EE.rev m.1 m.1⁻¹ (Reduced.redForm m b))

/-- Relative reduced Einstein density. -/
def color (g b : MField) (y) := redSlot (state g y) (state b y)

/-- Gauge one-form. -/
def chord (g b : MField) (y) := Reduced.wForm (state g y) (state b y)

private lemma sym_empty (m : MS) (x : V4) : Reduced.symForm m (Reduced.vs 0 x) = 0 := by
  ext i j
  have : dv (0 : KFieldV) x = 0 := dv_const ..
  simp [Reduced.symForm, Reduced.vs, Reduced.sym, EE.nablaCov, this]

def rawGauge (g : KFieldM) (v : KFieldV) := DeT.gaugeDen (vol g) g v

lemma red_diff (g b : KFieldM) (x) :
    den g x - red g b x = rawGauge g (DeT.w g b) x := by
  rw [red, DeT.redDen, sub_zero, den, sub_sub_cancel]
  rfl

lemma gauge_congr (g : KFieldM) {u v : KFieldV}
    (h : niceV u x) (e : u =ᶠ[hood x] v) : rawGauge g u x = rawGauge g v x := by
  unfold rawGauge DeT.gaugeDen DeT.symD nablaCov
  rw [hood_self e, dv_congr h e]

lemma w_self (g : KFieldM) : DeT.w g g = 0 := by
  funext x
  simp only [DeT.w, sub_self]
  have : DeT.trace (g x)⁻¹ 0 = 0 := by funext i; simp [DeT.trace]
  rw [this, Matrix.mulVec_zero]; rfl

lemma den_red (g : KFieldM) (x) : den g x = red g g x := by
  rw [← sub_eq_zero, red_diff, w_self]
  have : DeT.symD g 0 x = 0 := by
    ext i j
    have : dv (0 : KFieldV) x = 0 := dv_const ..
    simp [DeT.symD, nablaCov, EE.nablaCov, this]
  rw [rawGauge, DeT.gaugeDen, this, EE.rev_zero, EE.raise_zero, smul_zero]

/-! ## Close metric -/

structure Station (z : Zone) (g : MField) : Prop where
  small : Cost z 3 hVal (fun x => g x - eta)
  symm {x : Plane} : x ∈ z.set → (g x).IsSymm

namespace Station

lemma cost (h : Station z g) : Cost z 3 0 g :=
  ((h.small.weaken (by zprice [])).add (.const eta_price)).congr (fun _ _ => sub_add_cancel ..)

lemma det (h : Station z g) (hy : y ∈ z.set) : ExactPrice 0 (g y).det :=
  det_close eta_price (by rw [eta_det]; zprice []) (by zprice [h.small.price hy])

lemma metric (h : Station z g) (hx : bot2 x ∈ z.set) : IsMetricAt (spread g) x :=
  ⟨nice_spread (h.cost.hol hx), (bot_hood hx).mono (fun _ hy => h.symm hy),
    show (g (bot2 x)).det ≠ 0 by zprice [h.det hx]⟩

lemma plus (h : Station z g) {a : MField} (c : Cost z 3 hVal a)
    (s : ∀ x ∈ z.set, (a x).IsSymm) : Station z (g + a) where
  small := (h.small.add c).congr (fun _ _ => sub_add_eq_add_sub ..)
  symm hx := (h.symm hx).add (s _ hx)

lemma red_color (h : Station z g) (k : Station z b) (hx : bot2 x ∈ z.set) :
    red (spread g) (spread b) x = color g b (bot2 x) := by
  have m := (h.metric hx).reduced
  have v : niceV (0 : KFieldV) x := .const 0
  rw [red, m.redDen_eq, zero_smul, add_zero, m.red_eq (k.metric hx) v, sym_empty, add_zero,
    ms_spread h.cost.reg hx, ms_spread k.cost.reg hx]
  rfl

lemma w_chord (h : Station z g) (k : Station z b) (hx : bot2 x ∈ z.set) :
    DeT.w (spread g) (spread b) x = chord g b (bot2 x) := by
  rw [(h.metric hx).reduced.w_eq (k.metric hx), ms_spread h.cost.reg hx, ms_spread k.cost.reg hx]
  rfl

lemma color_symm (h : Station z g) (k : Station z b) (hy : y ∈ z.set) :
    (color g b y).IsSymm := by
  have x : bot2 (atX y) ∈ z.set := by simpa
  rw [← bot_atX y, ← h.red_color k x]
  exact ((h.metric x).reduced.redDen_nice 0 (h.metric x).nice_vol (k.metric x) (.const 0)).isSymm

lemma err_eq (h : Station z g) (k : Station z b) (hx : bot2 x ∈ z.set) :
    den (spread g) x - color g b (bot2 x) =
      rawGauge (spread g) (chord g b ∘ bot2) x := by
  rw [← h.red_color k hx, red_diff]
  exact gauge_congr _ ((h.metric hx).reduced.w_nice (k.metric hx))
    ((bot_hood hx).mono (fun _ hy => h.w_chord k hy))

end Station

/-- Divergence, the gauge recovery input. -/
def seep (g s : MField) (y) := divDen (spread g) (spread s) (atX y)

/-- Unreduced density mismatch. -/
def gap (g s : MField) (y) := den (spread g) (atX y) - s y

/-- Local relative gauge equation. -/
structure Circuit (z : Zone) (g b s : MField) : Prop where
  current : Station z g
  base : Station z b
  clock : z.Reg s
  clocked : Set.EqOn (color g b) s z.set

namespace Circuit

variable {s : MField} (h : Circuit z g b s)
include h

lemma equation (hx : bot2 x ∈ z.set) : red (spread g) (spread b) x = s (bot2 x) :=
  (h.current.red_color h.base hx).trans (h.clocked hx)

lemma err_eq (hx : bot2 x ∈ z.set) :
    den (spread g) x - s (bot2 x) = rawGauge (spread g) (chord g b ∘ bot2) x := by
  rw [← h.clocked hx]
  exact h.current.err_eq h.base hx

/-- Recovery equation. -/
lemma vec (v : z.Reg (chord g b)) (hx : bot2 x ∈ z.set) :
    vol (spread g) x • Reduced.vecForm (state g (bot2 x)) (state (chord g b) (bot2 x)) =
    spread g x *ᵥ (-divDen (spread g) (spread s) x) := by
  have m := h.current.metric hx
  have n := m.isVolumeAt
  have nd := m.nice_density 0 m.nice_vol
  have ns := nice_spread (Zone.at_pt h.clock hx)
  have e := (divDen_linear (spread g)).congr (nd.sub ns)
    (k := DeT.gaugeDen (vol (spread g)) (spread g) (chord g b ∘ bot2))
    ((bot_hood hx).mono (fun _ hy => h.err_eq hy))
  rw [(divDen_linear _).sub nd ns, m.divDen_density 0 n, zero_sub,
    m.reduced.gauge_div n (niceV_zoom.mpr (hol_left (Zone.at_pt v hx)))] at e
  rw [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ m.det_ne.isUnit,
    Matrix.one_mulVec, Reduced.Vect, ms_spread h.current.cost.reg hx, vs_spread v hx]

lemma price_vec {p} (v : z.Reg (chord g b)) (hy : y ∈ z.set) (l : Price p (seep g s y)) :
    Price p (Reduced.vecForm (state g y) (state (chord g b) y)) := by
  have e := h.vec v (show bot2 (atX y) ∈ z.set by simpa)
  change _ = g (bot2 (atX y)) *ᵥ (-(seep g s y)) at e
  rw [bot_atX] at e
  have w : ExactPrice 0 (vol (spread g) (atX y)) :=
    price_vol (h.current.det (by simpa))
  zprice [e, w, l, h.current.cost.price hy]

lemma price_gap {p} (c : Cost z 2 p (chord g b)) (hy : y ∈ z.set) :
    Price p (gap g s y) := by
  have hx : bot2 (atX y) ∈ z.set := by simpa
  have e := h.err_eq hx
  rw [bot_atX] at e
  rw [gap, e]
  have cg := h.current.cost
  unfold rawGauge
  refine price_gauge (cg.price hx) (h.current.det hx) ?_ (c.price hx) ?_
  · rw [dm_spread (cg.hol hx)]
    exact cg.track.toPd.atZero.price hx
  · rw [dv_spread (c.hol hx)]
    exact c.track.toPd.atZero.price hx

end Circuit

/-! ## Change of chart -/

lemma fetch_red {u : V4 → V4} {g g' b b' : KFieldM}
    (hu : IsChartAt u x) (hg : IsMetricAt g (u x)) (hb : IsMetricAt b (u x))
    (eg : g' =ᶠ[hood x] EE.Spot.pull u g) (eb : b' =ᶠ[hood x] EE.Spot.pull u b) :
    red g' b' x = fetch u (red g b) x := by
  apply fetch_redDen hu hg eg hb eb (show niceV (0 : KFieldV) (u x) from .const 0)
  exact Eventually.of_forall (fun _ => (Matrix.mulVec_zero _).symm)

def walk (a : M4) (z : V4) (x : V4) := z + a *ᵥ x

lemma walk_jac (a z x) : Jac (walk a z) x = a := by
  ext i j
  have d : HasDifZ (walk a z) x (Pi.single j 1) (0 + a *ᵥ Pi.single j 1) :=
    (HasDifZ.const z).add (HasDifZ.id.linear a.mulVecLin)
  rw [zero_add, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at d
  exact (d.apply i).difZ

lemma walk_chart {a : M4} (ha : a.det ≠ 0) (z x) : IsChartAt (walk a z) x :=
  ⟨niceV_zoom.mpr ((HolAt.const z).add (HolAt.id.linear a.mulVecLin)), by rwa [walk_jac]⟩

lemma walk_pull (a z) (g : KFieldM) (x) :
    EE.Spot.pull (walk a z) g x = EE.pull a (g (walk a z x)) := by
  rw [EE.Spot.pull, jac_self, walk_jac]

/-! ## Reflection

Fiber reflection is convenient for obtaining sharp estimates on mixed slots.
-/

lemma cases_axis (i : I) : (∃ j, i = mer j) ∨ (∃ j, i = fiber j) := by
  fin_cases i
  · exact .inr ⟨0, rfl⟩
  · exact .inr ⟨1, rfl⟩
  · exact .inl ⟨0, rfl⟩
  · exact .inl ⟨1, rfl⟩

namespace Flip
open scoped KArith

def sign : V4 := vec4 (-1) (-1) 1 1
def J : M4 := Matrix.diagonal sign

@[simp] lemma mer_pos (i) : sign (mer i) = 1 := by fin_cases i <;> rfl
@[simp] lemma fiber_neg (i) : sign (fiber i) = -1 := by fin_cases i <;> rfl

lemma det : J.det = 1 := by
  simp [J, Fin.prod_univ_four, sign]

lemma trans : Jᵀ = J := Matrix.diagonal_transpose _

lemma inv : J⁻¹ = J := by
  apply Matrix.inv_eq_left_inv
  rw [J, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases cases_axis i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp

lemma chart (x) : IsChartAt (walk J 0) x := walk_chart (by rw [det]; exact one_ne_zero) 0 x

lemma bot (x) : bot2 (walk J 0 x) = bot2 x := by
  simp [walk, J, bot2, Matrix.mulVec_diagonal, sign]

lemma pull_fix {m : M4} (h : unmixed m) (s : m.IsSymm) : m = EE.pull J m := by
  rw [EE.pull, trans, J]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have u i j : m (fiber i) (mer j) = 0 := (s.apply _ _).trans (h j i)
  rcases cases_axis i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases cases_axis j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [u, h _ _]

lemma germ (h : Station z g) (u : ∀ y ∈ z.set, unmixed (g y)) (hx : bot2 x ∈ z.set) :
    spread g =ᶠ[hood x] EE.Spot.pull (walk J 0) (spread g) := by
  filter_upwards [bot_hood hx] with x hx
  rw [walk_pull]
  simp only [spread, Function.comp_apply, bot]
  exact pull_fix (u _ hx) (h.symm hx)

lemma of_flux {m : M4} (e : m = flux J m) : unmixed m := by
  rw [flux, det, abs_one, one_smul, inv, trans, J] at e
  intro i j
  have k := congrArg (fun a => a (mer i) (fiber j)) e
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mer_pos, fiber_neg] at k
  karith [k]

lemma of_vector {a : V4} (e : a = Jᵀ *ᵥ a) : straight a := by
  intro i
  have k := congrFun e (fiber i)
  rw [trans, J, Matrix.mulVec_diagonal, fiber_neg] at k
  karith [k]

end Flip

open Flip in
lemma Station.parity (h : Station z g) (k : Station z b)
    (u : ∀ y ∈ z.set, unmixed (g y)) (w : ∀ y ∈ z.set, unmixed (b y))
    (hy : y ∈ z.set) :
    unmixed (color g b y) ∧ straight (chord g b y) := by
  have x : bot2 (atX y) ∈ z.set := by simpa
  have t : bot2 (walk J 0 (atX y)) ∈ z.set := by rw [Flip.bot]; exact x
  have hg := h.metric t
  have hb := k.metric t
  have eg := germ h u x
  have eb := germ k w x
  constructor
  · have e := fetch_red (Flip.chart _) hg hb eg eb
    rw [fetch, walk_jac, h.red_color k x, h.red_color k t, Flip.bot, bot_atX] at e
    exact of_flux e
  · have e := ((Flip.chart _).reduced hg eg).w_pull hb eb
    rw [Reduced.pullOne, jac_self, walk_jac, h.w_chord k x, h.w_chord k t, Flip.bot, bot_atX] at e
    exact of_vector e

/-! ## Scaling

Covariance under coordinate change and invariance under simultaneous
constant metric rescaling give scaling of the density terms.
-/

section
variable {c : K} (hc : c ≠ 0) {g b : KFieldM}
include hc

lemma den_scale (hg : niceM g x) : den (fun y => c • g y) x = den g x := by
  simpa only [mul_zero, den] using density_smul hc hg 0 (vol g)
    (vol_smul (by simp) (fun _ => c))

private lemma w_scale (hg : niceM g x) (hb : niceM b x) :
    DeT.w (fun y => c • g y) (fun y => c • b y) x = DeT.w g b x := by
  have e (u : M4) Γ : DeT.trace (c⁻¹ • u) Γ = c⁻¹ • DeT.trace u Γ := by
    funext i; simp [DeT.trace, Finset.mul_sum, mul_assoc]
  rw [DeT.w, christ_smul hc hg, christ_smul hc hb, inv_smul hc, e, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_inv_smul₀ hc]
  rfl

private lemma rev_scale (m u a : M4) : EE.rev (c • m) (c⁻¹ • u) a = EE.rev m u a := by
  rw [EE.rev, EE.smul_pair, smul_smul, mul_assoc, mul_comm c⁻¹, mul_assoc _ _ c,
    inv_mul_cancel₀ hc, mul_one]; rfl

private lemma gauge_scale (hg : niceM g x) (v : KFieldV) :
    rawGauge (fun y => c • g y) v x = rawGauge g v x := by
  have s : DeT.symD (fun y => c • g y) v x = DeT.symD g v x := by
    unfold DeT.symD nablaCov; rw [christ_smul hc hg]
  have e (k : K) : (2 * (c ^ 2 * k)) * c⁻¹ * c⁻¹ = 2 * k := by field_simp
  unfold rawGauge DeT.gaugeDen
  rw [vol_smul (by simp) (fun _ => c), inv_smul hc, s, rev_scale hc, EE.raise,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul, e]
  rfl

lemma red_scale (hg : IsMetricAt g x) (hb : IsMetricAt b x) :
    red (fun y => c • g y) (fun y => c • b y) x = red g b x := by
  have e : DeT.w g b =ᶠ[hood x] DeT.w (fun y => c • g y) (fun y => c • b y) := by
    filter_upwards [hg.nice.eventually, hb.nice.eventually] with _ ng nb
    exact (w_scale hc ng nb).symm
  have k := red_diff (fun y => c • g y) (fun y => c • b y) x
  rw [den_scale hc hg.nice, gauge_scale hc hg.nice,
    ← gauge_congr _ (hg.reduced.w_nice hb) e, ← red_diff] at k
  exact sub_right_inj.mp k

end

/-! Thus we can convert between compact and D units. -/

namespace Units

abbrev amt : K := DZ ^ 2

def mat : M4 := DZ⁻¹ • 1

def basepoint (j : Center) (y : Plane) := atX (site j y)

/-- Change of coordinates, centered so as to transport our section at y. -/
def unitMap (j : Center) (y : Plane) := walk mat (atX y - DZ⁻¹ • basepoint j y)

lemma nz : DZ ≠ 0 := (mon_pos _).ne'

lemma amt_ne : amt ≠ 0 := pow_ne_zero _ nz

lemma mv (x) : mat *ᵥ x = DZ⁻¹ • x := by rw [mat, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma det : mat.det = (DZ⁻¹) ^ 4 := by simp [mat]

lemma vol_factor : |mat.det| = (DZ⁻¹) ^ 4 := by
  rw [det, abs_of_pos (pow_pos (inv_pos.mpr (mon_pos _)) _)]

lemma flux_eq (m) : flux mat m = amt⁻¹ • m := by
  have i : mat⁻¹ = DZ • (1 : M4) := by
    rw [mat, inv_smul (inv_ne_zero nz), inv_inv]
    simp
  have k : (DZ⁻¹) ^ 4 * DZ * DZ = amt⁻¹ := by
    have := nz
    unfold amt; field_simp
  rw [flux, vol_factor, i, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, one_mul, smul_smul, smul_smul, k]

lemma pull_eq (m) : EE.pull mat (amt • m) = m := by
  have := nz
  simp only [EE.pull, mat, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, smul_smul]
  convert one_smul K m using 2
  unfold amt; field_simp

lemma step (j y) : unitMap j y (basepoint j y) = atX y := by
  rw [unitMap, walk, mv, sub_add_cancel]

lemma bot (j y x) : site j (bot2 (unitMap j y x)) = bot2 x := by
  suffices site j (bot2 (unitMap j y x)) - site j y = bot2 x - site j y by
    exact sub_left_inj.mp this
  rw [site_sub]
  change DZ • (bottom _ - y) = _
  rw [unitMap, walk, mv, map_add, map_sub, map_smul, map_smul]
  change DZ • (bot2 (atX y) - DZ⁻¹ • bot2 (atX (site j y)) + DZ⁻¹ • bot2 x - y) = _
  rw [bot_atX, bot_atX, sub_add_eq_add_sub, add_comm y, sub_right_comm, add_sub_cancel_right,
    ← smul_sub, smul_inv_smul₀ nz]

lemma matrix (j y x) : Jac (unitMap j y) x = mat := walk_jac ..

lemma chart (j y) : IsChartAt (unitMap j y) (basepoint j y) :=
  walk_chart (by rw [det]; exact pow_ne_zero _ (inv_ne_zero nz)) _ _

variable {j : Center} {G B : MField}

/-- Compact profile G, D profile g. -/
def Same (j : Center) (G g : MField) : Prop := ∀ y, G (site j y) = g y

lemma germ (eg : Same j G g) (y) : spread G =ᶠ[hood (basepoint j y)]
    EE.Spot.pull (unitMap j y) (fun a => amt • spread g a) := by
  refine Eventually.of_forall (fun a => ?_)
  rw [EE.Spot.pull, jac_self, matrix, pull_eq]
  simp only [spread, Function.comp_apply, ← eg _, bot]

private lemma met (hg : Station z g) (hy : y ∈ z.set) (j) :
    IsMetricAt (fun a => amt • spread g a) (unitMap j y (basepoint j y)) := by
  rw [step]
  exact (hg.metric (by simpa)).smul (.const amt) amt_ne

lemma color_eq (hg : Station z g) (hb : Station z b)
    (eg : Same j G g) (eb : Same j B b) (hy : y ∈ z.set) :
    color g b y = amt • red (spread G) (spread B) (atX (site j y)) := by
  have hx : bot2 (atX y) ∈ z.set := by simpa
  change _ = _ • red _ _ (basepoint j y)
  rw [fetch_red (chart j y) (met hg hy j) (met hb hy j) (germ eg y) (germ eb y),
    fetch, matrix, flux_eq, step, smul_inv_smul₀ amt_ne,
    red_scale amt_ne (hg.metric hx) (hb.metric hx), hg.red_color hb hx, bot_atX]

lemma self_eq (hg : Station z g) (eg : Same j G g) (hy : y ∈ z.set) :
    color g g y = amt • den (spread G) (atX (site j y)) := by
  rw [color_eq hg hg eg eg hy, den_red]

variable {S s : MField}

lemma miss_eq (hg : Station z g) (eg : Same j G g) (es : ∀ y, s y = amt • S (site j y))
    {Z} (hy : εZ • Z ∈ z.set) :
    gap g s (εZ • Z) = amt • miss j G S Z := by
  have hx : bot2 (atX (εZ • Z)) ∈ z.set := by simpa
  rw [gap, den_red, hg.red_color hg hx, bot_atX, self_eq hg eg hy, es, miss,
    place_eq_site, smul_sub]
  rfl

lemma seep_eq (hg : Station z g) (hs : z.Reg s) (eg : Same j G g)
    (es : ∀ y, s y = amt • S (site j y)) (hy : y ∈ z.set) :
    seep g s y = DZ ^ 3 • seep G S (site j y) := by
  have hx : bot2 (atX y) ∈ z.set := by simpa
  have ns : niceM (spread s) (unitMap j y (basepoint j y)) := by
    rw [step]; exact nice_spread (Zone.at_pt hs hx)
  have es' : spread S =ᶠ[hood (basepoint j y)] fetch (unitMap j y) (spread s) := by
    refine Eventually.of_forall (fun x => ?_)
    simp only [fetch, matrix, flux_eq, spread, Function.comp_apply, es, bot, inv_smul_smul₀ amt_ne]
  have e := fetch_div (chart j y) (met hg hy j) (germ eg y) ns es'
  rw [matrix, mv, vol_factor, step, divDen_smul_metric amt_ne (hg.metric hx).nice] at e
  change DZ⁻¹ • seep G S (site j y) = DZ⁻¹ ^ 4 • seep g s y at e
  have := nz
  rw [show DZ ^ 3 = DZ ^ 4 * DZ⁻¹ by field_simp, mul_smul, e, inv_pow,
    smul_inv_smul₀ (pow_ne_zero _ nz)]

end Units

end

namespace Roll

/-! ## Conormal propagation by local sliding

First we extend any curve testing sharp regularity to a motion family
on the disc of ordinary positive-valuation increments (in Z units).
Near radius 1, adjust radial motion according to local depth.
-/

open Luma hiding gap

private structure Ride (z : K → Plane) (a : K × Plane → Plane) : Prop where
  hol : Hol a (delta ×ˢ disc 0 (z 0))
  zero : ∀ Y ∈ disc 0 (z 0), a (0, Y) = Y
  friend : ∀ t ∈ delta, ∀ Y ∈ disc 0 (z 0), Friend Y (a (t, Y))
  center : ∀ t ∈ delta, a (t, z 0) = z t

private lemma ride_free {z} (h : Curve z) (b : breadth (z 0) = 0) : ∃ a, Ride z a := by
  have f {Y} (hy : Y ∈ disc 0 (z 0)) : Friend (z 0) Y :=
    Friend.of_high h.core.price (by rwa [b])
  refine ⟨fun p => p.2 + (z p.1 - z 0), ?_, fun Y _ => by simp, ?_, fun t _ => by simp⟩
  · intro x ax m
    exact ax.snd.add ((h.arc.hol ax.fst (fun _ ht => (m ht).1)).sub (.const _))
  · intro t ht Y hy
    refine (f hy).symm.trans (f ?_)
    change High 0 (Y + (z t - z 0) - z 0)
    rw [add_sub_right_comm]
    exact High.add hy (h.close t ht)

private lemma factor (Z : Plane) :
    ∃ f : Plane → K, Hol f Set.univ ∧ (∀ Y, Price (breadth Y) (f Y)) ∧
      ExactPrice (breadth Z) (f Z) := by
  by_cases h : breadth Z = 2 * τVal
  · refine ⟨fun _ => mon (breadth Z), .const _, fun Y => ?_, by zprice []⟩
    zprice [breadth_le Y, h]
  · refine ⟨Luma.gap, ?_, fun _ => (le_breadth.mp le_rfl).2, ?_⟩
    · unfold Luma.gap
      simp only [ dot_two]
      exact ((Hol.id.apply 0).mul (Hol.id.apply 0) |>.add
        ((Hol.id.apply 1).mul (Hol.id.apply 1))).sub (.const _)
    · have d := depth_exact Z
      unfold Luma.depth at d
      zprice [d, lt_of_le_of_ne (breadth_le Z) h]

private lemma ride {z} (h : Curve z) : ∃ a, Ride z a := by
  by_cases b : breadth (z 0) = 0
  · exact ride_free h b
  have pr := h.core.price
  have hr : ExactPrice 0 (Luma.radius (z 0)) := by
    have g := (le_breadth.mp (le_refl (breadth (z 0)))).2
    rw [Luma.gap, ← sq_radius] at g
    zprice [g, b, breadth_nonneg pr]
  obtain ⟨f, hf, pf, ef⟩ := factor (z 0)
  let s := sweep (z 0)
  let θ := angle (z 0)
  let c := fun Y => (Luma.radius Y - Luma.radius (z 0)) * (f (z 0))⁻¹
  have u {Y} (hy : Y ∈ disc 0 (z 0)) : High 0 (s Y) := high_sweep hr hy hy
  have e {Y} (hy : Y ∈ disc 0 (z 0)) : polar (Luma.radius Y) (θ + s Y) = Y :=
    (angle_add hr (polar_angle _) hy).2
  have d {t} (ht : t ∈ delta) : z t ∈ disc 0 (z 0) := h.close _ ht
  have cz : c (z 0) = 0 := by simp [c]
  have sz : s (z 0) = 0 := sweep_self _
  refine ⟨(fun p => polar (Luma.radius p.2 + c (z p.1) * f p.2) (θ + s p.2 + s (z p.1))),
    ?_, ?_, ?_, ?_⟩
  · intro a ha m
    have mz := fun t ht => d (m (x := t) ht).1
    have my := fun t ht => (m (x := t) ht).2
    have az := h.arc.hol ha.fst (fun _ ht => (m ht).1)
    have r := hol_radius pr hr.low
    have hs := hol_sweep hr
    apply arc_polar ((r ha.snd my).add
      ((((r az mz).sub (.const _)).mul (.const _)).mul (hf ha.snd (by simp [Set.MapsTo]))))
      (((Arc.const θ).add (hs ha.snd my)).add (hs az mz)) (θ := θ)
    intro t ht
    dsimp only
    rw [add_assoc, mem_disc, add_sub_cancel_left]
    exact (u (my t ht)).add (u (mz t ht))
  · intro Y hy; rw [cz, sz, zero_mul, add_zero, add_zero, e hy]
  · intro t ht Y hy
    have hc : High 0 (c (z t)) := by
      unfold c; zprice [(h.friend ht).radius_high hr.low, ef]
    conv_lhs => rw [← e hy]
    apply polar_friend (price_radius.mpr (by zprice [hy, pr]))
    · rw [e hy, add_sub_cancel_left]
      exact (hc.mul_price (pf Y)).mono (by simp)
    · rw [add_sub_cancel_left]; exact u (d ht)
  · intro t ht
    have ne : f (z 0) ≠ 0 := by zprice [ef]
    unfold c
    rw [sz, add_zero, mul_assoc, inv_mul_cancel₀ ne, mul_one, add_sub_cancel, e (d ht)]

/-! The slide interface uses a Cartesian belt frame. Here we can use a
constant change of basis frozen at a single point.

Take an affine pullback (map from Cartesian to profile coordinates).
Center point maps to our chosen core point; meridian increments are
the projection of the derivative of the coordinate map (`readDir`).
Our frame is chosen to ensure (i) the stationary direction is vertical
for this projection (ii) the pullback of eta is the required reference
up to positive valuation.
-/

open Atlas.Geometry

def point0 := point 0
def J := Mer.jac 0
def M := J⁻¹
def readDir : V4 →ₗ[K] Plane := bottom.comp M.mulVecLin

lemma tube0 : point0 ∈ tube := point_tube thin_zero
lemma dom0 : atX 0 ∈ Atlas.domain := atX_dom thin_zero
lemma priceJ : Price 0 J := jac_price thin_zero
lemma detJ : ExactPrice 0 J.det := jac_det thin_zero
lemma unitJ : IsUnit J.det := isUnit_iff_ne_zero.mpr (by zprice [detJ])
lemma priceM : Price 0 M := price_inv priceJ detJ
lemma detM : ExactPrice 0 M.det := by
  rw [M, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  zprice [detJ]

lemma readMV (v) : readDir v = bot2 (M *ᵥ v) := rfl

lemma readJ (v) : readDir (J *ᵥ v) = bot2 v := by
  rw [readMV, M, Matrix.mulVec_mulVec, J.nonsing_inv_mul unitJ, Matrix.one_mulVec]

lemma readProj (v) : readDir v = difZ project point0 v := by
  let w := M *ᵥ v
  have d := chart_hasDifZ dom0 w
  have e : Atlas.chartJac (atX 0) *ᵥ w = v := by
    change J *ᵥ J⁻¹ *ᵥ v = v
    rw [Matrix.mulVec_mulVec, J.mul_nonsing_inv unitJ, Matrix.one_mulVec]
  rw [e] at d
  have p := (d.comp (show HolAt project point0 from ⟨_, project_hol tube0⟩)).difZ
  have germ : bot2 =ᶠ[nhdsZ (atX 0)] fun x => project (Atlas.chart x) :=
    (disc_mem_nhdsZ 0).mono (fun _ hx => (project_chart (domain_open dom0 hx)).symm)
  exact (bot_has _ w).difZ.symm.trans ((difZ_congr germ _).trans p)

lemma readTime : readDir (Pi.single 0 1) = 0 := by
  have e (t : K) : point0 + t • Pi.single 0 (1 : K) = AxK.shiftT t point0 := by
    unfold AxK.shiftT
    apply ext4 <;> simp [ktx, ksp] <;> rfl
  rw [readProj, ← difZ_line]
  simp only [e, project_shiftT tube0, difZ_const]

lemma kerr_close {x} (hx : x ∈ disc εVal point0) :
    High 0 (KerrK.bl 0 x - refG point0) := by
  have a : (0, x) ∈ disc 0 (Atlas.spin, point0) := by
    rw [mem_disc, Prod.mk_sub_mk]
    zprice [spin_high, hx]
  rw [show (0 : ℝ) = 0 + 0 - 0 by ring]
  apply (KerrK.hol_bl spin_small (tube_sr tube0)).high_sub_disc _ a mem_disc_self a
  rintro ⟨u, v⟩ h
  change High 0 ((u, v) - (Atlas.spin, point0)) at h
  rw [Prod.mk_sub_mk, high_prod_iff] at h
  dsimp only at h
  exact KerrK.price_bl (show |u| ≤ 1 / 2 by zprice +sign [spin_high, h.1])
    (tube_sr (tube_open tube0 h.2))

def act (m : M4) : M4 →ₗ[K] M4 where
  toFun := EE.pull m
  map_add' _ _ := by simp [EE.pull, mul_add, add_mul]
  map_smul' _ _ := by simp [EE.pull]

lemma undo_aux {u v : M4} (e : v * u = 1) (a) : act u (act v a) = a := by
  change uᵀ * (vᵀ * a * v) * u = a
  rw [mul_assoc, mul_assoc _ v u, e, mul_one, ← mul_assoc, ← Matrix.transpose_mul, e,
    Matrix.transpose_one, one_mul]

lemma undo (a) : act J (act M a) = a :=
  undo_aux (J.nonsing_inv_mul unitJ) _

lemma act_eta : act M eta = refG point0 := by
  have : act J (refG point0) = eta := (pull_ref thin_zero).trans ref_zero
  rw [← this, M, undo_aux (J.mul_nonsing_inv unitJ)]

lemma act_price {p : ℝ} {a} (ha : Price p a) : Price p (act M a) := by
  change Price p (Mᵀ * a * M)
  zprice [priceM, ha]

lemma act_close {x} (hx : x ∈ disc εVal point0) {a} (ha : Price hVal (a - eta)) :
    High 0 (act M a - KerrK.bl 0 x) := by
  have e := act_price ha
  rw [map_sub, act_eta] at e
  zprice [e, kerr_close hx, sub_sub_sub_cancel_right (act M a) (KerrK.bl 0 x) (refG point0)]

def flow := |M.det| • act (M⁻¹)ᵀ

lemma flow_price {p : ℝ} {a} (ha : Price p a) : Price p (flow a) := by
  change Price p (flux M a)
  unfold flux
  zprice [price_inv priceM detM, ha, detM]

variable {Z : Plane} {x : V4}

abbrev block0 := disc εVal point0

def readY (Z : Plane) (x : V4) := εZ • Z + readDir (x - point0)
def readZ (Z : Plane) (x : V4) := εZ⁻¹ • readY Z x

lemma read_has (Z x v) : HasDifZ (readY Z) x v (readDir v) := by
  simpa only [sub_zero, zero_add] using!
    (HasDifZ.const (εZ • Z)).add
      (((HasDifZ.id (x := x) (v := v)).sub (.const point0)).linear readDir)

lemma read_disc (Z x w) :
    Set.MapsTo (readY Z) (disc w x) (disc w (readY Z x)) := by
  intro u hu
  rw [mem_disc, readY, readY, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right,
    readMV, high_pi_iff]
  have k : High w (M *ᵥ (u - x)) := by zprice [priceM, hu]
  intro i; fin_cases i
  · exact k.apply 2
  · exact k.apply 3

lemma read_unit (i) : Price 0 (readDir (Pi.single i 1)) := by
  rw [readMV, price_pi_iff]
  have k : Price 0 (M *ᵥ Pi.single i 1) := by zprice [priceM, Flash.price_unit i]
  intro j; fin_cases j
  · exact k.apply 2
  · exact k.apply 3

lemma read_hol (Z : Plane) (s) : Hol (readY Z) s :=
  (Hol.const _).add ((Hol.id.sub (.const _)).linear readDir)

lemma read_lifts (Z : Plane) (s) : LiftsOn (readY Z) s :=
  (LiftsOn.const _).add ((LiftsOn.id.sub (.const _)).linear readDir)

lemma ε_ne : εZ ≠ 0 := (mon_pos _).ne'

lemma read_eq (Z x) : εZ • readZ Z x = readY Z x := smul_inv_smul₀ ε_ne _

lemma read_center (Z) : readY Z point0 = εZ • Z := by simp [readY]

lemma read_site (Z) : readZ Z point0 = Z := by rw [readZ, read_center, inv_smul_smul₀ ε_ne]

lemma read_maps (Z) (hx : x ∈ block0) : readZ Z x ∈ disc 0 Z := by
  have h := read_disc Z _ _ hx
  rw [read_center, ← read_eq, mem_disc, ← smul_sub] at h
  zprice [h]

def seat (Z : Plane) := walk M (atX (εZ • Z) - M *ᵥ point0)

lemma seat_bot (Z x) : bot2 (seat Z x) = readY Z x := by
  change bottom (_ - _ + _) = _
  rw [sub_add_eq_add_sub, add_sub_assoc, map_add, ← Matrix.mulVec_sub, readY, readMV]
  exact congrArg (· + _) (bot_atX _)

def dress (Z : Plane) (L : M4 →ₗ[K] M4) (g : MField) (x) := L (g (readY Z x))
abbrev robe (Z) := dress Z (act M)
abbrev frock (Z) := dress Z flow

lemma seat_chart (Z x) : IsChartAt (seat Z) x := walk_chart (by zprice [detM]) _ _

lemma robe_eq (Z g) : robe Z g = EE.Spot.pull (seat Z) (spread g) := by
  funext x
  rw [EE.Spot.pull, jac_self, show Jac (seat Z) x = M from walk_jac ..]
  simp only [spread, Function.comp_apply, seat_bot]; rfl

section Rig
variable {z : Zone} {g b s : MField}
  (into : Set.MapsTo (readY Z) block0 z.set)
include into

lemma dress_hol (L) (h : z.Reg g) (hx : x ∈ block0) :
    Hol (dress Z L g) (disc z.w x) :=
  ((h.hol _ (into hx)).comp (read_hol Z _) (read_disc Z _ _)).linear L

lemma seat_metric (h : Station z g) (hx : x ∈ block0) :
    IsMetricAt (spread g) (seat Z x) :=
  h.metric (by rw [seat_bot]; exact into hx)

def turnDir (i) (g : MField) (y) := difZ g y (readDir (Pi.single i 1))

lemma d_robe (h : z.Reg g) (hx : x ∈ block0) (i) :
    D i (robe Z g) x = robe Z (turnDir i g) x :=
  (((read_has _ _ _).comp (Zone.at_pt h (into hx))).linear (act M)).difZ

lemma slide_metric (h : Station z g) : SlideMetric εVal z.w point0 (robe Z g) where
  lift := (h.cost.reg.lifts.comp (read_lifts Z _)
    (fun _ hx => subset_kThick (into hx))).linear (act M)
  hol _ hx := dress_hol into _ h.cost.reg hx
  metric x hx := by rw [robe_eq]; exact (seat_metric into h hx).pull (seat_chart Z _)
  close _ hx := act_close hx (h.small.price (into hx))
  first x hx i := by
    rw [d_robe into h.cost.reg hx]
    exact (act_price ((h.cost.direction (read_unit _)).price (into hx))).mono (by zprice [])
  second x hx i j := by
    have e : D j (robe Z g) =ᶠ[nhdsZ x] robe Z (turnDir j g) :=
      (disc_mem_nhdsZ εVal).mono
        (fun _ hy => d_robe into h.cost.reg (disc_subset hx hy) _)
    have c : Cost z 2 0 (turnDir j g) := (h.cost.direction (read_unit j)).weaken (by simp)
    rw [D_zoom, difZ_congr e, ← D_zoom, d_robe into c.reg hx]
    exact (act_price ((c.direction (read_unit _)).price (into hx))).mono (by zprice [])

lemma slide_eq (h : Circuit z g b s) (hw : εVal ≤ z.w)
    (ps : ∀ y ∈ z.set, Price (-2 * εVal) (s y)) :
    SlideEq εVal z.w point0 (robe Z g) (robe Z b) 0 (frock Z s) 0 where
  pos := by zprice []
  belt := PatchTheory.tube_belt tube0
  width := hw
  stationary x hx := by
    rw [d_robe into h.current.cost.reg hx]
    simp [robe, dress, turnDir, readTime]
  metric := slide_metric into h.current
  refMetric := slide_metric into h.base
  holS _ hx := dress_hol into _ h.clock hx
  holH _ _ := Hol.const 0
  cosmo := .zero
  priceS _ hx := flow_price (ps _ (into hx))
  priceH _ _ := Price.zero
  firstH _ _ i := by
    change Price _ (difZ (fun _ => 0) _ (Pi.single i 1))
    rw [difZ_const]
    exact Price.zero
  solved x hx := by
    change red (robe Z g) (robe Z b) x = flow (s (readY Z x))
    have t : bot2 (seat Z x) ∈ z.set := by rw [seat_bot]; exact into hx
    rw [robe_eq, robe_eq, fetch_red (seat_chart Z _) (h.current.metric t) (h.base.metric t)
      (EventuallyEq.refl ..) (EventuallyEq.refl ..), fetch, h.equation t, seat_bot,
      show Jac (seat Z) x = M from walk_jac ..]
    rfl

end Rig

/-! ## Movement -/

def insert : Plane →ₗ[K] V4 where
  toFun := atX
  map_add' _ _ := ext4 (zero_add _).symm (zero_add _).symm rfl rfl
  map_smul' _ _ := ext4 (mul_zero _).symm (mul_zero _).symm rfl rfl

lemma price_insert {p : ℝ} {y} (hy : Price p y) : Price p (insert y) := by
  rw [price_pi_iff]
  intro i; fin_cases i
  · exact Price.zero
  · exact Price.zero
  · exact hy.apply 0
  · exact hy.apply 1

def step (Z : Plane) (a : K × Plane → Plane) (t : K) (x : V4) :=
  εZ • (J *ᵥ insert (a (t, readZ Z x) - readZ Z x))

lemma step_eq (Z a t x) :
    readY Z (x + step Z a t x) = εZ • a (t, readZ Z x) := by
  rw [readY, add_sub_right_comm, map_add, ← add_assoc, ← readY]
  have i y : bot2 (insert y) = y := bot_atX y
  rw [step, map_smul, readJ, i, smul_sub, read_eq, add_sub_cancel]

end Roll

/-- Smooth core condition on D-profiles, tested in ring units. -/
def Silk {A : Type} [Arcs A] (f : Plane → A) :=
  Luma.SmoothCore (fun Z => f (εZ • Z))

namespace Roll
open Luma hiding gap

private lemma step_slide {f a} (r : Ride f a) :
    Slide εVal point0 (step (f 0) a) where
  hol := by
    intro c hc m
    have b : Arc (fun t => readZ (f 0) (c t).2) :=
      (Arc.const _).smul (read_hol _ Set.univ hc.snd (fun _ _ => trivial))
    have k := r.hol (hc.fst.pair b) (fun _ ht => ⟨(m ht).1, read_maps _ (m ht).2⟩)
    exact (Arc.const _).smul (((k.sub b).linear insert).linear J.mulVecLin)
  zero x hx := by
    rw [step, r.zero _ (read_maps _ hx), sub_self, map_zero, Matrix.mulVec_zero, smul_zero]
  price t ht x hx := by
    have c := price_insert (r.friend t ht _ (read_maps _ hx)).close.price
    unfold step
    zprice [priceJ, c]

private lemma step_moves {f a} (r : Ride f a) (c : Core (f 0)) (L) {g} (h : Silk g) :
    Moves εVal point0 (step (f 0) a) (dress (f 0) L g) := by
  intro x hx
  simp only [dress, step_eq]
  have hy := read_maps (f 0) hx
  exact (h (Curve.build (c.move hy)
    (r.hol (Arc.id.pair (.const _)) (fun _ ht => ⟨ht, hy⟩))
    (fun t ht => r.friend t ht _ hy))).linear L

end Roll

open Roll in
/-- Conormal regularity passes from sources and background to the solution. -/
lemma Circuit.silk [LocalSlideTheory] {z : Zone} {g b s}
    (h : Circuit z g b s)
    (hw : εVal ≤ z.w) (core : ∀ Z, Luma.Core Z → εZ • Z ∈ z.set)
    (ps : ∀ y ∈ z.set, Price (-2 * εVal) (s y))
    (hb : Silk b) (hs : Silk s) :
    Silk g := by
  intro f hf
  obtain ⟨a, r⟩ := ride hf
  have into : Set.MapsTo (readY (f 0)) block0 z.set := by
    intro x hx
    rw [← read_eq]
    exact core _ (hf.core.move (read_maps _ hx))
  have e := LocalSlideTheory.glides (slide_eq into h hw ps) (step_slide r)
    (step_moves r hf.core _ hb) (step_moves r hf.core _ hs) (fun _ _ => Arc.const 0)
  refine ((e.moves _ mem_disc_self).linear (act J)).congr (fun t ht => ?_)
  simp only [robe, dress, step_eq, read_site, r.center t ht, undo]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge
