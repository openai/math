module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Inversion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Tuning
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI

/-!
# From flat notes to local linearity

Fixed fields. Show how to use the conclusion from the high-frequency
experiment; see Beat.Listening for the experiment itself.

* `Venue`: geometry of vertical variation at resonance. `vibrance`
  measures frequency along the heard ray (affine velocity).
* `DeadChord`: flat-note data for vanishing relative momentum
  derivative on a beat resonance. `rippleMix_zero`: invert this
  datum once it holds throughout a neighborhood (vary the ratio to
  foliate). `affine_from_chords`: the three slope tests force
  linearity, by homogeneity.
* `Duet`: one resonant choice of ratio, on one trip.
  `conclude` proves linearity given flat-note data for all duets.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open ER
open Source (Config)
open scoped Accelerate FastAdditive

variable {u : Dark} {φ ψ : ScalF} {x : ST} {z : Z} {V : 𝒲 VecF}
variable {C : Config} {s : Station C} {R : ℝ} {m : Mode}

/-! ## Heard frequency at resonance -/

abbrev SmoothNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :=
  ∀ᶠ y in 𝓝 x, CAt ⊤ f y

lemma SmoothNear.germ (h : SmoothNear φ x) (e : φ =ᶠ[𝓝 x] ψ) : SmoothNear ψ x :=
  (h.and e.symm.eventually_nhds).mono fun _ p => p.1.congr_of_eventuallyEq p.2

lemma grad_add (h : CAt ⊤ φ x) (g : CAt ⊤ ψ x) :
    grad4 (φ + ψ) x = grad4 φ x + grad4 ψ x :=
  funext fun i => pd_add i (h.diff le_top) (g.diff le_top)

lemma vibrance_congr (e : φ =ᶠ[𝓝 z.1] ψ) : vibrance u φ z = vibrance u ψ z :=
  congrArg (· ⬝ᵥ _) (grad_congr e)

namespace Venue
variable (h : Venue u z)
include h

lemma v_reg (a : CAt ⊤ φ z.1) : CAt ⊤ (vibrance u φ) z :=
  contDiff_dot.contDiffAt.comp z (((grad_reg a).comp z contDiffAt_fst).prodMk h.t_reg)

lemma vibrance_slope (p : CAt ⊤ φ z.1) (a : vibrance u φ z = 0) :
    fderiv ℝ (vibrance u φ) z (0, spanOf φ z) =
      (phys u.g z.1).inv.bil (grad4 φ z.1) (grad4 φ z.1) := by
  have e : (fun p => vibrance u φ (z.1, p)) =
      fun p => Ray.cov (u.G z.1) 0 p ⬝ᵥ line u.g φ z.1 := by
    funext v
    rw [vibrance, tangent, line, ← Mat.bil_eq_dot, ← Mat.bil_eq_dot]
    exact h.sym.bil ..
  rw [← fderiv_right ((h.v_reg p).diff le_top), e, Mat.bil_eq_dot]
  exact h.fiber_dot a _

end Venue

lemma Dark.Valid.v_reg (h : u.Valid z) (p : SmoothNear φ z.1) :
    SmoothNear (vibrance u φ) z :=
  (h.near_venue.and (continuousAt_fst.eventually p)).mono fun _ e => e.1.v_reg e.2

/-- A resonant interaction with spacelike beat. -/
structure Ringing (u : Dark) (φ : ScalF) (z : Z) : Prop where
  reg : SmoothNear φ z.1
  flat : vibrance u φ z = 0
  loud : (phys u.g z.1).inv.bil (grad4 φ z.1) (grad4 φ z.1) ≠ 0

lemma Ringing.congr (p : Ringing u φ z) (e : φ =ᶠ[𝓝 z.1] ψ) : Ringing u ψ z :=
  ⟨p.reg.germ e,
    (vibrance_congr e.symm).trans p.flat, (grad_congr e) ▸ p.loud⟩

lemma Ringing.tip (p : Ringing u φ z) (h : u.Valid z) : Tip (vibrance u φ) z := by
  refine ⟨h.v_reg p.reg, ?_⟩
  by_contra! e
  apply p.loud
  rw [← h.venue.vibrance_slope p.reg.self_of_nhds p.flat]
  unfold Tilted at e
  push Not at e
  simp [fderiv_eq_sum, Fintype.sum_sum_type, e]

lemma Ringing.apart (p : Ringing u φ z) (h : Venue u z) (c : ℝ) :
    spanOf φ z ≠ c • z.2 := by
  intro e
  unfold spanOf at e
  have b := h.cov_diff p.flat
  rw [← Z.tail_q (G := u.G)] at e
  rw [e, map_smul, h.cov_diff h.q_null] at b
  apply p.loud
  rw [← b, Mat.bil_smul_left, Mat.bil_smul_right, q_phys_null h.temporal.temporal h.nz]
  simp

lemma ripple_congr (e : φ =ᶠ[𝓝 z.1] ψ) [Tick] : ripple u V φ z = ripple u V ψ z := by
  simp [ripple, sweep, spanOf, grad_congr e]

/-- Vanishing of the resonant ripple. -/
def Dull (u : Dark) (V : 𝒲 VecF) (φ : ScalF) (z : Z) :=
  FlatNote (ripple u V φ) (vibrance u φ) z

lemma Dull.congr (d : Dull u V φ z) (e : φ =ᶠ[𝓝 z.1] ψ) : Dull u V ψ z :=
  let g := continuousAt_fst.eventually e.eventually_nhds
  FlatNote.congr d (g.mono fun _ h => ripple_congr h) (g.mono fun _ h => vibrance_congr h)

lemma Dull.of_zero (h : u.Valid z) (p : Ringing u φ z)
    (e : WEq (readout u V) 0 z) : Dull u V φ z := by
  refine FlatNote.of_zero ?_ (p.tip h)
  have r (i : Fin 3) : SmoothNear (fun w => spanOf φ w i) z :=
    (continuousAt_fst.eventually p.reg).mono fun _ g =>
      contDiffAt_pi.mp ((grad_reg g).comp _ contDiffAt_fst) i.succ
  have g := WEq.sum (s := Finset.univ) fun i _ => (e.pd (Sum.inr i)).smul (r i)
  exact g.trans (g.right.eq (.of_forall fun _ => by intro; simp [pd]))

/-! ## The frequency ratio giving resonance -/

def ratio (u : Dark) (φ ψ : ScalF) (z : Z) :=
  -(vibrance u ψ z) / vibrance u φ z

def mix (u : Dark) (φ ψ : ScalF) (z : Z) :=
  ratio u φ ψ z • φ + ψ

def rippleMix (u : Dark) (V : 𝒲 VecF) (φ ψ : ScalF) : 𝒲 (Z → ℝ) :=
  fun z => ratio u φ ψ z * ripple u V φ z + ripple u V ψ z

lemma grad_comb (h : CAt ⊤ φ x) (g : CAt ⊤ ψ x) (b : ℝ) :
    grad4 (b • φ + ψ) x = b • grad4 φ x + grad4 ψ x := by
  rw [grad_add (φ := b • φ) (h.const_smul b) g, grad_scale h]

lemma ripple_comb (h : CAt ⊤ φ z.1) (g : CAt ⊤ ψ z.1) (b : ℝ) [Tick] :
    ripple u V (b • φ + ψ) z = b * ripple u V φ z + ripple u V ψ z := by
  simp only [ripple, sweep, spanOf, grad_comb h g,
    X.tail_add, X.tail_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

lemma vibrance_ratio (h : CAt ⊤ φ z.1) (g : CAt ⊤ ψ z.1) (b : ℝ)
    (n : vibrance u φ z ≠ 0) :
    vibrance u (b • φ + ψ) z = folio (ratio u φ ψ) b z * (-vibrance u φ z) := by
  rw [folio, ratio, vibrance, grad_comb h g, add_dotProduct, smul_dotProduct, smul_eq_mul]
  change b * vibrance u φ z + vibrance u ψ z = _
  field_simp
  ring

/-- Experiment varying the weight of the first probe. We always use
the ratio giving resonance at z. The input is silence at this ratio:
on the whole resonant leaf through z (germ), the gauge-adjusted phase
derivative vanishes (`Dull`). -/
structure DeadChord (u : Dark) (V : 𝒲 VecF) (φ ψ : ScalF) (z : Z) : Prop where
  valid : u.Valid z
  field : WAt V z.1
  reg₁ : SmoothNear φ z.1
  reg₂ : SmoothNear ψ z.1
  skew : vibrance u φ z ≠ 0
  ring : Ringing u (mix u φ ψ z) z
  dull : Dull u V (mix u φ ψ z) z

/-- When we have these leaf identities throughout a neighborhood,
obtain the ratio-adjusted identity on that neighborhood (locally)
by Beat.Inversion.
-/
theorem rippleMix_zero (h : ∀ᶠ w in 𝓝 z, DeadChord u V φ ψ w) :
    WEq (rippleMix u V φ ψ) 0 z := by
  refine FlatNote.foliate (φ := ratio u φ ψ) (h.mono fun w h => ?_)
  have g := h.valid.v_reg h.reg₁
  have n := g.self_of_nhds.continuousAt.eventually_ne h.skew
  have r : SmoothNear (ratio u φ ψ) w := by
    filter_upwards [h.valid.v_reg h.reg₂, g, n] with _ a b c using a.neg.div b c
  -- Factor the beat resonance by the defining function f of this ratio leaf.
  let b := ratio u φ ψ w
  let f := folio (ratio u φ ψ) b
  have a := continuousAt_fst.eventually (h.reg₁.and h.reg₂)
  have e : vibrance u (mix u φ ψ w) =ᶠ[𝓝 w] fun y => f y * (-vibrance u φ y) :=
    (a.and n).mono fun _ p => vibrance_ratio p.1.1 p.1.2 b p.2
  have zf : f w = 0 := sub_self _
  have hz := neg_ne_zero.mpr h.skew
  have tf : Tilted f w :=
    (tilted_iff (r.self_of_nhds.sub contDiffAt_const) g.self_of_nhds.neg e zf hz).mp
      (h.ring.tip h.valid).tilt
  have t : Tip (ratio u φ ψ) w := ⟨r, (tilted_folio r.self_of_nhds b).mp tf⟩
  -- Divide to restrict at f; then vary the ratio within the field
  -- (costs a multiple of f, which vanishes upon restriction).
  have c := h.valid.clear_ripple h.field h.reg₁
  have l := h.valid.clear_ripple h.field h.ring.reg
  have p := FlatNote.divide l (t.folio b) zf (g.mono fun _ k => k.neg) hz
    (FlatNote.congr h.dull (.of_forall fun _ _ => rfl) e)
  refine ⟨(c.smul r).add (h.valid.clear_ripple h.field h.reg₂), t,
    (p.adjust (t.folio b) l c).congr (a.mono ?_) (EventuallyEq.refl ..)⟩
  intro y k _
  rw [mix, ripple_comb k.1 k.2, rippleMix, folio]
  dsimp only [b]
  ring

/-! ## Detecting linearity with a basis -/

lemma SmoothNear.det_ne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {A : E → Mat 4} (r : SmoothNear A p) (n : (A p).det ≠ 0) :
    ∀ᶠ y in 𝓝 p, (A y).det ≠ 0 :=
  (Mat.continuous_det.continuousAt.comp r.self_of_nhds.continuousAt).eventually_ne n

section
open MeasureTheory

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E] [Axes E ι]
    [Fintype ι] [MeasureSpace E] [BorelSpace E] [IsAxesVolume E] {p : E}
    {w : 𝒲 (E → ST)}
include ι

lemma silence_dot {a : E → ST} (r : SmoothNear a p) (h : WEq w 0 p) :
    WEq (fun y => a y ⬝ᵥ w y) 0 p :=
  let q := WEq.sum (s := Finset.univ) fun i _ => (wEq_each.mp h i).smul
    (r.mono fun _ g => contDiffAt_pi.mp g i)
  q.trans (q.right.eq (.of_forall fun _ => by intro; simp))

lemma silence {A : E → Mat 4} (r : SmoothNear A p) (n : (A p).det ≠ 0)
    (h : ∀ i, WEq (fun y => A y i ⬝ᵥ w y) 0 p) :
    WEq w 0 p := by
  have g : WEq (fun y => (A y).mv (w y)) 0 p := wEq_each.mpr h
  have nz := r.det_ne n
  have k : WEq (fun y => (A y).inv.mv ((A y).mv (w y))) 0 p :=
    wEq_each.mpr fun i => silence_dot
      ((r.and nz).mono fun _ b => contDiffAt_pi.mp (b.1.matInv b.2) i) g
  exact (k.left.eq (nz.mono fun _ b => Mat.inv_mv_mv b _)).symm.trans k

end

/-- Vector of momentum derivatives, adjusted by a multiple of the
heard tangent to pair to zero against the first gradient.
`rippleMix` gives its pairings with the other gradients. -/
def finger (u : Dark) (V : 𝒲 VecF) (φ : ScalF) : 𝒲 (Z → ST) :=
  fun z => X.cons 0 (fun i => pd (Sum.inr i) (readout u V) z)
    - (ripple u V φ z / vibrance u φ z) • tangent u.g z

lemma finger_dot [Tick] :
    grad4 ψ z.1 ⬝ᵥ finger u V φ z = rippleMix u V φ ψ z := by
  rw [finger, dotProduct_sub, X.dot_tail, dotProduct_smul, X.tail_cons, X.cons_zero,
    mul_zero, zero_add, smul_eq_mul, rippleMix, ratio]
  change ripple u V ψ z - _ * vibrance u ψ z = _
  ring

lemma Venue.q_finger (h : Venue u z) [Tick] :
    z.q u.G ⬝ᵥ finger u V φ z = euler (readout u V) z := by
  rw [finger, dotProduct_sub, dotProduct_smul, h.q_null, smul_zero, sub_zero,
    X.dot_tail, X.tail_cons, X.cons_zero, mul_zero, zero_add, Z.tail_q]
  simp [dotProduct, euler, fderiv_eq_sum, Fintype.sum_sum_type]

/-- Thus, by Euler homogeneity, contracting further with q recovers
the adjusted phase field itself. -/
lemma Dark.Valid.euler_readout (h : u.Valid z) (v : WAt V z.1) :
    WEq (euler (readout u V)) (readout u V) z := by
  have a := (h.clear_qX v).valid
  have b := h.homogeneous.add a.refl
  refine (b.left.eq ?_).symm.trans b
  filter_upwards [h.transform.near, a.near, h.near_venue] with _ y q g
  intro
  rw [Pi.add_apply, readout, euler, euler, fderiv_add (y.smooth.diff le_top) (q.smooth.diff le_top)]
  rw [add_apply]
  congr 1
  exact (g.qX_euler (q.smooth.diff le_top)).symm

def staves (Φ : Fin 4 → ScalF) (x : ST) : Mat 4 :=
  fun i => grad4 (Φ i) x

variable {Φ : Fin 4 → ScalF}

lemma reg_staves (p : ∀ i, SmoothNear (Φ i) x) : SmoothNear (staves Φ) x :=
  (eventually_all.mpr p).mono fun _ g => contDiffAt_pi.mpr fun i => grad_reg (g i)

/-- The three slopes force linearity of the transform. -/
theorem affine_from_chords (p : ∀ i, SmoothNear (Φ i) z.1)
    (n : (staves Φ z.1).det ≠ 0)
    (g : ∀ j : Fin 3, ∀ᶠ w in 𝓝 z, DeadChord u V (Φ 0) (Φ j.succ) w) :
    u.Aff z := by
  have h := (g 0).self_of_nhds.valid
  have v := (g 0).self_of_nhds.field
  have b : WEq (finger u V (Φ 0)) 0 z := by
    refine silence (A := fun w => staves Φ w.1)
      ((continuousAt_fst.eventually (reg_staves p)).mono fun _ k => k.comp _ contDiffAt_fst) n ?_
    intro i
    unfold staves
    simp_rw [finger_dot]
    induction i using Fin.cases with
    | succ j => exact rippleMix_zero (g j)
    | zero =>
      refine (WAt.zero.eq ((g 0).mono fun w d => ?_)).symm
      intro
      simp [rippleMix, ratio, d.skew]
  have t := silence_dot (h.near_venue.mono fun _ k => k.q_reg) b
  have e := (t.left.eq (h.near_venue.mono fun _ k => k.q_finger)).symm.trans t
  have f := ((h.euler_readout v).symm.trans e).sub (h.clear_qX v).valid.refl
  simp only [readout, add_sub_cancel_right, zero_sub] at f
  exact ⟨-V, v.neg, f.trans (f.right.eq (.of_forall fun _ => by intro; simp [qX]))⟩

/-! ## Choosing a gauge and setting up the chords -/

lemma Bow.reg (p : Bow u φ x) : SmoothNear φ x := p.eik.mono fun _ g => g.1

lemma shadow_zero (h : Bow u φ x) (e : WEq u.y 0 (backRay φ x)) :
    WEq (shadow u φ) 0 x := by
  have t : u.Tuned (backRay φ x) 0 :=
    ⟨WAt.zero, e.trans (e.right.eq (.of_forall fun _ => by intro; simp [qX]))⟩
  have b := (h.fit t).eqn.symm
  exact b.trans (b.right.eq (.of_forall fun _ => by intro; simp))

lemma silent_four (p : ∀ i, Bow u (Φ i) z.1)
    (n : (staves Φ z.1).det ≠ 0)
    (v : ∀ i, Held u (Φ i) V z.1)
    (h : u.Valid z)
    (e : WEq u.y 0 z)
    (b : ∀ i, WEq u.y 0 (backRay (Φ i) z.1)) :
    WEq (readout u V) 0 z := by
  have r := reg_staves fun i => (p i).reg
  have t := silence r n fun i => (v i).eqn.trans (shadow_zero (p i) (b i))
  have k := e.add (Dark.qX_congr h.toReads t)
  exact k.trans (k.right.eq (.of_forall fun _ => by intro; simp [qX]))

lemma StageOK.glass (h : StageOK s R m u) : u.G = s.glass := congrArg tensor h.metric

/-- The basis lets us prescribe the calibrated gauge (`Held`) for
all four inputs simultaneously. -/
lemma hold_four (h : ∀ i, Bow u (Φ i) x)
    (indep : Mat.det (staves Φ x) ≠ 0) :
    ∃ V, ∀ i, Held u (Φ i) V x := by
  let G := staves Φ
  let s : 𝒲 VecF := fun y i => shadow u (Φ i) y
  have hg : SmoothNear G x := reg_staves fun i => (h i).reg
  have hn := hg.det_ne indep
  have hi := (hg.and hn).mono fun _ e => e.1.matInv e.2
  let V : 𝒲 VecF := fun y => (G y).inv.mv (s y)
  refine ⟨V, fun i => ⟨?_, ((h i).valid_shadow.eq ?_).symm⟩⟩
  · suffices WEq V V x from this.left
    refine wEq_each.mpr fun a => WAt.refl (WAt.sum (fun j _ => ?_))
    exact (h j).valid_shadow.smul (hi.mono fun _ r =>
      contDiffAt_pi.mp (contDiffAt_pi.mp r a) j)
  · exact hn.mono fun y r _ => congrFun (Mat.mv_inv_mv r (s y)).symm i

lemma Bow.parallel (p : Bow u φ x) (q : Bow u ψ x)
    (e : (phys u.g x).inv.bil (grad4 φ x) (grad4 ψ x) = 0) :
    ∃ t : ℝ, grad4 ψ x = t • grad4 φ x := by
  rw [p.eik.self_of_nhds.2, q.eik.self_of_nhds.2] at e ⊢
  rw [Mat.bil_neg_left, Mat.bil_neg_right, neg_neg, phys_inv, Mat.smul_bil] at e
  obtain ⟨t, ht, b⟩ := Ray.mom_same_dir p.valid.venue.temporal.temporal
    p.valid.nonzero q.valid.nonzero
    ((mul_eq_zero.mp e).resolve_left (inv_ne_zero (Real.exp_pos _).ne'))
  use t
  rw [Z.q, b, smul_neg, neg_inj]
  simpa only [mul_zero] using! Ray.cov_dil (u.G x) 0 ht.le (backRay φ x).2

lemma stave_cross (p : ∀ i, Bow u (Φ i) x) (n : (staves Φ x).det ≠ 0) (j : Fin 3) :
    (phys u.g x).inv.bil (grad4 (Φ 0) x) (grad4 (Φ j.succ) x) ≠ 0 := by
  intro k
  obtain ⟨t, e⟩ := (p 0).parallel (p j.succ) k
  let a : ST := Pi.single j.succ 1
  have g i : grad4 (Φ i) x ⬝ᵥ _ = a i := congrFun (Mat.mv_inv_mv n a) i
  have b := g j.succ
  rw [e, smul_dotProduct, g] at b
  simp [a] at b

lemma ringing_mix (h : Venue u z)
    (p : Bow u φ z.1) (q : Bow u ψ z.1)
    (n : vibrance u φ z ≠ 0) (n' : vibrance u ψ z ≠ 0)
    (k : (phys u.g z.1).inv.bil (grad4 φ z.1) (grad4 ψ z.1) ≠ 0) :
    Ringing u (mix u φ ψ z) z where
  reg := (p.reg.and q.reg).mono fun _ e => (e.1.const_smul (ratio u φ ψ z)).add e.2
  flat := by
    rw [mix, vibrance_ratio p.reg.self_of_nhds q.reg.self_of_nhds _ n, folio, sub_self, zero_mul]
  loud := by
    rw [mix, grad_comb p.reg.self_of_nhds q.reg.self_of_nhds]
    simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left,
      Mat.bil_smul_right, p.null.self_of_nhds, q.null.self_of_nhds, smul_eq_mul,
      mul_zero, zero_add, add_zero,
      h.sym.bil (grad4 ψ z.1) (grad4 φ z.1), ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n') n) k)

/-! ## Conclusion -/

def weighted (ξ : Bool → ScalF) (a : Bool → ℝ) : Bool → ScalF :=
  fun i => a i • ξ i

/-- Inputs for a resonant interaction on a trip. -/
structure Duet (s : Station C) (u : Dark) (r : Trip) (V : 𝒲 VecF)
    (ξ : Bool → ScalF) (a : Bool → ℝ) : Prop where
  valid : u.Valid r.z
  bow i : Bow u (ξ i) r.event
  held i : Held u (ξ i) V r.event
  freq i : r.k s i = grad4 (ξ i) r.event
  matching (φ : _) : r.Matched s φ → ∀ i, ξ i =ᶠ[𝓝 r.event] φ i
  nz i : a i ≠ 0
  skew i : vibrance u (ξ i) r.z ≠ 0
  ring : Ringing u (weighted ξ a false + weighted ξ a true) r.z

/-- Input from the high-frequency experiment. See Beat.Listening. -/
def Silence (s : Station C) (R : ℝ) (m : Mode) (u : Dark) :=
  ∀ ⦃r V ξ a⦄, r.Valid s R m → Duet s u r V ξ a →
    Dull u V (weighted ξ a false + weighted ξ a true) r.z

namespace Strings

variable (hs : StageOK s R m u) (g : Strings s R m z Φ)
include hs

lemma oblique_iff :
    vibrance u φ z ≠ 0 ↔ (s.glass z.1).inv.bil (grad4 φ z.1) (z.q s.glass) ≠ 0 := by
  rw [vibrance, tangent, ← Mat.bil_eq_dot, phys_inv, Mat.smul_bil,
    show tensor u.g = _ from hs.glass]
  simp [size_ne]

include g

lemma skew i : vibrance u (Φ i) z ≠ 0 := (oblique_iff hs).mpr (g.oblique i)

lemma bow i : Bow u (Φ i) z.1 :=
  ⟨hs.valid _ (g.rays i), hs.glass.symm ▸ g.eik i⟩

lemma near [C.Ready] : ∀ᶠ w in 𝓝 z, Strings s R m w Φ := by
  have h := hs.valid _ g.band
  have p i := (g.bow hs i).reg
  have c := continuousAt_fst (p := z)
  filter_upwards [g.band.near hs.good hs.lobby,
    c.eventually ((reg_staves p).det_ne g.independent),
    c.eventually (eventually_all.mpr fun i => (g.eik i).eventually_nhds),
    c.eventually (eventually_all.mpr fun i =>
      (back_reg (p i).self_of_nhds).continuousAt.eventually ((g.rays i).near hs.good hs.lobby)),
    eventually_all.mpr fun i =>
      (h.v_reg (p i)).self_of_nhds.continuousAt.eventually_ne (g.skew hs i),
    g.pluck.eventually_nhds] with w band indep e a n d
  exact ⟨band, indep, e, a, fun i => (oblique_iff hs).mp (n i), d⟩

lemma dead (silent : Silence s R m u) (t : ∀ i, Held u (Φ i) V z.1) (j : Fin 3) :
    DeadChord u V (Φ 0) (Φ j.succ) z := by
  have b := g.bow hs
  have n := g.skew hs
  have h := hs.valid _ g.band
  have r := ringing_mix h.venue (b _) (b _) (n _) (n _) (stave_cross b g.independent j)
  refine ⟨h, (t 0).valid, (b _).reg, (b _).reg, n _, r, ?_⟩
  rcases lt_or_ge 0 (hgap s z.1) with o | l
  · -- Automatic exterior silence.
    exact Dull.of_zero h r (silent_four b g.independent t h
      (hs.zero _ g.band o) (fun i => hs.zero _ (g.rays i) o))
  -- Here we can run a probe.
  obtain ⟨q, v, rfl, k, d⟩ := g.pluck.self_of_nhds l j
  let c : Bool → ℝ := fun i => cond i 1 (ratio u (Φ 0) (Φ j.succ) q.z)
  have l : weighted (pickPair Φ j) c false + weighted (pickPair Φ j) c true =
      mix u (Φ 0) (Φ j.succ) q.z := by
    simp [weighted, c, pickPair, mix]
  rw [← l]
  refine silent v ⟨h, ?_, ?_, k, d, ?_, ?_, l.symm ▸ r⟩
  · rintro (_ | _) <;> exact b _
  · rintro (_ | _) <;> exact t _
  · rintro (_ | _)
    · exact div_ne_zero (neg_ne_zero.mpr (n _)) (n _)
    · exact one_ne_zero
  · rintro (_ | _) <;> exact n _

end Strings

theorem conclude [C.Ready] (hs : StageOK s R m u) (silent : Silence s R m u)
    (g : Strings s R m z Φ) : u.Aff z := by
  obtain ⟨V, t⟩ := hold_four (g.bow hs) g.independent
  refine affine_from_chords (V := V) (fun i => (g.bow hs i).reg) g.independent (fun j => ?_)
  filter_upwards [g.near hs, continuousAt_fst.eventually (eventually_all.mpr fun i => (t i).near)]
    with _ g t using g.dead hs silent t j

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
