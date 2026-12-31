module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.PricesAndConservativeDerivatives
public import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Linker.Balance


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.StressInverse.Linker

open Analysis.AsymptoticField MovingDomain Set ProbeBudget
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
variable [Scale]

/-!
## Newton bills

Transfer negative bill for `f` to an ordinary bill through one dot
for `∇New f` pullback, via spatial IBP and moving-kernel estimates.
To later price the spatial gradient, we'll use a separate ordinary bill on `f`.
-/

section
variable [Params]

variable {d : ProbeBudget} (c : d.Climate)
open Moments

def phys (d : ProbeBudget) (f : ST → 𝓡) (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  newtonGrad (send d f t)

omit [Params] in
lemma Weak.newton [NearlyInternal.ColKernelTheory] {m n r} (h : Weak m n r) (y) (i) :
    newtonGrad m y i = NearlyInternal.cPDNewton i n y +
      cgrad univ (NearlyInternal.cNewtonDiv r) y i := by
  rw [newtonGrad, h.eq, (NearlyInternal.cPDNewton_op i).add h.regN h.regDiv h.suppN h.suppDiv,
    ← NearlyInternal.dirDerivWithin_cNewton h.regDiv h.suppDiv,
      NearlyInternal.cNewton_cdiv h.regR h.suppR]
  rfl

variable {k : Rate} (e : d.Edition k) {r A : ℝ}

variable {f : ST → 𝓡}

include c in
lemma dirDerivWithin_phys [NearlyInternal.ColKernelTheory] (hf : Parcel d f) {t} (ht : t ∈ d.days)
    (y) (i) :
    HasRegularDerivAlongAt y (asymptoticUnitVec i) (phys d f t)
      (fun j => dirDerivWithin univ (asymptoticUnitVec i)
        (NearlyInternal.cPDNewton j (send d f t)) y) :=
  HasRegularDerivAlongAt.pi (fun j =>
    (((NearlyInternal.cPDNewton_op j).reg (hf.sent c ht)
      (hf.spaceable c ht).supp).regAt Filter.univ_mem).cdat _)

variable [HarmonicTransfer.FarApart]
include c e

lemma post_phys [NearlyInternal.ColKernelTheory]
    (hr : 1 ≤ r) (h : Negative d k r f A) :
    Post (d.press k) (1, 0) r (fun p => phys d f p.1 (d.Y p)) (d.tier.G ^ 2 * A) := by
  have ha := h.nonneg
  obtain ⟨n, v, hn, hv, he, hpn, hpv⟩ := h
  apply Post.pi (by ratify d.tier [ha])
  intro i
  have a := cargo_post c e hr hn hpn (MovingDomain.door_cPDNewton i).cargo
  have b := cargo_post c e hr hv hpv MovingDomain.door_grad_cNewtonDiv.cargo
  apply ((a.add (b.apply i)).congr c.open_yard.isOpen _).mono (by ratify d.tier [ha])
  exact fun p hp => (weak c hn hv he hp.1).newton _ _

end

/-!
## Smooth kernel bills

In pairing `∫ f k` on physical space, both inputs evaluated along the
motion have bills through the time derivative (for `f`, a negative
bill). Integrate by parts in the physical source to use the negative
bill, then pull back to label space to use spacetime bills.
-/

section
variable [Params]

variable [HarmonicTransfer.Return.Baseline] [HarmonicTransfer.FarApart]
  {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
  {d : ProbeBudget} (h : d.World) {l : Rate} (e : d.Edition l)
  {f : ST → 𝓡} {k : Kernel E} {A B r : ℝ}

include h e

lemma pair_regular (hr : 1 ≤ r) (pf : Parcel d f)
    (hf : Post (d.press l) (1, 0) r f A)
    (hk : Post (d.arena (AsymptoticVector3 × AsymptoticVector3)) (1, 0) 1 k B) :
    Post (d.press l) (1, 0) r (fun p => pair d k f p.1 (d.Y p))
      (d.tier.rate 10 * B * A) := by
  have c := h.toClimate
  have rk := hk.loan.reg c.arena.sheet
  have ry := c.yard_move.reg
  let F (p : ST × AsymptoticVector3) := f (p.1.1, p.2) • k (p.1.1, d.Y p.1, d.Y (p.1.1, p.2))
  have rf : RegularOn F (d.yard ×ˢ d.omega) :=
    (pf.reg.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd) fun _ hp => ⟨hp.1.1, hp.2⟩).smul
      (rk.comp (RegularOn.id.fst.fst.prod ((ry.comp RegularOn.id.fst fun _ hp => hp.1).prod
        (ry.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd) fun _ hp => ⟨hp.1.1, hp.2⟩)))
        fun _ hp => ⟨hp.1.1, mem_univ _⟩)
  have bill z (hz : z ∈ d.omega) : Post (d.press l) (1, 0) r (fun p => F (p, z))
      (A * (B * d.tier.bill * d.tier.G)) :=
    let y := h.probe e
    ((hf.alarm hz).from_clock (c.edition_ok e)).smul
      (((y.prod (y.clock (y.post.alarm hz))).pull hk).rate hr)
  have inside p (hp : p ∈ d.yard) : MovingDomain.Inside d.omega d.body (MovingDomain.freeze F p) :=
    (pf.compact hp.1).of_imp fun z _ (he : f (p.1, z) = 0) => by simp [MovingDomain.freeze, F, he]
  have a := hf.nonneg
  have b := hk.nonneg
  have hg := h.post_integral c.open_yard rf inside (by ratify d.tier [a, b]) bill
  apply (hg.congr c.open_yard.isOpen _).mono (by ratify d.tier [a, b])
  exact fun _ hp => pair_label c pf hp.1 _ (row_regular rk hp.1 _)

lemma post_pair (hr : 1 ≤ r) (hf : Negative d l r f A)
    (hk : Post (d.arena (AsymptoticVector3 × AsymptoticVector3)) (1, 0) 1 k B) :
    Post (d.press l) (1, 0) r (fun p => pair d k f p.1 (d.Y p))
      (d.tier.rate 15 * B * A) := by
  have c := h.toClimate
  have ha := hf.nonneg
  have hb := hk.nonneg
  obtain ⟨n, v, pn, pv, he, hn, hv⟩ := hf
  have a := pair_regular h e hr pn hn hk
  have b (i) := pair_regular h e hr (pv.coord i) (hv.apply i)
    (hk.site_dirDerivWithin c.day_clock d.tier.bill_pos
      (v := (0, asymptoticUnitVec i)) (by simp [norm_asymptoticUnitVec]))
  have s := Post.sum (s := Finset.univ) (by ratify d.tier [ha, hb]) (fun i _ => b i)
  apply ((a.sub s).congr c.open_yard.isOpen _).mono (by ratify d.tier [ha, hb])
  exact fun _ hp => pair_weak c hp.1 (weak c pn pv he hp.1) (hk.loan.reg c.arena.sheet) _

end

/-!
## The local body solve — physical calculation

Here `g` is the divergence of the body stress. A rowwise first-order
Newton solver with compact germ gives `-div N = g + f`, `f` the negative
local average. Since each row has symmetric Jacobian,
`div (transpose N) = grad (trace N)`; the skew difference thus gives
the same receipt. We also localize the outputs. Bills are separate.
-/

section
variable [Params]

open Moments

/-- Twice skew part. -/
def spin (A : AsymptoticMatrix3) := A - Aᵀ

/-- Row potential, evaluated physically. -/
def potential (d : ProbeBudget) (R : GermPair) (g : Vec)
    (t : 𝓡) (y : AsymptoticVector3) : AsymptoticMatrix3 :=
  Matrix.of fun i => R.solve (send d (fun p => g p i) t) y

def localN (d : ProbeBudget) (R : GermPair) (g : Vec) (p : ST) : AsymptoticMatrix3 :=
  potential d R g p.1 (d.Y p)

def refund (d : ProbeBudget) (R : GermPair) (g : Vec) (p : ST) : AsymptoticVector3 :=
  fun i => -spaceIntegral fun x => send d (fun q => g q i) p.1 x * R.bump (d.Y p - x)

omit [Params] in
lemma spin_div {M : AsymptoticVector3 → AsymptoticMatrix3} {y} (hm : RegularAt M y)
    (hs : ∀ j, (jacobianWithin univ (fun x => M x j) y).IsSymm) (i) :
    cdiv univ (fun x => spin (M x) i) y =
      cdiv univ (fun x => M x i) y - cgrad univ (fun x => (M x).trace) y i := by
  have dx := hm.cdat
  unfold spin cdiv cgrad
  rw [(dx (asymptoticUnitVec i)).trace.eqn, Matrix.trace, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := (hs j).apply j i
  rw [jacobianWithin_apply, jacobianWithin_apply, ((dx (asymptoticUnitVec j)).rowApply j).eqn,
    ((dx (asymptoticUnitVec i)).rowApply j).eqn] at e
  rw [(((dx (asymptoticUnitVec j)).sub (dx (asymptoticUnitVec j)).transpose).rowApply i).eqn,
    ((dx (asymptoticUnitVec j)).rowApply i).eqn, Matrix.sub_apply, Matrix.transpose_apply, e]
  rfl

variable {d : ProbeBudget} (c : d.Climate) {R : GermPair} (hr : R.Good d.tier.G)
variable {g : Vec} {t : 𝓡}
include c hr

lemma action (hg : Parcel d g) (ht : t ∈ d.days) (i) :
    R.Action d.tier.G (send d (fun p => g p i) t) :=
  hr.action _ ((hg.coord i).sent c ht) ((hg.coord i).spaceable c ht).supp

lemma local_eq (hg : Parcel d g) {p : ST} (hp : p ∈ d.yard) :
    -MovingDomain.sdivY d.Y (spin ∘ localN d R g) p =
      g p + refund d R g p + MovingDomain.gradY d.Y (fun q => (localN d R g q).trace) p := by
  obtain ⟨t, x⟩ := p
  obtain ⟨ht, hx⟩ := hp
  let M := potential d R g t
  let Y := MovingDomain.freeze d.Y t
  let y := Y x
  have hY := c.yard_place ht
  have h := action c hr hg ht
  have hm : RegularAt M y := RegularAt.matrix_of <|
    .pi fun i => (h i).reg.regAt Filter.univ_mem
  ext i
  change -MovingDomain.divAt Y ((fun z => spin (M z) i) ∘ Y) x =
    g (t, x) i + refund d R g (t, x) i + MovingDomain.gradAt Y ((fun z => (M z).trace) ∘ Y) x i
  have hs : RegularAt (fun z => spin (M z) i) y :=
    (hm.sub hm.transpose).rowApply i
  rw [hY.divAt_comp hx hs, hY.gradAt_comp hx hm.trace, spin_div hm (fun j => (h j).jac y),
    neg_sub, sub_eq_add_neg, add_comm]
  refine congrArg (· + _) ?_
  have e := (h i).neg_div y
  rw [send_apply c ht hx] at e
  exact e

variable (room : d.Room)
include room

omit hr in
lemma away (hi : MovingDomain.Inside d.yard d.floor g)
    {p : ST} (hp : p ∈ d.yard) (hne : p ∉ d.floor) (i)
    (x : AsymptoticVector3) (hx : ‖d.Y p - x‖ ≤ d.tier.G⁻¹) :
    send d (fun q => g q i) p.1 x = 0 := by
  by_cases hl : p.1 ∈ d.late
  · by_contra hn
    have hx' := send_support c hp.1 hi (a := x) <|
      show send d g p.1 x ≠ 0 from fun h => hn (by simp [send_coord, h])
    have hy := room _ hp.1 _ hx' (show d.Y p ∈ _ from
      Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    exact hne ⟨hl, (c.yard_place hp.1).inj.mem_of_mem_image c.body_omega hp.2 hy⟩
  · rw [send_coord, send_early c hp.1 hi hl]
    rfl

lemma localN_inside (hg : Parcel d g) (hi : MovingDomain.Inside d.yard d.floor g) :
    MovingDomain.Inside d.yard d.floor (localN d R g) := by
  refine MovingDomain.inside_iff.mpr fun p hp hn => ?_
  ext i j
  exact congrFun ((action c hr hg hp.1 i).vanishes _ (away c room hi hp hn i)) j

lemma refund_inside (hi : MovingDomain.Inside d.yard d.floor g) :
    MovingDomain.Inside d.yard d.floor (refund d R g) := by
  refine MovingDomain.inside_iff.mpr fun p hp hn => ?_
  ext i
  refine neg_eq_zero.mpr <| Eq.trans ?_ (spaceIntegral_zero (d := 3))
  refine congrArg spaceIntegral (funext fun x => ?_)
  rcases le_or_gt ‖d.Y p - x‖ d.tier.G⁻¹ with hx | hx
  · rw [away c room hi hp hn i x hx, zero_mul]
  · rw [hr.support_bump _ hx, mul_zero]

end

/-!
## Patching a P-body stress

Pay local potential and bump via negative estimates through the
magazine. Only need the price of these outputs themselves.
-/

section
variable [Params]

open Moments

variable [HarmonicTransfer.FarApart]
  {d : ProbeBudget}

lemma shift_kernel (c : d.Climate)
    {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    {k : AsymptoticVector3 → E} {B : ℝ}
    (hk : Regular k) (hj : ∀ x, JetBound (steps d.tier.bill⁻¹) k x B) :
    Post (d.arena (AsymptoticVector3 × AsymptoticVector3)).sheet
      (1, 0) 1 (fun p => k (p.2.1 - p.2.2)) B := by
  let L : AsymptoticVector3 × AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
    ContinuousLinearMap.fst _ _ _ - ContinuousLinearMap.snd _ _ _
  apply static_site (f := k ∘ L) c.day_clock d.tier.bill_pos
  · exact hk.comp (RegularOn.id.clm L) (mapsTo_univ _ _)
  · intro x
    refine JetBound.comp_linear L (hj _) fun v (hv : ‖v‖ ≤ _) => ?_
    change ‖v.1 - v.2‖ ≤ _
    rw [Prod.norm_def] at hv
    trop [hv]

variable [HarmonicTransfer.Return.Baseline] [NearlyInternal.ColKernelTheory]

/-- Compact local solve for a P-body stress. -/
public lemma patch [CompactAPI] (h : d.World) (hp : d.tier = .P)
    {T} (ht : MovingDomain.LineExtensionBound d.magazine T 1)
      (hi : MovingDomain.Inside d.yard d.floor T) :
    ∃ J f, Patch d T J f := by
  obtain ⟨R, hR⟩ := CompactAPI.local_solver (B := d.tier.G) (by ratify d.tier [])
  let g := MovingDomain.sdivY d.Y T
  have c := h.toClimate
  have pg : MovingDomain.Inside d.yard d.floor g := hi.sdivY (c.open_yard.isOpen.sdiff c.closed_floor)
  have rt := ht.reg c.magazine_ok.sheet
  have hg : Parcel d g := Parcel.make (c.yard_move.reg_sdivY rt) pg
  obtain ⟨r, hr, hn⟩ := negative_stress c (.make rt hi) ht
  have n := shift_kernel c hR.reg hR.jet
  have b := shift_kernel c hR.regular_bump hR.jet_bump
  have e : d.Edition d.paid.cap := .magazine hp
  have l : MovingDomain.LineExtensionBound d.magazine (localN d R g) (d.tier.rate 25) :=
    (LineExtensionBound.pi (by ratify d.tier []) fun i =>
      (((post_phys c e hr (hn i)).add (post_pair h e hr (hn i) n)).loan.mono
        (by ratify d.tier []))).matrix_of
  let J := spin ∘ localN d R g
  have lj : MovingDomain.LineExtensionBound d.magazine J (d.tier.rate 25) :=
    (l.sub l.transpose).mono (max_le le_rfl le_rfl)
  have ln := l.reg c.magazine_ok.sheet
  have a := localN_inside c hR (h.room hp) hg pg
  refine ⟨J, refund d R g, lj, a.of_imp (fun _ _ h => by simp [J, spin, h]),
    fun _ _ => by simp [J, spin], ?_, refund_inside c hR (h.room hp) pg,
    _, ln.trace, ?_⟩
  · exact LineExtensionBound.pi (by ratify d.tier []) fun i =>
      (post_pair h e hr (hn i) b).loan.neg.mono (by ratify d.tier [])
  · intro p hx
    have he := local_eq c hR hg hx
    have nh := c.open_yard.isOpen.mem_nhds hx
    change -MovingDomain.sdivY d.Y (fun x => T x + J x) p = _ + _
    rw [MovingDomain.sdivY_add (rt.regAt nh) ((lj.reg c.magazine_ok.sheet).regAt nh),
      neg_add, he]
    change -g p + _ = _
    abel

end

/-!
## Paying also the anchored derivative

Evaluating a physical-space field on the motion. To bill an anchored
derivative, it suffices to pay pulled physical-space derivatives,
as the late-norm columns of the frame are affordable.
-/

section
variable [Params]

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {d : ProbeBudget}

/-- Final pair of bills needed for a prize. -/
structure Twin (d : ProbeBudget) (f : ST → E) : Prop where
  post : Post d.journal (1, 0) d.tier.flick f d.tier.issue
  anchor : MovingDomain.LineExtensionBound d.journal (d.anchored 2 f) (d.tier.H * d.tier.issue)

variable [ModelVectorSpace E E₀] {f g : ST → E}

lemma twin [HarmonicTransfer.FarApart] (c : d.Climate)
    {F : 𝓡 → AsymptoticVector3 → E} (hp : Post d.journal (1, 0) d.tier.flick
      (fun p => F p.1 (d.Y p)) d.tier.issue)
    {v : Fin 3 → ST → E} (dv : ∀ i p, p ∈ d.yard →
      HasRegularDerivAlongAt (d.Y p) (asymptoticUnitVec i) (F p.1) (v i p))
    {A} (h : ∀ i, MovingDomain.LineExtensionBound d.journal (v i) A)
    (ha : d.tier.G * A ≤ d.tier.H * d.tier.issue) :
    Twin d (fun p => F p.1 (d.Y p)) := by
  have b := c.beta_bill 2
  refine ⟨hp, ((LineExtensionBound.sum (s := Finset.univ)
    (mul_nonneg b.nonneg (h 0).nonneg)
    (fun i _ => (b.apply i).smul (h i))).mono ha).congr ?_⟩
  rintro ⟨t, x⟩ hx
  have y := c.yard_move.regAt hx
  have e : HasRegularDerivAlongAt x (d.axis 2 (t, x))
    (MovingDomain.freeze d.Y t) (d.beta 2 (t, x)) := by
    rw [beta_frame, MovingDomain.frame_mulVec y, ← MovingDomain.dirDerivWithin_freeze y]
    exact y.freeze.cdat _
  rw [anchored, ← (hp.germ hx).dirDerivWithin_right]
  refine (((dv 0 _ hx).reg.cdat _).comp (f := MovingDomain.freeze d.Y t) e).eqn.trans
    ((dirDerivWithin_eq_sum_asymptoticUnitVec ..).trans ?_)
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (dv i _ hx).eqn

lemma Twin.add (h : Twin d f) (k : Twin d g) : Twin d (fun p => f p + g p) where
  post := h.post.add_same k.post
  anchor := (h.anchor.add_same k.anchor).congr fun _ hp =>
    (((h.post.germ hp).cdat _).add ((k.post.germ hp).cdat _)).eqn

lemma Twin.sum {G : Fin 3 → ST → E} (h : ∀ i, Twin d (G i)) :
    Twin d (fun p => ∑ i, G i p) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

lemma Twin.matrix {G : Fin 3 → Vec} (h : ∀ i, Twin d (G i)) :
    Twin d (fun p => Matrix.of fun i => G i p) where
  post := (Post.pi (h 0).post.nonneg fun i => (h i).post).matrix_of
  anchor := (LineExtensionBound.pi
    (h 0).anchor.nonneg fun i => (h i).anchor).matrix_of.congr
    fun _ hp => (HasRegularDerivAlongAt.pi fun i => ((h i).post.germ hp).cdat _).matrix_of.eqn

lemma Twin.reflect {M : Stress} (h : Twin d M) :
    Twin d (fun p => Moments.reflect (M p)) where
  post := ((h.post.add_same h.post.transpose).sub (h.post.trace.smul (Post.const 1))).mono (by simp)
  anchor := by
    apply (((h.anchor.add_same h.anchor.transpose).sub
      (h.anchor.trace.smul (LineExtensionBound.const _ (1 : AsymptoticMatrix3)))).mono
        (by simp)).congr
    intro p hp
    have t := (h.post.germ hp).cdat (0, d.axis 2 p)
    exact ((t.add t.transpose).sub (t.trace.smul_const _)).eqn

end

/-!
## Symmetric inverse — physical calculation

Using the moving atlas of the station. Bills are separate.
-/

section
variable [Params]

open Moments

/-- Symmetric antidivergence solution (labels). -/
def inverse (d : ProbeBudget) (R : SymKernel) (m : Vec) (p : ST) :=
  R.solve p.1 (send d m p.1) (d.Y p)

variable {d : ProbeBudget} (c : d.Climate) {R : SymKernel} {m : Vec}

omit [Params] in
lemma solve_zero [NearlyInternal.ColKernelTheory] (t y) : R.solve t 0 y = 0 := by
  have h : (Matrix.of fun _ : Fin 3 => newtonGrad 0 y) = 0 := by
    ext i j
    exact congrFun (NearlyInternal.cPDNewton_op j).zero y
  rw [SymKernel.solve]
  erw [h]
  simp [reflect, spaceIntegral_zero]

include c

lemma inverse_eq {B Γ} {p : ST} (hp : p ∈ d.yard)
    (ha : R.Action B Γ p.1 (send d m p.1)) :
    -(MovingDomain.sdivY d.Y (inverse d R m)) p = m p := by
  obtain ⟨t, x⟩ := p
  obtain ⟨ht, hx⟩ := hp
  let Y := MovingDomain.freeze d.Y t
  let M := R.solve t (send d m t)
  have h : RegularAt M (Y x) := ha.reg.regAt Filter.univ_mem
  ext i
  rw [← send_apply c ht hx (f := m)]
  refine (congrArg Neg.neg ((c.yard_place ht).divAt_comp hx (h.rowApply i))).trans
    (Eq.trans ?_ (ha.neg_div _ i))
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  exact congrFun ((h.cdat (asymptoticUnitVec j)).rowApply i).eqn j

lemma inverts [NearlyInternal.ColKernelTheory] {core Γ Γ' q w b j} (st : d.Station core Γ Γ' q w b j)
    (hr : R.Good d.tier.G d.days w Γ')
    (hm : Parcel d m) (hi : MovingDomain.Inside d.yard (d.late ×ˢ core) m)
    (hmean : ∀ t ∈ d.days, d.total m t = 0)
    (htorque : ∀ t ∈ d.days, ZeroTorque (send d m t)) :
    Inverts d m (inverse d R m) := by
  have a (t) (ht : t ∈ d.days) :=
    hr.action t ht _ (hm.sent c ht)
      ((send_support c ht hi).trans (st.covers t ht))
      ((hm.total c ht).trans (hmean t ht)) (htorque t ht)
  refine ⟨fun _ hp => (a _ hp.1).symm _, fun _ hp => inverse_eq c hp (a _ hp.1), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ hn
  refine ⟨?_, (c.yard_place ht).inj.mem_of_mem_image c.body_omega hx
    (st.outer t ht ((a t ht).support hn))⟩
  by_contra hl
  apply hn
  change R.solve t _ _ = _
  rw [send_early c ht hi hl, solve_zero]

end

/-!
## Prizing a balanced force

A balanced letter can be realized as negative divergence of a symmetric
stress within Late body, paid as in `Prize`.
-/

section
variable [Params]

open Moments

omit [Params] in
lemma solve_eq (d : ProbeBudget) (R : SymKernel) (g : Vec) (t y) :
    R.solve t (send d g t) y =
      reflect (Matrix.of fun i => phys d (fun p => g p i) t y) +
      ∑ i, pair d (R.smooth i) (fun p => g p i) t y := by
  simp_rw [SymKernel.solve, phys, pair, send_coord]

variable [HarmonicTransfer.Return.Baseline] [HarmonicTransfer.FarApart]
  [NearlyInternal.ColKernelTheory]
  {d : ProbeBudget} (h : d.World)
  {core Γ Γ' q w b j} (st : d.Station core Γ Γ' q w b j)
  {g : Vec}

include h st

lemma twin_solve {R : SymKernel} (hr : R.Good d.tier.G d.days w Γ')
    (hg : d.Letter core g (d.tier.rate 25 * d.tier.closing)) :
    Twin d (inverse d R g) := by
  have c := h.toClimate
  have p := (parcel_letter c hg st.core_subset).coord
  have n := negative_letter c hg st.core_subset
  have hr₁ : 1 ≤ d.tier.flick := by ratify d.tier []
  unfold inverse
  simp_rw [solve_eq]
  apply Twin.add
  · refine (Twin.matrix (fun i => ?_)).reflect
    have a := post_phys c .journal hr₁ (n i)
    have pass k j := ((MovingDomain.door_dirDerivWithin_cPDNewton k j).cargo.lineExtensionBound_pull
      (c.edition_passage .journal 0)
      ((p i).lading c) (hg.loan.apply i)).congr (pull_eq c)
    exact twin c (a.mono (by ratify d.tier []))
      (fun _ _ hp => dirDerivWithin_phys c (p i) hp.1 _ _)
      (fun k => LineExtensionBound.pi (pass k 0).nonneg (pass k))
      (by ratify d.tier [])
  · refine Twin.sum fun i => ?_
    have m := hr.smooth i
    have s := st.priced c m
    exact twin c ((post_pair h .journal hr₁ (n i) s).mono (by ratify d.tier []))
      (fun _ _ hp => dirDerivWithin_pair c (p i) m.reg hp.1 _ _)
      (fun k => (post_pair h .journal hr₁ (n i)
        (s.site_dirDerivWithin c.day_clock d.tier.bill_pos (v := (asymptoticUnitVec k, 0))
          (by simp [norm_asymptoticUnitVec]))).loan)
      (by ratify d.tier [])

/-- Compact symmetric antidivergence with both bills. -/
public lemma prize [CompactAPI] {m K} (bala : Balance d core m K g) :
    ∃ U, Prize d g U := by
  obtain ⟨R, hr⟩ := CompactAPI.sym_solver st.prices st.atlas
  have c := h.toClimate
  have t := twin_solve h st hr bala.letter
  exact ⟨_, inverts c st hr (parcel_letter c bala.letter st.core_subset)
    bala.letter.inside bala.mean bala.torque,
    t.post, t.anchor⟩

end

end PressureFeedback.StressInverse.Linker

end

end OAI.MathematicalPhysics.NavierStokes
