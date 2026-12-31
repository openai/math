module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Cylinder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Shooting theorem for warm pencils

For the normalized ray launch of ADS `tprivate` we work with a small
parameter, over K. The normalized metric γ respects the
warmth estimates and comes as a family over spectator variables.

* `Weather` = a graded warm metric. Here we obtain stability and
  some two-point bounds for the metric and its gradient.
* In each local zone, for a fixed spectator, we make a choice
  `Rig` of gauge shift (in outer pencils this will be zero). We can
  still use this frame to examine what happens with spectators
  moving microscopically; the shift itself stays fixed.
* We subtract off the linear Minkowski field from the shifted field,
  giving `excess`. To estimate it in a tube of momenta near
  the pole, we use exact identities for the shifted field at the
  pole. These identities involve the *derivative* of the eikonal
  residual. This gives the key small Lipschitz bound in phase
  space.
* Joint microscopic stability of `excess` follows from this bound,
  the other direction of variation (spectators) being tamer.

All estimates are in belt units. A second part takes care of
estimates for the launch momentum. Then a third puts the shooting
argument together.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KSolve KArith

section
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

open Set ZoomCalc.BigZ

/-! ## Warmth -/

variable {ρ : Type}
local notation "V" => (ρ → K)

structure Weather (w : ℝ) (g : Grade) (m : Mount K) (γ : V → Metric K) : Prop
    extends warm : Warm w g.ε m γ

/-- Overall service region in belt positions. -/
def service (w : ℝ) : Set (Space K) :=
  core (width w) {x | mer x ≤ 3.5}

variable {w : ℝ} {g : Grade} {m : Mount K} {γ : (ρ → K) → Metric K}
  {t z : K} {v : ρ → K} {x y : Space K}

local notation "W" => width w
local notation "U" => service w
local notation "Z" => m.zone w t z

theorem service_pad : Pad W U := core_pad

theorem service_mer (hx : x ∈ U) : mer x ≤ 3.5 :=
  hx mem_disc_self

theorem service_front (hx : x ∈ U) : Front x :=
  mer_box ((service_mer hx).trans (show (3.5:K) ≤ 10 by karith))

theorem Tuned.zone_service (h : Tuned w g m) : Z ⊆ U :=
  fun _ hx _ hy => h.box_mer (core_subset (core_pad hx hy))

/-! ### Some grade abbreviations in proofs -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x : A}

theorem Bound.of_nat {n : ℕ} (h : size x ≤ g.ε ^ n) : Bound g n x :=
  ⟨h.trans_eq (g.nat n).symm⟩

theorem Bound.nat {n : ℕ} (h : Bound g n x) : size x ≤ g.ε ^ n :=
  h.val.trans_eq (g.nat n)

theorem Bound.of_inv_nat {n : ℕ} (h : size x ≤ (g.ε ^ n)⁻¹) :
    Bound g (-(n:ℤ)) x :=
  ⟨by rw [← g.inv, g.nat]; exact h⟩

variable [GenericTheory] {i : ℤ}

theorem Bound.price (h : Bound g i x) (hi : 0 ≤ i) : Price 0 x :=
  price_of_size (h.val.trans ((g.unit hi).trans (by karith)))

end

namespace Weather
variable (h : Weather w g m γ)
include h

theorem tune : Tuned w g m := ⟨h.ready⟩

theorem temper (v) (hx : x ∈ U) :
    Bound g 5500 (γ v x - keta 4) :=
  Bound.of_nat ((h.slice v).metric (service_mer hx))

theorem deriv (v) (hx : x ∈ U) (i) :
    Bound g 5500 (pd i (γ v) x) :=
  Bound.of_nat ((h.slice v).deriv (service_mer hx) i)

theorem reg :
    Reg W (univ ×ˢ U) (Function.uncurry γ) :=
  ⟨.prod .univ service_pad, h.lifts.mono (subset_univ _),
    fun hx => (h.hol (service_mer hx.2) _).mono (disc_anti h.tune.wide)⟩

variable [GenericTheory]

theorem sound (v) (hx : x ∈ U) : Sound (γ v x) :=
  sound_of_near ((h.temper v hx).val.trans
    ((g.thin (by decide)).trans (by karith)))

variable [Finite ρ]

theorem medium (v) : Medium W U (γ v) :=
  ⟨h.reg.right (mem_univ v) service_pad, h.sound v,
    fun hx => h.symm (service_mer hx) v⟩

variable [ArcTheory]

theorem soft (v) (hx : x ∈ U) :
    Soft W (v,x) (Function.uncurry γ) := by
  refine ⟨Stable.of_deriv (h.reg.hol ⟨trivial,hx⟩) ?_, (h.sound v hx).price, h.tune.nn⟩
  rintro ⟨v',x'⟩ hz ⟨a,b⟩ hp
  have hx' : x' ∈ U := service_pad hx (mem_disc.mp hz).snd
  rw [dif_split (h.reg.atZ ⟨trivial,hx'⟩)]
  refine (h.rate (service_mer hx') v' a hp.fst).add ?_
  change Price 0 (difZ (γ v') x' b)
  simpa only [zero_add] using dif_price ((h.medium v').reg.atZ hx') hp.snd
    (fun i => (h.deriv v' hx' i).price (by decide))

theorem soft_inv (v) (hx : x ∈ U) :
    Soft W (v,x) (fun p => (γ p.1 p.2)⁻¹) :=
  (h.soft v hx).matInv (h.sound v hx).det.low

variable [TransferTheory] [FilterTheory]

omit [GenericTheory] in
theorem reg_deriv (i) :
    Reg W (univ ×ˢ U) (fun p => pd i (γ p.1) p.2) :=
  h.reg.partialRight i

theorem soft_deriv (v) (hx : x ∈ U) (i) :
    Soft W v (fun p => pd i (γ p) x) :=
  ⟨.of_deriv (((h.reg_deriv i).left .univ hx).hol (mem_univ v))
      (fun v _ => h.rate_deriv (service_mer hx) i v),
    (h.deriv v hx i).price (by decide), h.tune.nn⟩

end Weather

/-! ## Pairing in one zone -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {δ : K} {i : ℤ} {x y u : A}

theorem Gap.shift (h : Gap g δ i x y) (u : A) : Gap g δ i (x-u) (y-u) :=
  ⟨by rw [sub_sub_sub_cancel_right]; exact h.diff⟩

theorem Gap.unshift (h : Gap g δ i (x-u) (y-u)) : Gap g δ i x y :=
  ⟨by rw [← sub_sub_sub_cancel_right x y u]; exact h.diff⟩

end

variable {δ : K}

namespace Weather

variable [Finite ρ] [GenericTheory] (h : Weather w g m γ)
include h

theorem reg_zone (v) : Reg W Z (γ v) :=
  (h.medium v).reg.mono h.tune.zone_service zone_pad

variable [ArcTheory] [IntegrationTheory]

theorem pair_temper (v) (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y) :
    Pair g δ 5499 (γ v x - keta 4) (γ v y - keta 4) :=
  (((h.reg_zone v).lip_gap zone_convex hx hy hd
    (fun _ hx i => h.deriv v (h.tune.zone_service hx) i)).shift _).pair
      ((h.temper v (h.tune.zone_service hx)).weaken (by decide))
      ((h.temper v (h.tune.zone_service hy)).weaken (by decide))

theorem pair_perturb (v) (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y) :
    Pair g δ 5493 ((γ v x)⁻¹ - keta 4) ((γ v y)⁻¹ - keta 4) :=
  (h.pair_temper v hx hy hd).inv_perturb (h.sound v (h.tune.zone_service hx))
    (h.sound v (h.tune.zone_service hy)) (by decide)

theorem pair_inv (v) (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y) :
    Pair g δ (-1) (γ v x)⁻¹ (γ v y)⁻¹ := by
  have := (h.pair_perturb v hx hy hd).plus ((Bound.eta g).self hd.nn)
  rw [sub_add_cancel,sub_add_cancel] at this
  exact this

variable [TransferTheory] [FilterTheory]

theorem pair_deriv (v) (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 5000 x y) (i) :
    Pair g δ 999 (pd i (γ v) x) (pd i (γ v) y) :=
  ((h.reg_zone v).partialReg i).lip_pair zone_convex hx hy hd
    (fun _ hx => h.deriv v (h.tune.zone_service hx) i)
    (fun _ hx j => .of_inv_nat ((h.slice v).second
      (service_mer (h.tune.zone_service hx)) j i))

theorem pair_outer (v) (hm : m.inner = false) (hx : x ∈ Z) (hy : y ∈ Z)
    (hd : Gap g δ 0 x y) (i) :
    Pair g δ 5499 (pd i (γ v) x) (pd i (γ v) y) :=
  ((h.reg_zone v).partialReg i).lip_pair zone_convex hx hy hd
    (fun _ hx => h.deriv v (h.tune.zone_service hx) i)
    (fun _ hx j => .of_nat ((h.slice v).outer hm
      (service_mer (h.tune.zone_service hx)) (zone_outer hm hx) j i))

end Weather

/-! ## Rigging the pencil at a fixed setting -/

/-- Choice of local gauge shift. In inner pencils a supplied
gauge is the witness; the outer condition records vanishing
globally (only local information used in estimates). -/
structure Rig (w : ℝ) (g : Grade) (m : Mount K) (γ : V → Metric K)
    (v : V) (t z : K) (d : Space K → Space K) : Prop
    extends weather : Weather w g m γ where
  inner : m.inner = true → ∃ f, Gauge w g.ε m (γ v) (m.corridor t z) f ∧ d = grad f
  outer : m.inner = false → d = (fun _ => 0)

theorem Weather.rig (h : Weather w g m γ) (v t z) :
    ∃ d, Rig w g m γ v t z d := by
  cases he : m.inner
  · exact ⟨fun _ => 0, h, by simp [he], fun _ => rfl⟩
  obtain ⟨f,hf⟩ := (h.slice v).inner he t z
  exact ⟨grad f, h, fun _ => ⟨f,hf,rfl⟩, by simp [he]⟩

variable {d : Space K → Space K}

theorem pd_const {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (c : A) (i) :
    pd i (fun _ => c) = fun _ => 0 :=
  funext fun _ => (HasDifZ.const _).difZ

namespace Rig
variable (h : Rig w g m γ v t z d)
include h

theorem pd_outer (hm : m.inner = false) (i) :
    pd i d = fun _ => 0 := by rw [h.outer hm, pd_const]

section
variable [GenericTheory]

theorem shift_size (hx : x ∈ Z) : Bound g 5500 (d x) := by
  cases he : m.inner
  · rw [h.outer he]
    exact .zero
  obtain ⟨f,hf,rfl⟩ := h.inner he
  exact Bound.of_nat (hf.shift (zone_inner he hx))

theorem pd_size (hx : x ∈ Z) (i) : Bound g 5500 (pd i d x) := by
  cases he : m.inner
  · rw [h.pd_outer he]
    exact .zero
  obtain ⟨f,hf,rfl⟩ := h.inner he
  exact Bound.of_nat (hf.deriv (zone_inner he hx) i)

theorem second_size (hx : x ∈ Z) (i j) : Bound g (-4000) (pd i (pd j d) x) := by
  cases he : m.inner
  · rw [h.pd_outer he, pd_const]
    exact .zero
  obtain ⟨f,hf,rfl⟩ := h.inner he
  exact Bound.of_inv_nat (hf.second (zone_inner he hx) i j)

end

private theorem reg_gauge {f} (hm : m.inner = true)
    (hf : Gauge w g.ε m (γ v) (m.corridor t z) f) : Reg W Z f :=
  ⟨zone_pad, hf.lifts.mono (zone_inner hm),
    fun hx => (hf.hol (zone_inner hm hx)).mono (disc_anti h.tune.wide)⟩

variable [ArcTheory]

theorem symm_jac (hx : x ∈ Z) : (jac d x).IsSymm := by
  cases he : m.inner
  · rw [h.outer he]
    simp only [jac,pd_const,Pi.zero_apply]
    exact Matrix.ext fun _ _ => rfl
  obtain ⟨f,hf,rfl⟩ := h.inner he
  exact symmetric_hessian ((h.reg_gauge he hf).atZ hx)

variable [TransferTheory] [FilterTheory]

theorem reg_shift : Reg W Z d := by
  cases he : m.inner
  · rw [h.outer he]
    exact .const zone_pad _
  obtain ⟨f,hf,rfl⟩ := h.inner he
  exact (h.reg_gauge he hf).gradReg

theorem boostable : Boostable d Z :=
  ⟨h.reg_shift.lifts, h.reg_shift.atZ,
    h.reg_shift.tangent_lifts.mono (fun _ hx => ⟨hx,trivial⟩)⟩

variable [GenericTheory]

theorem soft_shift (hx : x ∈ Z) : Soft W x d :=
  ⟨stable_pd (h.reg_shift.hol hx)
    (fun _ hy i => (h.pd_size (zone_pad hx hy) i).price (by decide)),
    (h.shift_size hx).price (by decide), h.tune.nn⟩

variable [IntegrationTheory]

theorem pair_shift (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y) :
    Pair g δ 5499 (d x) (d y) :=
  h.reg_shift.lip_pair zone_convex hx hy hd
    (fun _ => h.shift_size) (fun _ => h.pd_size)

theorem pair_pd (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 5000 x y) (i) :
    Pair g δ 999 (pd i d x) (pd i d y) :=
  (h.reg_shift.partialReg i).lip_pair zone_convex hx hy hd
    (fun _ hx => h.pd_size hx i) (fun _ hx j => h.second_size hx j i)

end Rig

/-! ## Flat phase flow field -/

/-- Linear field in Minkowski geometry. -/
def drift (y : Phase) : Phase :=
  (-(keta 4 *ᵥ y.2), 0)

section

variable {A R : Type} [AddCommGroup A] [Prices A] [Arcs A] [Reps A R]

theorem Reg.drift {S : Set A} {f : A → Phase} (h : Reg w S f) :
    Reg w S (fun y => drift (f y)) :=
  (((Reg.const h.pad _).mulVec h.snd).neg).pair (.const h.pad 0)

theorem drift_reg : Reg w univ drift :=
  (Reg.id .univ).drift

theorem drift_zero : drift 0 = 0 := by simp [drift]

theorem drift_add (y u) : drift (y + u) = drift y + drift u := by
  refine Prod.ext ?_ (add_zero _).symm
  rw [drift,drift,drift,Prod.snd_add,Matrix.mulVec_add]
  exact neg_add _ _

variable [GenericTheory]

theorem drift_size (y) : size (drift y) ≤ size y :=
  size_prod_le ((Cart.size_neg _).trans_le ((eta_vec_size _).trans_le (size_snd_le _)))
    (Cart.size_zero.trans_le (Cart.size_nonneg _))

theorem drift_lip (y u) :
    size (drift y - drift u) ≤ size (y-u) := by
  have e : drift y = drift (y-u) + drift u := by rw [← drift_add, sub_add_cancel]
  rw [e, add_sub_cancel_right]
  exact drift_size _

theorem stable_drift (w y) : Stable w y drift :=
  ⟨drift_reg.hol (mem_univ _),
    fun _ hx => high_of_size (Cart.high_size.mpr (mem_disc.mp hx)) (drift_lip ..)⟩

theorem Bound.drift {i u} (h : Bound g i u) : Bound g i (drift u) :=
  ⟨(drift_size _).trans h.val⟩

theorem Pair.drift {i u v} (h : Pair g δ i u v) :
    Pair g δ i (drift u) (drift v) :=
  ⟨h.left.drift,h.right.drift,(drift_lip ..).trans h.diff⟩

end

/-! ## Excess -/

/-- Shifted vector field minus the linear field. -/
def excess (d : Space K → Space K) (γ : Metric K) (y : Phase) : Phase :=
  tilt d (field γ) y - drift y

/-- Shifted velocity. -/
def slide (d : Space K → Space K) (γ : Metric K) (y : Phase) : Space K :=
  -((γ y.1)⁻¹ *ᵥ (y.2 + d y.1))

/-- At the pole, gauged eikonal residual. -/
def stress (m : Mount K) (d : Space K → Space K) (γ : Metric K) (x : Space K) :=
  ham γ x (m.pole x + d x)

section

variable (d) (G : Metric K)

theorem slide_inc (x p q) :
    slide d G (x,p) - slide d G (x,q) = -((G x)⁻¹ *ᵥ (p-q)) := by
  simp only [slide]
  rw [neg_sub_neg, ← Matrix.mulVec_sub, add_sub_add_right_eq_sub,
    ← Matrix.mulVec_neg, neg_sub]

theorem excess_slide (y) :
    (excess d G y).1 = slide d G y - -(keta 4 *ᵥ y.2) := rfl

theorem excess_fst (y) :
    (excess d G y).1 = -((((G y.1)⁻¹ - keta 4) *ᵥ y.2) + (G y.1)⁻¹ *ᵥ d y.1) := by
  rw [excess_slide, slide, Matrix.mulVec_add, Matrix.sub_mulVec]
  abel

theorem excess_snd_tilt (y) :
    (excess d G y).2 = (field G (boost d y)).2 - difZ d y.1 (slide d G y) :=
  sub_zero _

end

namespace Rig

variable [Finite ρ] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable (h : Rig w g m γ v t z d)
include h

/-- Formula in any spectator slice. -/
theorem excess_snd (r) {u : Phase} (hx : u.1 ∈ Z) (i) :
    (excess d (γ r) u).2 i =
      let s := slide d (γ r) u;
      -((s ⬝ᵥ (pd i (γ r) u.1 *ᵥ s)) / 2) - (pd i d u.1 ⬝ᵥ s) := by
  rw [excess_snd_tilt, Pi.sub_apply,
    (h.medium r).field_snd (show (boost d u).1 ∈ U from h.tune.zone_service hx),
    dif_component_of_symm (h.reg_shift.atZ hx) (h.symm_jac hx)]
  rfl

/-! ### Joint regularity -/

local notation "D" => (Set.prod univ (Set.prod Z univ) : Set (V × Phase))

theorem reg_excess :
    Reg W D (fun p => excess d (γ p.1) p.2) := by
  have hp : Pad W D := .prod .univ (.prod zone_pad .univ)
  have hh := (Reg.id hp).snd
  have sx (p : V × Phase) (_ : p ∈ D) : Stable W p (fun p => p.2.1) :=
    Stable.id.snd.fst
  have xm : MapsTo (fun p => p.2.1) D Z :=
    fun _ he => he.2.1
  have ds := h.reg_shift.comp hp hh.fst.lifts sx xm

  have joint (f : V × Space K → Square K) (hf : Reg W (univ ×ˢ U) f) :
      Reg W D (fun p => f (p.1,p.2.1)) :=
    hf.comp hp ((Reg.id hp).fst.pair hh.fst).lifts
      (fun p he => Stable.id.fst.pair (sx p he))
      (fun _ he => ⟨trivial,h.tune.zone_service (xm he)⟩)

  have inv := joint _ (h.reg.matInv (fun y hy => (h.sound y.1 hy.2).det))
  have s : Reg W D (fun p => slide d (γ p.1) p.2) :=
    (inv.mulVec (hh.snd.add ds)).neg
  refine (s.sub hh.drift.fst).pair (Reg.pi (fun i => ?_))
  have mat := joint _ (h.reg_deriv i)
  have di := (h.reg_shift.partialReg i).comp hp hh.fst.lifts sx xm
  exact (((s.dot (mat.mulVec s)).divConst 2).neg.sub (di.dot s)).congr
    (fun p he => (h.excess_snd p.1 he.2.1 i).symm)

theorem soft_spectator {u : Phase} (hx : u.1 ∈ Z) (hp : Price 0 u.2) :
    Soft W v (fun p => excess d (γ p) u) := by
  have nn := h.tune.nn
  have hm := h.tune.zone_service hx
  have inv : Soft W v (fun p => (γ p u.1)⁻¹) :=
    (h.soft_inv v hm).comp (f := fun p => (p,u.1)) (.pair .id (.const _))
  have hs : Soft W v (fun p => slide d (γ p) u) :=
    (inv.mulVec (.const nn (hp.add (h.soft_shift hx).price))).neg

  have eta := (Bound.eta g).price (by decide)
  refine (hs.sub (((Soft.const nn eta).mulVec (.const nn hp)).neg)).pair
    (Soft.pi (fun i => ?_))
  have left := hs.dot ((h.soft_deriv v hm i).mulVec hs)
  have half := left.div (.const nn (price_of_abs (show |(2:K)| ≤ _ by ksolve [])))
    (low_of_pos (by karith))
  change Soft W v (fun p => (excess d (γ p) u).2 i)
  simp only [h.excess_snd _ hx]
  exact half.neg.sub ((Soft.const nn ((h.pd_size hx i).price (by decide))).dot hs)

/-! ## Pole identity -/

variable [ElemTheory]

omit [Finite ρ] [GenericTheory] [TransferTheory] [FilterTheory] in
theorem pole_reg : Reg W Z m.pole :=
  h.tune.reg_pole h.tune.nn zone_pad
    (fun _ hx => service_front (h.tune.zone_service hx))

theorem stress_reg : Reg W Z (stress m d (γ v)) :=
  have M := ((h.medium v).reg_inv.mono h.tune.zone_service zone_pad)
  have p := h.pole_reg.add h.reg_shift
  ((p.dot (M.mulVec p)).neg).divConst 2

/-- Cancellation at the pole: differentiated stress is a good
proxy for minus the vertical component of the field. Indeed,
by the chain rule the discrepancy is differential-of-pole
paired with the velocity; but the Minkowski velocity pairs to
zero by flat nullity, so we can pair with just the excess velocity.

Crucially, this is an identity in an open set, so it controls
transverse variation too. In inner pencils the gauge conditions
already bound two derivatives of the stress. -/
theorem pole_identity (hx : x ∈ Z) (i) :
    (excess d (γ v) (x,m.pole x)).2 i =
      (pd i m.pole x ⬝ᵥ (excess d (γ v) (x,m.pole x)).1) -
      pd i (stress m d (γ v)) x := by
  have hx' := h.tune.zone_service hx
  have p := (has_pd (h.pole_reg.atZ hx) i).add (has_pd (h.reg_shift.atZ hx) i)
  let a := boost d (x,m.pole x)
  have he := (h.medium v).reg_energy.atZ (x := a) ⟨hx',trivial⟩
  have e : pd i (stress m d (γ v)) x =
      difZ (energy (γ v)) a (Pi.single i 1, pd i m.pole x + pd i d x) :=
    ((HasDifZ.id.pair p).comp he).difZ
  rw [(h.medium v).dif_energy (show a.1 ∈ U from hx')] at e
  simp only [dotProduct_single, mul_one] at e
  rw [dotProduct_comm, add_dotProduct] at e
  have orth := h.tune.pd_pole_dot h.tune.nn zone_pad
    (fun _ hx => service_front (h.tune.zone_service hx)) hx i
  rw [excess_snd_tilt, Pi.sub_apply, dif_component_of_symm
    (h.reg_shift.atZ hx) (h.symm_jac hx), excess_slide, dotProduct_sub, dotProduct_neg,
    orth, e]
  rw [show slide d (γ v) (x, m.pole x) = (field (γ v) a).1 from rfl]
  abel

variable [IntegrationTheory]

theorem pair_stress (hm : m.inner = true)
    (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y) (i) :
    Pair g δ 5499 (pd i (stress m d (γ v)) x) (pd i (stress m d (γ v)) y) := by
  obtain ⟨f,hf,rfl⟩ := h.inner hm
  have hb x (hx : x ∈ Z) := hf.error_deriv (zone_inner hm hx) i
  have hd' x (hx : x ∈ Z) j := hf.error_second (zone_inner hm hx) j i
  exact (h.stress_reg.partialReg i).lip_pair zone_convex hx hy hd
    (fun x hx => Bound.of_nat ((Cart.size_k _).trans_le (hb x hx)))
    (fun x hx j => Bound.of_nat ((Cart.size_k _).trans_le (hd' x hx j)))

end Rig

/-! ## Perturbation in momenta -/

theorem Pair.half [GenericTheory] {a b : K} {i} (h : Pair g δ i a b) :
    Pair g δ (i-1) (a/2) (b/2) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  simpa only [add_zero] using h.mul ((Bound.unit g (show |(2:K)⁻¹| ≤ 1 by ksolve [])).self h.nn)

namespace Rig

variable [Finite ρ] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable (h : Rig w g m γ v t z d)
include h

theorem excess_diff (hx : x ∈ Z) (p q i) :
    let s := slide d (γ v) (x,p)
    let l := slide d (γ v) (x,q)
    let M := pd i (γ v) x
    (excess d (γ v) (x,p)).2 i - (excess d (γ v) (x,q)).2 i =
      -((((s-l) ⬝ᵥ (M *ᵥ s)) + (l ⬝ᵥ (M *ᵥ (s-l)))) / 2) - (pd i d x ⬝ᵥ (s-l)) := by
  rw [h.excess_snd v (u := (x,p)) hx, h.excess_snd v (u := (x,q)) hx]
  simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
  karith

variable [IntegrationTheory] {p p' q q' : Space K}

omit [TransferTheory] [FilterTheory] in
theorem pair_slide_inc (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y)
    (hs : Pair g δ 4900 (p-q) (p'-q')) :
    Pair g δ 4897 (slide d (γ v) (x,p) - slide d (γ v) (x,q))
      (slide d (γ v) (y,p') - slide d (γ v) (y,q')) := by
  rw [slide_inc, slide_inc]
  exact ((h.pair_inv v hx hy hd).mulVec hs).neg

theorem pair_slide (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y)
    (hp : Pair g δ (-20) p p') :
    Pair g δ (-24) (slide d (γ v) (x,p)) (slide d (γ v) (y,p')) :=
  ((h.pair_inv v hx hy hd).mulVec (hp.plus (h.pair_shift hx hy hd))).neg

theorem pair_excess_fst (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y)
    (hp : Pair g δ (-20) p p') :
    Pair g δ 5470 (excess d (γ v) (x,p)).1 (excess d (γ v) (y,p')).1 := by
  rw [excess_fst,excess_fst]
  exact (((h.pair_perturb v hx hy hd).mulVec hp).plus
    ((h.pair_inv v hx hy hd).mulVec (h.pair_shift hx hy hd))).neg

/-- Costing the change off the pole (or any reference momentum).
The differentiated metric can have big variation: but we charge
on the fine scale of tube displacements (`δ * g.pow 5000`),
**and** it always comes with a small factor here. Thus the
change costs very little. This argument works for either pencil;
outer pencils already have especially good control everywhere. -/
theorem pair_excess_diff (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 5000 x y)
    (hp : Pair g δ (-20) p p') (hq : Pair g δ (-20) q q')
    (hs : Pair g δ 4900 (p-q) (p'-q')) (i) :
    Pair g δ 5600 ((excess d (γ v) (x,p)).2 i - (excess d (γ v) (x,q)).2 i)
      ((excess d (γ v) (y,p')).2 i - (excess d (γ v) (y,q')).2 i) := by
  rw [h.excess_diff hx, h.excess_diff hy]
  have hd' : Gap g δ 0 x y := hd.weaken (by decide)
  have s := h.pair_slide hx hy hd' hp
  have l := h.pair_slide hx hy hd' hq
  have i₁ := h.pair_slide_inc hx hy hd' hs
  have M := h.pair_deriv v hx hy hd i
  have i₂ := ((i₁.dot (M.mulVec s)).plus (l.dot (M.mulVec i₁))).half
  exact (i₂.neg.minus ((h.pair_pd hx hy hd i).dot i₁)).weaken (by decide)

theorem pair_excess_outer (hm : m.inner = false)
    (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y)
    (hp : Pair g δ (-20) p p') (i) :
    Pair g δ 5440 ((excess d (γ v) (x,p)).2 i) ((excess d (γ v) (y,p')).2 i) := by
  have s := h.pair_slide hx hy hd hp
  rw [h.excess_snd v (u := (x,p)) hx, h.excess_snd v (u := (y,p')) hy]
  simp only [h.pd_outer hm, zero_dotProduct, sub_zero]
  exact (s.dot ((h.pair_outer v hm hx hy hd i).mulVec s)).half.neg.weaken (by decide)

variable [ElemTheory]

/-- At the optical pole, the residual and its derivatives give
the crucial extra cancellation. -/
theorem pair_at_pole (hx : x ∈ Z) (hy : y ∈ Z) (hd : Gap g δ 0 x y) (i) :
    Pair g δ 5430 ((excess d (γ v) (x, m.pole x)).2 i)
      ((excess d (γ v) (y, m.pole y)).2 i) := by
  have fx := service_front (h.tune.zone_service hx)
  have fy := service_front (h.tune.zone_service hy)
  have hp := (h.tune.pair_pole fx fy hd).weaken (show (-20:ℤ) ≤ _ by decide)
  cases he : m.inner
  · exact (h.pair_excess_outer he hx hy hd hp i).weaken (by decide)
  rw [h.pole_identity hx, h.pole_identity hy]
  exact (((h.tune.pair_pd_pole fx fy hd i).dot
    (h.pair_excess_fst hx hy hd hp)).minus (h.pair_stress he hx hy hd i)).weaken (by decide)

end Rig

/-! ## Lipschitz bound in the tube -/

/-- Phase-space tube of shifted momenta close to the pole. -/
def tube (w : ℝ) (g : Grade) (m : Mount K) (t z : K) : Set Phase :=
  core (width w)
    {u | u.1 ∈ m.zone w t z ∧ Bound g 4900 (u.2 - m.pole u.1)}

local notation "T" => tube w g m t z
variable {u l : Phase}

theorem tube_pad : Pad W T := core_pad

theorem tube_zone (hu : u ∈ T) : u.1 ∈ Z := (core_subset hu).1

theorem tube_bound (hu : u ∈ T) : Bound g 4900 (u.2 - m.pole u.1) :=
  (core_subset hu).2

variable [GenericTheory]

theorem Bound.fst {i} (h : Bound g i u) : Bound g i u.1 :=
  ⟨(size_fst_le _).trans h.val⟩

theorem Bound.snd {i} (h : Bound g i u) : Bound g i u.2 :=
  ⟨(size_snd_le _).trans h.val⟩

namespace Tuned
variable (h : Tuned w g m)
include h

theorem tube_price (hu : u ∈ T) : Price 0 u.2 := by
  have hp := h.pole_size (service_front (h.zone_service (tube_zone hu)))
  rw [← sub_add_cancel u.2 (m.pole u.1)]
  exact ((tube_bound hu).price (by decide)).add (price_of_size (hp.trans (by karith)))

private theorem tube_gap (hx : x ∈ Z) (hy : y ∈ Z) {p q}
    (hd : Gap g δ 4999 (x,p) (y,q)) :
    Gap g δ 4900 (p - m.pole x) (q - m.pole y) :=
  have hp := h.gap_pole (service_front (h.zone_service hx))
    (service_front (h.zone_service hy)) hd.fst
  (hd.snd.minus hp).weaken (by decide)

/-- Containment of the working radius along a local ray. -/
theorem tube_of_close {a} (ha : Local m t z a)
    (hu : Bound g 5000 (u - (m.flat a, m.dart a))) :
    u ∈ T := by
  intro l hl
  have hm : Bound g 4999 (l - (m.flat a, m.dart a)) := by
    rw [← sub_add_sub_cancel l u]
    exact Bound.add ⟨h.disc_key hl⟩ hu
  have hx := h.flat_zone ha (hm.fst.weaken (by decide))
  refine ⟨hx,?_⟩
  have hd := (h.tube_gap hx (h.flat_in ha) (p := l.2) (q := m.dart a) (.one hm)).bound
  rwa [h.pole_flat (ha.broad.2.trans (by karith)), sub_self, sub_zero] at hd

theorem tube_pair (hu : u ∈ T) (hl : l ∈ T) (hd : Gap g δ 5000 u l) :
    Pair g δ 4900 (u.2 - m.pole u.1) (l.2 - m.pole l.1) :=
  (h.tube_gap (tube_zone hu) (tube_zone hl) (hd.weaken (by decide))).pair
    (tube_bound hu) (tube_bound hl)

end Tuned

namespace Rig
variable [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [IntegrationTheory]
variable (h : Rig w g m γ v t z d)
include h

/-- Pairing in tube. -/
theorem pair_excess (hu : u ∈ T) (hl : l ∈ T) (hd : Gap g δ 5000 u l) :
    Pair g δ 5400 (excess d (γ v) u) (excess d (γ v) l) := by
  have hx := tube_zone hu
  have hy := tube_zone hl
  have hd0 : Gap g δ 0 u.1 l.1 := hd.fst.weaken (by decide)
  have hp := h.tune.pair_pole (service_front (h.tune.zone_service hx))
    (service_front (h.tune.zone_service hy)) hd0
  have hs := h.tune.tube_pair hu hl hd
  have hb : Pair g δ (-20) u.2 l.2 := by
    have f := hs.plus hp
    rw [sub_add_cancel, sub_add_cancel] at f
    exact f.weaken (by decide)
  refine ((h.pair_excess_fst hx hy hd0 hb).weaken (by decide)).pair
    (Pair.pi (f := (excess d (γ v) u).2) (f' := (excess d (γ v) l).2) (fun i => ?_))
  have f := (h.pair_excess_diff hx hy hd.fst hb (hp.weaken (by decide)) hs i).plus
    (h.pair_at_pole hx hy hd0 i)
  rw [sub_add_cancel, sub_add_cancel] at f
  exact f.weaken (by decide)

theorem bound_excess (hu : u ∈ T) : Bound g 5400 (excess d (γ v) u) :=
  (h.pair_excess hu hu (.self zero_le_one)).left

theorem lip_excess (hu : u ∈ T) (hl : l ∈ T) :
    size (excess d (γ v) u - excess d (γ v) l) ≤ g.pow 400 * size (u-l) :=
  lip_from_gap (i := 5000) (j := 5400) (fun _ hd => (h.pair_excess hu hl hd).toGap)

/-- Stability on the spectator-phase disc, at budget `W`.
For joint displacements use a nominal phase displacement first, then
a spectator displacement with phase point fixed (though the phase
point may be displaced from the center). -/
theorem soft_excess (hu : u ∈ T) :
    Soft W (v,u) (fun p => excess d (γ p.1) p.2) := by
  refine ⟨⟨h.reg_excess.hol ⟨trivial,tube_zone hu,trivial⟩, ?_⟩,
    (h.bound_excess hu).price (by decide), h.tune.nn⟩
  rintro ⟨v',l⟩ hp
  have hl := tube_pad hu (mem_disc.mp hp).snd
  have hm : size (excess d (γ v) l - excess d (γ v) u) ≤ size (l-u) :=
    (h.lip_excess hl hu).trans
      (mul_le_of_le_one_left (Cart.size_nonneg _) (g.unit (by decide)))
  have hn := high_of_size (Cart.high_size.mpr (mem_disc.mp hp).snd) hm
  exact disc_subset hn
    ((h.soft_spectator (tube_zone hl) (h.tune.tube_price hl)).maps (mem_disc.mp hp).fst)

end Rig

end

/-!
# Part II: setting the launch

Here we estimate the launch momentum. We need it to be null and very
close (also in variation) to the flat dart. We rewrite the quadratic
formula two ways: centered on the dart rather than zero in the X
component, and with rationalized numerator to exhibit the smallness.
-/

section

open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

/-! ## Quadratic -/

section
open scoped ZoomCalc.KRing
variable (W : Square K)

def quadratic (p : Space K) : K := p ⬝ᵥ (W *ᵥ p)

def slope (p : Space K) : K := (W *ᵥ p) 2

def discX (p : Space K) : K := slope W p ^ 2 - W 2 2 * quadratic W p

def rootX (p : Space K) : K := (-slope W p - K.sqrt (discX W p)) / W 2 2

def divisor (p : Space K) : K := -slope W p + K.sqrt (discX W p)

def bumpX (p : Space K) (c : K) := p + Pi.single 2 c

theorem slope_bump (p c) :
    slope W (bumpX p c) = slope W p + W 2 2 * c := by
  rw [slope,bumpX,Matrix.mulVec_add,Pi.add_apply]
  exact congrArg ((W *ᵥ p) 2 + ·) (dotProduct_single ..)

variable {W}

theorem quadratic_bump (hs : W.IsSymm) (p c) :
    quadratic W (bumpX p c) =
      quadratic W p + 2 * slope W p * c + W 2 2 * c ^ 2 := by
  have e := slope_bump W p c
  unfold slope bumpX at e
  unfold slope quadratic bumpX
  rw [add_dotProduct, single_dotProduct, e, Matrix.mulVec_add, dotProduct_add,
    dot_vec hs p (Pi.single _ c), dotProduct_single]
  karith

theorem disc_bump (hs : W.IsSymm) (p c) :
    discX W (bumpX p c) = discX W p := by
  unfold discX
  rw [quadratic_bump hs, slope_bump]
  karith

theorem root_bump (hs : W.IsSymm) (hd : W 2 2 ≠ 0) (p c) :
    rootX W (bumpX p c) = rootX W p - c := by
  unfold rootX
  rw [slope_bump, disc_bump hs]
  kring +merge [hd]

/-- Slack for quadratic solution at a dart. -/
structure Safe (W : Square K) (p : Space K) : Prop where
  diag : 0.01 ≤ W 2 2
  discr : 0.01 ≤ discX W p
  den : 0.01 ≤ divisor W p

variable {p : Space K}

theorem Safe.ne (h : Safe W p) : W 2 2 ≠ 0 :=
  (show (0:K) < _ by karith [h.diag]).ne'

theorem Safe.sq (h : Safe W p) :
    K.sqrt (discX W p) ^ 2 = slope W p ^ 2 - W 2 2 * quadratic W p :=
  K.sq_sqrt (show 0 ≤ discX W p by karith [h.discr])

theorem Safe.root (h : Safe W p) :
    rootX W p = quadratic W p / divisor W p := by
  rw [rootX, div_eq_div_iff h.ne (show divisor W p ≠ 0 by ksolve [h.den]), divisor]
  karith [h.sq]

theorem Safe.null (h : Safe W p) (hs : W.IsSymm) :
    quadratic W (bumpX p (rootX W p)) = 0 := by
  rw [quadratic_bump hs, rootX]
  kring +merge [h.ne,h.sq]

end

namespace Mount
variable (m : Mount K) (γ : Metric K)

/-- Small correction vector in momentum space. -/
def kick (a : Space K) : Space K :=
  Pi.single 2 (rootX (γ (launch a))⁻¹ (m.dart a))

theorem momentum_eq (a) (hs : ((γ (launch a))⁻¹).IsSymm)
    (h : Safe (γ (launch a))⁻¹ (m.dart a)) :
    m.momentum γ a = m.dart a + m.kick γ a := by
  let d := m.vel a 2
  let q : Space K := ![1, -m.b, 0, -(m.vel a 3)]
  have e : q = bumpX (m.dart a) d := by
    funext i
    rw [bumpX,m.dart_vec,Pi.add_apply,Pi.single_apply]
    revert i
    exact four (add_zero _).symm (add_zero _).symm (neg_add_cancel _).symm (add_zero _).symm
  change q + Pi.single 2 (rootX (γ (launch a))⁻¹ q) = _
  rw [e,root_bump hs h.ne,bumpX,add_assoc,← Pi.single_add,add_sub_cancel]
  rfl

end Mount

/-! ## Paired correction -/

variable {w : ℝ} {g : Grade} {m : Mount K}
  {a b : Space K} {δ : K}

section
variable {W W' : Square K}

theorem safe_of_estimates {p} (hd : |W 2 2 - 1| ≤ 0.001)
    (hs : slope W p ≤ -0.9) (hq : |quadratic W p| ≤ 0.001) :
    Safe W p := by
  refine ⟨by ksolve [hd], ?_, ?_⟩
  · unfold discX; ksolve [hd, hs, hq]
  · unfold divisor; karith [hs, K.sqrt_nonneg (discX W p)]

namespace Tuned
variable (h : Tuned w g m)
include h

private theorem quad (ha : a ∈ m.broad) (W) :
    quadratic W (m.dart a) = quadratic (W - keta 4) (m.dart a) := by
  have e : m.dart a ⬝ᵥ (keta 4 *ᵥ m.dart a) = 0 := h.pole_null (h.front_launch ha)
  rw [quadratic, quadratic, Matrix.sub_mulVec, dotProduct_sub, e, sub_zero]

variable [GenericTheory]

private theorem safe_of_bound (ha : a ∈ m.broad) (hW : Bound g 5493 (W - keta 4))
    (hs : Bound g 5478 (slope (W - keta 4) (m.dart a)))
    (hq : Bound g 5463 (quadratic W (m.dart a))) :
    Safe W (m.dart a) := by
  have ht {i : ℤ} (hi : 1 ≤ i) : g.pow i ≤ 0.001 := (g.thin hi).trans (by karith)
  apply safe_of_estimates
  · have hd := (((hW.self zero_le_one).entry 2 2).left.abs).trans (ht (by decide))
    rw [Matrix.sub_apply, keta, Matrix.diagonal_apply_eq] at hd
    exact hd
  · have he : slope (W - keta 4) (m.dart a) =
        slope W (m.dart a) + m.vel a 2 := by
      rw [slope, slope, m.vel_eq, Matrix.sub_mulVec, sub_eq_add_neg]
      rfl
    have hs' := hs.abs.trans (ht (by decide))
    rw [he] at hs'
    karith [(abs_le.mp hs').2,h.vel_x ((h.broad_bound ha).1.trans (by karith))]
  · exact hq.abs.trans (ht (by decide))

theorem safe_pair (ha : a ∈ m.broad) (hb : b ∈ m.broad) (hd : Gap g δ 0 a b)
    (hw : Pair g δ 5493 (W - keta 4) (W' - keta 4)) :
    Safe W (m.dart a) ∧
      Pair g δ 5400 (rootX W (m.dart a)) (rootX W' (m.dart b)) := by
  have hp := h.pair_dart ha hb hd
  have hx := hw.mulVec hp
  have hq : Pair g δ 5463 (quadratic W (m.dart a)) (quadratic W' (m.dart b)) := by
    rw [h.quad ha, h.quad hb]
    exact hp.dot hx
  have sa := h.safe_of_bound ha hw.left (hx.apply 2).left hq.left
  have sb := h.safe_of_bound hb hw.right (hx.apply 2).right hq.right
  refine ⟨sa, ?_⟩
  have hw' : Pair g δ (-1) W W' := by
    have := hw.plus ((Bound.eta g).self hw.nn)
    rwa [sub_add_cancel,sub_add_cancel] at this
  have hs := (hw'.mulVec hp).apply 2
  have hD : Pair g δ (-34) (discX W (m.dart a)) (discX W' (m.dart b)) :=
    hs.sq.minus ((hw'.entry 2 2).mul hq)
  rw [sa.root,sb.root]
  exact (hq.div (hs.neg.plus (hD.sqrt sa.discr sb.discr)) sa.den sb.den).weaken (by decide)

end Tuned

end

/-! ## Some stability helpers -/

theorem Pair.single [GenericTheory] {x y : K} {i}
    (h : Pair g δ i x y) (j : Fin 4) :
    Pair g δ i (Pi.single j x : Space K) (Pi.single j y) := by
  refine Pair.pi fun k => ?_
  rw [Pi.single_apply,Pi.single_apply]
  split
  · exact h
  · exact .zero h.nn

namespace Soft

variable {X : Type} [AddCommGroup X] [Prices X] [Arcs X] {x : X}

theorem single {f : X → K} (h : Soft w x f) (j : Fin 4) :
    Soft w x (fun t => Pi.single j (f t) : X → Space K) := by
  refine Soft.pi fun k => ?_
  by_cases e : k = j
  · simp only [Pi.single_apply,ite_eq_left e]; exact h
  · simp only [Pi.single_apply,ite_eq_right e]; exact .const h.nonneg .zero

theorem entry {m n : Type} {f : X → Matrix m n K} (h : Soft w x f) (i j) :
    Soft w x (fun t => f t i j) :=
  ((Soft.apply (f := fun t i => f t i) h i).apply j)

variable [ArcTheory] [ElemTheory] {W : X → Square K} {p : X → Space K}

theorem rootX (hW : Soft w x W) (hp : Soft w x p) (hs : Safe (W x) (p x)) :
    Soft w x (fun t => Bow.rootX (W t) (p t)) := by
  have r := hW.mulVec hp
  have s := r.apply 2
  have d := hW.entry 2 2
  have D : Soft w x (fun t => discX (W t) (p t)) :=
    s.sq.sub (d.mul (hp.dot r))
  exact (s.neg.sub (D.sqrt (low_of_pos (by karith [hs.discr])))).div d
    (low_of_pos (by karith [hs.diag]))

end Soft

/-! ## Launch in the family -/

variable {ρ : Type} {γ : (ρ → K) → Metric K} {t z : K}

theorem Tuned.launch_service [GenericTheory] (h : Tuned w g m)
    (ha : a ∈ m.broad) : launch a ∈ service w :=
  h.zone_service (h.launch_in (Local.self ha))

namespace Weather

variable [GenericTheory] [ArcTheory] [IntegrationTheory] [Finite ρ]
  (h : Weather w g m γ)
include h

theorem safe (v) (ha : a ∈ m.broad) :
    Safe (γ v (launch a))⁻¹ (m.dart a) :=
  have hx := h.tune.launch_in (Local.self ha)
  (h.tune.safe_pair ha ha (.self zero_le_one)
    (h.pair_perturb v hx hx (.self zero_le_one))).1

theorem launch_eq (v) (ha : a ∈ m.broad) :
    m.momentum (γ v) a = m.dart a + m.kick (γ v) a :=
  m.momentum_eq _ _ ((h.medium v).symm (h.tune.launch_service ha)).inv (h.safe v ha)

theorem launch_null (v) (ha : a ∈ m.broad) :
    ham (γ v) (launch a) (m.momentum (γ v) a) = 0 := by
  rw [h.launch_eq v ha]
  change -(quadratic (γ v (launch a))⁻¹ (bumpX (m.dart a) (rootX _ _))) / 2 = _
  rw [(h.safe v ha).null ((h.medium v).symm (h.tune.launch_service ha)).inv,
    neg_zero, zero_div]

theorem pair_kick (v) (ha : Local m t z a) (hb : Local m t z b)
    (hd : Gap g δ 0 a b) :
    Pair g δ 5400 (m.kick (γ v) a) (m.kick (γ v) b) :=
  (h.tune.safe_pair ha.broad hb.broad hd
    (h.pair_perturb v (h.tune.launch_in ha) (h.tune.launch_in hb)
      (gap_launch hd))).2.single 2

theorem soft_kick [ElemTheory] (v) (ha : a ∈ m.broad) :
    Soft (width w) (v,a) (fun p => m.kick (γ p.1) p.2) := by
  have hs : Stable (width w) (v,a) (fun p => (p.1,launch p.2)) :=
    Stable.id.fst.pair (stable_launch.comp Stable.id.snd)
  have hp : Soft (width w) (v,a) (fun p => m.dart p.2) :=
    (h.tune.broad_dart ha).comp Stable.id.snd
  have hW := (h.soft_inv v (h.tune.launch_service ha)).comp
    (f := fun p : _ × _ => (p.1,launch p.2)) hs
  exact (hW.rootX hp (h.safe v ha)).single 2

end Weather

/-! ## Rendering -/

def rawLaunch (a : Space ℝ) : Space ℝ := ![a 0, a 1, 0, a 2]

def rawRadius (y : ℝ) := Real.sqrt (1000 ^ 2 + y ^ 2)

def rawRoot (W : Square ℝ) (q : Space ℝ) :=
  let d := W 2 2
  let h := W *ᵥ q
  (-h 2 - Real.sqrt (h 2 ^ 2 - d * (q ⬝ᵥ h))) / d

namespace Mount

def rawSpeed (M : Mount ℝ) := Real.sqrt (1 - M.b ^ 2)

def rawMomentum (M : Mount ℝ) (G : Metric ℝ) (a : Space ℝ) : Space ℝ :=
  let q : Space ℝ := ![1, -M.b, 0, -(M.rawSpeed * a 2 / rawRadius (a 2))]
  q + Pi.single 2 (rawRoot (G (rawLaunch a))⁻¹ q)

end Mount

theorem reads_launch {A : Hy (Space ℝ)} (h : Reads a A) :
    Reads (launch a) (rawLaunch A) :=
  reads_vec (h.apply 0) (h.apply 1) Reads.zero (h.apply 2)

theorem reads_radius {y : K} {Y : Hy ℝ} (h : Reads y Y) :
    Reads (radius y) (rawRadius Y) :=
  (((Reads.ofNat 1000).pow 2).add (h.pow 2)).sqrt

theorem Mount.Renders.speed {M : Hy (Mount ℝ)} (h : m.Renders M) :
    Reads m.speed M.rawSpeed :=
  (Reads.one.sub (h.b.pow 2)).sqrt

theorem reads_root {W : Square K} {M : Hy (Square ℝ)} {q : Space K} {p : Hy (Space ℝ)}
    (h : Reads W M) (hq : Reads q p) (hne : W 2 2 ≠ 0) :
    Reads (rootX W q) (rawRoot M p) :=
  have r := h.mulVec hq
  have s := r.apply 2
  have d := (h.apply 2).apply 2
  (s.neg.sub ((s.pow 2).sub (d.mul (reads_dot hq r))).sqrt).div d hne

theorem Weather.reads_momentum [Finite ρ] [GenericTheory] [ArcTheory] [IntegrationTheory]
    (h : Weather w g m γ) (v) {G : Hy (Metric ℝ)} {M : Hy (Mount ℝ)}
    (hm : m.Renders M) (hG : ModelsOn (γ v) G (service w))
    (ha : a ∈ m.broad) {A : Hy (Space ℝ)} (hr : Reads a A) :
    Reads (m.momentum (γ v) a) (M.rawMomentum G A) := by
  have hx := h.tune.launch_service ha
  have W := (hG hx (reads_launch hr)).inv_mat (h.sound v hx).det.ne_zero
  have y := hr.apply 2
  have q := reads_vec Reads.one hm.b.neg Reads.zero
    (((hm.speed.mul y).div (reads_radius y) (radius_pos _).ne').neg)
  exact q.add (reads_single _ (reads_root W q (h.safe v ha).ne))

end

/-!
# Part III: shooting

Final step for the normalized ray estimate of ADS `tprivate`, using
the flat geometry and the excess field in a local rig.

* The cylinder argument applies to the error solution relative
  to the flat ray, in shifted variables. We use a normalized
  interval for this step. Secants in labels are small, **also for
  the velocity errors**.
* Returning to the original variables, we obtain a canonical
  parametrized family of true rays at high regularity, and a renderer.
* `Helm` concludes this part of the estimate. It is stated without
  making any choices of rig.

-/

section
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

open Set ZoomCalc.BigZ

/-! ## Trajectories -/

namespace Mount
variable (m : Mount K)

/-- Reaching time s via the unit interval: the path to follow in
the flat geometry. -/
def guide (a : Space K) (t : K) : Phase :=
  (m.flat (setTime a (a 3 * t)), m.dart a)

variable {ρ : Type}
local notation "P" => ((ρ → K) × Space K)

variable (γ : (ρ → K) → Metric K) (d : Space K → Space K)

/-- Error field without the time scale factor. -/
def push (p : P) (t : K) (z : Phase) : Phase :=
  drift z + excess d (γ p.1) (m.guide p.2 t + z)

/-- Unit-time error field. -/
def force (p : P) (t : K) (z : Phase) : Phase :=
  p.2 3 • m.push γ d p t z

def seed (p : P) : Phase :=
  (0, m.kick (γ p.1) p.2 - d (launch p.2))

def err (p : P) : K → Phase :=
  flowZ (m.force γ d p) 0 (m.seed γ d p)

/-- Boosting the completed path. -/
def ride (p : P) (t : K) : Phase :=
  boost d (m.guide p.2 t + m.err γ d p t)

/-- Canonical phase position by shooting in original variables. -/
def trace (G : Metric K) (a : Space K) : Phase :=
  flowZ (fun _ => field G) 0 (launch a, m.momentum G a) (a 3)

theorem trace_time (G : Metric K) (a) (s) :
    m.trace G (setTime a s) =
      flowZ (fun _ => field G) 0 (launch a, m.momentum G a) s := rfl

theorem trace_init (G : Metric K) (a) :
    m.trace G (setTime a 0) = (launch a, m.momentum G a) :=
  flowZ_self ..

end Mount

/-! ## Following guides -/

namespace Mount

variable (m : Mount K)

theorem guide_zero (a) : m.guide a 0 = (launch a, m.dart a) := by
  rw [guide,mul_zero,flat_start]

theorem guide_one (a) : m.guide a 1 = (m.flat a, m.dart a) := by
  rw [guide,mul_one,setTime_self]

theorem drift_guide (a t) : drift (m.guide a t) = (m.vel a,0) :=
  Prod.ext (m.vel_eq _).symm rfl

theorem guide_sol (a) :
    SolvesZ (fun _ _ => a 3 • (m.vel a, (0 : Space K)))
      (m.guide a) unitI := by
  have e : m.guide a = fun t =>
      (launch a, m.dart a) + t • (a 3 • (m.vel a,(0 : Space K))) := by
    funext t
    rw [smul_smul,mul_comm,guide,flat_setTime]
    refine Prod.ext rfl ?_
    simp
  rw [e]
  exact affine_sol _ _

end Mount

variable {w : ℝ} {g : Grade} {m : Mount K}
  {a b : Space K} {s r : K} -- corridor center
  {δ t : K} {z z' : Phase}
local notation "W" => width w
local notation "T" => tube w g m s r

namespace Tuned
variable (h : Tuned w g m)
include h

theorem stable_guide [ArcTheory] [ElemTheory]
    (ha : a ∈ m.broad) (ht : t ∈ unitI) :
    Stable W a (fun a => m.guide a t) := by
  have he : Soft W a (fun a => a 3 * t) :=
    (h.broad_time ha).mul (.const h.nn (price_of_abs ((unitI.iff.mp ht).trans (by karith))))
  simp only [Mount.guide,m.flat_setTime]
  exact (stable_launch.add (he.smul (h.broad_vel ha)).stable).pair
    (h.broad_dart ha).stable

variable [GenericTheory]

theorem gap_guide (ha : a ∈ m.broad) (hb : b ∈ m.broad) (ht : t ∈ unitI)
    (hd : Gap g δ 0 a b) :
    Gap g δ (-19) (m.guide a t) (m.guide b t) := by
  have hc := (Bound.unit g (unitI.iff.mp ht)).self hd.nn
  rw [Mount.guide, Mount.guide,m.flat_setTime,m.flat_setTime]
  exact ((gap_launch hd).plus
    (((pair_time ha hb hd).mul hc).smul (h.pair_vel ha hb hd)).toGap).prod
      ((h.pair_dart ha hb hd).toGap.weaken (by decide))

theorem follows (ha : Local m s r a) (ht : t ∈ unitI) (hz : Bound g 5000 z) :
    m.guide a t + z ∈ T := by
  apply h.tube_of_close (ha.along (unitI.iff.mp ht))
  rwa [m.dart_setTime, Mount.guide, add_sub_cancel_left]

end Tuned

variable {ρ : Type} [Finite ρ] {γ : (ρ → K) → Metric K} {v : ρ → K}
  {d : Space K → Space K}
variable [GenericTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory]

local notation "P" => ((ρ → K) × Space K)
local notation "Z" => m.zone w s r
local notation "F" => m.force γ d
local notation "S" => m.seed γ d

/-! ## Field of errors -/

namespace Rig
variable (h : Rig w g m γ v s r d)
include h

omit [ElemTheory] in
theorem pair_seed (ha : Local m s r a) (hb : Local m s r b)
    (hd : Gap g δ 0 a b) :
    Pair g δ 5399 (S (v,a)) (S (v,b)) :=
  (Pair.zero hd.nn).pair ((h.pair_kick v ha hb hd).minus
    (h.pair_shift (h.tune.launch_in ha) (h.tune.launch_in hb) (gap_launch hd)))

theorem pair_follows (ha : Local m s r a) (hb : Local m s r b)
    (hd : Gap g δ 0 a b) (ht : t ∈ unitI)
    (hz : Bound g 5000 z) (hz' : Bound g 5000 z') (he : Gap g δ 0 z z') :
    Pair g δ 380 (excess d (γ v) (m.guide a t + z))
      (excess d (γ v) (m.guide b t + z')) := by
  have hx := h.tune.follows ha ht hz
  have hy := h.tune.follows hb ht hz'
  exact (((h.tune.gap_guide ha.broad hb.broad ht hd).plus he).lip (h.lip_excess hx hy)).pair
    ((h.bound_excess hx).weaken (by decide)) ((h.bound_excess hy).weaken (by decide))

theorem pair_force (ha : Local m s r a) (hb : Local m s r b)
    (hd : Gap g δ 0 a b) (ht : t ∈ unitI) (hz : Bound g 5000 z) :
    Pair g δ 377 (F (v,a) t z) (F (v,b) t z) :=
  (pair_time ha.broad hb.broad hd).smul ((hz.drift.self hd.nn).plus
    (h.pair_follows ha hb hd ht hz hz (.self hd.nn)))

theorem force_zero (ha : Local m s r a) (ht : t ∈ unitI) :
    Bound g 5399 (F (v,a) t 0) := by
  have hx := h.tune.follows ha ht .zero
  rw [Mount.force, Mount.push, drift_zero, zero_add]
  exact (Bound.basic g (ha.broad.2.trans (by karith))).smul (h.bound_excess hx)

theorem force_lip (ha : Local m s r a) (ht : t ∈ unitI)
    (hz : Bound g 5000 z) (hz' : Bound g 5000 z') :
    size (F (v,a) t z - F (v,a) t z') ≤ 5 * size (z-z') := by
  have he := h.lip_excess (h.tune.follows ha ht hz) (h.tune.follows ha ht hz')
  rw [add_sub_add_left_eq_sub] at he
  simp only [Mount.force, Mount.push]
  rw [← smul_sub,Cart.size_smul,add_sub_add_comm]
  have he' := he.trans (mul_le_of_le_one_left (Cart.size_nonneg _) (g.unit (by decide)))
  refine (mul_le_mul ha.broad.2
    ((Cart.size_add_le ..).trans (add_le_add (drift_lip ..) he'))
    (Cart.size_nonneg _) (by karith)).trans ?_
  karith [Cart.size_nonneg (z-z')]

end Rig

/-! ## Stability and cylinder -/

section

omit [GenericTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory]

variable {A B C : Type} [AddCommGroup A] [Prices A] [Arcs A]
  [AddCommGroup B] [Prices B] [Arcs B] [AddCommGroup C] [Prices C] [Arcs C]
  {x : A} {f : A → B} {g : B → C}

theorem Stable.post (hf : Stable w x f) (hg : Stable w (f x) g) :
    Stable w x (fun t => g (f t)) :=
  hg.comp hf

theorem Stable.softPost (hf : Stable w x f) (hg : Soft w (f x) g) :
    Soft w x (fun t => g (f t)) :=
  hg.comp hf

theorem Stable.congr {h : A → B} (hf : Stable w x f) (hx : x ∈ disc w x)
    (e : EqOn f h (disc w x)) :
    Stable w x h :=
  ⟨hf.hol.congr e, fun _ hy => by rw [← e hy, ← e hx]; exact hf.maps hy⟩

end

namespace Rig
variable (h : Rig w g m γ v s r d)
include h

theorem stable_seed (ha : Local m s r a) :
    Stable W (v,a) S := by
  have hk := h.soft_kick v ha.broad
  have hi := Stable.id (w := W) (x := (v,a))
  have hd := (hi.snd.post stable_launch).softPost (h.soft_shift (h.tune.launch_in ha))
  exact (.pair (.const 0) (hk.sub hd).stable)

theorem stable_force (ha : Local m s r a) (ht : t ∈ unitI) (hz : Bound g 5000 z) :
    Stable W ((v,a),z) (fun p => F p.1 t p.2) := by
  have hi := Stable.id (w := W) (x := ((v,a),z))
  have ht' := hi.fst.snd.softPost (h.tune.broad_time ha.broad)
  have hd := hi.snd.softPost ((stable_drift W z).soft h.tune.nn (hz.drift.price (by decide)))
  have hf := hi.fst.snd.post (h.tune.stable_guide ha.broad ht)
  have he := (hi.fst.fst.pair (hf.add hi.snd)).softPost
    (h.soft_excess (h.tune.follows ha ht hz))
  exact (ht'.smul (hd.add he)).stable

omit [IntegrationTheory] [ElemTheory] in
theorem lifts_force {p : P} (ha : Local m s r p.2) :
    LiftsOn (Function.uncurry (F p))
      (tubeZ unitI (fun _ => {z | size z ≤ g.pow 5000})) := by
  let D := tubeZ unitI (fun _ => {z : Phase | size z ≤ g.pow 5000})
  have hi := LiftsOn.id (U := D)
  have hf := (m.guide_sol p.2).lifts.comp hi.fst (fun _ ht => ht.1)
  have hd := (drift_reg (w := W)).lifts.comp hi.snd (fun _ _ => trivial)
  have he := h.reg_excess.lifts.comp ((LiftsOn.const p.1).pair (hf.add hi.snd))
    (fun _ ht => ⟨trivial,tube_zone (h.tune.follows ha ht.1 ⟨ht.2⟩),trivial⟩)
  exact (LiftsOn.const (p.2 3)).smul (hd.add he)

end Rig

/-- A shot site with rig set to its launch coordinates. -/
structure Site (w : ℝ) (g : Grade) (m : Mount K) (γ : (ρ → K) → Metric K)
    (v : ρ → K) (d : Space K → Space K) (a : Space K) : Prop extends
    rig : Rig w g m γ v (a 0) (a 1) d where
  station : a ∈ m.station w

omit [Finite ρ] [GenericTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] in
theorem Weather.site (h : Weather w g m γ) (v) (ha : a ∈ m.station w) :
    ∃ d, Site w g m γ v d a :=
  let ⟨d,hr⟩ := h.rig v (a 0) (a 1)
  ⟨d, hr, ha⟩

namespace Site
variable (h : Site w g m γ v d a)
include h

local notation "o" => (v,a)

section

omit [Finite ρ] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem near (hb : b ∈ disc W a) : Local m (a 0) (a 1) b :=
  h.tune.station_local h.station hb

theorem around {p : P} (hp : p ∈ disc W o) : Local m (a 0) (a 1) p.2 :=
  h.near (mem_disc.mp hp).snd

theorem here : Local m (a 0) (a 1) a := h.near mem_disc_self

end

/-- Unit-time ODE hypotheses at this site. -/
theorem cylinder : Cylinder g W o F S where
  low := h.tune.key
  lifts hp := h.lifts_force (h.around hp)
  seed :=
    ((h.pair_seed h.here h.here (.self zero_le_one)).left.weaken (by decide)).val
  stable_seed := h.stable_seed h.here
  center ht := ((h.force_zero h.here ht).weaken (by decide)).val
  lip ht hx hy := h.force_lip h.here ht ⟨hx⟩ ⟨hy⟩
  stable_field ht hx := h.stable_force h.here ht ⟨hx.trans (g.mono (by decide))⟩

variable [SolveTheory] {p : (ρ → K) × Space K}

local notation "e" => m.err γ d
local notation "B" => m.zone w (a 0) (a 1)

theorem bound (hp : p ∈ disc W o) (ht : t ∈ unitI) :
    Bound g 5000 (e p t) :=
  ⟨h.cylinder.mem hp ht⟩

theorem endpoint_zone (hp : p ∈ disc W o) (ht : t ∈ unitI) :
    (m.guide p.2 t + e p t).1 ∈ B :=
  tube_zone (h.tune.follows (h.around hp) ht (h.bound hp ht))

/-! ## Return to original variables -/

theorem flow_tilted (hp : p ∈ disc W o) :
    FlowZ (fun _ x => p.2 3 • tilt d (field (γ p.1)) x)
      (fun t => m.guide p.2 t + e p t) unitI := by
  apply translate_flow (m.guide_sol p.2)
    (show FlowZ (F p) (e p) unitI from h.cylinder.flow hp)
  intro t x
  rw [Mount.force, Mount.push, ← smul_add,
    ← m.drift_guide p.2 t, ← add_assoc, ← drift_add, excess, add_sub_cancel]

theorem flow_ride (hp : p ∈ disc W o) :
    FlowZ (fun _ x => p.2 3 • field (γ p.1) x) (m.ride γ d p) unitI :=
  boost_flow h.boostable (h.flow_tilted hp)
    (zone_pad.room (fun _ ht => h.endpoint_zone hp ht))

omit [ElemTheory] [TransferTheory] [FilterTheory] [SolveTheory] in
theorem ride_init (hp : p ∈ disc W o) :
    m.ride γ d p 0 = (launch p.2, m.momentum (γ p.1) p.2) := by
  rw [Mount.ride, m.guide_zero, Mount.err, flowZ_self, Mount.seed, boost,
    h.launch_eq _ (h.around hp).broad]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, add_assoc, sub_add_cancel]

theorem trace_ride (hp : p ∈ disc W o) :
    m.trace (γ p.1) p.2 = m.ride γ d p 1 := by
  rw [Mount.trace, ← h.ride_init hp]
  exact unscale_end (h.flow_ride hp)

/-- For nonzero time scale, can go back to the true time variable.
In the zero case we still have `trace_ride`: at scale zero the unit-time
trajectory in original variables is constant. -/
theorem flow_trace (hne : a 3 ≠ 0) :
    FlowZ (fun _ => field (γ v))
      (fun t => m.trace (γ v) (setTime a t)) (Icc (-|a 3|) |a 3|) := by
  have hf := unscale_flowZ (h.flow_ride mem_disc_self) hne
  rw [h.ride_init mem_disc_self] at hf
  exact hf

theorem stable_trace : Stable W o (fun p => m.trace (γ p.1) p.2) := by
  have he : Stable W o (fun p => e p 1) := h.cylinder.stable unitI.one
  have hg := (Stable.id (w := W) (x := o)).snd.post
    (h.tune.stable_guide h.here.broad unitI.one)
  have hy := hg.add he
  have hs : Stable W o (fun p => m.ride γ d p 1) :=
    hy.fst.pair (hy.snd.add (hy.fst.post
      (h.soft_shift (h.endpoint_zone (p := o) mem_disc_self unitI.one)).stable))
  exact hs.congr mem_disc_self (fun _ hp => (h.trace_ride hp).symm)

theorem trace_service : (m.trace (γ v) a).1 ∈ service w := by
  rw [show m.trace (γ v) a = _ from h.trace_ride (p := o) mem_disc_self]
  exact h.tune.zone_service (h.endpoint_zone (p := o) mem_disc_self unitI.one)

/-! ## Ordinary secant estimates

Compare endpoints with label varied within its width disc.
`δ` need only bound the label difference, as opposed to difference
divided by tube scale. Thus these secant estimates give small label
derivatives of the errors by zoom calculus.
-/

omit [Finite ρ] [GenericTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [SolveTheory] h in
private theorem same (v : ρ → K) (hb : b ∈ disc W a) : (v,b) ∈ disc W (v,a) :=
  (mem_disc.mp mem_disc_self).pair (mem_disc.mp hb)

theorem pair_err (hb : b ∈ disc W a) (hd : Gap g δ 0 b a) :
    Pair g δ 376 (e (v,b) 1) (e o 1) := by
  have hm := same v hb
  have h₁ := h.near hb
  have hs := h.cylinder.sec hm unitI.one
    ((h.pair_seed h₁ h.here hd).weaken (show (377:ℤ) ≤ _ by decide)).diff
    (fun _ ht _ hx => (h.pair_force h₁ h.here hd ht ⟨hx⟩).diff)
  rw [mul_left_comm] at hs
  exact ⟨(h.bound hm unitI.one).weaken (by decide),
      (h.bound mem_disc_self unitI.one).weaken (by decide),
      hs.trans (mul_le_mul_of_nonneg_left (g.step _) hd.nn)⟩

theorem pair_push (hb : b ∈ disc W a) (hd : Gap g δ 0 b a) :
    Pair g δ 375 (m.push γ d (v,b) 1 (e (v,b) 1))
      (m.push γ d o 1 (e o 1)) :=
  have he := h.pair_err hb hd
  he.drift.plus (h.pair_follows (h.near hb) h.here hd unitI.one
    (h.bound (same v hb) unitI.one) (h.bound mem_disc_self unitI.one)
    (he.toGap.weaken (by decide)))

private theorem position_error (hb : b ∈ disc W a) :
    (m.trace (γ v) b).1 - m.flat b = (e (v,b) 1).1 := by
  have eq : m.trace (γ v) b = m.ride γ d (v,b) 1 := h.trace_ride (p := (v,b)) (same v hb)
  rw [eq,Mount.ride,boost,m.guide_one]
  exact add_sub_cancel_left _ _

private theorem velocity_error (hb : b ∈ disc W a) :
    (field (γ v) (m.trace (γ v) b)).1 - m.vel b =
      (m.push γ d (v,b) 1 (e (v,b) 1)).1 := by
  have eq : m.trace (γ v) b = m.ride γ d (v,b) 1 := h.trace_ride (p := (v,b)) (same v hb)
  rw [eq,Mount.ride, Mount.push, excess]
  change (tilt d (field (γ v)) (m.guide b 1 + e (v,b) 1)).1 - m.vel b =
    (drift (e (v,b) 1) + (tilt d (field (γ v)) (m.guide b 1 + e (v,b) 1)
      - drift (m.guide b 1 + e (v,b) 1))).1
  rw [drift_add,← sub_sub,add_sub_cancel,m.drift_guide]
  rfl

omit [Finite ρ] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [SolveTheory] h in
private theorem pair_fst {u l : Phase} {i} (p : Pair g δ i u l) :
    Pair g δ i u.1 l.1 :=
  p.toGap.fst.pair p.left.fst p.right.fst

theorem pair_pos (hb : b ∈ disc W a) (hd : Gap g δ 0 b a) :
    Pair g δ 100 ((m.trace (γ v) b).1 - m.flat b) ((m.trace (γ v) a).1 - m.flat a) := by
  rw [h.position_error hb, h.position_error mem_disc_self]
  exact (pair_fst (h.pair_err hb hd)).weaken (by decide)

theorem pair_vel (hb : b ∈ disc W a) (hd : Gap g δ 0 b a) :
    Pair g δ 100 ((field (γ v) (m.trace (γ v) b)).1 - m.vel b)
      ((field (γ v) (m.trace (γ v) a)).1 - m.vel a) := by
  rw [h.velocity_error hb, h.velocity_error mem_disc_self]
  exact (pair_fst (h.pair_push hb hd)).weaken (by decide)

end Site

/-! ## Actual flow around the endpoint -/

omit [GenericTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] in
theorem near_window {x s : K} (hs : |x| < s) :
    NearZ x (Icc (-s) s) := by
  have h := sub_pos.mpr hs
  obtain ⟨p,hp⟩ := exists_exact h.ne'
  refine ⟨p,fun y hy => abs_le.mp ?_⟩
  have hd := (mem_disc.mp hy).abs_lt hp.low
  rw [abs_of_pos h] at hd
  rw [← sub_add_cancel y x]
  exact (abs_add_le ..).trans (by karith [hd])

omit [GenericTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] in
theorem pd_time {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    (f : Space K → A) (a : Space K) :
    pd 3 f a = difZ (fun t => f (setTime a t)) (a 3) 1 := by
  apply difZ_congr_line
  refine Filter.Eventually.of_forall fun t => congrArg f ?_
  funext i
  rw [Pi.add_apply, Pi.smul_apply,Pi.single_apply]
  revert i
  have e (y : K) : y + t • (0:K) = y := by rw [smul_zero, add_zero]
  exact four (e _) (e _) (e _) rfl

namespace Weather
variable [SolveTheory] (h : Weather w g m γ)
include h

theorem window (v) (ha : a ∈ m.station w) :
    ∃ s, |a 3| < s ∧ FlowZ (fun _ => field (γ v))
      (fun t => m.trace (γ v) (setTime a t)) (Icc (-s) s) := by
  obtain ⟨s,hs,hb⟩ := station_more ha
  have hp := (abs_nonneg _).trans_lt hs
  obtain ⟨d,hr⟩ := h.site v hb
  have hf := hr.flow_trace hp.ne'
  rw [show |setTime a s 3| = s from abs_of_pos hp] at hf
  exact ⟨s,hs,hf⟩

theorem flow (v) (ha : a ∈ m.station w) :
    FlowZ (fun _ => field (γ v)) (fun t => m.trace (γ v) (setTime a t))
      (uIcc 0 (a 3)) := by
  obtain ⟨s,hs,hf⟩ := h.window v ha
  exact hf.mono (ordConnected_Icc.uIcc_subset
    (abs_le.mp (abs_zero.trans_le ((abs_nonneg _).trans hs.le))) (abs_le.mp hs.le))

theorem trace_pd (v) (ha : a ∈ m.station w) :
    pd 3 (m.trace (γ v)) a = field (γ v) (m.trace (γ v) a) := by
  obtain ⟨s,hs,hf⟩ := h.window v ha
  rw [pd_time,(hf.toSolvesZ.hasDifZ (near_window hs)).difZ,setTime_self]

theorem service_trace (v) (ha : a ∈ m.station w) :
    (m.trace (γ v) a).1 ∈ service w :=
  let ⟨_,hr⟩ := h.site v ha
  hr.trace_service

theorem stable_trace (v) (ha : a ∈ m.station w) :
    Stable W (v,a) (fun p => m.trace (γ p.1) p.2) :=
  let ⟨_,hr⟩ := h.site v ha
  hr.stable_trace

end Weather

/-! ## Rendering, hence lifting -/

def rawTrace (τ : ℝ) (M : Mount ℝ) (G : Metric ℝ) (a : Space ℝ) :=
  rawFollow τ G (rawLaunch a, M.rawMomentum G a) (a 3)

omit [GenericTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] in
theorem Mount.exists_render (m : Mount K) : ∃ M : Hy (Mount ℝ), m.Renders M :=
  ⟨⟨m.inner,rep m.ℓ,rep m.b⟩, .of_forall rfl, Reads.rep _, Reads.rep _⟩

variable [SolveTheory]

namespace Weather
variable (h : Weather w g m γ)
include h

theorem render (v) {τ : Hy ℝ} {M : Hy (Mount ℝ)} {G : Hy (Metric ℝ)} (hf : Fine W τ)
    (hm : m.Renders M) (hg : ModelsOn (γ v) G (service w)) :
    ModelsOn (m.trace (γ v)) (rawTrace τ M G) (m.station w) := by
  intro a ha A hr
  have hs : Reads (m.trace (γ v) (setTime a 0)) (rawLaunch A, M.rawMomentum G A) := by
    rw [m.trace_init]
    exact (reads_launch hr).pair (h.reads_momentum v hm hg (station_broad ha) hr)
  have hy := (h.medium v).follow hg hf (h.flow v ha)
    (fun _ ht => h.service_trace v (station_prefix ha ht)) hs (hr.apply 3)
  rw [setTime_self] at hy
  exact hy

theorem trace_lifts : LiftsOn (fun p => m.trace (γ p.1) p.2)
    (univ ×ˢ m.station w) := by
  obtain ⟨M,hm⟩ := m.exists_render
  have hp := lt_add_one W
  let τ : Hy ℝ := rep (mon (W+1))
  have hf : Fine W τ :=
    Fine.of_tiny h.tune.nn (Reads.rep _) ((Price.mon _).high hp) (mon_pos _).ne'
  obtain ⟨G,hG⟩ := h.reg.lifts
  refine ⟨fun p => rawTrace τ M (fun x => G (p.1,x)) p.2, ?_⟩
  intro p hp q hq
  have hg : ModelsOn (γ p.1) (fun x => G (q.1,x)) (service w) :=
    fun b hx x hr => hG (a := (p.1,b)) (x := (q.1,x)) ⟨trivial,hx⟩ (hq.fst.pair hr)
  exact h.render p.1 hf hm hg (a := p.2) (x := q.2) hp.2 hq.snd

theorem trace_reg : Reg W (univ ×ˢ m.station w) (fun p => m.trace (γ p.1) p.2) :=
  ⟨.prod .univ station_pad,h.trace_lifts,fun hp => (h.stable_trace _ hp.2).hol⟩

end Weather

/-! ## Position guarantees -/

namespace Mount

def positions (m : Mount K) (G : Metric K) (a : Space K) :=
  (m.trace G a).1

end Mount

namespace Weather

local notation "x" => m.positions (γ v)
variable (h : Weather w g m γ)
include h

theorem ruling (v) :
    Ruling W (service w) (m.station w) m (γ v)
      (m.positions (γ v)) (fun a => (m.trace (γ v) a).2) where
  med := h.medium v
  convex := station_convex
  start := station_start
  pos := (h.trace_reg.right (mem_univ v) station_pad).fst
  cov := (h.trace_reg.right (mem_univ v) station_pad).snd
  zone := h.service_trace v
  init _ := m.trace_init _ _
  null_launch ha := h.launch_null v (station_broad ha)
  derive ha := by
    have ht := has_pd ((h.trace_reg.right (mem_univ v) station_pad).atZ ha) 3
    change HasDifZ (m.trace (γ v)) _ _ (pd 3 (m.trace (γ v)) _) at ht
    rw [h.trace_pd v ha] at ht
    exact Prod.ext ht.fst.difZ ht.snd.difZ

variable (v)

theorem lifted_eq (ha : a ∈ m.station w) :
    lifted (γ v) x a = m.trace (γ v) a :=
  Prod.ext rfl (neg_eq_iff_eq_neg.mpr ((h.ruling v).lower ha))

theorem pd_eq (ha : a ∈ m.station w) :
    pd 3 x a = (field (γ v) (m.trace (γ v) a)).1 :=
  congrArg Prod.fst ((h.ruling v).derive ha)

omit h [SolveTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] in
private theorem close_pd {f q : Space K → Space K} (hf : HolAt f a) (hq : HolAt q a)
    (h : ∀ b ∈ disc W a, ∀ δ, Gap g δ 0 b a →
      Pair g δ 100 (f b - q b) (f a - q a)) (i) :
    size (pd i f a - pd i q a) ≤ g.ε ^ 100 := by
  refine pd_sub_size hf hq (w := W) ?_ i
  intro b hb
  exact (lip_from_gap (fun δ hd => (h b hb δ hd).toGap)).trans_eq
    (congrArg (· * size (b-a)) (g.nat 100))

theorem ray (ha : a ∈ m.station w) : Ray g.ε m (γ v) x a := by
  obtain ⟨d,hr⟩ := h.site v ha
  have hp : Bound g 100 (x a - m.flat a) :=
    (hr.pair_pos mem_disc_self (.self zero_le_one)).right
  have hv {b δ} (hb : b ∈ disc W a) (hd : Gap g δ 0 b a) :
      Pair g δ 100 (pd 3 x b - m.vel b) (pd 3 x a - m.vel a) := by
    rw [h.pd_eq v (station_pad ha hb), h.pd_eq v ha]
    exact hr.pair_vel hb hd
  have hx := (h.ruling v).pos.atZ ha
  have hb := station_broad ha
  exact {
    launch_eq := (h.lifted_eq v (station_start ha)).trans (m.trace_init _ _)
    flow := (h.flow v ha).congr (fun _ ht => (h.lifted_eq v (station_prefix ha ht)).symm)
    dual := (h.ruling v).dual ha
    bound := h.tune.flat_bound hb (hp.weaken (by decide))
    near := hp.nat
    near_pd := close_pd hx (h.tune.broad_flat hb).holAt
      (fun _ he _ => hr.pair_pos he)
    near_vel := (hv mem_disc_self (.self zero_le_one)).right.nat
    near_pd_vel := close_pd (holAt_pd hx 3) (h.tune.broad_vel hb).holAt
      (fun _ he _ => hv he)
  }

end Weather

/-! ## Helm -/

/-- Shooting recipe. -/
def archer : Shooter where
  sim m G := m.positions G
  real τ M G a := (rawTrace τ M G a).1
  cut := 1 / 10 ^ 30

theorem Weather.shoot (h : Weather w g m γ) :
    Shoot archer w g.ε m γ where
  ray v _ ha := h.ray v (h.tune.range_station ha)
  lifts := h.trace_lifts.fst.mono (fun _ ha => ⟨trivial,h.tune.range_station ha⟩)
  hol v _ ha := (h.stable_trace v (h.tune.range_station ha)).fst.hol
  rate v _ _ ha hv := (h.stable_trace v (h.tune.range_station ha)).fst.deriv hv
  render v _ ht hp _ _ _ hr hm hg := by
    have hf := Fine.of_tiny h.tune.nn hr ht hp.ne'
    intro _ ha _ hx
    exact (h.render v hf hm (hg.mono (subset_univ _)) (h.tune.range_station ha) hx).fst

omit [Zoom] in
theorem makeHelm : Helm := by
  refine ⟨archer, ?_, ?_⟩
  · change (0:ℝ) < 1 / 10^30
    karith
  · intro _ ρ _ w ε m γ hw he
    have ht : ε ≤ 1 / 10^30 := by
      simpa only [archer,map_div₀,map_one,map_pow,map_ofNat] using he
    exact Weather.shoot (g := ⟨ε,hw.ready.pos,ht⟩) ⟨hw⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Bow.makeHelm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow
