module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsRigid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Silk: exact TT wall waves

We package the local differential construction of exact
transverse trace-free (TT) stress tensors on the AdS boundary (the wall).

A wave can be specified by potentials, rather than TT data themselves.
This is useful in particular because we sometimes need to do
approximation, cutoffs, changes of scale, etc., retaining the exact
constraint.

* `Silk.Ward` collects the results on `Wall.stress`, the differential
  operator from potentials to tensors. This includes a stencil expansion,
  with principal symbol.
* `Silk.Weave` gives a projection: in two situations, approximately TT
  tensors are close to ones made this way.

See also `...G.Wall` for formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc AxK
open scoped Matrix

/-! ## Differentiating on the boundary or nearby -/

/-- Four tangential derivatives, in display time and angle. -/
inductive Letter
  | time
  | angle (i : Fin 3)

variable [Zoom]

def Letter.dir (a : Letter) (d : Drum K) (x : KV 4) : KV 4 :=
  match a with
  | time => Wall.tick d x
  | angle i => Wall.tangent x i

section
variable {A : Type} [Sub A] [SMul K A] [Prices A]

def Letter.D (a : Letter) (d : Drum K) (f : KV 4 → A) (x : KV 4) : A :=
  difZ f x (a.dir d x)

/-- Iterated tangential derivative, outermost letter first. -/
def word (d : Drum K) (l : List Letter) (f : KV 4 → A) : KV 4 → A :=
  l.foldr (fun a => a.D d) f

theorem word_nil (d : Drum K) (f : KV 4 → A) : word d [] f = f := rfl

theorem word_cons (d : Drum K) (a : Letter) (l : List Letter) (f : KV 4 → A) :
    word d (a :: l) f = a.D d (word d l f) := rfl

end

/-- The scalar entries (leaves) of the input. -/
inductive Leaf
  | softA
  | softB
  | hard (i j : Fin 3)
  | energy
  | spin (i : Fin 3)

namespace Leaf

def read {A : Type} (a : Leaf) (c : Charges A) (p : Potential A) : A :=
  match a with
  | softA => p.1.1
  | softB => p.1.2
  | hard i j => p.2 i j
  | energy => c.1
  | spin i => c.2 i

/-- In grading by number of derivatives. -/
def weight : Leaf → ℕ
  | softA | softB => 0
  | hard .. => 1
  | energy | spin .. => 4

end Leaf

/-- A term in a differential operator (sans coefficient). -/
structure Stroke where
  letters : List Letter
  leaf : Leaf

def Stroke.order (s : Stroke) : ℕ :=
  s.letters.length + s.leaf.weight

def Stroke.eval {A : Type} [Sub A] [SMul K A] [Prices A]
    (s : Stroke) (d : Drum K) (c : Charges A) (f : KV 4 → Potential A) : KV 4 → A :=
  word d s.letters (fun x => s.leaf.read c (f x))

/-- Symbol for hard input (before restricting to top order). -/
def Stroke.symbol (s : Stroke) (d : Drum K) (x ξ : KV 4) (M : Sq 3 K) : K :=
  (s.letters.map (fun a => a.dir d x ⬝ᵥ ξ)).prod * s.leaf.read 0 (0, M)

/-- `t` advances the spin by a whole number of periods. -/
def Beat (d : Drum K) (t : K) : Prop :=
  IntK ((d.spin * t) / (2 * K.pi))

structure Cheap {A R : Type} [Prices A] [Arcs A] [Reps A R] (d : Drum K) (f : KV 4 → A)
    : Prop extends Velvet f where
  period {t x} : Beat d t → x ∈ Around → f (shiftT t x) = f x

/-- A differential operator in sum form. -/
structure Stencil (A : Type) where
  ι : Type
  [finite : Fintype ι]
  stroke : ι → Stroke
  coeff : ι → KV 4 → A

attribute [instance] Stencil.finite

namespace Stencil

variable {A R : Type} [AddCommMonoid A] [SMul K A]

def symbol (s : Stencil A) (d : Drum K) (n : ℕ) (x ξ : KV 4) (M : Sq 3 K) : A :=
  ∑ i, (if (s.stroke i).order = n then (s.stroke i).symbol d x ξ M else (0 : K)) • s.coeff i x

structure Realizes [Prices A] [Arcs A] [Reps A R] (s : Stencil A) (d : Drum K)
    (op : Charges K → (KV 4 → Potential K) → KV 4 → A) : Prop where
  framed : d.Framed
  order i : (s.stroke i).order ≤ 4
  cheap i : Cheap d (s.coeff i)
  expand {x} (hx : x ∈ Around) (c) {f} (hf : HolAt f x) :
    op c f x = ∑ i, (s.stroke i).eval d c f x • s.coeff i x

end Stencil

/-! ## Hard principal symbol

The hard symbol will be exactly the principal part of the stencil
for stress, on hard input. At order four in the grading (three literal
derivatives). No factor of i. We use a body covector `ξ` for frequency;
only its restriction to the cylinder matters. The components used here
are with respect to the display frame.
-/

section
variable (d : Drum K) (x ξ : KV 4)

def tau : K := Wall.tick d x ⬝ᵥ ξ
def freq : KV 3 := Drum.angularBasis x *ᵥ ξ
def pitch : K := tau d x ξ ^ 2 - (freq x ξ ⬝ᵥ freq x ξ) / 2

def facetSymbol (M : Sq 3 K) : Facet K :=
  let P := Wall.tf x M
  let t := tau d x ξ
  let w := freq x ξ
  let p := pitch d x ξ
  let j := w ⬝ᵥ (P *ᵥ w)
  (t*j, p • (P *ᵥ w) + (j/2) • w, (t*p) • P)

def symbol (M : Sq 3 K) : Sq 4 K :=
  Wall.dress d x (facetSymbol d x ξ M)

/-- TT symbol constraints at the wall. -/
structure Polarization (σ : Sq 4 K) : Prop where
  symm : σ.IsSymm
  tangent : σ *ᵥ dr x = 0
  trace : ((d.blank x)⁻¹ * σ).trace = 0
  div : σ *ᵥ ((d.blank x)⁻¹ *ᵥ ξ) = 0

/-- To prescribe a given polarization at timelike wall frequency. -/
def polarSource (σ : Sq 4 K) : Sq 3 K :=
  let T := Drum.angularBasis x
  (tau d x ξ * pitch d x ξ)⁻¹ • (T * σ * Tᵀ)

end

/-! ## Rigid motions -/

/-- Pullback of charges (the second is an angular momentum). -/
def pullCharge (d : Drum K) (R : Rigid) (c : Charges K) : Charges K :=
  let v := Rigid.yaw3 (-(d.spin * R.shift)) *ᵥ c.2
  (c.1, R.ortho.det • (R.orthoᵀ *ᵥ v))

/-- Fiber action by pullback; second soft scalar is odd. -/
def pullPot (R : Rigid) (p : Potential K) : Potential K :=
  ((p.1.1, R.ortho.det * p.1.2), R.orthoᵀ * p.2 * R.ortho)

/-! ## Ward contract -/

class Ward : Prop where
  stress_tt [Zoom] {d : Drum K} (hd : d.Framed) {x} (hx : z x = 0)
    (c) {f} (hf : HolAt f x) :
    d.StressAt (Wall.stress d c f) x
  make_tt [Zoom] {d : Drum K} (hd : d.Framed) {x} (hx : x ∈ Around)
    (c) {f} (hf : HolAt f x) :
    Wall.TTAt d (Wall.make d c f) x

  stress [Zoom] {d : Drum K} (hd : d.Framed) :
    ∃ s : Stencil (Sq 4 K), s.Realizes d (Wall.stress d) ∧
      ∀ x ∈ Around, ∀ ξ M, s.symbol d 4 x ξ M = symbol d x ξ M
  initial [Zoom] {d : Drum K} (hd : d.Framed) :
    ∃ s : Stencil (Paint K), s.Realizes d d.initial ∧
      ∀ x ∈ Around, ∀ ξ M, s.symbol d 4 x ξ M = d.slope x (symbol d x ξ M)

  symbol_polar [Zoom] {d : Drum K} (hd : d.Framed) {x} (hx : z x = 0) (ξ M) :
    Polarization d x ξ (symbol d x ξ M)
  symbol_onto [Zoom] {d : Drum K} (hd : d.Framed) {x} (hx : z x = 0)
    {ξ σ} (hp : Polarization d x ξ σ) (ht : tau d x ξ ≠ 0) (h : pitch d x ξ ≠ 0) :
    symbol d x ξ (polarSource d x ξ σ) = σ

  stress_pull [Zoom] {d : Drum K} (hd : d.Framed) {x} (hx : x ∈ Around)
    (R : Rigid) (c) {f} (hf : HolAt f (R.φ x)) :
    Wall.stress d (pullCharge d R c) (fun y => pullPot R (f (R.φ y))) x =
      R.cloth (Wall.stress d c f (R.φ x))

/-! ## Using a stencil

Here are some tools for using the stencils acquired via Ward. In
particular we derive locality with respect to the restrictions of
input to a cylinder.
-/

open Drums (FrameTheory)
open Filter

variable {p q r : ℝ} {d : Drum K} {x y v : KV 4}

/-! ### Cylinder retraction -/

theorem around_of_wall (hx : z x = 0) : x ∈ Around := by
  show High 0 (z x)
  rw [hx]
  exact .zero

theorem sq_radius (x : KV 4) : srad x ^ 2 = ksp x ⬝ᵥ ksp x :=
  K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem dr_dot (x v : KV 4) :
    dr x ⬝ᵥ v = (srad x)⁻¹ * (ksp x ⬝ᵥ ksp v) := by
  rw [dr, dotProduct, Fin.sum_univ_succ, ktx_zero, zero_mul, zero_add]
  simp only [ktx_succ, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rfl

/-- Maps to fixed spatial radius. -/
def retract (r : K) (x : KV 4) : KV 4 :=
  x + (r - srad x) • dr x

theorem retract_self (x : KV 4) : retract (srad x) x = x := by simp [retract]

section
variable [FrameTheory]

theorem disc_around (hx : x ∈ Around) (hp : 0 ≤ p) : disc p x ⊆ Around :=
  (disc_anti hp).trans (FrameTheory.velvet.disc_subset hx)

theorem srad_pos (hx : x ∈ Around) : 0 < srad x := by
  have h : Drum.Framed ⟨1, 0⟩ := ⟨one_ne_zero, .one, by simp [Price.one], .zero⟩
  exact (h.velvet.regularAt hx).radius

theorem sdir_unit (hx : x ∈ Around) : sdir x ⬝ᵥ sdir x = 1 := by
  have h := (srad_pos hx).ne'
  simp only [sdir, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← sq_radius]
  field_simp

theorem sp_retract (hx : x ∈ Around) (r : K) :
    ksp (retract r x) = r • sdir x := by
  rw [retract, ksp_add, ksp_smul, dr, ksp_ktx, sub_smul,
    smul_inv_smul₀ (srad_pos hx).ne', add_sub_cancel]
  rfl

theorem radius_retract (hx : x ∈ Around) {r : K} (hr : 0 ≤ r) :
    srad (retract r x) = r := by
  rw [srad, sp_retract hx, smul_dotProduct, dotProduct_smul, sdir_unit hx]
  simpa only [smul_eq_mul, mul_one, ← sq] using K.sqrt_sq hr

theorem hol_retract (hx : x ∈ Around) (hp : 0 ≤ p) (r : K) :
    Hol (retract r) (disc p x) := by
  have H := FrameTheory.velvet
  exact (Hol.id.add (((Hol.const _).sub (H.radius.hol hx)).smul (H.dr.hol hx))).mono (disc_anti hp)

variable [ArcTheory]

theorem retract_mem (hx : x ∈ Around) (hp : 0 ≤ p) (hy : y ∈ disc p x) :
    retract (srad x) y ∈ disc p x ∧ z (retract (srad x) y) = z x := by
  have ay := disc_around hx hp hy
  refine ⟨disc_subset hy (add_mem_disc ?_), ?_⟩
  · have H := FrameTheory.velvet
    have h := (H.radius.hol hx).high_sub_disc
      (fun _ t => H.radius.price (H.disc_subset hx t))
      (disc_anti hp hy) mem_disc_self (mem_disc.mp hy)
    simpa using h.sub_symm.smul_price (H.dr.price ay)
  · simp only [z, radius_retract ay (srad_pos hx).le]

theorem hasDifZ_srad (hx : x ∈ Around) (v) :
    HasDifZ srad x v (dr x ⬝ᵥ v) := by
  have h := ((FrameTheory.velvet.radius.hol hx).at_disc mem_disc_self).hasDifZ v
  have h₂ : HasDifZ (fun y => srad y ^ 2) x v (2 * (ksp x ⬝ᵥ ksp v)) := by
    simp only [sq_radius, dotProduct, Finset.mul_sum]
    apply HasDifZ.sum
    intro i _
    have hi : HasDifZ (fun z => ksp z i) x v (ksp v i) := HasDifZ.id.apply _
    exact (hi.mul hi).congr_value (by ring)
  have h₁ := (h.pow 2).uniq h₂
  norm_num at h₁
  refine h.congr_value ?_
  rw [dr_dot, eq_inv_mul_iff_mul_eq₀ (srad_pos hx).ne']
  linear_combination h₁ / 2

theorem hasDifZ_retract (hx : x ∈ Around) (hv : dr x ⬝ᵥ v = 0) :
    HasDifZ (retract (srad x)) x v v :=
  have h := ((FrameTheory.velvet.dr.hol hx).at_disc mem_disc_self).hasDifZ v
  (HasDifZ.id.add (((HasDifZ.const _).sub (hasDifZ_srad hx v)).smul h)).congr_value (by simp [hv])

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : KV 4 → A}

theorem difZ_retract (hx : x ∈ Around) (hv : dr x ⬝ᵥ v = 0) (hf : HolAt f x) :
    difZ (fun y => f (retract (srad x) y)) x v = difZ f x v := by
  rw [((hasDifZ_retract hx hv).comp _).difZ, retract_self]
  simpa only [retract_self] using hf

/-- A price on one cylinder suffices to estimate tangential derivatives. -/
theorem price_difZ (hx : x ∈ Around) (hp : 0 ≤ p) (hf : Hol f (disc p x))
    (h : ∀ y ∈ disc p x, z y = z x → Price q (f y)) (hv : dr x ⬝ᵥ v = 0) (hr : Price r v) :
    Price (q+r-p) (difZ f x v) := by
  rw [← difZ_retract hx hv (hf.at_disc mem_disc_self)]
  exact (hf.comp (hol_retract hx hp _) (fun _ hy => (retract_mem hx hp hy).1)).price_difZ_disc
    (fun _ hy => let t := retract_mem hx hp hy; h _ t.1 t.2) mem_disc_self hr

end

/-! ### Tangential words -/

theorem eventually_around [FrameTheory] (hx : x ∈ Around) : ∀ᶠ y in nhdsZ x, y ∈ Around :=
  mem_nhdsZ.mpr ⟨_, FrameTheory.velvet.disc_subset hx⟩

namespace Letter

variable [FrameTheory]

theorem velvet (hd : d.Framed) (a : Letter) : Velvet (a.dir d) := by
  cases a with
  | time => exact hd.velvet.tick
  | angle i => exact hd.velvet.tangent.apply i

theorem tangent (hd : d.Framed) (hx : x ∈ Around) (a : Letter) : dr x ⬝ᵥ a.dir d x = 0 := by
  have h := (hd.velvet.regularAt hx).frame
  cases a with
  | time => exact h.dr_tick
  | angle i => exact h.dr_tangent i

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : KV 4 → A}

theorem hol (hd : d.Framed) (hx : x ∈ Around) (hp : 0 ≤ p) (hf : Hol f (disc p x)) (a : Letter) :
    Hol (a.D d f) (disc p x) :=
  (hf.hol_difZ (.disc ..)).comp (.pair .id (((a.velvet hd).hol hx).mono (disc_anti hp)))
    (fun _ hy => ⟨hy, trivial⟩)

theorem price (hd : d.Framed) (hx : x ∈ Around) (hp : 0 ≤ p) (hf : Hol f (disc p x))
    (h : ∀ y ∈ disc p x, z y = z x → Price q (f y)) (a : Letter) :
    Price (q-p) (a.D d f x) := by
  simpa only [D, add_zero] using
    price_difZ hx hp hf h (a.tangent hd hx) ((a.velvet hd).price hx)

end Letter

namespace word

variable [FrameTheory] [ArcTheory] {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {f g : KV 4 → A}

theorem hol (hd : d.Framed) (hx : x ∈ Around) (hp : 0 ≤ p) (hf : Hol f (disc p x)) (l) :
    Hol (word d l f) (disc p x) := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact a.hol hd hx hp ih

theorem holAt (hd : d.Framed) (hx : x ∈ Around) (hf : HolAt f x) (l) :
    HolAt (word d l f) x :=
  let ⟨p, h⟩ := hf
  ⟨max p 0, hol hd hx (le_max_right ..) (h.mono (disc_anti (le_max_left ..))) l⟩

theorem price (hd : d.Framed) (hx : x ∈ Around) (hp : 0 ≤ p) (hf : Hol f (disc p x))
    (h : ∀ y ∈ disc p x, z y = z x → Price q (f y)) (l : List Letter) :
    Price (q-l.length*p) (word d l f x) := by
  induction l generalizing x with
  | nil => simpa [word_nil] using h x mem_disc_self rfl
  | cons a l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub]
    exact a.price hd hx hp (hol hd hx hp hf l) (fun _ hy e =>
      ih (disc_around hx hp hy) (hf.center hy) (fun _ hu g => h _ (disc_subset hy hu) (g.trans e)))

theorem linear (hd : d.Framed) (hx : x ∈ Around) (hf : HolAt f x) (l) (L : A →ₗ[K] B) :
    word d l (fun y => L (f y)) x = L (word d l f x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [word_cons, Letter.D]
    rw [← (holAt hd hx hf l).difZ_linear]
    apply difZ_congr
    filter_upwards [eventually_around hx, hf.eventually] with y hy h using ih hy h

theorem add (hd : d.Framed) (hx : x ∈ Around) (hf : HolAt f x) (hg : HolAt g x) (l) :
    word d l (fun y => f y + g y) x = word d l f x + word d l g x :=
  let e := linear hd hx (hf.pair hg) l
  let fst := LinearMap.fst K A A
  let snd := LinearMap.snd K A A
  (e (fst + snd)).trans (congrArg₂ (· + ·) (e fst).symm (e snd).symm)

theorem smul (hd : d.Framed) (hx : x ∈ Around) (hf : HolAt f x) (l) (t : K) :
    word d l (fun y => t • f y) x = t • word d l f x :=
  linear hd hx hf l (t • LinearMap.id)

end word

theorem shift_eq (t : K) : shiftT t = (Rigid.delay t).φ :=
  funext fun x => (Rigid.φ_delay t x).symm

theorem shift_add (t : K) (x y) : shiftT t (x + y) = shiftT t x + y := by
  rw [shift_eq, Rigid.φ_affine, Rigid.mat4_delay]
  simp only [Matrix.one_mulVec]
  exact add_right_comm ..

theorem difZ_shift {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    (f : KV 4 → A) (t : K) (x v) :
    difZ (fun y => f (shiftT t y)) x v = difZ f (shiftT t x) v := by
  rw [← difZ_line]
  simp only [shift_add, difZ_line]

theorem rigid_around (hx : x ∈ Around) (R : Rigid) : R.φ x ∈ Around := by
  simpa [Around] using hx

theorem shift_around (hx : x ∈ Around) (t) : shiftT t x ∈ Around :=
  shift_eq t ▸ rigid_around hx _

theorem Letter.dir_shift (a : Letter) (d) (x) (t) : a.dir d (shiftT t x) = a.dir d x := by
  cases a with
  | time => rfl
  | angle i => simp [dir, Wall.tangent, Wall.roundQ, sdir, srad, shiftT]

theorem word.shift {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    (d) (l) (f : KV 4 → A) (t : K) :
    word d l (fun y => f (shiftT t y)) = fun x => word d l f (shiftT t x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext x
    rw [word_cons, word_cons, ih, Letter.D, difZ_shift, Letter.D, Letter.dir_shift]

namespace Leaf

def readLinear {A : Type} [AddCommGroup A] [Module K A] (a : Leaf) :
    Charges A × Potential A →ₗ[K] A where
  toFun x := a.read x.1 x.2
  map_add' _ _ := by cases a <;> rfl
  map_smul' _ _ := by cases a <;> rfl

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f : KV 4 → Potential A}

theorem hol {s} (hf : Hol f s) (c) (a : Leaf) :
    Hol (fun x => a.read c (f x)) s :=
  ((Hol.const c).pair hf).linear a.readLinear

theorem holAt (hf : HolAt f x) (c) (a : Leaf) :
    HolAt (fun x => a.read c (f x)) x :=
  let ⟨_, h⟩ := hf; ⟨_, a.hol h c⟩

end Leaf

namespace Stroke

variable [FrameTheory] [ArcTheory] (hd : d.Framed) (hx : x ∈ Around)
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : KV 4 → Potential A}

include hd hx

theorem hol (hp : 0 ≤ p) (hf : Hol f (disc p x)) (c) (s : Stroke) :
    Hol (s.eval d c f) (disc p x) :=
  word.hol hd hx hp (s.leaf.hol hf c) _

theorem add (hf : HolAt f x) (hg : HolAt g x) (c c') (s : Stroke) :
    s.eval d (c + c') (f + g) x = s.eval d c f x + s.eval d c' g x := by
  have e : (fun y => s.leaf.read (c + c') ((f + g) y)) =
      (fun y => s.leaf.read c (f y) + s.leaf.read c' (g y)) :=
    funext fun y => s.leaf.readLinear.map_add (c, f y) (c', g y)
  rw [eval, e]
  exact word.add hd hx (s.leaf.holAt hf c) (s.leaf.holAt hg c') _

theorem smul (hf : HolAt f x) (c) (t : K) (s : Stroke) :
    s.eval d (t • c) (t • f) x = t • s.eval d c f x := by
  have e : (fun y => s.leaf.read (t • c) ((t • f) y)) =
      (fun y => t • s.leaf.read c (f y)) :=
    funext fun y => s.leaf.readLinear.map_smul t (c, f y)
  rw [eval, e]
  exact word.smul hd hx (s.leaf.holAt hf c) _ t

theorem price (hp : 0 ≤ p) (hf : Hol f (disc p x)) {c : Charges A} (hc : Price q c)
    (h : ∀ y ∈ disc p x, z y = z x → Price (q+4*p) (f y).1 ∧ Price (q+3*p) (f y).2)
    (s : Stroke) (hs : s.order ≤ 4) :
    Price q (s.eval d c f x) := by
  let w : ℝ := s.leaf.weight
  have h' : ∀ y ∈ disc p x, z y = z x → Price (q+(4-w)*p) (s.leaf.read c (f y)) := by
    intro y hy hz
    obtain ⟨a,b⟩ := h y hy hz
    unfold w
    cases s.leaf <;> norm_num [Leaf.weight]
    · exact a.1
    · exact a.2
    · exact b _ _
    · exact hc.1
    · exact hc.2 _
  refine (word.price hd hx hp (s.leaf.hol hf c) h' s.letters).mono ?_
  have h₁ : (s.letters.length : ℝ) ≤ 4-w := by
    rw [le_sub_iff_add_le]
    unfold w
    exact_mod_cast hs
  linarith only [mul_le_mul_of_nonneg_right h₁ hp]

end Stroke

/-! ### Consequences of a stencil formula -/

namespace Stencil.Realizes

variable [FrameTheory] [ArcTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Reps A R]
variable {s : Stencil A} {op : Charges K → (KV 4 → Potential K) → KV 4 → A}
variable {f g : KV 4 → Potential K}
variable (h : s.Realizes d op) (hx : x ∈ Around)
include h hx

theorem add (hf : HolAt f x) (hg : HolAt g x) (c c') :
    op (c + c') (f + g) x = op c f x + op c' g x := by
  rw [h.expand hx _ (f := f + g) (hf.add hg), h.expand hx _ hf, h.expand hx _ hg]
  simp only [Stroke.add h.framed hx hf hg, add_smul, Finset.sum_add_distrib]

theorem smul (hf : HolAt f x) (c) (t : K) :
    op (t • c) (t • f) x = t • op c f x := by
  rw [h.expand hx _ (f := t • f) ((HolAt.const _).smul hf), h.expand hx _ hf]
  simp only [Stroke.smul h.framed hx hf, smul_assoc, Finset.smul_sum]

theorem zero : op 0 0 x = 0 := by
  have hz : HolAt (0 : KV 4 → Potential K) x := .const _
  simpa only [smul_zero, zero_smul] using h.smul hx hz 0 0

theorem neg (hf : HolAt f x) (c) : op (-c) (-f) x = -op c f x := by
  simpa only [neg_smul, one_smul] using h.smul hx hf c (-1)

theorem sub (hf : HolAt f x) (hg : HolAt g x) (c c') :
    op (c - c') (f - g) x = op c f x - op c' g x := by
  simp only [sub_eq_add_neg]
  rw [h.add hx (g := -g) hf hg.neg, h.neg hx hg]

omit [FrameTheory] in
theorem shift (c) {t} (ht : Beat d t) (hf : HolAt f (shiftT t x)) :
    op c f (shiftT t x) = op c (fun y => f (shiftT t y)) x := by
  have ht' : HolAt (shiftT t) x := by rw [shift_eq]; exact Rigid.holAt_φ _
  rw [h.expand (shift_around hx t) _ hf, h.expand hx _ (hf.comp ht')]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(h.cheap i).period ht hx]
  exact congrArg (· • s.coeff i x) (congrFun (word.shift d _ _ t) x).symm

variable [Cart A]

theorem hol (hp : 0 ≤ p) (hf : Hol f (disc p x)) (c) :
    Hol (op c f) (disc p x) := by
  have hr : Hol (fun y => ∑ i, (s.stroke i).eval d c f y • s.coeff i y) (disc p x) :=
    .sum (fun i _ =>
      ((s.stroke i).hol h.framed hx hp hf c).smul (((h.cheap i).hol hx).mono (disc_anti hp)))
  exact hr.congr (fun _ hy => (h.expand (disc_around hx hp hy) _ (hf.at_disc hy)).symm)

theorem holAt (hf : HolAt f x) (c) : HolAt (op c f) x :=
  let ⟨p, g⟩ := hf
  ⟨max p 0, h.hol hx (le_max_right ..) (g.mono (disc_anti (le_max_left ..))) c⟩

theorem price (hp : 0 ≤ p) (hf : Hol f (disc p x)) {c : Charges K} (hc : Price q c)
    (h₁ : ∀ y ∈ disc p x, z y = z x → Price (q+4*p) (f y).1 ∧ Price (q+3*p) (f y).2) :
    Price q (op c f x) := by
  rw [h.expand hx _ (hf.at_disc mem_disc_self)]
  refine .sum (fun i _ => ?_)
  have a := (s.stroke i).price h.framed hx hp hf hc h₁ (h.order i)
  simpa only [add_zero] using a.smul ((h.cheap i).price hx)

theorem congr (hf : HolAt f x) (hg : HolAt g x)
    (e : ∀ᶠ y in nhdsZ x, z y = z x → f y = g y) (c) :
    op c f x = op c g x := by
  obtain ⟨p, h₁⟩ := hf.sub hg
  obtain ⟨r, h₂⟩ := mem_nhdsZ.mp e
  refine eq_of_price (fun q => ?_)
  rw [← h.sub hx hf hg, sub_self]
  refine h.price hx (le_max_right (max p r) 0)
    (h₁.mono (disc_anti (le_max_of_le_left (le_max_left ..)))) .zero ?_
  intro y hy he
  have t := h₂ (disc_anti (le_max_of_le_left (le_max_right p r)) hy) he
  rw [t, sub_self]
  exact ⟨.zero, .zero⟩

end Stencil.Realizes

/-! ### Complexified expansion -/

section
open Tint (re im pack wash)

variable [FrameTheory] [ArcTheory] {f : KV 4 → Potential KC}

private def reMap (B : Type) {A : Type} [AddCommGroup B] [AddCommGroup A] [Module K B] [Module K A]
    [Tint B A] [Tint.Plus B A] [Tint.Via K B A] : B →ₗ[K] A :=
  (LinearMap.fst ..).comp (Tint.axes K B).toLinearMap

private def imMap (B : Type) {A : Type} [AddCommGroup B] [AddCommGroup A] [Module K B] [Module K A]
    [Tint B A] [Tint.Plus B A] [Tint.Via K B A] : B →ₗ[K] A :=
  (LinearMap.snd ..).comp (Tint.axes K B).toLinearMap

theorem Stroke.eval_re (hd : d.Framed) (hx : x ∈ Around) (hf : HolAt f x) (c : Charges KC)
    (s : Stroke) :
    s.eval d (re c) (re f) x = (s.eval d c f x).re := by
  cases s with
  | mk l a =>
    have h := word.linear hd hx (a.holAt hf c) l (reMap KC)
    cases a <;> exact h

theorem Stroke.eval_im (hd : d.Framed) (hx : x ∈ Around) (hf : HolAt f x) (c : Charges KC)
    (s : Stroke) :
    s.eval d (im c) (im f) x = (s.eval d c f x).im := by
  cases s with
  | mk l a =>
    have h := word.linear hd hx (a.holAt hf c) l (imMap KC)
    cases a <;> exact h

variable {A R B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Reps A R]
  [AddCommGroup B] [Hue A B] [Tint B A] [SMul KC B] [Tint.Plus B A] [Tint.Turns B A]

variable {s : Stencil A} {op : Charges K → (KV 4 → Potential K) → KV 4 → A}

theorem Stencil.Realizes.expand_complex (h : s.Realizes d op) (hx : x ∈ Around)
    (hf : HolAt f x) (c : Charges KC) :
    pack (op (re c) (re f) x) (op (im c) (im f) x) =
      ∑ i, (s.stroke i).eval d c f x • (wash (s.coeff i x) : B) := by
  apply Tint.ext
  · have g : HolAt (re f) x := hf.linear (reMap _)
    rw [Tint.re_pack, h.expand hx _ g]
    refine Eq.trans ?_ (map_sum (Tint.reAdd (Z := B)) _ _).symm
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(s.stroke i).eval_re h.framed hx hf]
    change _ = re (_ : B)
    rw [Tint.re_cmul, Tint.re_wash, Tint.im_wash, smul_zero, sub_zero]
  · have g : HolAt (im f) x := hf.linear (imMap _)
    rw [Tint.im_pack, h.expand hx _ g]
    refine Eq.trans ?_ (map_sum (Tint.imAdd (Z := B)) _ _).symm
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(s.stroke i).eval_im h.framed hx hf]
    change _ = im (_ : B)
    rw [Tint.im_cmul, Tint.re_wash, Tint.im_wash, smul_zero, zero_add]

theorem Stencil.Realizes.expand_tint (h : s.Realizes d op) (hx : x ∈ Around)
    (hf : HolAt f x) :
    tint (fun g => op 0 g x) f =
      ∑ i, (s.stroke i).eval d 0 f x • (wash (s.coeff i x) : B) := by
  simpa only [tint, Tint.re_zero, Tint.im_zero] using h.expand_complex (B := B) hx hf 0

end

/-! ## Projecting approximately TT inputs -/

/-- Projection operators.

The potential depends only on wall values at each time. The charge
is to be calculated at time 0 (only used in the loop case).
The results off the regular domain are immaterial. -/
structure Shuttle where
  pot : (KV 4 → Sq 4 K) →ₗ[K] (KV 4 → Potential K)
  charge : (KV 4 → Sq 4 K) →ₗ[K] Charges K

def wall (T : Set K) : Set (KV 4) :=
  {x | z x = 0 ∧ x 0 ∈ T}

/-- Input regularity. Time set thick at width p. Price and lift only
needed on wall restrictions. -/
structure Ready (p : ℝ) (T : Set K) (τ : KV 4 → Sq 4 K) : Prop where
  width : 0 ≤ p
  thick : ∀ t ∈ T, disc p t ⊆ T
  lifts : LiftsOn τ (wall T)
  hol : ∀ x ∈ wall T, Hol τ (disc p x)
  bounded : ∃ s, ∀ x ∈ wall T, Price s (τ x)

/-- Approximately TT at the wall. -/
structure Nearly (d : Drum K) (q : ℝ) (T : Set K) (τ : KV 4 → Sq 4 K) : Prop where
  symm : ∀ x ∈ wall T, (τ x).IsSymm
  tangent : ∀ x ∈ wall T, τ x *ᵥ dr x = 0
  trace : ∀ x ∈ wall T, Price q (d.wallTrace τ x)
  div : ∀ x ∈ wall T, Price q (d.wallDiv τ x)

structure Shuttle.Good (P : Shuttle) (d : Drum K) : Prop where
  framed : d.Framed

  -- Algebraic properties
  support τ x : srad x ∉ Set.Icc 1 2 → P.pot τ x = 0
  soft τ x : (P.pot τ x).2 = 0
  sameTime {τ σ} (x) : (wall {x 0}).EqOn τ σ → P.pot τ x = P.pot σ x
  sameZero {τ σ} : (wall {0}).EqOn τ σ → P.charge τ = P.charge σ
  shift τ t x : P.pot τ (shiftT t x) = P.pot (fun y => τ (shiftT t y)) x

  -- Regularity and pricing
  hol {p T τ} : Ready p T τ → ∀ x, x 0 ∈ T → Hol (P.pot τ) (disc p x)

  price {p T τ s} : Ready p T τ → ∀ x, x 0 ∈ T →
    (∀ y ∈ wall {x 0}, Price s (τ y)) → Price (s-p) (P.pot τ x)

  charge_price {p T τ s} : Ready p T τ → 0 ∈ T →
    (∀ y ∈ wall {0}, Price s (τ y)) → Price (s-p) (P.charge τ)

  /-- Liftability in families with uniform price and joint lifts. -/
  lifts_family {I J : Type} [Reps I J] {p} {T : I → Set K} {τ : I → KV 4 → Sq 4 K} :
    (∀ i, Ready p (T i) (τ i)) →
    (∃ s, ∀ i, ∀ x ∈ wall (T i), Price s (τ i x)) →
    LiftsOn (Function.uncurry τ) {v | v.2 ∈ wall (T v.1)} →
    LiftsOn (fun v : I × KV 4 => P.pot (τ v.1) v.2) {v | v.2 0 ∈ T v.1} ∧
      LiftsOn (fun i => P.charge (τ i)) {i | 0 ∈ T i}

  /-- Approximation on a slab, quiet at some time.

  We pay for the duration and ten derivatives.
  No charges are used. -/
  slab {p q T τ L t₀} (hf : Ready p T τ) (hq : Nearly d q T τ) (hL : 0 ≤ L)
    (ht : t₀ ∈ T) (hI : ∀ t ∈ T, Set.uIcc t₀ t ⊆ T)
    (hlen : ∀ t ∈ T, Price (-L) (t - t₀))
    (start : ∀ x ∈ wall {t₀}, Price q (τ x)) :
    ∀ x ∈ wall T, Price (q-10*p-L) (Wall.stress d 0 (P.pot τ) x - τ x)

  /-- Approximation for looping data with antipodal symmetry.

  We pay for the period and ten derivatives. -/
  loop {p q τ L T} (hf : Ready p Set.univ τ) (hq : Nearly d q Set.univ τ) (hL : 0 ≤ L)
    (ht : 0 < T) (hb : Beat d T) (hlen : Price (-L) T)
    (period : ∀ m, IntK m → ∀ x, z x = 0 → τ (shiftT (m*T) x) = τ x)
    (parity : ∀ x, z x = 0 → Rigid.parity.cloth (τ (Rigid.parity.φ x)) = τ x) :
    ∀ x, z x = 0 → Price (q-10*p-L) (Wall.stress d (P.charge τ) (P.pot τ) x - τ x)

class Weave : Prop where
  project [Zoom] {d : Drum K} (hd : d.Framed) :
    ∃ P : Shuttle, P.Good d

variable {P : Shuttle} {T : Set K} {τ σ : KV 4 → Sq 4 K}

theorem Shuttle.Good.lifts (h : P.Good d) (hτ : Ready p T τ) :
    LiftsOn (P.pot τ) {x | x 0 ∈ T} :=
  have ⟨s,g⟩ := hτ.bounded
  (h.lifts_family (fun _ : K => hτ) ⟨s, fun _ => g⟩
    (hτ.lifts.comp (.snd .id) (fun _ hx => hx))).1.comp
    (.pair (.const 0) .id) (fun _ hx => hx)

theorem Ready.sub (h : Ready p T τ) (g : Ready p T σ) : Ready p T (τ - σ) where
  width := h.width
  thick := h.thick
  lifts := h.lifts.sub g.lifts
  hol x hx := (h.hol x hx).sub (g.hol x hx)
  bounded := by
    obtain ⟨a,u⟩ := h.bounded
    obtain ⟨b,v⟩ := g.bounded
    exact ⟨min a b, fun x hx => ((u x hx).mono (min_le_left ..)).sub ((v x hx).mono (min_le_right ..))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk
