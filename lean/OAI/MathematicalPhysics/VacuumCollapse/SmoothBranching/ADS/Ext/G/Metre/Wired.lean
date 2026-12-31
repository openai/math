module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Batch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Scroll
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Closed constraints

Linear constraints (e.g. tying together outputs at different points of
an aperture) that survive both integration and differentiation can often
be handled in one step: exhibit preservation under **arbitrary** batching,
a pointwise property. Then closedness and linearity are automatic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped FastAdd

variable [Zoom]
variable {B : Type} [AddCommGroup B] [Module K B]

/-- A linear constraint on values. -/
structure Cord (P : B → Prop) : Prop where
  zero : P 0
  add {x y} : P x → P y → P (x+y)
  smul (r : K) {x} : P x → P (r • x)

def Cord.space {P : B → Prop} (h : Cord P) : Submodule K B where
  carrier := {x | P x}
  zero_mem' := h.zero
  add_mem' := h.add
  smul_mem' := h.smul

theorem Cord.neg {P : B → Prop} (h : Cord P) {x} (hx : P x) : P (-x) :=
  h.space.neg_mem hx

theorem Cord.sub {P : B → Prop} (h : Cord P) {x y} (hx : P x) (hy : P y) : P (x-y) :=
  h.space.sub_mem hx hy

variable [Prices B]

/-- A closed linear constraint. -/
structure Shut (P : B → Prop) : Prop extends Cord P where
  solid : Solid toCord.space

theorem Shut.of {V : Submodule K B} (h : Solid V) : Shut (· ∈ V) where
  zero := V.zero_mem
  add := V.add_mem
  smul r := V.smul_mem r
  solid := h

section
variable [Batched B]

/-- Preserved by arbitrary batches, even those based on pure algebraic
dual elements without positivity or internality properties. -/
def Wired (P : B → Prop) : Prop :=
  ∀ ⦃α : Type⦄ (μ : MeasureZ α) ⦃f : α → B⦄, (∀ x ∈ μ.set, P (f x)) → P (batch μ f)

namespace Wired
variable {P Q : B → Prop}

theorem zero (h : Wired P) : P 0 := by
  let μ : MeasureZ Empty := ⟨Set.univ, 0, fun _ => rfl⟩
  rw [← batch_zero μ]
  exact h μ (fun x => nomatch x)

theorem smul (h : Wired P) (r : K) {x} (hx : P x) : P (r • x) := by
  let μ : MeasureZ Unit :=
    ⟨Set.univ, r • LinearMap.proj (), fun e => congrArg _ (funext fun _ => e trivial)⟩
  have m : μ.mass = r := (integralZ_k ..).trans (mul_one r)
  simpa only [batch_const, m] using h μ (fun _ _ => hx)

theorem add (h : Wired P) {x y} (hx : P x) (hy : P y) : P (x+y) := by
  let p (b : Bool) : (Bool → K) →ₗ[K] K := LinearMap.proj b
  let μ : MeasureZ Bool :=
    ⟨Set.univ, p true + p false, fun e => congrArg _ (funext fun _ => e trivial)⟩
  have e : batch μ (fun b => if b then x else y) = x+y := Batched.ext fun i => by
    rw [Batched.map, integralZ_k, map_add]
    rfl
  rw [← e]
  exact h μ (fun | true,_ => hx | false,_ => hy)

theorem cord (h : Wired P) : Cord P := ⟨h.zero,h.add,h.smul⟩

theorem neg (h : Wired P) {x} (hx : P x) : P (-x) := h.cord.neg hx
theorem sub (h : Wired P) {x y} (hx : P x) (hy : P y) : P (x-y) := h.cord.sub hx hy

/-- A generalized limit functional, recovering any fast price-limit.
Just algebraic separation of the constants from the space of null nets. -/
private theorem functional : ∃ μ : MeasureZ ℝ,
    ∀ f : ℝ → K, ∀ c : K, (∀ p, Price p (f p - c)) → integralZ μ f = c := by
  let V : Submodule K (ℝ → K) := {
    carrier := {f | ∃ q : ℝ, ∀ p, Price (q+p) (f p)}
    zero_mem' := ⟨0, fun _ => .zero⟩
    add_mem' := by
      rintro _ _ ⟨q,h⟩ ⟨r,k⟩
      exact ⟨min q r, fun p =>
        ((h p).mono (by gcongr; exact min_le_left ..)).add
        ((k p).mono (by gcongr; exact min_le_right ..))⟩
    smul_mem' := by
      rintro a _ ⟨q,h⟩
      obtain ⟨r,hr⟩ := exists_price a
      exact ⟨r+q, fun p => add_assoc r q p ▸ hr.smul (h p)⟩
  }
  have hn : 1 ∉ V := by
    rintro ⟨q,h⟩
    apply one_ne_zero (α := K)
    apply eq_of_price
    intro p
    rw [sub_zero]
    exact (h (p-q)).mono (by rw [add_comm, sub_add_cancel])
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V),
    Submodule.mem_dualCoannihilator] at hn
  push Not at hn
  obtain ⟨φ,hφ,n⟩ := hn
  let μ : MeasureZ ℝ :=
    ⟨Set.univ, (φ 1)⁻¹ • φ, fun e => congrArg _ (funext fun _ => e trivial)⟩
  refine ⟨μ, fun f c h => ?_⟩
  have m : f - c • (1 : ℝ → K) ∈ V :=
    ⟨0, fun p => by simpa using h p⟩
  have e := (Submodule.mem_dualAnnihilator _).mp hφ _ m
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, mul_comm] at e
  rw [integralZ_k]
  change (φ 1)⁻¹ * φ f = c
  rw [e, inv_mul_cancel_left₀ n]

theorem shut (h : Wired P) : Shut P := by
  refine ⟨h.cord, fun v hv => ?_⟩
  obtain ⟨μ,m⟩ := functional
  choose f hf k using hv
  have e : batch μ f = v := Batched.ext fun i => by
    rw [Batched.map]
    exact m _ _ fun p => by rw [← map_sub]; exact Batched.price.mp (k p) i
  exact e ▸ h μ (fun p _ => hf p)

theorem and (h : Wired P) (k : Wired Q) : Wired (fun x => P x ∧ Q x) :=
  fun _ μ _ g => ⟨h μ (fun _ m => (g _ m).1), k μ (fun _ m => (g _ m).2)⟩

theorem comap {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Batched C]
    {L : C → B} (h : Wired P) (k : Passes L) : Wired (fun x => P (L x)) := by
  intro _ μ f g
  rw [k]
  exact h μ g

end Wired
end

/-! ## Differentiating constrained outputs -/

variable {A : Type} [AddCommGroup A] [Module K A] [Arcs B]
variable {s : Scale A} {r : ℝ} {f : A → B} {P : A → Prop} {Q : B → Prop}

/-- Preservation of constraints on the ball. -/
structure Relay (s : Scale A) (r : ℝ) (f : A → B) (P : A → Prop) (Q : B → Prop) : Prop where
  input : Cord P
  output : Shut Q
  canvas : ∃ p, Canvas s r p f
  sends {x} : s.fits r x → P x → Q (f x)

namespace Relay
variable [Tested B] [PriceComplete B] [ArcTheory]
variable (h : Relay s r f P Q)
include h

theorem step {v} (hv : v ∈ s.space) (pv : P v) :
    Relay s r (fun x => difZ f x v) P Q := by
  obtain ⟨q,hv'⟩ := hv
  obtain ⟨p,c⟩ := h.canvas
  refine ⟨h.input, h.output, ⟨_,c.step hv'⟩, fun {x} hx px => ?_⟩
  refine h.output.solid (fun j => ?_)
  obtain ⟨i,hi⟩ := c.hasDifZ hx (s.mem hv') j
  have m := Price.mon (max i (r-q))
  exact ⟨_, h.output.smul _ (h.output.sub
    (h.sends (s.add hx (s.smul_sub (m.mono (le_max_right ..)) hv'))
      (h.input.add px (h.input.smul _ pv))) (h.sends hx px)),
    hi _ (m.mono (le_max_left ..)) (mon_pos _).ne'⟩

variable {x : A} (hx : s.fits r x)
include hx

theorem d1 {v} (hv : v ∈ s.space) (px : P x) (pv : P v) : Q (difZ f x v) :=
  (h.step hv pv).sends hx px

theorem d2 {v w} (hv : v ∈ s.space) (hw : w ∈ s.space) (px : P x) (pv : P v) (pw : P w) :
    Q (difZ2 f x v w) :=
  (h.step hw pw).d1 hx hv px pv

theorem d3 {u v w} (hu : u ∈ s.space) (hv : v ∈ s.space) (hw : w ∈ s.space)
    (px : P x) (pu : P u) (pv : P v) (pw : P w) : Q (difZ3 f x u v w) :=
  (h.step hw pw).d2 hx hu hv px pu pv

end Relay

open Tint (re im)

def Dyed {R Z : Type} [Tint Z R] (P : R → Prop) (P' : Z → Prop) : Prop :=
  ∀ ⦃z⦄, P' z ↔ P (re z) ∧ P (im z)

variable {Z W : Type} [Tint Z A] [Tint W B]
variable {P' : Z → Prop} {Q' : W → Prop}

namespace Dyed

omit [Arcs B] in
theorem wired [Batched B] [AddCommGroup W] [Module K W] [Prices W] [Batched W] [Vivid W B]
    (e : Dyed Q Q') (h : Wired Q) : Wired Q' := by
  intro _ μ f k
  rw [e, re_batch, im_batch]
  exact ⟨h μ (fun _ m => (e.mp (k _ m)).1), h μ (fun _ m => (e.mp (k _ m)).2)⟩

theorem wash [Hue A Z] (e : Dyed P P') (h : Cord P) {x} (hx : P x) : P' (Tint.wash x) :=
  by rw [e,Tint.re_wash,Tint.im_wash]; exact ⟨hx,h.zero⟩

theorem bar (e : Dyed P P') (h : Cord P) {z} (hz : P' z) : P' (Tint.bar z) := by
  rw [e,Tint.re_bar,Tint.im_bar]
  exact ⟨(e.mp hz).1, h.neg (e.mp hz).2⟩

theorem smul [SMul KC Z] [Tint.Turns Z A]
    (e : Dyed P P') (h : Cord P) (r : KC) {z} (hz : P' z) : P' (r • z) := by
  rw [e,Tint.re_cmul,Tint.im_cmul]
  rcases e.mp hz with ⟨x,y⟩
  exact ⟨h.sub (h.smul _ x) (h.smul _ y), h.add (h.smul _ y) (h.smul _ x)⟩

end Dyed

/-- Preservation, including for oriented derivatives. -/
structure SignalRelay (s : Scale A) (r : ℝ) (f : A → B) (P : A → Prop) (Q : B → Prop)
    (P' : Z → Prop) (Q' : W → Prop) : Prop extends Relay s r f P Q where
  dye_in : Dyed P P'
  dye_out : Dyed Q Q'

namespace SignalRelay

variable [Hue A Z] [Hue B W] [AddCommGroup Z] [Module KC Z] [Tint.Plus Z A] [Tint.Turns Z A]
variable [Tested B] [PriceComplete B] [ArcTheory]
variable (h : SignalRelay s r f P Q P' Q') {x : A} (hx : s.fits r x)
include h hx

theorem v1 {v} (hv : v ∈ pigment s.space) (px : P x) (pv : P' v) : Q' (var1 f x v) := by
  rw [h.dye_out, var1, tint, Tint.re_pack, Tint.im_pack]
  rcases h.dye_in.mp pv with ⟨l,m⟩
  exact ⟨h.d1 hx hv.1 px l, h.d1 hx hv.2 px m⟩

theorem v2 {v w} (hv : v ∈ pigment s.space) (hw : w ∈ pigment s.space)
    (px : P x) (pv : P' v) (pw : P' w) : Q' (var2 f x v w) := by
  change Q' (tint2 (difZ2 f x) v w)
  rw [h.dye_out, tint2, Tint.re_pack, Tint.im_pack]
  rw [h.dye_in] at pv pw
  exact ⟨h.output.sub (h.d2 hx hv.1 hw.1 px pv.1 pw.1) (h.d2 hx hv.2 hw.2 px pv.2 pw.2),
    h.output.add (h.d2 hx hv.2 hw.1 px pv.2 pw.1) (h.d2 hx hv.1 hw.2 px pv.1 pw.2)⟩

theorem v3 {u v w} (hu : u ∈ pigment s.space) (hv : v ∈ pigment s.space) (hw : w ∈ pigment s.space)
    (px : P x) (pu : P' u) (pv : P' v) (pw : P' w) : Q' (var3 f x u v w) := by
  change Q' (tint3 (difZ3 f x) u v w)
  rw [h.dye_out, tint3, Tint.re_pack, Tint.im_pack]
  rw [h.dye_in] at pu pv pw
  rcases hu; rcases hv; rcases hw; rcases pu; rcases pv; rcases pw
  refine ⟨h.output.sub (h.output.sub (h.output.sub ?_ ?_) ?_) ?_,
    h.output.sub (h.output.add (h.output.add ?_ ?_) ?_) ?_⟩
  all_goals apply h.d3 hx <;> assumption

end SignalRelay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre
