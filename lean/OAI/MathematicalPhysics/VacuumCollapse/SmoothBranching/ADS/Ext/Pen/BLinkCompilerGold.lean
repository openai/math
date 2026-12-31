module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerKeyPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Peels and gilded apertures

These are tools for compiling an ordinary pen, i.e. one packet of
waves for the exterior expansion (ADS, bchirp and breact; especially
slots/chirps and running kernels).

Two scales of testing will meet. The rapid **kernel operators** will need
certain softness on coordinate windows when applied at a given mode.
For this the wave expansion will supply peeled-field tests on the slot
apertures, using specific representatives of phases. In the other
direction, we need that an output, not just at one mode but after Fourier
synthesis, again follows the wave grammar. For this we will use exact
formulas pulled back to the slot apertures. In particular we want all
coefficients to be available to the grammar to multiply the waves.

We introduce these two interfaces.

* Peeling: `Snap.HPeel`, `MPeel`, `HSoft`, `MSoft`. For instance the hard
  peel strips the fast phase, testing as position and **absolute** mask
  time move, as suggested by chirp slotting.
* Gilding: an abstract way to account for the multipliers. The stocked
  algebra `Gilt` will let us pass to the allowed moves on the grammar
  even for masked operators with cuts along the rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

@[expose] public section

noncomputable section

open DSL ZoomCalc
variable [Zoom]

/-! ## Peels -/

variable {s : Staff}

namespace Snap

/-- Vary a spot in patch coordinates at fixed tile clock.
We use *absolute* mask time `t`; the corresponding mask clock will also
vary, generally very fast compared with these coordinates. -/
def retouch (p : Snap s K) (e : Bool) (q : Spot) (a : Coord K) (t : K) : Spot :=
  (q.z + ((p.wing e).theta a.1 - (p.wing e).theta q.l), a, t)

/-- Test a field in these coordinates. -/
def dab (p : Snap s K) (e : Bool) (q : Spot) (f : Spot → KC) (x : Coord K × K) : KC :=
  f (p.retouch e q x.1 x.2)

variable (k : Key) (p : Snap s K)

/-- Hard peel: divide a mode by its representative and test softness,
joint in position and mask time. `ct` is the tile clock; the argument of
`f` before spacetime is mask clock. `i` designates a lane on wing `e`. -/
def HPeel (e : Bool) (i : s.Lane) (h : Label) (ct : K) (f : K → K4 → KC) : Prop :=
  ∀ q, p.live e i q → IntK (ct - p.clkT e q) →
    Hol (p.dab e q (fun q' => f (p.clkM e q') (p.hit e q') / p.rep e i h q'))
      (disc (k.w 101000) (q.a, q.t))

/-- Mask peel: this one is tested directly on the field before Fourier
analysis in mask clock (hence no representative to divide out). -/
def MPeel (e : Bool) (ct : K) (f : K → K4 → KC) : Prop :=
  ∀ q, p.face e q → IntK (ct - p.clkT e q) →
    Hol (p.dab e q (fun q' => f (p.clkM e q') (p.hit e q')))
      (disc (k.w 101000) (q.a, q.t))

/-- Softness test furnished to calibrate a hard-mode response. Existence
of an extension in mask clock that passes all the applicable peels. -/
def HSoft (ct cm : K) (h : Label) (f : K4 → KC) : Prop :=
  ∃ g : K → K4 → KC, PeriodicZ g ∧ g cm = f ∧
    ∀ e i, s.Takes i h → p.HPeel k e i h ct g

/-- Mask-mode softness test, at frequency `j`: divide out the
corresponding mask phase wave and test in the patch coordinates. -/
def MSoft (ct j : K) (f : K4 → KC) : Prop :=
  ∀ e q, p.face e q → IntK (ct - p.clkT e q) →
    Hol (fun a =>
      let q' := p.retouch e q a q.t
      f (p.hit e q') / KC.wave (j * (q.t - p.clkM e q')))
      (disc (k.w 101000) q.a)

end Snap

/-! ## Algebra -/

/-- A unital algebra of fields — bookkeeping for coefficients. -/
structure Filigree (α : Type) where
  Gold : (α → KC) → Prop
  const (c) : Gold (fun _ => c)
  add {f g} : Gold f → Gold g → Gold (fun a => f a + g a)
  mul {f g} : Gold f → Gold g → Gold (fun a => f a * g a)

variable {α ι : Type}

namespace Filigree
variable {P : Filigree α} {f g : α → KC}

theorem Gold.congr (hf : P.Gold f) (e : ∀ a, f a = g a) : P.Gold g :=
  funext e ▸ hf

theorem Gold.const (c) : P.Gold (fun _ => c) := P.const c

theorem Gold.add (hf : P.Gold f) (hg : P.Gold g) : P.Gold (fun a => f a + g a) :=
  P.add hf hg

theorem Gold.mul (hf : P.Gold f) (hg : P.Gold g) : P.Gold (fun a => f a * g a) :=
  P.mul hf hg

theorem Gold.neg (hf : P.Gold f) : P.Gold (fun a => -f a) :=
  ((P.const (-1)).mul hf).congr fun _ => neg_one_mul _

theorem Gold.sub (hf : P.Gold f) (hg : P.Gold g) : P.Gold (fun a => f a - g a) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem Gold.pow (hf : P.Gold f) (n : ℕ) : P.Gold (fun a => f a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using P.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Gold.sum {u : Finset ι} {f : α → ι → KC} (hf : ∀ i ∈ u, P.Gold fun a => f a i) :
    P.Gold (fun a => ∑ i ∈ u, f a i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using P.const 0
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem Gold.prod {u : Finset ι} {f : α → ι → KC} (hf : ∀ i ∈ u, P.Gold fun a => f a i) :
    P.Gold (fun a => ∏ i ∈ u, f a i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using P.const 1
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Real-coefficient version. -/
def Ore (P : Filigree α) (f : α → K) : Prop :=
  P.Gold fun a => (f a : KC)

variable {x y : α → K}

theorem Ore.cast (h : P.Ore x) : P.Gold (fun a => (x a : KC)) := h

theorem Ore.const (c) : P.Ore (fun _ => c) := P.const c

theorem Ore.congr (hx : P.Ore x) (e : ∀ a, x a = y a) : P.Ore y :=
  funext e ▸ hx

theorem Ore.add (hx : P.Ore x) (hy : P.Ore y) : P.Ore (fun a => x a + y a) :=
  (hx.cast.add hy.cast).congr fun _ => (KC.ofK_add ..).symm

theorem Ore.mul (hx : P.Ore x) (hy : P.Ore y) : P.Ore (fun a => x a * y a) :=
  (hx.cast.mul hy.cast).congr fun _ => (KC.ofK_mul ..).symm

theorem Ore.neg (hx : P.Ore x) : P.Ore (fun a => -x a) :=
  hx.cast.neg.congr fun _ => (KC.ofK_neg ..).symm

theorem Ore.sub (hx : P.Ore x) (hy : P.Ore y) : P.Ore (fun a => x a - y a) :=
  (hx.cast.sub hy.cast).congr fun _ => (KC.ofK_sub ..).symm

theorem Ore.pow (hx : P.Ore x) (n : ℕ) : P.Ore (fun a => x a ^ n) :=
  (hx.cast.pow n).congr fun _ => (KC.ofK_pow ..).symm

theorem Ore.sum {u : Finset ι} {f : α → ι → K} (hf : ∀ i ∈ u, P.Ore fun a => f a i) :
    P.Ore (fun a => ∑ i ∈ u, f a i) := by
  simp only [Ore, KC.ofK_sum]
  exact .sum hf

theorem Ore.prod {u : Finset ι} {f : α → ι → K} (hf : ∀ i ∈ u, P.Ore fun a => f a i) :
    P.Ore (fun a => ∏ i ∈ u, f a i) := by
  simp only [Ore, KC.ofK_prod]
  exact .prod hf

end Filigree

/-! ## Gilded aperture -/

/-- Addressing: `i=none` for mask operations and `i=some lane` at hard.
Coefficients on spots will matter only on this aperture. -/
def Snap.GiltFace (p : Snap s K) (e : Bool) : Option s.Lane → Spot → Prop
  | none => p.face e
  | some i => p.live e i

open Wing

/-- Gilding: a unital algebra of multipliers in spot coordinates. These
include a menu coming out of the stock of available coefficients (see
`Wing.PoseStock`). All with **simultaneous** dependence on a parameter
`α` (case and spectator). -/
structure Gilt (p : α → Snap s K) (e : Bool) (i : Option s.Lane)
    extends Filigree (α × Spot) where
  agree {f g} : Gold f → (∀ x, (p x.1).GiltFace e i x.2 → f x = g x) → Gold g
  conj {f} : Gold f → Gold (fun x => star (f x))
  neumann {f a} : Gold f → 0 < a →
    (∀ x, (p x.1).GiltFace e i x.2 → Price a (1 - f x)) →
      Gold (fun x => (f x)⁻¹)

  fringe : toFiligree.Ore (fun x => ((p x.1).wing e).fringe x.2.a)
  mix {l} (j k) : i = some l → toFiligree.Ore (fun x => (p x.1).mix e l x.2 j k)

  nom (j k) : toFiligree.Ore (fun x => (p x.1).nom ((p x.1).hit e x.2) j k)
  nom_inv (j k) : toFiligree.Ore (fun x => ((p x.1).nom ((p x.1).hit e x.2))⁻¹ j k)
  vol : toFiligree.Ore (fun x => Stave.volume ((p x.1).nom ((p x.1).hit e x.2)))
  vol_inv : toFiligree.Ore (fun x => (Stave.volume ((p x.1).nom ((p x.1).hit e x.2)))⁻¹)
  w (j k) : toFiligree.Ore (fun x => ((p x.1).wing e).w x.2.z x.2.a j k)
  pol (j k) : toFiligree.Ore (fun x => ((p x.1).wing e).pol x.2.z x.2.a j k)
  jac (j k) : toFiligree.Ore (fun x => ((p x.1).wing e).jac x.2.z x.2.a j k)
  jac_inv (j k) : toFiligree.Ore (fun x => (((p x.1).wing e).jac x.2.z x.2.a)⁻¹ j k)
  opt (j) : toFiligree.Ore (fun x => ((p x.1).wing e).opt x.2.z x.2.a j)
  opt_inv : toFiligree.Ore (fun x => (((p x.1).wing e).opt x.2.z x.2.a 0)⁻¹)
  frame (j k) : toFiligree.Ore (fun x => ((p x.1).wing e).frame 0 x.2.z x.2.a j k)
  frame_inv (j k) : toFiligree.Ore (fun x => (((p x.1).wing e).frame 0 x.2.z x.2.a)⁻¹ j k)
  screen (j k) : toFiligree.Ore (fun x => ((p x.1).wing e).screen (p x.1).nom 0 x.2.z x.2.a j k)
  screen_inv (j k) : toFiligree.Ore (fun x =>
    (((p x.1).wing e).screen (p x.1).nom 0 x.2.z x.2.a)⁻¹ j k)
  area : toFiligree.Ore (fun x => quarter (((p x.1).wing e).screen (p x.1).nom 0 x.2.z x.2.a))
  area_inv : toFiligree.Ore (fun x =>
    (quarter (((p x.1).wing e).screen (p x.1).nom 0 x.2.z x.2.a))⁻¹)
  quad (t : Fin 2 → K) : toFiligree.Ore (fun x =>
    let G := ((p x.1).wing e).screen (p x.1).nom 0 x.2.z x.2.a
    (dotProduct t (G⁻¹.mulVec t))⁻¹)

namespace Gilt

variable {p : α → Snap s K} {e : Bool} {i : Option s.Lane} (P : Gilt p e i)

theorem agree_ore {f g} (hf : P.Ore f)
    (h : ∀ x, (p x.1).GiltFace e i x.2 → f x = g x) : P.Ore g :=
  P.agree hf.cast (fun x hx => congrArg _ (h x hx))

/-- Invert using an approximate inverse. -/
theorem approx_inv {f g} (hf : P.Gold f) (hg : P.Gold g) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, (p x.1).GiltFace e i x.2 → Price a (1 - f x * g x)) :
    P.Gold (fun x => (f x)⁻¹) := by
  refine P.agree (hg.mul (P.neumann (hf.mul hg) ha h)) fun x hx => ?_
  have hne : g x ≠ 0 := by
    intro he
    have hh := h x hx
    rw [he, mul_zero, sub_zero] at hh
    exact ha.not_ge (ExactPrice.one.price_iff.mp hh)
  rw [mul_inv_rev, mul_inv_cancel_left₀ hne]

theorem approx_inv_ore {f g} (hf : P.Ore f) (hg : P.Ore g) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, (p x.1).GiltFace e i x.2 → Price a (1 - f x * g x)) :
    P.Ore (fun x => (f x)⁻¹) := by
  simp only [Filigree.Ore, KC.ofK_inv]
  refine P.approx_inv hf.cast hg.cast ha fun x hx => ?_
  simpa only [KC.ofK_sub, KC.ofK_mul, KC.ofK_one] using (h x hx).ofK

end Gilt

/-! ## Retouch helpers -/

namespace Snap

section
variable (p : Snap s K) (e : Bool) (q : Spot) (a : Coord K) (t u : K)

@[simp] theorem retouch_here : p.retouch e q q.a q.t = q := by
  unfold retouch
  rw [show q.l = q.a.1 from rfl, sub_self, add_zero]
  rfl

@[simp] theorem clkT_retouch : p.clkT e (p.retouch e q a t) = p.clkT e q := by
  unfold clkT retouch
  simp only [Spot.z, Spot.l, Spot.a]
  ring

theorem clkM_retouch :
    p.clkM e (p.retouch e q a t) =
      t + (p.clkM e (p.retouch e q a u) - u) := by
  unfold clkM retouch
  simp only [Spot.z, Spot.l, Spot.t, Spot.a]
  ring

theorem hit_retouch :
    p.hit e (p.retouch e q a t) = p.hit e (p.retouch e q a u) := rfl

end

namespace SpotAPI

variable {k : Key} {r : Stave.Gear} {p : Snap s K} (h : p.SpotAPI k r)
include h

private theorem wing_rich' (e) : (p.wing e).Rich r p.nom := h.rich.pen e

theorem lifts_retouch (e q) :
    Lifts (fun x : Coord K × K => p.retouch e q x.1 x.2) :=
  .pair (.add (.const _) (.sub (.post (.fst (.fst .id))
    (h.wing_rich' e).smooth.theta.lifts) (.const _))) .id

theorem hol_retouch (e q) :
    Hol (fun x : Coord K × K => p.retouch e q x.1 x.2)
      (disc (k.w 101000) (q.a, q.t)) := by
  refine .pair (.add (.const _) (.sub
    (((h.wing_rich' e).smooth.theta.hol q.l).comp (.fst (.fst .id)) ?_) (.const _))) .id
  exact fun _ hx => ((High.fst hx).fst).mono (by penfee [h.badged.b])

variable {e : Bool} {q : Spot} {a : Coord K} {t : K}

theorem retouch_close (hq : (p.wing e).Lit q.a) (hx : (a, t) ∈ disc (k.w 101000) (q.a, q.t)) :
    p.retouch e q a t ∈ disc (k.w 100000) q := by
  have ha := High.fst hx
  have hθ := ((h.wing_rich' e).motion hq (ha.mono (by penfee [h.badged.b])) ha.price).theta
  have hm : High (k.w 100000) (q.z + ((p.wing e).theta a.1 - (p.wing e).theta q.l) - q.z) := by
    rw [add_sub_cancel_left]
    exact hθ.high (by penfee [h.badged.b, h.badged.pitch])
  exact hm.pair (High.mono hx (by penfee []))

theorem retouch_face (hq : p.face e q) (hx : (a, t) ∈ disc (k.w 101000) (q.a, q.t)) :
    p.face e (p.retouch e q a t) :=
  (h.face_wide ((disc_anti (by penfee [h.badged.b])) (h.retouch_close (h.face hq).lit hx)) _).mp hq

theorem retouch_live {i} (hq : p.live e i q) (hx : (a, t) ∈ disc (k.w 101000) (q.a, q.t)) :
    p.live e i (p.retouch e q a t) :=
  (h.live_wide (h.retouch_close (h.face hq.1).lit hx) _ _).mp hq

end SpotAPI
end Snap

/-! ## Hard frequencies -/

namespace Label

abbrev band (h : Label) : Clock (Fin 23) := fun j => (h j : K)

theorem band_zero : band 0 = 0 := funext fun _ => Int.cast_zero

theorem band_add (h k : Label) : band (h + k) = h.band + k.band :=
  funext fun _ => Int.cast_add ..

theorem band_neg (h : Label) : band (-h) = -h.band :=
  funext fun _ => Int.cast_neg ..

theorem band_injective : Function.Injective band :=
  fun _ _ he => funext fun j => Int.cast_injective (congrFun he j)

theorem band_eq_zero {h : Label} : band h = 0 ↔ h = 0 := by
  rw [← band_zero, band_injective.eq_iff]

theorem price_band (h : Label) : Price 0 h.band := price_pi_iff.mpr fun _ => .intCast _

theorem whole_band (h : Label) : CartInt h.band :=
  fun i => IntK.intCast (h i.1)

end Label

/-- Scalar for a hard glyph's base at a spot. -/
def Snap.baseScalar (p : Snap s K) (e : Bool) (i : s.Lane) (h : Label)
    (ch : Clock (Fin 23)) (q : Spot) : KC :=
  KC.wave (h.band ⬝ᵥ ch) * p.rep e i h q *
    (((p.wing e).fringe q.a * p.stave.glow e q.z q.l * (p.badge e i q).glow : K) : KC)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
