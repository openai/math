module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareHub
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVTaylorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Square of the supported return

The spectral quadratic of the seam, computed by finite-time return.
No center-manifold contribution needs to be included: we want the
projection of the ordinary second-order variation, and at a semisimple
neutral point this already controls the obstruction for periodic lifts.

`force2` is the **negative** quadratic coefficient of the reduced
residual; the second-order variation driven by a homogeneous first variation
`w` therefore solves the ordinary linear equation with force
`force2 ... w w`. We lift a pair of phase vectors to first variations
and record terminal data of this second-order variation with zero initial
data (`recoil`), then restrict to the spectral packet with reading
`R` and apply the spectral projection (`square`).

## API for the square of the supported return

For a periodic reactor cell on a shop with support condition, with
a spectral packet equipped with reading R and (except in
`WeakPacket`) high-frequency stability.
No semisimplicity needed except in `Neutral`.

* The square is the spectral projection of recoil, the second-order
  variation of the terminal data. Formula in terms of the Hessian
  applied to global modes.
* `peano`: actual quadratic expansion along center data.
* `Neutral` (identity packet action, nonpositive log cut):
  characterize periodic modes. Solutions at second order with
  increment given by the square.
* Box and smooth dependence for the square and the induced matrix
  through the reactor dial.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "H" => Phase (Ten ℝ)

namespace SmoothBranching.Ha.Reactor.Cell
open Stabilization.Branching.Ha.Reactor.Cell

abbrev ret (γ : ℕ) (P β : ℝ) (h : Cell) : Return SymIx :=
  ⟨machine γ h, h.shop, P, β⟩

def force2 (γ : ℕ) (h : Cell) (u v : U) : U :=
  (-1/2:ℝ) • (clip γ).d2eval h.scene h.u u v

def recoil (γ : ℕ) (P : ℝ) (h : Cell) (x y : H) : H :=
  let r := h.ret γ P 0
  r.kick (h.force2 γ (r.solve (x, 0)) (r.solve (y, 0)))

def square (γ : ℕ) (P β : ℝ) (h : Cell) {d : ℕ} (R : H →ₗ[ℝ] V d) :
    V d →L[ℝ] V d →L[ℝ] V d :=
  Classical.epsilon fun (Q : V d →L[ℝ] V d →L[ℝ] V d) =>
    let r := h.ret γ P β
    ∀ a b, Q a b = r.get R (h.recoil γ P (r.emb R a) (r.emb R b))

end SmoothBranching.Ha.Reactor.Cell

namespace Stabilization.Square

variable (γ : ℕ) (P β : ℝ) (h : Cell) (k : ℕ) {d : ℕ} (R : H →ₗ[ℝ] V d)

local notation "r" => h.ret γ P β

/-- Reference reactor and spectral packet hypotheses. -/
structure Packet : Prop where
  firm : Firm γ P h k
  frozen : (r).Frozen (k - 20 : ℝ)
  gap : (r).gap
  reads : (r).Reads R

/-- For results not involving continuation of the packet. -/
structure WeakPacket : Prop where
  firm : Firm γ P h k
  base : (r).Base (k - 20 : ℝ)
  split : (r).Split (k - 20 : ℝ)
  reads : (r).Reads R

/-- Recoil as second variation terminal data. -/
structure Formulas : Prop where
  square (x y) :
    h.square γ P β R x y =
      (r).get R (h.recoil γ P ((r).emb R x) ((r).emb R y))
  symm (x y) : h.square γ P β R x y = h.square γ P β R y x
  recoil (x y) :
    h.recoil γ P ((r).emb R x) ((r).emb R y) =
      (r).kick (h.force2 γ ((r).mode R x) ((r).mode R y))
  recoil_symm (x y) :
    h.recoil γ P ((r).emb R x) ((r).emb R y) = h.recoil γ P ((r).emb R y) ((r).emb R x)
  recoil_add_left (x y z) :
    h.recoil γ P ((r).emb R (x+y)) ((r).emb R z) =
      h.recoil γ P ((r).emb R x) ((r).emb R z) +
      h.recoil γ P ((r).emb R y) ((r).emb R z)
  recoil_smul_left (x y) (a : ℝ) :
    h.recoil γ P ((r).emb R (a • x)) ((r).emb R y) = a • h.recoil γ P ((r).emb R x) ((r).emb R y)
  recoil_mem (x y) :
    ((r).X (k-200 : ℝ)).mem (h.recoil γ P ((r).emb R x) ((r).emb R y))

  /-- Project the seam equation. -/
  seam {f w} (hw : (r).m.Sol h.shop 32 (r).slab f w) :
    (r).get R (w.pair P) =
      (r).action R ((r).get R (w.pair 0)) + (r).get R ((r).kick f)
  periodic {f w} (hw : h.shop.Tube P 40 w)
      (he : (clip γ).deval h.scene h.u w = f) :
    (r).get R (w.pair 0) =
      (r).action R ((r).get R (w.pair 0)) + (r).get R ((r).kick f)

structure Neutral : Prop where
  mode (x) : h.shop.Tube P (k-100) ((r).mode R x)
  kernel (x) : (clip γ).deval h.scene h.u ((r).mode R x) = 0

  kernel_eq {w} (hw : (r).m.Sol h.shop 32 univ 0 w) (hp : Function.Periodic w P) :
    w = (r).mode R ((r).get R (w.pair 0))

  identify {w} (hw : h.shop.Tube P 40 w) (he : (clip γ).deval h.scene h.u w = 0) :
    w = (r).mode R ((r).get R (w.pair 0))

  high : (32 : ℝ) ≤ k - 400
  measure {f w y} (hw : (r).Global 32 f w) (he : advance P w = w + (r).mode R y) :
    (r).get R ((r).kick f) = y
  recover (x y) {w z}
      (hw : (r).Global 32 (h.force2 γ ((r).mode R x) ((r).mode R y)) w)
      (he : advance P w = w + (r).mode R z) :
    h.square γ P β R x y = z
  force (x y) :
    (r).Force 32 (h.force2 γ ((r).mode R x) ((r).mode R y))
  shift (x y) :
    ∃ w : U, (r).Global (k-400) (h.force2 γ ((r).mode R x) ((r).mode R y)) w ∧
      advance P w = w + (r).mode R (h.square γ P β R x y)

structure Turn : Prop where
  smooth_action :
    (dialGauge P k).SmoothNear .ofNorm 9
      (fun q => ((h.edit q).ret γ P β).action R) h.dial
  smooth_square :
    (dialGauge P k).SmoothNear .ofNorm 9
      (fun q => (h.edit q).square γ P β R) h.dial

/-- Nonlinear evolution from packet data. -/
structure Path (x : V d) (w : U) : Prop where
  cd : w.Class 2 (r).slab
  per : w.Per (r).slab
  safe : ∀ t ∈ (r).slab, h.shop.Safe t (w t)
  pair : w.pair 0 = (r).emb R x
  same : EqOn ((clip γ).eval h.scene (h.u + w)) ((clip γ).eval h.scene h.u) (r).slab

structure Facts : Prop extends Formulas γ P β h k R where
  of_le {j} (lo : HubLevel j) (hi : j ≤ k) : Packet γ P β h j R
  neutral (hb : β ≤ 0) (hn : (r).action R = 1) : Neutral γ P β h k R

  peano {x : Hy (V d)} {w : Hy U} (hx : ‖x‖ ≲ 1)
      (hw : Ev (Path γ P β h R x w)) (hs : w ≲g[Iso (k-400) (r).slab] ‖x‖) :
    w.pair P - (r).emb R ((r).action R x) -
      h.recoil γ P ((r).emb R x) ((r).emb R x) ≲g[(r).X (k-1000)] ‖x‖^3

  mode {B : Hy Box} {v : HC Cell} (hv : HubBox γ P h k B v)
      (hd : Ev (B.dim ≤ 10)) (x : V d) :
    (v.ret γ P β).mode R x ≲g[(Iso 200 (r).slab).box B] 1
  action_box {B : Hy Box} {v : HC Cell} (hv : HubBox γ P h k B v) (hd : Ev (B.dim ≤ 10)) :
    (v.ret γ P β).action R ≲g[Gauge.ofNorm.box B] 1
  turn (lo : HubLevel (k-1)) (hs : Strong γ P h k) : Turn γ P β h k R

class API : Prop where
  facts {γ : ℕ} {P β : ℝ} {h : Cell} {k : ℕ} {d : ℕ} {R : H →ₗ[ℝ] V d} (hp : Packet γ P β h k R) :
    Facts γ P β h k R
  formulas {γ : ℕ} {P β : ℝ} {h : Cell} {k : ℕ} {d : ℕ} {R : H →ₗ[ℝ] V d}
      (hp : WeakPacket γ P β h k R) :
    Formulas γ P β h k R
  neutral {γ : ℕ} {P β : ℝ} {h : Cell} {k : ℕ} {d : ℕ} {R : H →ₗ[ℝ] V d}
      (hp : WeakPacket γ P β h k R) (hb : β ≤ 0) (hn : (h.ret γ P β).action R = 1) :
    Neutral γ P β h k R

namespace WeakPacket

export Stabilization.Square.API (formulas neutral)
end WeakPacket

namespace Packet

export Stabilization.Square.API (facts)
end Packet

variable {γ P β h k R}

private theorem shifts {w v : U} (hp : Function.Periodic v P) (hw : advance P w = w + v) (m : ℕ) :
    advance (m*P) w = w + m • v := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_smul, add_zero]
    exact funext fun t => by rw [advance_apply, add_zero]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, succ_nsmul, ← add_assoc, ← ih]
    exact funext fun t => by
      rw [advance_apply, ← add_assoc, ← advance_apply P w, hw, Pi.add_apply, hp.nat_mul m]
      rfl

/-- Linear accumulation of the square if we compare the same neutral
modes at a period multiple. -/
theorem Neutral.reprise (n : Neutral γ P β h k R) {m : ℕ} (n' : Neutral γ (m*P) β h k R)
    (he : ((r).rep m).mode R = (r).mode R) :
    h.square γ (m*P) β R = m • h.square γ P β R := by
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  obtain ⟨w, hw, hs⟩ := n.shift x y
  change (h.ret γ (m*P) β).mode R = _ at he
  apply n'.recover x y (w := w)
  · rw [he]
    exact fun _ _ lt => (hw _ _ lt).of_le n.high
  · rw [he, smul_apply, smul_apply, map_nsmul]
    exact shifts (n.mode _).periodic hs _

end Stabilization.Square

end
end

end OAI.MathematicalPhysics.VacuumCollapse
