module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SpaceMemo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitAperture
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Aperture stencils

Finitely many coefficients on which the aperture response depends smoothly.
`Stencil.run`: universal model (linear transform, kick, linear transform).
`stencil`: coefficients for the ideal leg map.

This separation lets us treat high aperture derivatives without asking
for high metric derivatives. We also give a symbol
lemma for the kick force (which works even on the subpower scale,
not just on compact sets, by polynomiality).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

abbrev Met := X 4 → Mat 4
abbrev Pose := Ray.Phase 3

-- Performance: scoped name aliases for instances on these spaces.

open scoped SpaceMemo
namespace Cache

variable (n m : ℕ)
memo_space (X n)
memo_space (Mat n m)
memo_space Pose
end Cache
open scoped Cache

abbrev Op := Pose →L[ℝ] Pose
abbrev Kick (J : ℕ) := Fin J → ℂ

namespace Cache
memo_space Op
variable (J : ℕ)
memo_space (Kick J)
end Cache

/-- Linear change to Jacobi or label coordinates on a time slice. -/
def liftIn (B D : Mat 3) : Op :=
  (B.clm.comp (.fst ..)).prod
    (B.inv.tp.clm.comp (.snd .. - D.clm.comp (.fst ..)))

def liftOut (B D : Mat 3) : Op :=
  let u : Pose →L[ℝ] X 3 := B.inv.clm.comp (.fst ..)
  u.prod (B.tp.clm.comp (.snd ..) + D.clm.comp u)

def toJac (G : Met) (t : ℝ) (z : Pose) (F : Mat 4) : Op :=
  liftIn (Ray.jbase F) (Ray.Γdot G 0 t z)

def fromJac (G : Met) (t : ℝ) (z : Pose) (F : Mat 4) : Op :=
  liftOut (Ray.jbase F) (Ray.Γdot G 0 t z)

def fly (G : Met) (s t : ℝ) (z : Pose) : Op :=
  fderiv ℝ (Ray.flow G 0 s t) z

theorem liftIn_apply (B D : Mat 3) (w : Pose) :
    liftIn B D w = (B.mv w.1, B.inv.tp.mv (w.2 - D.mv w.1)) := rfl

theorem liftOut_apply (B D : Mat 3) (w : Pose) :
    liftOut B D w = (B.inv.mv w.1, B.tp.mv w.2 + D.mv (B.inv.mv w.1)) := rfl

theorem toJac_apply (G : Met) (t : ℝ) (z : Pose) (F : Mat 4) (w : Pose) :
    toJac G t z F w = Ray.jcoord G 0 t z F w := rfl

theorem fromJac_apply (G : Met) (t : ℝ) (z : Pose) (F : Mat 4) (w : Pose) :
    fromJac G t z F w = Ray.unjcoord G 0 t z F w := rfl

def scrC : X 3 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Leg.toC (scr x)
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => Complex.ext
        (Complex.smul_re c (Leg.toC (scr x))).symm
        (Complex.smul_im c (Leg.toC (scr x))).symm }

def injectC : ℂ →L[ℝ] X 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => extZ (Leg.fromC z)
      map_add' := fun _ _ => by
        funext i; fin_cases i
        · rfl
        · rfl
        · exact (add_zero _).symm
      map_smul' := fun c z => by
        funext i; fin_cases i
        · exact Complex.smul_re c z
        · exact Complex.smul_im c z
        · exact (mul_zero _).symm }

def injectBar : ℂ →L[ℝ] X 3 :=
  injectC.comp Complex.conjCLE.toContinuousLinearMap

variable {J : ℕ}

def force (k : Kick J) (x : X 3) : X 3 :=
  injectBar (∑ i : Fin J, k i * scrC x ^ (i.val + 1))

def jump (k : Kick J) (θ : ℝ) (w : Pose) : Pose :=
  (w.1, w.2 + θ • force k w.1)

def kickOf (J : ℕ) (l : Leg) : Kick J := fun i => l.kick (i.val + 1)

theorem force_leg (J : ℕ) (l : Leg) (x : X 3) :
    force (kickOf J l) x = extZ (l.grad J (scr x)) :=
  congrArg (⇑injectBar) (Fin.sum_univ_eq_sum_range (fun i => l.kick (i+1) * scrC x ^ (i+1)) J)

theorem jump_leg (J : ℕ) (l : Leg) (θ : ℝ) (w : Pose) :
    jump (kickOf J l) θ w = l.impulse J θ w := by
  rw [jump, force_leg]; rfl

theorem force_zero (k : Kick J) : force k 0 = 0 := by
  simp [force]

theorem force_passive (x : X 3) : force (0 : Kick J) x = 0 := by
  simp [force]

theorem jump_zero (k : Kick J) (θ : ℝ) : jump k θ 0 = 0 := by
  simp [jump, force_zero]

theorem jump_passive (θ : ℝ) (w : Pose) : jump (0 : Kick J) θ w = w := by
  simp [jump, force_passive]

abbrev Stencil (J : ℕ) := Op × Op × Kick J × ℝ

namespace Cache
variable (J)
memo_space (Stencil J)
end Cache

def Stencil.run (S : Stencil J) (w : Pose) : Pose :=
  S.2.1 (jump S.2.2.1 S.2.2.2 (S.1 w))

theorem Stencil.run_zero (S : Stencil J) : S.run 0 = 0 := by
  rw [Stencil.run, map_zero, jump_zero, map_zero]

def stencil (G : Met) (J : ℕ) (l : Leg) (u θ : ℝ) : Stencil J :=
  let z := l.sweep G θ
  let g := physical G l.t
  ((toJac g l.t (l.before G) l.F).comp (fly G l.start l.t l.z),
   (fly G l.t u z).comp (fromJac g l.t z (l.frame θ)),
   kickOf J l, θ)

theorem stencil_leg (G : Met) (J : ℕ) (l : Leg) (u θ : ℝ) :
    (stencil G J l u θ).run = l.ap G J u θ := by
  funext w
  simp only [Stencil.run, stencil, jump_leg]
  rfl

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞} {x : E}
  {k : E → Kick J} {a : E → X 3} {w : E → Pose} {t : E → ℝ}

theorem force_cat (hk : CAt n k x) (ha : CAt n a x) :
    CAt n (fun y => force (k y) (a y)) x := by
  have u := ha.clm scrC
  unfold force
  exact CAt.clm (ContDiffAt.sum fun i _ => (hk.clm (.proj i)).mul (u.pow _)) injectBar

theorem jump_cat (hk : CAt n k x) (ht : CAt n t x) (hw : CAt n w x) :
    CAt n (fun y => jump (k y) (t y) (w y)) x :=
  hw.fst.prodMk (hw.snd.add (ht.smul (force_cat hk hw.fst)))

theorem stencil_cat {S : E → Stencil J} (hS : CAt n S x) (hw : CAt n w x) :
    CAt n (fun y => (S y).run (w y)) x :=
  hS.snd.fst.clm_apply (jump_cat hS.snd.snd.fst hS.snd.snd.snd (hS.fst.clm_apply hw))

end

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {P : Gauge} {x : ℋ E} {k : ℋ (E → Kick J)} {a : ℋ (E → X 3)}

local notation "cost" => (fun _ => (1 : ℝ))

theorem force_sym (hk : P.Sym ⊤ k x cost 1) (ha : P.Sym ⊤ a x cost 1) :
    P.Sym ⊤ (fun y => force (k y) (a y)) x cost 1 := by
  unfold force
  refine Gauge.Sym.clm (Gauge.Sym.sum _ fun i _ => ?_) _
  simpa only [one_pow, one_mul] using (hk.apply i).mul ((ha.clm scrC).pow (i.val + 1))

theorem sym_id (hx : P.Dom x 1) : P.Sym ⊤ (fun y => y) x cost 1 :=
  (Gauge.Drift.of_linear (.id ℝ E) (fun i => by
    simpa only [one_mul] using! Gauge.Dom.const (axis E i))).sym hx

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
