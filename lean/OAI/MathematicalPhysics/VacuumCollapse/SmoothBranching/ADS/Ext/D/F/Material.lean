module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance

/-!
# Material for emission

Entrance criterion in the era of low projection. Besides the
earnings at entrance we take information on the payload at
the last fan and the optics. See ADS demit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

def stall (r : Purse) : Set K4 :=
  {q | Fuzzy (1e-14 * r.z.dial.Ldiam) (q 2) ∧ Fuzzy (q 2) (2 * r.z.dial.Ldiam)}

/-- Invoice for the entrance wind (the family may encode an extra clock). -/
structure Incoming (r : Purse) (ga : K4 → Matrix (Fin 4) (Fin 4) K)
    (w : K → Wind r.active) (c : Fan.Cast) : Prop where
  blank (t) : (w t).f = 0
  width : UniformZ (r.width 75) (fun z : K × Sky × K4 => (w z.1).metric z.2.1 z.2.2)
  close (t a X) : 0 ≤ r.h.level X → r.h.level X ≤ 2.02 * r.z.dial.Ldiam →
    Price (r.z.x * r.y.page.v 233.38) ((w t).metric a X - (ga X).map (↑))
  clear : c.Clear r.y r.h.ann r.h.mz r.h.lam (geo r.y)
  coat (i j) : c.Coat r.y r.h.ann (stall r) (fun t a X => (w t).metric a X i j)

def shelf (r : Purse) : K := 1e-10 * r.z.dial.Ldiam
def apron (r : Purse) (x : K) : Prop := Fuzzy (shelf r) x ∧ Fuzzy x (8 * shelf r)

/-- Optical payload on the apron, with spectral information. -/
structure Veil (r : Purse) (C : Fan.Cast) (P : Plate K)
    (s : K → Sky → Plate.Fn K) : Prop where
  cast (p : Fin 3 → K) : ExactPrice 0 p →
    C.Coat r.y r.h.ann {q | apron r (q 2)} (fun t a X => (s t a (X,p) : KC))
  regular : Plate.Regular (r.width 75) (s 0 0)
  time : Plate.Time r.y.time.merged (s 0 0)
  spin : Plate.Spin r.h.mz (s 0 0)
  rigid (a : Sky) (z) : z ∈ Plate.slit →
    s 0 (still a) z = s 0 0 (Plate.rigid (a 0) (a 1) z)
  small (z) : z ∈ Plate.band → apron r (r.h.level z.1) → Price (r.stipend 0.65) (s 0 0 z)
  close (X p) : p ⬝ᵥ p = 1 → apron r (r.h.level X) →
    r.h.Cone (r.port 0.65) X p → Price (r.tier 0.65 X) (s 0 0 (X,p) - P.S (X,p))
  shape (X p) : ExactPrice 0 p → apron r (r.h.level X) →
    Hol (fun ξ => s 0 0 (X,ξ)) (disc (6 * Fan.d r.y) p)

/-- The entrance criterion. -/
def Material (r : Purse) (ga : K4 → Matrix (Fin 4) (Fin 4) K)
    (w : K → Wind r.active) (p : Plate K) : Prop :=
  ∃ c : Fan.Cast, Incoming r ga w c ∧ ∃ s, Veil r c p s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
