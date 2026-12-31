module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSExpansion

/-!
# Price estimates for stationary operators

Elementary weighted bounds and comparison with Schwarzschild. Most estimates
do not require the input field to be stationary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

public section

open ZoomCalc AxK Ext

section

variable [Zoom]

/-- Two pilots. Estimate the change in operators from the change in the metric. -/
structure Compare (p p' : Pilot) (w gain fee : ℝ) : Prop where
  A_diff {h : Ten} {d q} :
    RegAF w h → BoundAF w 2 d q h →
    BoundAF w 0 (d+2+gain) (q+fee) (A p h - A p' h)
  App_diff {h : Ten} {d q} :
    RegAF w h → BoundAF w 2 d q h →
    BoundAF w 0 (d+2+gain) (q+fee) (App p h - App p' h)
  rough_diff {v : Vec} {d q} :
    RegAF w v → BoundAF w 2 d q v →
    BoundAF w 0 (d+2+gain) (q+fee) (rough p v - rough p' v)
  D_diff {h : Ten} {k d q} :
    RegAF w h → BoundAF w (k+1) d q h → k ≤ 1 →
    BoundAF w k (d+1+gain) (q+fee) (D p h - D p' h)
  B_diff {h : Ten} {k d q} :
    RegAF w h → BoundAF w (k+1) d q h → k ≤ 1 →
    BoundAF w k (d+1+gain) (q+fee) (B p h - B p' h)
  L_diff {X : Vec} {k d q} :
    RegAF w X → BoundAF w (k+1) d q X → k ≤ 1 →
    BoundAF w k (d+1+gain) (q+fee) (L p X - L p' X)

/-- Bounds on the coefficients and operators on a single pilot. -/
structure Facts (p : Pilot) (w : ℝ) : Prop where
  width : 0 ≤ w
  reg : RegAF w p.g
  metric {x} : x ∈ extAF w → EE.Spot.IsMetricAt p.g x
  det {x} : x ∈ extAF w → (p.g x).det < 0 ∧ ExactPrice 0 (p.g x).det
  g : BoundAF w 2 0 0 p.g
  g_flat : BoundAF w 2 1 0 (p.g - fun _ => keta 4)
  inv_reg : RegAF w (fun x => (p.g x)⁻¹)
  inv : BoundAF w 2 0 0 (fun x => (p.g x)⁻¹)
  inv_flat : BoundAF w 2 1 0 (fun x => (p.g x)⁻¹ - keta 4)
  vol_reg : RegAF w (EE.Spot.vol p.g)
  vol : BoundAF w 2 0 0 (EE.Spot.vol p.g)
  vol_flat : BoundAF w 2 1 0 (EE.Spot.vol p.g - 1)
  vol_inv :
    RegAF w (fun x => (EE.Spot.vol p.g x)⁻¹) ∧ BoundAF w 2 0 0 (fun x => (EE.Spot.vol p.g x)⁻¹)

  jetA {x} {h : Ten} {s q} :
    x ∈ extAF w → ExactPrice (-s) (srad x) → HolAt h x → AFJet 2 s q h x →
    Price (q+2*s) (A p h x) ∧ Price (q+3*s) (A p h x - AFlat h x)
  A_reg {h : Ten} : RegAF w h → RegAF w (A p h)
  D_reg {h : Ten} : RegAF w h → RegAF w (D p h)
  L_reg {h : Vec} : RegAF w h → RegAF w (L p h)
  App_reg {h : Ten} : RegAF w h → RegAF w (App p h)
  rough_reg {h : Vec} : RegAF w h → RegAF w (rough p h)
  B_reg {h : Ten} : RegAF w h → RegAF w (B p h)
  Bstar_reg {h : Vec} : RegAF w h → RegAF w (Bstar p h)
  reverse_reg {h : Ten} : RegAF w h → RegAF w (reverse p h)

  A_bound {h : Ten} {d q} :
    RegAF w h → BoundAF w 2 d q h → BoundAF w 0 (d+2) q (A p h)
  A_flat {h : Ten} {d q} :
    RegAF w h → BoundAF w 2 d q h → BoundAF w 0 (d+3) q (A p h - AFlat h)
  D_bound {h : Ten} {k d q} :
    RegAF w h → BoundAF w (k+1) d q h → k ≤ 1 → BoundAF w k (d+1) q (D p h)
  D_flat {h : Ten} {k d q} :
    RegAF w h → BoundAF w (k+1) d q h → k ≤ 1 → BoundAF w k (d+2) q (D p h - DFlat h)
  L_bound {h : Vec} {k d q} :
    RegAF w h → BoundAF w (k+1) d q h → k ≤ 1 → BoundAF w k (d+1) q (L p h)
  L_flat {h : Vec} {k d q} :
    RegAF w h → BoundAF w (k+1) d q h → k ≤ 1 → BoundAF w k (d+2) q (L p h - LFlat h)
  App_bound {h : Ten} {d q} :
    RegAF w h → BoundAF w 2 d q h → BoundAF w 0 (d+2) q (App p h)
  rough_bound {h : Vec} {d q} :
    RegAF w h → BoundAF w 2 d q h → BoundAF w 0 (d+2) q (rough p h)
  B_bound {h : Ten} {k d q} :
    RegAF w h → BoundAF w (k+1) d q h → k ≤ 1 → BoundAF w k (d+1) q (B p h)
  Bstar_bound {h : Vec} {k d q} :
    RegAF w h → BoundAF w (k+1) d q h → k ≤ 1 → BoundAF w k (d+1) q (Bstar p h)
  reverse_bound {h : Ten} {k d q} :
    RegAF w h → BoundAF w k d q h → k ≤ 2 → BoundAF w k d q (reverse p h)

  A_ok {h} : TenOK w h → TenOK w (A p h)
  D_ok {h} : TenOK w h → VecOK w (D p h)
  L_ok {v} : VecOK w v → TenOK w (L p v)
  App_ok {h} : TenOK w h → TenOK w (App p h)
  rough_ok {v} : VecOK w v → VecOK w (rough p v)
  B_ok {h} : TenOK w h → VecOK w (B p h)
  Bstar_ok {v} : VecOK w v → TenOK w (Bstar p v)

end

class ToolsTheory : Prop where
  schwarz_eq [Zoom] {x : KV 4} : 2 < srad x → schwarzPilot.g x = KerrK.bl 0 x
  schwarz_okay [Zoom] {w : ℝ} : 0 ≤ w → Okay schwarzPilot w
  facts [Zoom] {p : Pilot} {w} : Okay p w → Facts p w
  compare [Zoom] {p p' : Pilot} {w d q} :
    Okay p w → Okay p' w → BoundAF w 2 d q (p.g-p'.g) → Compare p p' w d q
  jetA_diff [Zoom] {p p' : Pilot} {w} :
    Okay p w → Okay p' w → ∀ {x} {h : Ten} {s q fee},
    x ∈ extAF w → ExactPrice (-s) (srad x) → HolAt h x → AFJet 2 s q h x →
    AFJet 2 s fee (p.g - p'.g) x → Price (q+fee+2*s) (A p h x - A p' h x)

alias Okay.facts := ToolsTheory.facts
alias Okay.compare := ToolsTheory.compare
alias Okay.jetA_diff := ToolsTheory.jetA_diff
export ToolsTheory (schwarz_eq schwarz_okay)

/-! ### Screen traces -/

local macro "∀shape " E:ident ", " e:term : term =>
  `(∀ [Zoom] {$E R : Type}
      [AddCommGroup $E] [Module K $E] [Prices $E] [Arcs $E] [Cart $E]
      [AddCommGroup R] [Module ℝ R] [Reps $E R] [RepsCart $E R], $e)

class KinToolsTheory : Prop where
  kin [Zoom] {p : Pilot} {w} :
    Okay p w → ∀ {h : Ten} {b : Knob} {d q},
    RegAF w h → RegularZ w b.1 Set.univ → BoundAF w 2 d q h → BoundK 2 q b →
    ∀ T, BoundS 2 q (Kin.clin p h b T) ∧ BoundK 1 q (Kin.reply p h b T)
  kin_diff [Zoom] {p p' : Pilot} {w d' fee} :
    Okay p w → Okay p' w → BoundAF w 2 d' fee (p.g - p'.g) →
    ∀ {h : Ten} {b : Knob} {d q},
    RegAF w h → RegularZ w b.1 Set.univ → BoundAF w 2 d q h → BoundK 2 q b →
    ∀ T, BoundS 2 (q+fee) (Kin.clin p h b T - Kin.clin p' h b T) ∧
      BoundK 1 (q+fee) (Kin.reply p h b T - Kin.reply p' h b T)

  face_reg : ∀shape E, ∀ {f : KV 4 → E} {w},
    RegAF w f → 0 ≤ w → ∀ T, RegularZ w (fun n => f (Kin.face T n)) Set.univ
  face_bound : ∀shape E, ∀ {f : KV 4 → E} {w k d q},
    RegAF w f → BoundAF w k d q f → ∀ T, BoundS k q (fun n => f (Kin.face T n))
  val : ∀shape E, ∀ {f : KS2 → E} {k q}, BoundS k q f → ∀ n, Price q (f n)
  of_val : ∀shape E, ∀ {f : KS2 → E} {q}, (∀ n, Price q (f n)) → BoundS 0 q f
  more : ∀shape E, ∀ {f : KS2 → E} {w k q},
    BoundS k q f → RegularZ w f Set.univ → 0 ≤ w →
    ∀ n : ℕ, BoundS (k+n) (q - n*w) f
  add : ∀shape E, ∀ {f g : KS2 → E} {w k q},
    BoundS k q f → BoundS k q g →
    RegularZ w f Set.univ → RegularZ w g Set.univ → BoundS k q (f+g)
  sub : ∀shape E, ∀ {f g : KS2 → E} {w k q},
    BoundS k q f → BoundS k q g →
    RegularZ w f Set.univ → RegularZ w g Set.univ → BoundS k q (f-g)

alias Okay.kin := KinToolsTheory.kin
alias Okay.kin_diff := KinToolsTheory.kin_diff

namespace BoundS

export KinToolsTheory (val of_val more add sub)

end BoundS

export KinToolsTheory (face_reg face_bound)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
