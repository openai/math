module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreWorks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CorePrism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickSpec

/-!
# Prices of Cartesian chamber operators

A package of estimates at the WKB station, allowing polynomial losses,
for use in launching and correcting the split equations for PRS. See
`Works` for the meaning (includes passage to twists).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Render Cyl Micro House
open Ultra hiding Box
open scoped FastInstances Render.ModuleShortcut

local notation "X" => V 4

structure Price (b : Budget) (p : Hy ℕ) (d : Hy VField) (g : Hy Fabric) : Prop where
  health (s : ℕ) : Health b s g
  cost (s : ℕ) : d ≲g[b, h4 s] 1
  echo : Ev (Echo p g)
  echo_d : Ev (Echo p d)
  lin {s : ℕ} {A : Hy (Set X)} :
    4 ≤ s → Ev (Boundary A) → Works b p A (s+1) s (lin d g)
  cut {s : ℕ} {A : Hy (Set X)} :
    4 ≤ s → Ev (Boundary A) → Works b p A (s+1) s (cut d g)
  gravLin {s : ℕ} {A : Hy (Set X)} :
    4 ≤ s → Ev (Boundary A) → Works b p A (s+2) s (gravLin g)
  divert {s : ℕ} {A : Hy (Set X)} :
    4 ≤ s → Ev (Boundary A) → Works b p A (s+1) s (divert g)

structure Amp (b : Budget) (p : Hy ℕ) (B : Hy Box) : Prop where
  run {s t : ℕ} (i : Bool) : 4 ≤ s → Works b p (wing i) s t (fun u => B.act u)

class PriceAPI : Prop where
  gust {D : Desk} : D.RawOK →
    ∀ {g : Hy Fabric} {R}, D.Gust g R → Price (Budget.poly 0 D.K) D.p D.d g
  wing (i : Bool) : Boundary (wing i)

theorem wing_ev [PriceAPI] (i : Bool) : Ev (Boundary (wing i)) :=
  .of_forall (PriceAPI.wing i)

theorem overlap_ev [PriceAPI] : Ev (Boundary overlap) :=
  .of_forall ((PriceAPI.wing false).inter (PriceAPI.wing true))

variable {b : Budget} {p : Hy ℕ} {d : Hy VField} {g : Hy Fabric}
variable {s : ℕ} {B : Hy Box}

theorem amp [Brick.Sense]
    (hp : Std 1 p) (hB : Std 1 B) (h : Ev (B.Playing p))
    (hl : Budget.level 1 ≤ b) : Amp b p B where
  run i hs := {
    runs := {
      linear := .of_forall {
        add := fun _ _ => map_add _ _ _
        smul := fun _ _ _ => map_smul _ _ _
      }
      bound := fun hu =>
        (Brick.Sense.price hp hB h hl (hu.h4_cd (by omega)) _).cd_loc
    }
    commute := h.mono fun h u => (h.recent u).symm
    support := h.mono fun h _ => h.region (by norm_num)
  }

theorem Price.good (h : Price b p d g) : Ev (Good g) := (h.health 0).good

theorem Price.band {A : Hy (Set X)} (h : Price b p d g) (hs : 4 ≤ s) (ha : Ev (Boundary A)) :
    Works b p A (s+2) s (band d g) :=
  (h.gravLin hs ha).add ((h.cut hs ha).comp (h.lin (by omega) ha))

theorem Price.addCut [PriceAPI] (h : Price b p d g) (hb : Amp b p B) (hs : 4 ≤ s) (i : Bool) :
    Works b p (wing i) (s+1) s (B.addCut d g) :=
  (h.cut hs (wing_ev i)).add (hb.run i (by omega))

theorem Price.addBand [PriceAPI] (h : Price b p d g) (hb : Amp b p B) (hs : 4 ≤ s) (i : Bool) :
    Works b p (wing i) (s+2) s (B.addBand d g) :=
  (h.gravLin hs (wing_ev i)).add
    ((h.addCut hb hs i).comp (h.lin (by omega) (wing_ev i)))

/-! ## Applying gravity estimates -/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI] {K : Hy ℝ}

theorem Price.gamma_poly (h : Price (Budget.poly 0 K) p d g) :
    CdPoly K (gamma g) :=
  fun j => ((h.health (j+4+1)).gamma_bound (by omega)).h4_cd (by omega)

theorem Price.bianchi_negl [Gravity.API] (h : Price (Budget.poly 0 K) p d g)
    (hr : CdNegl K (grav g)) {u : Hy Fabric} (hu : CdPoly K u) :
    CdNegl K (Render.divert g (Render.gravLin g u)) :=
  fun j => ((h.health (j+5+1)).bianchi_bound (by omega)
    (hr _).cd_loc (hu _).cd_loc).h4_cd (by omega)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
