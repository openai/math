module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# Clear tube around a track

The eikonal and ray coordinates used through a whole wire or a free
beam, with an adapted clock and sharp label estimates. Interface of
ELens.8 and Kit.4 to Far.1, Beam.3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

/--
Ray tube. The spacetime coordinates of `emb q` are cylinder coordinates.
Tube coordinates `q` consist of the clock followed by three labels
(constant along each ray). `back` maps world points to tube coordinates.
Clock may be a general resection. `birth` is both the reference clock
reading for the birth gate, and the cylinder time of the launch
section (clock need not be constant on that section). `stop` is a fixed
exit clock reading. `radius` gives the aperture in labels and a buffer in
clock.
-/
structure Duct where
  birth : ℝ
  stop : ℝ
  radius : ℝ
  emb : X 4 → X 4
  back : X 4 → X 4
  launch : X 3 → Ray.Phase 3
deriving Inhabited

namespace Duct

open Filter Topology

variable (d : Duct)

def shift (s : ℝ) : Duct :=
  let w := X.cons s (0 : X 3)
  ⟨d.birth+s, d.stop+s, d.radius, fun q => d.emb (q-w)+w,
    fun x => d.back (x-w)+w, d.launch⟩

def time (x : X 4) : ℝ := d.back x 0
def labels (x : X 4) : X 3 := X.tail (d.back x)
/-- The carrier eikonal. -/
def phase (x : X 4) : ℝ := d.labels x 2

/-- Phase covector (by the chain rule; see `pd_phase` in DuctUse). -/
def cov (x : X 4) : X 4 := jac d.back x 3

def cyl (q : X 4) : ℝ := d.emb q 0
def speed (q : X 4) : ℝ := jac d.emb q 0 0
def pose (x : X 4) : Ray.Phase 3 := (X.tail x, X.tail (d.cov x))

section
variable (g : X 4 → Mat 4)

def k (x : X 4) : X 4 := (g x).inv.mv (d.cov x)

/-- Cylinder parallel from the launch section in duct coordinates. -/
def par (q : X 4) : Mat 4 :=
  Ray.transport g 0 d.birth (d.cyl q) (d.launch (X.tail q))

/-- Local tube properties at `q`. -/
structure Works (q : X 4) : Prop where
  back : d.back ∘ d.emb =ᶠ[𝓝 q] id
  fwd : d.emb ∘ d.back =ᶠ[𝓝 (d.emb q)] id
  speed : 0 < d.speed q
  flows : Ray.Flows g 0 d.birth (d.cyl q) (d.launch (X.tail q))
  pose : d.pose (d.emb q) = Ray.flow g 0 d.birth (d.cyl q) (d.launch (X.tail q))
  cov : d.cov (d.emb q) = Ray.momentum g 0 (d.cyl q) (d.pose (d.emb q))
  future : 0 < d.k g (d.emb q) 0
  eik : (g (d.emb q)).inv.bil (d.cov (d.emb q)) (d.cov (d.emb q)) = 0
  tangent :
    d.k g (d.emb q) = (d.k g (d.emb q) 0 / d.speed q) • (pd 0 d.emb q)

end

/-- Distance beyond the (unbuffered) clock interval. -/
def over (t : ℝ) : ℝ := max (max (d.birth - t) (t - d.stop)) 0

end Duct

namespace Duct
open Ep

/-- Clear aperture, in tube coordinates. -/
structure Here (d : ℋ Duct) (q : ℋ (X 4)) : Prop where
  time : K.g.Dom (d.over (q 0)) d.radius
  labels : K.g.Dom (X.tail q) d.radius

/-- In the image of the clear aperture. -/
structure Inside (d : ℋ Duct) (x : ℋ (X 4)) : Prop where
  here : Here d (d.back x)
  eq : Ev (d.emb (d.back x) = x)

def cap [Cur] (t y : ℝ) (i : Fin 4) : ℝ :=
  K.val ^ (if i = 0 then t else y)

/-- Chart estimates at the tube point `q`, clock and world cap exponent `t`,
label cap exponent `y`. -/
structure Sound (d : ℋ Duct) (g : ℋ (X 4 → Mat 4)) (q : ℋ (X 4)) (t y : ℝ) : Prop where
  works : Ev (d.Works g q)
  clock : ¬ K.Lo 0 (d.cyl q - q 0)
  speed : K.Mag 0 (d.speed q)
  k : K.Mag 0 (d.k g (d.emb q) 0)
  temporal : K.Bd 0 (temporalSize (g (d.emb q)))
  emb : UCAt ⊤ d.emb q
  back : UCAt ⊤ d.back (d.emb q)
  jac_emb : K.g.Sym ⊤ (jac d.emb) q (cap t y) 1
  jac_back : K.g.Sym ⊤ (jac d.back) (d.emb q) (fun _ => K.val ^ t) 1
  jac_pull : K.g.Sym ⊤ (jac d.back ∘ d.emb) q (cap t y) 1
  metric : K.g.Sym ⊤ (g ∘ d.emb) q (cap t y) 1
  par : K.g.Sym ⊤ (d.par g) q (cap t y) 1
  par_inv : K.g.Sym ⊤ (fun z => (d.par g z).inv) q (cap t y) 1

/-- Estimates on a whole clear aperture. Even in world coordinates the
image is open to the aperture radius (`halo`). And `cover`: in each ray,
the buffered interval of clock readings also occurs as cylinder times. -/
structure Clear (d : ℋ Duct) (g : ℋ (X 4 → Mat 4)) (t y : ℝ) : Prop where
  pos : Ev (0 < d.radius)
  stop : Ev (d.birth < d.stop)
  sound {q : ℋ (X 4)} : Here d q → Sound d g q t y
  halo {q x : ℋ (X 4)} : Here d q → K.g.Dom (x - d.emb q) d.radius →
    Inside d x ∧ K.g.Dom (d.back x - q) ‖x - d.emb q‖
  lip {q r : ℋ (X 4)} : Here d q → Here d r →
    K.g.Dom (d.emb r - d.emb q) ‖r - q‖
  mono {s u : ℋ ℝ} {z : ℋ (X 3)} :
    Here d (X.cons s z) → Here d (X.cons u z) →
    Ev (d.cyl (X.cons s z) ≤ d.cyl (X.cons u z) ↔ s ≤ u)
  cover {q : ℋ (X 4)} :
    Here d q → ∃ s : ℋ ℝ, Here d (X.cons s (X.tail q)) ∧
      Ev (d.cyl (X.cons s (X.tail q)) = q 0)

end Duct

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
