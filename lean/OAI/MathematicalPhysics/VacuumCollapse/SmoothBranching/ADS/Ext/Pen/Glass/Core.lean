module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Angular cutoffs and reciprocals for optical averaging

At each pen we need cutoffs and reciprocals for taking optical
primitives. In particular we want to average through a cone of
directions, and have to allow for angular degeneracy (see ADS breact).
Here is one recipe. It's geometric; it uses the **nominal** metric
and speeds. It doesn't depend on Ink being played. It can be rendered
over ℝ.

The index T (tile) uses the tile covector. The index H (hard or mask)
uses the negative affine velocity on the **core** of the wing. We give
a single H cutoff which works for both wings without a need to switch
at pad boundaries. We don't require any angle clearance, i.e., we
allow the cutoff to go to zero.

All these ingredients are defined on full phase space. On sufficient
momenta they are homogeneous as needed, even on bad directions. We
make a saturation near zero momentum. The ingredients consume a width
across a whole phase chamber. We also provide a simple probe criterion,
so one can use them in sharper anisotropic regions.

This file is the statement/recipe layer (`Theory` for assembly).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set Filter
open DSL

/-- Velocity index. T = `none`, H = `some e` (`e` the wing). -/
abbrev Ix := Option Bool

/-! ## Speed data and ingredients -/

section
variable {A : Type}

def Gate (s : Stave A) : Ix → (Fin 4 → A) → A
  | none => s.sail.flag
  | some e => (s.wing e).chart.pad

def factor [One A] (τ : A) : Ix → A
  | none => τ
  | some _ => 1

def χ (f : Glass A) : Ix → (Fin 4 → A) × (Fin 4 → A) → A
  | none => f.χT
  | some _ => f.χH

def I (f : Glass A) : Ix → (Fin 4 → A) × (Fin 4 → A) → A
  | none => f.it
  | some e => f.ih e

variable [Field A]

def velocity (δ : (Coord A → (Fin 4 → A)) → Coord A → Coord A → Fin 4 → A)
    (τ : A) (g : (Fin 4 → A) → Matrix (Fin 4) (Fin 4) A)
    (s : Stave A) : Ix → (Fin 4 → A) → Fin 4 → A
  | none, x => (g x)⁻¹.mulVec (τ • s.sail.freq x)
  | some e, x =>
    let c := (s.wing e).chart;
    -∑ j, c.share j x • δ c.pos (c.back j x) (0, 1)

/-- The pair of indices at H are combined. -/
def like (i j : Ix) : Prop := i = none ↔ j = none

end

section
variable [Zoom]

def fee (r : Stave.Gear) : Ix → ℝ
  | none => r.pitch
  | some _ => 0

def V (τ : K) (g : K4 → Wing.M4) (s : Stave K) : Ix → K4 → K4 :=
  velocity difZ τ g s

def speed (τ : K) (g : K4 → Wing.M4) (s : Stave K) (i : Ix) (x p : K4) : K :=
  p ⬝ᵥ V τ g s i x

/-- At any valid chart point, the H velocity agrees with minus the core ruling. -/
theorem V_pos {τ : K} {g : K4 → Wing.M4} {s : Stave K} {e : Bool} {a : Coord K}
    (hl : (s.wing e).chart.Legal) (ha : 0 < (s.wing e).chart.light a) :
    V τ g s (some e) ((s.wing e).chart.pos a) = -difZ (s.wing e).chart.pos a (0,1) := by
  let c := (s.wing e).chart
  let x := c.pos a
  have hp : 0 < c.pad x := (hl.pad_at ha).symm ▸ ha
  unfold V velocity
  dsimp only
  congr 1
  calc
    _ = ∑ j, c.share j x • difZ c.pos a (0,1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change c.share j x • difZ c.pos (c.back j x) (0,1) = _
      rcases (hl.share j x).1.eq_or_lt with h | h
      · rw [← h, zero_smul, zero_smul]
      · rw [hl.deck_dif (b := a)
          ⟨(hl.light_back hp h).symm ▸ hp, ha, hl.pos_back hp h⟩]
    _ = _ := by rw [← Finset.sum_smul, hl.sum_share hp, one_smul]

/-! ## Legality

The momentum condition `Low r.b p` is the *lower* bound
on momentum size.
-/

structure Test (r : Stave.Gear) (τ : K) (g : K4 → Wing.M4) (s : Stave K)
    (f : Glass K) : Prop where
  cutoff (i x p) : f.χ i (x,p) ∈ Icc 0 1
  paid (i x p) : Low r.b p → Price (fee r i - 2 * r.b) (f.I i (x,p))
  reciprocal (i x p) : Low r.b p → f.χ i (x,p) ≠ 0 → 1/4 ≤ Gate s i x →
    f.I i (x,p) * speed τ g s i x p = factor τ i
  low (i x p) : Low r.b p → f.χ i (x,p) ≠ 0 → 1/4 ≤ Gate s i x →
    Low (2 * r.b) (speed τ g s i x p)
  conic (i x p) (a : K) : 0 < a → Low r.b p → Low r.b (a • p) →
    f.χ i (x,a • p) = f.χ i (x,p) ∧ a * f.I i (x,a • p) = f.I i (x,p)

variable {ρ : Type}
local notation "Par" => (ρ → K)

structure Coated (r : Stave.Gear) (u : Par → K4 × K4 → K) : Prop where
  uniform : UniformZ (1000 * r.pitch) (Function.uncurry u)
  hol (v x p) : Low r.b p → Hol (Function.uncurry u) (disc (1000 * r.b) (v,x,p))

structure Deserves (r : Stave.Gear) (τ : K) (g : Par → K4 → Wing.M4)
    (s : Par → Stave K) (f : Par → Glass K) : Prop where
  test (v) : Test r τ (g v) (s v) (f v)
  χ (i) : Coated r (fun v => (f v).χ i)
  I (i) : Coated r (fun v => (f v).I i)

/-- An angular threshold band, needed where a gate is appreciable. -/
structure GoodBand (b : ℝ) (s : Par → Stave K) (band : Par → K4 → K) : Prop where
  lifts : Lifts (Function.uncurry band)
  ready (v x i) : 1/16 ≤ Gate (s v) i x →
    0 < band v x ∧ Price (-b) (band v x) ∧ Low b (band v x) ∧
    Hol (Function.uncurry band) (disc b (v,x))

structure Guard (r : Stave.Gear) (τ : K) (g : Par → K4 → Wing.M4)
    (s : Par → Stave K) (band : Par → K4 → K) : Prop where
  quality : Stave.Quality r g s
  pos : 0 < τ
  pitch : ExactPrice r.pitch τ
  band : GoodBand r.b s band

end

/-! ## Recipe

We use a smooth transition S (0 at 0, 1 at 1) and a saturated
momentum size squared. The formulas for reciprocals use the
convention `0⁻¹ = 0`. -/

namespace Recipe

variable {A : Type} [Field A] (S : A → A)

def sat (τ P : A) : A :=
  P + τ^2 * (1 - S (2 * P / τ^2 - 1))

def mask (a : A) : A := S (8 * a - 1)

def tap (a u Q : A) : A :=
  1 - mask S a * (1 - S (u^2 / Q - 1))

def invTap (a u Q : A) : A :=
  mask S a * S (16 * u^2 / Q - 1) / u

def meet (t : Ix → A) : Ix → A
  | none => t none
  | some _ => t (some false) * t (some true)

def stamp (τ : A) (gate : Ix → (Fin 4 → A) → A)
    (vel : Ix → (Fin 4 → A) → Fin 4 → A)
    (band : (Fin 4 → A) → A) : Glass A :=
  let Q x p := band x ^ 2 * sat S τ (p ⬝ᵥ p)
  let cut i (z : (Fin 4 → A) × (Fin 4 → A)) := meet
    (fun j => tap S (gate j z.1) (z.2 ⬝ᵥ vel j z.1) (Q z.1 z.2)) i
  let recip i (z : (Fin 4 → A) × (Fin 4 → A)) :=
    factor τ i * invTap S (gate i z.1) (z.2 ⬝ᵥ vel i z.1) (Q z.1 z.2)
  { χH := cut (some false)
    χT := cut none
    ih := fun e => recip (some e)
    it := recip none }

end Recipe

/-- Angular cutoffs and reciprocals. -/
def make [Zoom] (τ : K) (g : K4 → Wing.M4) (s : Stave K)
    (band : K4 → K) : Glass K :=
  Recipe.stamp K.smoothTransition τ (Gate s) (V τ g s) band

def render (τ : ℝ) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (s : Stave ℝ)
    (band : (Fin 4 → ℝ) → ℝ) : Glass ℝ :=
  Recipe.stamp Real.smoothTransition τ (Gate s)
    (velocity (Render.difZ τ) τ g s) band

section
variable [Zoom]

/-- Speed criteria for opening and closing the cutoffs. -/
structure Angle (r : Stave.Gear) (τ : K) (g : K4 → Wing.M4)
    (s : Stave K) (band : K4 → K) (f : Glass K) : Prop where
  clear (i x p) : Low r.b p →
    (∀ j, like i j → 1/8 < Gate s j x →
      4 * band x ^ 2 * (p ⬝ᵥ p) ≤ speed τ g s j x p ^ 2) →
    f.χ i (x,p) = 1
  shut (i x p) : 1/4 ≤ Gate s i x →
    speed τ g s i x p ^ 2 ≤ band x ^ 2 * (p ⬝ᵥ p) → f.χ i (x,p) = 0
  mute (i x p) : Gate s i x ≤ 1/8 ∨
    16 * speed τ g s i x p ^ 2 ≤ band x ^ 2 * (p ⬝ᵥ p) → f.I i (x,p) = 0

/-- Pointwise compatibility at each gate. Includes the case both gates
are off. The signs `ε` allow orientation reversal of speed. -/
structure Compat (σ : Equiv.Perm Bool) (ε : Ix → K)
    (τ : K)
    (g : K4 → Wing.M4) (s : Stave K) (band : K4 → K) (x p : K4)
    (g' : K4 → Wing.M4) (s' : Stave K) (band' : K4 → K) (x' p' : K4) : Prop where
  norm : p' ⬝ᵥ p' = p ⬝ᵥ p
  sign (i) : (ε i)^2 = 1
  cell (i : Ix) :
    (Gate s i x ≤ 1/8 ∧ Gate s' (i.map σ) x' ≤ 1/8) ∨
    (Gate s' (i.map σ) x' = Gate s i x ∧ band' x' = band x ∧
      speed τ g' s' (i.map σ) x' p' = ε i * speed τ g s i x p)

/-- Speed varies either within its own scale or within the cutoff scale. -/
def Tame (r : ℝ) (u : K → K) : Prop :=
  (∀ t ∈ delta, Price r (u t)) ∨
  ∃ d : ℝ, ∀ t ∈ delta, ExactPrice d (u t)

/-- Criterion to probe along arcs. Does not use any family regularity.
On the arc, we know scales `e` of the momentum and `d` of the band.
No need to analytically track the speed through angles at scales finer
than `e + d`. -/
structure Probe (e : ℝ) (τ : K) (g : K → K4 → Wing.M4)
    (s : K → Stave K) (band : K → K4 → K) (x p : K → K4) : Prop where
  arc : Arc p
  scale_p : ∀ t ∈ delta, ExactPrice e (p t)
  at_gate (i) :
    (∀ t ∈ delta, Gate (s t) i (x t) ≤ 1/8) ∨
    (Arc (fun t => Gate (s t) i (x t)) ∧
      (∀ t ∈ delta, Price 0 (Gate (s t) i (x t))) ∧
      Arc (fun t => band t (x t)) ∧
      Arc (fun t => speed τ (g t) (s t) i (x t) (p t)) ∧
      ∃ d : ℝ, (∀ t ∈ delta, ExactPrice d (band t (x t))) ∧
        Tame (e + d) (fun t => speed τ (g t) (s t) i (x t) (p t)))

end

open Ultra in
/-- Main contract. -/
class Theory : Prop where
  V_hol : ∀ [Zoom] {ρ : Type} [Finite ρ] {r : Stave.Gear} {τ : K}
    {g : (ρ → K) → K4 → Wing.M4} {s : (ρ → K) → Stave K},
    Stave.Quality r g s → ExactPrice r.pitch τ →
    ∀ v x i, Stave.Bright (Gate (s v) i x) →
      Price (-2*r.b) (V τ (g v) (s v) i x) ∧
      Hol (fun z => V τ (g z.1) (s z.1) i z.2) (disc (2*r.b) (v,x))
  deserves : ∀ [Zoom] {ρ : Type} [Finite ρ] {r : Stave.Gear} {τ : K}
    {g : (ρ → K) → K4 → Wing.M4} {s : (ρ → K) → Stave K} {band : (ρ → K) → K4 → K},
    Guard r τ g s band →
    Deserves r τ g s (fun v => make τ (g v) (s v) (band v))
  angle : ∀ [Zoom] {ρ : Type} [Finite ρ] {r : Stave.Gear} {τ : K}
    {g : (ρ → K) → K4 → Wing.M4} {s : (ρ → K) → Stave K} {band : (ρ → K) → K4 → K},
    Guard r τ g s band → ∀ v,
    Angle r τ (g v) (s v) (band v) (make τ (g v) (s v) (band v))
  make_off : ∀ [Zoom] {τ : K} {g : K4 → Wing.M4} {s : Stave K} {band : K4 → K}
    {i : Ix} {x p : K4},
    (∀ j, like i j → Gate s j x ≤ 1/8) →
    (make τ g s band).χ i (x,p) = 1 ∧ (make τ g s band).I i (x,p) = 0
  renders : ∀ [Zoom] {ρ : Type} [Finite ρ] {r : Stave.Gear} {τ : K}
    {g : (ρ → K) → K4 → Wing.M4} {s : (ρ → K) → Stave K} {band : (ρ → K) → K4 → K}
    {v : ρ → K} {P : Hy ℝ} {G : Hy ((Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)}
    {S : Hy (Stave ℝ)} {B : Hy ((Fin 4 → ℝ) → ℝ)},
    Guard r τ g s band → Reads τ P → Models (g v) G →
    (s v).Renders S → Models (band v) B →
    (make τ (g v) (s v) (band v)).Renders (render P G S B)
  rotate : ∀ [Zoom] {σ : Equiv.Perm Bool} {ε : Ix → K} {τ : K}
    {g g' : K4 → Wing.M4} {s s' : Stave K} {band band' : K4 → K} {x p x' p' : K4},
    Compat σ ε τ g s band x p g' s' band' x' p' → ∀ i : Ix,
    (make τ g' s' band').χ (i.map σ) (x',p') = (make τ g s band).χ i (x,p) ∧
    (make τ g' s' band').I (i.map σ) (x',p') = ε i * (make τ g s band).I i (x,p)
  probe : ∀ [Zoom] {e : ℝ} {τ : K} {g : K → K4 → Wing.M4}
    {s : K → Stave K} {band : K → K4 → K} {x p : K → K4},
    Probe e τ g s band x p → ∀ i : Ix,
    Arc (fun t => (make τ (g t) (s t) (band t)).χ i (x t,p t)) ∧
    Arc (fun t => (make τ (g t) (s t) (band t)).I i (x t,p t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass
