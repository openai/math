module
public import OAI.NumberTheory.HeckeWeil.EN.Registers
public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

/-- The state spaces: axial (CAT(0) geometry with an axis; see AR), with
gate action `on` and tensor product `cross`. The product of two anchors is fixed
by controlled gates from hotter to colder (`control`). -/
structure Geo (s : Scale) where
  /-- Type of states on each register. -/
  Pt : Reg s → Type 1
  [axial : ∀ A, Axial (Pt A)]
  rate_eq (A) : Axis.rate (Pt A) = A.rate
  /-- Gate action on states. -/
  on : ∀ {A B}, Gate A B → Pt A → Pt B
  /-- Tensor product on states. -/
  cross : ∀ {A B}, Pt A → Pt B → Pt (A ×ₑ B)
  on_refl {A} (x : Pt A) : on (Gate.refl _) x = x
  on_trans {A B C} (g : Gate A B) (h : Gate B C) (x : Pt A) :
    on (g.trans h) x = on h (on g x)
  dist_on {A B} (g : Gate A B) (x x' : Pt A) :
    dist (on g x) (on g x') = dist x x'
  dist_cross {A B} (x x' : Pt A) (y y' : Pt B) :
    dist (cross x y) (cross x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  on_prod {A B C D} (g : Gate A B) (h : Gate C D) (x : Pt A) (y : Pt C) :
    on (g.prod h) (cross x y) = cross (on g x) (on h y)
  on_swap {A B} (x : Pt A) (y : Pt B) :
    on (Gate.swap _ _) (cross x y) = cross y x
  on_assoc {A B C} (x : Pt A) (y : Pt B) (z : Pt C) :
    on (Gate.assoc _ _ _) (cross (cross x y) z) = cross x (cross y z)
  on_anchor {A B} (g : Gate A B) (t) :
    on g (anchor t) = anchor t
  cross_anchor (A B t) :
    cross (anchor t : Pt A) (anchor t : Pt B) = anchor t
  control {A B} (f : ∀ i, A.carrier i → (B.carrier i ≃ B.carrier i)) {t u : ℝ} (h : u ≤ t) :
    on (Gate.ctrl (A := A) (B := B) (C := B) f)
      (cross (anchor t) (anchor u)) = cross (anchor t) (anchor u)

attribute [instance] Geo.axial

variable {s : Scale}

instance : CoeFun (Geo s) (fun _ => Reg s → Type 1) := ⟨Geo.Pt⟩

variable {A B : Reg s} {G : Geo s}

/-- Transport along a bijection on labels. -/
def Gate.act (g : Gate A B) (x : G A) : G B := G.on g x

/-- Tensor product (realizing the metric product for squared distances). -/
def tensor (x : G A) (y : G B) : G (A ×ₑ B) := G.cross x y

/-- Tensor product of states. -/
scoped infixr:70 " ⊗ₑ " => tensor

/-- Convenience for the inferred argument form `anchor t : G A`. -/
abbrev anch (G : Geo s) (A : Reg s) (t : ℝ) : G A := anchor t

/-- Displacement of a gate. -/
def Gate.disp (g : Gate A A) (x : G A) : ℝ := dist x (g.act x)

/-- Displacement of the shear for an arbitrary value. -/
def disp (x : G A) (f : Value A B) (y : G B) : ℝ :=
  (Gate.shear f).disp (x ⊗ₑ y)

/-- Zero displacement shear. -/
def Emit (x : G A) (f : Value A B) (y : G B) : Prop :=
  (Gate.shear f).act (x ⊗ₑ y) = x ⊗ₑ y

/-- Lower cap `t`: can shear into the corresponding anchor. -/
def Lower (x : G A) (t : ℝ) : Prop :=
  Emit x (Value.id _) (anchor t)

/-- Upper cap `t`: can receive a shear from the corresponding anchor. -/
def Upper (x : G A) (t : ℝ) : Prop :=
  Emit (anchor t) (Value.id _) x

/-- Split metric projection as a pair. -/
def split (x : G (A ×ₑ B)) : G A × G B :=
  letI : Nonempty (G A × G B) := ⟨(0, 0)⟩
  Classical.epsilon fun p =>
    ∀ a b, dist x (p.1 ⊗ₑ p.2) ≤ dist x (a ⊗ₑ b)

/-- Stability of split projection with spectator. -/
class ProjLaw (G : Geo s) : Prop where
  spectator {A B C : Reg s} (x : G (A ×ₑ B)) (y : G C) :
    split ((Gate.assoc _ _ _).act (x ⊗ₑ y)) =
      ((split x).1, (split x).2 ⊗ₑ y)

class GroupLaw (G : Geo s) : Prop extends ProjLaw G where
  split_prod {A B C D : Reg s} (x : G (A ×ₑ B)) (y : G (C ×ₑ D)) :
    split ((Gate.inter _ _ _ _).act (x ⊗ₑ y)) =
      ((split x).1 ⊗ₑ (split y).1, (split x).2 ⊗ₑ (split y).2)

class EA (G : Geo s) : Prop where
  bound {A B C : Reg s} (x : G A) (f : Value A B)
    (p : ∀ i, B i → (C i ≃ C i)) (t : ℝ) :
    (Gate.ctrl (fun i a => p i (f i a))).disp (x ⊗ₑ anch G C t) ≤
      16 * disp x f (anchor t)

/-- Extra data in the generic (cone) case. -/
class Conical (G : Geo s) where
  /-- Radial dilation, returning zero for nonpositive factors. -/
  scale : ∀ {A}, ℝ → G A → G A
  nonpos {A t} (ht : t ≤ 0) (x : G A) : scale t x = 0
  one {A : Reg s} (x : G A) : scale 1 x = x
  mul {A t r} (ht : 0 ≤ t) (hr : 0 ≤ r) (x : G A) :
    scale (t * r) x = scale t (scale r x)
  dist_scale {A t} (ht : 0 ≤ t) (x y : G A) :
    dist (scale t x) (scale t y) = t * dist x y
  radial {A t r} (ht : 0 ≤ t) (hr : 0 ≤ r) (x : G A) :
    dist (scale t x) (scale r x) = |t - r| * size x

instance [Conical G] : AxialCone (G A) where
  toAxial := Geo.axial G A
  dil := Conical.scale
  dil_nonpos := Conical.nonpos
  dil_one := Conical.one
  dil_mul := Conical.mul
  dist_dil := Conical.dist_scale
  dist_dil_self := Conical.radial

def IsEmitter (x : G A) : Prop :=
  Emit x (Value.id _) x ∧ ∃ a b : ℝ, Lower x a ∧ Upper x b

/-- The metric-completed emitter lattice. -/
@[ext] structure Em (G : Geo s) (A : Reg s) where
  /-- Ambient state. -/
  val : G A
  mem : val ∈ closure {x | IsEmitter x}

instance : CoeOut (Em G A) (G A) := ⟨Em.val⟩

/-- Raw emitter as a point of the completion. -/
def IsEmitter.em {x : G A} (hx : IsEmitter x) : Em G A := ⟨x, subset_closure hx⟩

@[simp] lemma IsEmitter.val_em {x : G A} (hx : IsEmitter x) :
    hx.em.val = x := rfl

end OAI.NumberTheory.HeckeWeil.Ent
