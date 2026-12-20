module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.PreaddPlus
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

def Builder.Preadd.transport {O : Type*} {Hom : O → O → Type*}
    [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)
    {A B : O} (h : A = B) : Hom A B := h ▸ P.id A

structure StudioData where
  Obj : Type 1
  [objMonoid : Monoid Obj]
  Hom : Obj → Obj → Type 1
  [homGroup : ∀ A B, AddCommGroup (Hom A B)]

attribute [instance] StudioData.objMonoid StudioData.homGroup

/-- Strict symmetric monoidal structure on an additive category, biadditive.
`Obj` symbols; `Hom` wires, with operations from `Builder.Preadd`. -/
structure Studio extends StudioData, Builder.Preadd Obj Hom where
  zero : Obj
  tensor {A B C D} : Hom A C → Hom B D → Hom (A * B) (C * D)
  braid (A B) : Hom (A * B) (B * A)

  id_zero : id zero = 0
  tensor_id (A B) : tensor (id A) (id B) = id (A * B)
  tensor_comp {A B C D E F}
      (f : Hom C E) (g : Hom D F) (h : Hom A C) (k : Hom B D) :
    tensor (comp f h) (comp g k) = comp (tensor f g) (tensor h k)
  tensor_add {A B C D} (f : Hom A C) (g h : Hom B D) :
    tensor f (g + h) = tensor f g + tensor f h
  tensor_one {A B} (f : Hom A B) :
    comp (toPreadd.transport (mul_one B)) (tensor f (id 1)) =
      comp f (toPreadd.transport (mul_one A))
  one_tensor {A B} (f : Hom A B) :
    comp (toPreadd.transport (one_mul B)) (tensor (id 1) f) =
      comp f (toPreadd.transport (one_mul A))
  tensor_assoc {A B C D E F} (f : Hom A D) (g : Hom B E) (h : Hom C F) :
    comp (toPreadd.transport (mul_assoc D E F)) (tensor (tensor f g) h) =
      comp (tensor f (tensor g h)) (toPreadd.transport (mul_assoc A B C))
  braid_braid (A B) : comp (braid B A) (braid A B) = id (A * B)
  braid_nat {A B C D} (f : Hom A C) (g : Hom B D) :
    comp (braid C D) (tensor f g) = comp (tensor g f) (braid A B)
  braid_mul (A B C) :
    braid (A * B) C =
      comp (toPreadd.transport (mul_assoc C A B))
        (comp (tensor (braid A C) (id B))
          (comp (toPreadd.transport (mul_assoc A C B).symm)
            (comp (tensor (id A) (braid B C))
              (toPreadd.transport (mul_assoc A B C)))))

namespace Studio
variable (S : Studio) {A B C : S.Obj}

/-- Tensor an arrow on the left by a symbol. -/
def whisker (H : S.Obj) (f : S.Hom A B) := S.tensor (S.id H) f

def IsIso (f : S.Hom A B) : Prop :=
  ∃ g, S.comp g f = S.id A ∧ S.comp f g = S.id B
end Studio

open OAI.NumberTheory.HeckeWeil.AR

structure CarpetData (S : Studio) where
  Cut : S.Obj → Type 1
  [rankLat : ∀ A, RankLat (Cut A)]

attribute [instance] CarpetData.rankLat

/-- Lattices with degree and an action of the wiring category. -/
structure Carpet (S : Studio) extends CarpetData S, Builder.Seed S.toPreadd Cut where
  /-- Right cylinder (tensoring on the right). -/
  right {A} (x : Cut A) (B : S.Obj) : Cut (A * B)
  D (A) : Deg (Cut A) ℝ

  full (A) : (D A).Full
  rank_nullity {A B} (f : S.Hom A B) (x y) :
    len x - len (x ⊓ comap f y) = len (map f x) - len (map f x ⊓ y)
  rk_one : len (⊤ : Cut 1) = 1
  len_right {A} (x : Cut A) (B) : len (right x B) = len x * len (⊤ : Cut B)
  right_top (A B) : right (⊤ : Cut A) B = ⊤
  right_sup {A} (x y : Cut A) (B) : right (x ⊔ y) B = right x B ⊔ right y B
  right_one {A} (x : Cut A) : map (S.transport (mul_one A)) (right x 1) = x
  right_mul {A} (x : Cut A) (B C) :
    map (S.transport (mul_assoc A B C)) (right (right x B) C) = right x (B * C)
  right_map {A B} (f : S.Hom A B) (x) (C) :
    right (map f x) C = map (S.tensor f (S.id C)) (right x C)
  map_whisker_right_le {A B C} (x : Cut A) (g : S.Hom B C) :
    map (S.whisker A g) (right x B) ≤ right x C

namespace Carpet

variable {S : Studio} (P : Carpet S)

section
variable {A B C : S.Obj}

abbrev Reg (x : P.Cut A) := (P.D A).Reg x
abbrev deg (x : P.Cut A) := (P.D A).deg x
abbrev rk (A : S.Obj) := len (⊤ : P.Cut A)
abbrev total (A : S.Obj) := P.deg (⊤ : P.Cut A)

def graph (f : S.Hom A B) : P.Cut (S.plus A B) :=
  P.map (S.pair (S.id A) f) ⊤

def block (i : S.Hom A C) (j : S.Hom B C) (x : P.Cut A) (y : P.Cut B) :=
  P.map i x ⊔ P.map j y

def plus (x : P.Cut A) (y : P.Cut B) :=
  P.block (S.inl A B) (S.inr A B) x y

def left (A : S.Obj) (y : P.Cut B) := P.map (S.braid B A) (P.right y A)

def box (x : P.Cut A) (y : P.Cut B) := P.right x B ⊓ P.left A y

def elbow (x x' : P.Cut A) (y y' : P.Cut B) :=
  P.box x y' ⊔ P.box x' y

def prediction (x : P.Cut A) (y : P.Cut B) :=
  P.deg x * len y + len x * P.deg y

structure Split (i : S.Hom A C) (j : S.Hom B C) : Prop where
  reg (x y) : P.Reg (P.block i j x y) ↔ P.Reg x ∧ P.Reg y
  deg {x : P.Cut A} {y : P.Cut B} : P.Reg x → P.Reg y →
    P.deg (P.block i j x y) = P.deg x + P.deg y

structure Move (f : S.Hom A B) (k : ℝ) : Prop where
  reg (x) : P.Reg (P.map f x) ↔ P.Reg x
  lip {x y : P.Cut A} : P.Reg x → P.Reg y →
    |(P.deg (P.map f x) - P.deg x) - (P.deg (P.map f y) - P.deg y)| ≤ k * dist x y

/-- Variation allowed in any context with a uniform constant. -/
structure Glide (f : S.Hom A B) (k : ℝ) : Prop where
  iso : S.IsIso f
  nonneg : 0 ≤ k
  move_whisker (H) : P.Move (S.whisker H f) k

structure Neutral (A : S.Obj) : Prop where
  total : P.total A = 0
  nonpos {x : P.Cut A} : P.Reg x → P.deg x ≤ 0

end

structure Sym : Prop where
  split_ctx (H A B) :
    P.Split (S.whisker H (S.inl A B)) (S.whisker H (S.inr A B))
  braid_ctx (H A B) : P.Move (S.whisker H (S.braid A B)) 0

/-- Rectangle ranks (from action to genuine tensor). -/
structure Pure : Prop where
  len_box {A B} (x : P.Cut A) (y : P.Cut B) :
    len (P.box x y) = len x * len y

/-- Rectangle and union-of-cylinders degrees. -/
structure Grid : Prop where
  reg_box {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y → P.Reg (P.box x y)
  deg_box {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y → P.deg (P.box x y) = P.prediction x y
  deg_cylinders {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y →
    P.deg (P.right x B ⊔ P.left A y) =
      P.deg (P.right x B) + P.deg (P.left A y) - P.deg (P.box x y)

/-- Input hypotheses; `N` chosen neutral symbols. -/
structure Input (N : S.Obj → Prop) : Prop extends P.Sym, P.Pure, P.Grid where
  reg_graph {A B} (f : S.Hom A B) : P.Reg (P.graph f)
  dense (A) : Dense {x : P.Cut A | P.Reg x}
  one : N 1
  mul {A B} : N A → N B → N (A * B)
  neutral {A} : N A → P.Neutral A
  vary (A) : ∃ B, N B ∧ ∃ (f : S.Hom A B) (k : ℝ), P.Glide f k

abbrev slopes {A} (x y : P.Cut A) : SLaw := ((P.D A).interval x y).slope

structure Upper : Prop where
  convol {A B} {x x' : P.Cut A} {y y' : P.Cut B} :
    P.Reg x → P.Reg x' → x ≤ x' → P.Reg y → P.Reg y' → y ≤ y' →
    (P.slopes (P.elbow x x' y y') (P.box x' y')).CallLE
      (P.slopes x x' * P.slopes y y')

/-- Embedding of cuts, no degrees. The remaining operation compatibilities
(e.g. meet or inverse image) are derived. -/
structure Emb (Q : Carpet S) where
  cut {A} : P.Cut A → Q.Cut A
  top (A) : cut (⊤ : P.Cut A) = ⊤
  sup {A} (x y : P.Cut A) : cut (x ⊔ y) = cut x ⊔ cut y
  len_cut {A} (x : P.Cut A) : len (cut x) = len x
  map {A B} (f : S.Hom A B) (x) : cut (P.map f x) = Q.map f (cut x)
  right {A} (x : P.Cut A) (B) : cut (P.right x B) = Q.right (cut x) B

variable {P}

structure Emb.Better {Q : Carpet S} (e : P.Emb Q) : Prop where
  total (A) : Q.total A = P.total A
  reg {A} {x : P.Cut A} : P.Reg x → Q.Reg (e.cut x)
  deg {A} {x : P.Cut A} : P.Reg x → P.deg x ≤ Q.deg (e.cut x)
  glide {A B} {f : S.Hom A B} {k} : P.Glide f k → Q.Glide f k
  diff {A B} {f : S.Hom A B} {k} : P.Glide f k → ∀ ⦃x : P.Cut A⦄, P.Reg x →
    Q.deg (e.cut (P.map f x)) - Q.deg (e.cut x) =
      P.deg (P.map f x) - P.deg x

/-- Conditioning theorem (proof separate). -/
class Theory : Prop where
  extend {S : Studio} {P : Carpet S} {N} : P.Input N →
    ∃ Q : Carpet S, Q.Input N ∧ Q.Upper ∧ ∃ e : P.Emb Q, e.Better

end Carpet

end OAI.NumberTheory.BSD.RADCOM
