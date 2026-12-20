module

public import OAI.NumberTheory.BSD.C03.Coord.Defs
public import OAI.NumberTheory.BSD.C07.Horiz.Wrap
public import OAI.NumberTheory.BSD.C07.Horiz.Page
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.C12.BLex.Defs
public import OAI.NumberTheory.BSD.C07.Horiz.ValidAPI
public import OAI.NumberTheory.BSD.C07.OK.Defs
public import OAI.NumberTheory.BSD.C03.TensorMaps

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

section
open RankCircuits.EC ShaFiniteness ShaFiniteness.Stage Function AC Lit

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) (J : Scope)

abbrev raw (W : Width) : A.Bundle := C.obj (canon E J W).space

@[expose] def rawMul (U V : Width) (f : ℕ+ → MarkVal) :
    (raw C E J U).fiber ⟶ₒ (raw C E J V).fiber :=
  C.map ((canon E J U).mulMat (canon E J V) f)

abbrev Reading (F : BLex (widthChart E J) A) :=
  ∀ W, raw C E J W ⟶ᵦ F.obj (.ofTag W)

structure Model (F : BLex (widthChart E J) A) (r : Reading C E J F) : Prop where
  bijective (W) (h : Valid J W) : Bijective (r W).obj
  act (U V : Width) (h : Valid J U) (g : Valid J V)
      (s) (hs : s ∈ marks E (V - U)) :
    F.gen.act U V s ∘ₒ (r U).fiber = (r V).fiber ∘ₒ rawMul C E J U V (pluck s)

/-- The pure horizontal module. Intended for `UniformDiv J`. -/
def plain : BLex (widthChart E J) A :=
  Classical.epsilon fun F => ∃ r, Model C E J F r

abbrev obj (W : Width) : A.Bundle := (plain C E J).obj (.ofTag W)

/-- Identifies the literal realization, on valid widths. -/
def launch : ∀ W, raw C E J W ⟶ᵦ obj C E J W :=
  Classical.epsilon (Model C E J (plain C E J))

theorem plain_spec (h : ∃ F r, Model C E J F r) :
    Model C E J (plain C E J) (launch C E J) :=
  Classical.epsilon_spec (show ∃ r, Model C E J (plain C E J) r from
    Classical.epsilon_spec h)

@[expose] def receive (W) : obj C E J W ⟶ᵦ raw C E J W :=
  reverse (launch C E J W)

/-- Multiplication. Marker multiplication uses `pluck` for `f`. -/
def mul (U V : Width) (f : ℕ+ → MarkVal) :
    (obj C E J U).fiber ⟶ₒ (obj C E J V).fiber :=
  (launch C E J V).fiber ∘ₒ rawMul C E J U V f ∘ₒ (receive C E J U).fiber

theorem mul_def (U V : Width) (f : ℕ+ → MarkVal) :
    mul C E J U V f =
      (launch C E J V).fiber ∘ₒ rawMul C E J U V f ∘ₒ (receive C E J U).fiber := by rfl

/-- Columns to arrows. -/
def leaf (W : Width) {X : Space} (v : ∀ D, X.idx D → MarkVal) :
    (C.obj X).fiber ⟶ₒ (obj C E J W).fiber :=
  (launch C E J W).fiber ∘ₒ C.map ((canon E J W).mat v)

theorem leaf_def (W : Width) {X : Space} (v : ∀ D, X.idx D → MarkVal) :
    leaf C E J W v =
      (launch C E J W).fiber ∘ₒ C.map ((canon E J W).mat v) := by rfl

/-- Generic arrow from an operation on literal sections. -/
@[expose] def run (I J : Scope) (U V : Width) (f : ℕ+ → MarkVal → MarkVal) :
    (obj C E I U).fiber ⟶ₒ (obj C E J V).fiber :=
  leaf C E J V (fun D i => f D ((canon E I U).vec D i)) ∘ₒ (receive C E I U).fiber

/-- Unimodular change of variables. -/
def change (I J : Scope) (U V M : Width) :
    obj C E I U ⟶ᵦ obj C E J V :=
  wrap _ _ (run C E I J U V (fun _ => pullM M))

theorem change_def (I J : Scope) (U V M : Width) :
    change C E I J U V M = wrap _ _ (run C E I J U V (fun _ => pullM M)) := by rfl

/-- Unit map, used at empty scope and width zero. -/
def empty (J : Scope) (W : Width) : A.unit ⟶ᵦ obj C E J W :=
  wrap _ _ (leaf C E J W (X := .unit) 1) ∘ᵦ C.unitIso.symm.hom

theorem empty_def (J : Scope) (W : Width) :
    empty C E J W = wrap _ _ (leaf C E J W (X := .unit) 1) ∘ᵦ C.unitIso.symm.hom := by rfl

@[expose] def joinCore (I I' J : Scope) (U U' V : Width) :
    (obj C E I U ⊗ᵦ obj C E I' U').fiber ⟶ₒ (obj C E J V).fiber :=
  let B := canon E I U
  let B' := canon E I' U'
  leaf C E J V (X := B.space.tens B'.space) (fun D i => B.vec D i.1 * B'.vec D i.2) ∘ₒ
    (C.tensIso _ _).fiber.symm.hom ∘ₒ
    (receive C E I U).fiber ⊗ₕ (receive C E I' U').fiber

/-- External product. -/
def join₂ (I I' J : Scope) (U U' V : Width) :
    obj C E I U ⊗ᵦ obj C E I' U' ⟶ᵦ obj C E J V :=
  wrap _ _ (joinCore C E I I' J U U' V)

theorem join₂_def (I I' J : Scope) (U U' V : Width) :
    join₂ C E I I' J U U' V = wrap _ _ (joinCore C E I I' J U U' V) := by rfl

/-- Splitting into external product. -/
def split₂ (I I' J : Scope) (U U' V : Width) :
    obj C E J V ⟶ᵦ obj C E I U ⊗ᵦ obj C E I' U' :=
  reverse (join₂ C E I I' J U U' V)

theorem split₂_def (I I' J : Scope) (U U' V : Width) :
    split₂ C E I I' J U U' V = reverse (join₂ C E I I' J U U' V) := by rfl

end

/-!
## Main laws of the plain horizontal system

The formulas here work for the literal realization on valid widths,
**without** PD requirements. Non-PD terms on this domain have rank
zero. In particular binary split equations can be used uniformly,
even with zero terms.
-/

open RankCircuits.EC ShaFiniteness ShaFiniteness.Stage AC Function Lit Filter
open scoped ComplexOrder

structure PlainLaws {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) : Prop where
  -- Bundles.
  neutral {J U} (h : Valid J U) : (obj C E J U).Neutral
  rank {J U} (h : Pos J U) : (obj C E J U).rank = (U.det J).re
  rank_zero {J U} (h : Valid J U) (hn : ¬ U.PD J) : (obj C E J U).rank = 0
  good {J U} (h : Pos J U) : (plain C E J).over.Good U

  -- Multipliers.
  mul_zero {J U V} (h : Valid J U) (h' : Valid J V) : mul C E J U V 0 = 0
  mul_one {J U} (h : Valid J U) :
    mul C E J U U 1 = (obj C E J U).fiber.id
  mul_add {J U V D f d g e} (h : Step J U V D) (hf : OK E D f d) (hg : OK E D g e) :
    mul C E J U V (f + g) = mul C E J U V f + mul C E J U V g
  mul_comp {J U V W D D' f d g e}
      (h₁ : Step J U V D) (h₂ : Step J V W D')
      (hf : OK E D f d) (hg : OK E D' g e) :
    mul C E J V W g ∘ₒ mul C E J U V f = mul C E J U W (f * g)
  mul_congr {J U V D f d g} (h : Step J U V D) (hf : OK E D f d) (he : f =ᶠ[dlarge] g) :
    mul C E J U V f = mul C E J U V g
  mul_injective {J U V D f d} (h : Step J U V D)
      (hf : OK E D f d) (hne : ∀ᶠ n in dlarge, f n ≠ 0) :
    Injective (mul C E J U V f)
  mul_integral {J U V D f d} (h : Step J U V D) (hf : OK E D f d) :
    (obj C E J U).Integral (C.tw d (obj C E J V)) (mul C E J U V f)
  mul_pluck {J U V D s} (h : Step J U V D) (hs : s ∈ marks E D) :
    mul C E J U V (pluck s) = (plain C E J).gen.act U V s

  -- Change of variables.
  change_bijective {I J U V M} (h : Changed I J U V M) :
    Bijective (change C E I J U V M).obj
  change_proj {I U} (h : Valid I U) :
    change C E I I U U (projW I) = (obj C E I U).id
  change_comp {I J K U V W M N} (h : Changed I J U V M) (h' : Changed J K V W N) :
    change C E J K V W N ∘ᵦ change C E I J U V M = change C E I K U W (M * N)
  change_mul {I J U V U' V' M f d}
      (h : Changed I J U V M) (h' : Changed I J U' V' M) (hf : OK E (U' - U) f d) :
    (change C E I J U' V' M).fiber ∘ₒ mul C E I U U' f =
    mul C E J V V' (fun n => pullM M (f n)) ∘ₒ (change C E I J U V M).fiber

  -- Splitting.
  split₂_bijective {I I' J U U' V} (h : Parts₂ I I' J U U' V) :
    Bijective (split₂ C E I I' J U U' V).obj
  split₂_mul {I I' J U₁ U₁' V₁ U₂ U₂' V₂ f d g e}
      (h₁ : Parts₂ I I' J U₁ U₁' V₁) (h₂ : Parts₂ I I' J U₂ U₂' V₂)
      (hf : OK E (U₂ - U₁) f d) (hg : OK E (U₂' - U₁') g e) :
    (split₂ C E I I' J U₂ U₂' V₂).fiber ∘ₒ mul C E J V₁ V₂ (f * g) =
    mul C E I U₁ U₂ f ⊗ₕ mul C E I' U₁' U₂' g ∘ₒ (split₂ C E I I' J U₁ U₁' V₁).fiber
  split₂_braid {I I' J U U' V} (h : Parts₂ I I' J U U' V) :
    (Bundle.braid _ _).hom ∘ᵦ split₂ C E I I' J U U' V = split₂ C E I' I J U' U V
  split₂_assoc {I₁ I₂ I₃ I₁₂ I₂₃ J U₁ U₂ U₃ U₁₂ U₂₃ V}
      (h₁₂ : Parts₂ I₁ I₂ I₁₂ U₁ U₂ U₁₂) (hₗ : Parts₂ I₁₂ I₃ J U₁₂ U₃ V)
      (h₂₃ : Parts₂ I₂ I₃ I₂₃ U₂ U₃ U₂₃) (hᵣ : Parts₂ I₁ I₂₃ J U₁ U₂₃ V) :
    (Bundle.assoc _ _ _).hom ∘ᵦ
      split₂ C E I₁ I₂ I₁₂ U₁ U₂ U₁₂ ⊗ₕᵦ (obj C E I₃ U₃).id ∘ᵦ
      split₂ C E I₁₂ I₃ J U₁₂ U₃ V =
    (obj C E I₁ U₁).id ⊗ₕᵦ split₂ C E I₂ I₃ I₂₃ U₂ U₃ U₂₃ ∘ᵦ
      split₂ C E I₁ I₂₃ J U₁ U₂₃ V
  empty_bijective : Bijective (empty C E ∅ 0).obj
  split₂_empty {I U} (h : Valid I U) :
    split₂ C E ∅ I I 0 U U =
    empty C E ∅ 0 ⊗ₕᵦ (obj C E I U).id ∘ᵦ (Bundle.unitLeft _).symm.hom

class PlainAPI : Prop where
  plainLaws {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) : PlainLaws C E

export PlainAPI (plainLaws)

end OAI.NumberTheory.BSD.Horiz
