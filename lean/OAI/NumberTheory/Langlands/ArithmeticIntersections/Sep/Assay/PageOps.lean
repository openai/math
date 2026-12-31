module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Page
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Full
public import OAI.NumberTheory.Langlands.SeamVolume
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Prepare

/-!
# Operations on pages
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Assay

open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

namespace Page

variable (x : Page s p A)

lemma full (K) : (x.tri K).Full := x.prepared.full _

lemma sound (K) : (x.tri K).Sound := (x.full K).sound

/-- Origin page. -/
@[instance_reducible]
def base (s : Assay F B) (p : B → ℕ+) (A : Row s.C) : Page s p A where
  code := .prod (.ix A.obj) (.tape A.grade)
  tri K := Tri.base F (s.I A.obj K) (s.Tape p A.grade)
  prepared := .base (s.size _)

/-- Score increment. -/
@[instance_reducible]
def bump (f : ∀ K, x.Col K → ℝ) (hf : ∃ d, ∀ K j, |f K j| ≤ d) : Page s p A where
  code := x.code
  tri K := (x.tri K).bump (f K)
  prepared := x.prepared.bump f hf

/-- Uniform score increment. -/
@[instance_reducible]
def shift (d : ℝ) : Page s p A where
  code := x.code
  tri K := (x.tri K).shift d
  prepared := x.prepared.shift d

/-- Concatenate. -/
@[instance_reducible]
def cat (y : Page s p A) : Page s p A where
  code := .sum x.code y.code
  tri K := (x.tri K).cat (y.tri K)
  prepared := x.prepared.cat y.prepared

/-- Project on the row leg. -/
@[instance_reducible]
def proj (f : A.Proj D) : Page s p D where
  code := x.code
  tri K := (x.tri K).send (tapeCast p f.same) (s.ev f.hom K)
  prepared := by
    obtain ⟨g,h⟩ := f.split
    exact x.prepared.send _ (s.size _) (s.bd f.hom) (s.bd g)
      (fun K => s.ev_cancel g f.hom h K)

/-- Active sum. -/
@[instance_reducible]
def pair (a : A.Same D) (y : Page s p D) : Page s p a.sum where
  code := .sum x.code y.code
  tri K :=
    ((x.tri K).pair ((y.tri K).reindex (.refl _) (tapeCast p a.symm) (.refl _))).reindex
      (s.bipI _ _ K) (.refl _) (.refl _)
  prepared :=
    (x.prepared.pair (y.prepared.reindex (fun _ => .refl _) _ (fun _ => .refl _))).reindex
      (s.bipI _ _) (.refl _) (fun _ => .refl _)

/-- Shuffle product. -/
@[instance_reducible]
def mul (y : Page s p D) : Page s p (A * D) where
  code := .prod (.mix A.grade D.grade) (.prod x.code y.code)
  tri K :=
    (((x.tri K).prod (y.tri K)).copies (s.mulTape p)).reindex
      (s.mulI A D K) (.refl _) (.refl _)
  prepared :=
    ((x.prepared.prod y.prepared).copies (s.mulTape p)).reindex
      (s.mulI A D) (.refl _) (fun _ => .refl _)

lemma base_tri (K) :
    (base s p A).tri K = Tri.base F (s.I A.obj K) (s.Tape p A.grade) := rfl

lemma bump_tri (f hf K) : (x.bump f hf).tri K = (x.tri K).bump (f K) := rfl

lemma shift_tri (d K) : (x.shift d).tri K = (x.tri K).shift d := rfl

lemma cat_tri (y : Page s p A) (K) :
    (x.cat y).tri K = (x.tri K).cat (y.tri K) := rfl

lemma proj_tri (f : A.Proj D) (K) :
    (x.proj f).tri K = (x.tri K).send (tapeCast p f.same) (s.ev f.hom K) := rfl

lemma pair_tri (a : A.Same D) (y) (K) :
    (x.pair a y).tri K =
    ((x.tri K).pair ((y.tri K).reindex (.refl _) (tapeCast p a.symm) (.refl _))).reindex
      (s.bipI _ _ K) (.refl _) (.refl _) := rfl

lemma mul_tri (y : Page s p D) (K) :
    (x.mul y).tri K =
    (((x.tri K).prod (y.tri K)).copies (s.mulTape p)).reindex
      (s.mulI A D K) (.refl _) (.refl _) := rfl

lemma small_base : (base s p A).Small :=
  (Prepared.base (s.size _)).bd

namespace Small

variable {x}

lemma prepared (hx : x.Small) : Prepared .slow x.tri := x.prepared.of_bd hx

lemma bump (hx : x.Small) (f hf) : (x.bump f hf).Small := hx

lemma shift (hx : x.Small) (d) : (x.shift d).Small := hx

lemma cat {y} (hx : x.Small) (hy : y.Small) : (x.cat y).Small :=
  (hx.prepared.cat hy.prepared).bd

lemma proj (hx : x.Small) {f : A.Proj D} (hf : s.Small f.hom) : (x.proj f).Small := by
  obtain ⟨g,h⟩ := f.split
  exact (hx.prepared.send _ (s.size _) hf (s.bd g) (fun K => s.ev_cancel g f.hom h K)).bd

lemma pair (a : A.Same D) {y} (hx : x.Small) (hy : y.Small) : (x.pair a y).Small :=
  ((hx.prepared.pair (hy.prepared.reindex (fun _ => .refl _) _ (fun _ => .refl _))).reindex
    (s.bipI _ _) (.refl _) (fun _ => .refl _)).bd

lemma mul {y : Page s p D} (hx : x.Small) (hy : y.Small) : (x.mul y).Small :=
  (((hx.prepared.prod hy.prepared).copies (s.mulTape p)).reindex
    (s.mulI A D) (.refl _) (fun _ => .refl _)).bd

end Small
end Page

/-- The page chart system. -/
@[instance_reducible]
def charts (s : Assay F B) (p : B → ℕ+) : Charts s.C where
  carrier := Page s p
  origin := Page.base s p
  shift := Page.shift
  act e x := x.proj e.proj
  sum a x y := x.pair a y
  mul := Page.mul

end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
