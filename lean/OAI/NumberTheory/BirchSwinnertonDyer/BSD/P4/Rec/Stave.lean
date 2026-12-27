module
public import Mathlib.Algebra.Homology.QuasiIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Motif
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Mer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PIP

/-!
# Interface: paired meromorphic and residue cochains

A `Stave` consists of a residue totalization `Z`, compatible inclusion
maps from reactor levels, and a map into it from paired meromorphic
cochains, compatible with the recurrence operation on all stages.
A `Screen` moreover models the original bundle's residue cochains
by this stave up to positive quasiisomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec
open _root_.CategoryTheory CategoryTheory Limits CochainComplex
open P3.Paired Shore SharedCat
open Category

variable {R : P2.Realization} {C : Type*} [Category.{1} C] [Abelian C]
  {S : Set Nat.Primes} (J : Fog R ⥤ C)

/-- Constant PIP after realization. -/
abbrev glaze : Fog R ⥤ PIP C := mist J ⋙ Pro.const

variable (x : Pair (Restrict R S) ℤ) [J.Additive]

/-- Forget restriction. -/
abbrev bare (x : Pair (Restrict R S) ℤ) := x.map (Restrict.forget R S)

/-- Meromorphic realization in PIP. -/
abbrev spring (S : Set Nat.Primes) : Restrict R S ⥤ PIP C :=
  Restrict.waters J S ⋙ Pro.const

/-- Lanes realized in meromorphic cochains. -/
abbrev pipeSlots : Slots (PIP C) :=
  ⟨(x.map (spring J S)).R, std _⟩

/-- Paired meromorphic cochains. -/
abbrev pipe := (x.map (spring J S)).complex' (pipeSlots J x).sum

/-- Profile supported on `S`. -/
abbrev Profile.On (p : Profile) (S : Set Nat.Primes) : Prop :=
  ∀ n, Support S (p n)

/-- Entry into `pipe` from a stage of poles. -/
def slotPush (t : ℝ) {p : Profile} (hp : p.On S) (i : ℤ) :
    (glaze J).obj ((waves (bare x).R t p).term i) ⟶ (pipe J x).X i :=
  ((waves (bare x).R t p).image (glaze J)).dia (pipeSlots J x)
    (fun n => Pro.const.map (((bare x).R n).ι J t (hp n))) i

@[reassoc]
lemma feed_slotPush (t : ℝ) {p : Profile} (hp : p.On S) (b : Rest) (i : ℤ) :
    (glaze J).map ((waves (bare x).R t p).feed b i) ≫ slotPush J x t hp i =
      Pro.const.map (((bare x).R _).ι J t (hp _)) ≫ (pipeSlots J x).feed b i := by
  have h : (glaze J).map ((waves (bare x).R t p).feed b i) =
      ((waves (bare x).R t p).image (glaze J)).feed b i := by cases b <;> rfl
  rewrite [h]
  exact Slots.feed_dia ((waves (bare x).R t p).image (glaze J)) (pipeSlots J x)
    (fun n => Pro.const.map (((bare x).R n).ι J t (hp n))) b i

variable {r : Radii} {L : Loom r (bare x).R}

/-- Residue total and paired global map. -/
structure Stave (M : Motif L (bare x).blocks) where
  Z : CochainComplex (PIP C) ℤ
  u (s : ℝ) (i : ℤ) : (glaze J).obj ((L.stack.slot s).term i) ⟶ Z.X i
  k : pipe J x ⟶ Z
  slide {s t} (h : s ≤ t) (i : ℤ) :
    (glaze J).map (L.stack.slide s t i) ≫ u t i = u s i
  ext {i : ℤ} {A : PIP C} {f g : Z.X i ⟶ A}
      (h : ∀ s, u s i ≫ f = u s i ≫ g) : f = g
  universal (i : ℤ) {A : PIP C}
      (f : ∀ s, (glaze J).obj ((L.stack.slot s).term i) ⟶ A)
      (h : ∀ s t, s ≤ t → (glaze J).map (L.stack.slide s t i) ≫ f t = f s) :
    ∃ g, ∀ s, u s i ≫ g = f s
  differential {s} (hs : r.ν ≤ s) (i : ℤ) :
    u s i ≫ Z.d i (i+1) = (glaze J).map (M.reactor.jump s (s + 7*r.T) i) ≫ u _ _
  stage {s} (hs : r.a ≤ s) {p : Profile} (hp : p.On S) (i : ℤ) :
    slotPush J x s hp i ≫ k.f i = (glaze J).map (M.F s p s i) ≫ u s i

/-- Comparison with the uncompressed residue edge, over a specified
map `q` indexing the paired meromorphic projection. -/
structure Screen (M : Motif L (bare x).blocks)
    {X Rc : CochainComplex (PIP C) ℤ} (q : X ⟶ pipe J x) (f : X ⟶ Rc) extends Stave J x M where
  push : Rc ⟶ Z
  quasi (i : ℤ) : 0 < i → QuasiIsoAt push i
  square : Homotopy (f ≫ push) (q ≫ k)
  trim : square.hom 2 1 = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec
