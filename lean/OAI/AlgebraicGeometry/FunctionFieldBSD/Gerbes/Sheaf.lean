module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.TB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB

/-!
# TB and vector bundles: definitions

A neutral TB models an ordinary vector bundle in a strict henselian frame.
`A.Rep` is our predicate for this. Coordinate family: `TB.Coord`.

For each A we choose such a sheaf when possible:

* `A.sheaf`, `A.coords`, `A.coord`
* `hF.sheaf` for `hF : A.Hom B F`
* `A.pullSheafMap f`

These definitions are specified on **neutral** TBs by subsequent files.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix

namespace TB

variable {X Y : Scheme.{0}} {M : Y.Mod} {N P : X.Mod} {i j : Type}

/-- Strict henselian coordinates of vectors in a sheaf. -/
structure Coord (i : Type) (N : X.Mod) where
  stalk (p : X.GeomPt) : N p.center →ₛₗ[p.ofOs] (i → p.O)

/-- Raw coordinates. -/
def Coord.raw (c : Coord i N) : N.Raw →ₛₗ[X.rawR0] (i → X.R0) where
  toFun s a := .mk fun p ↦ c.stalk p (s p.center) a
  map_add' s t := funext fun a ↦ R0.ext fun p ↦ by
    rw [Pi.add_apply, map_add, r0_mk, r0_mk, r0_mk, Pi.add_apply, map_add]; rfl
  map_smul' r s := funext fun a ↦ R0.ext fun p ↦ by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, r0_mk, r0_mk, Pi.smul_apply',
      LinearMap.map_smulₛₗ, eval_rawR0]; rfl

lemma Coord.eval_raw (c : Coord i N) (p : X.GeomPt) (s) :
    p.r0 ∘ c.raw s = c.stalk p (s p.center) :=
  funext fun _ ↦ r0_mk _ _

lemma Coord.eval_raw_apply (c : Coord i N) (p : X.GeomPt) (s) (a) :
    p.r0 (c.raw s a) = c.stalk p (s p.center) a := congrFun (c.eval_raw p s) _

/-- A sheaf map has matrix F in coordinates. -/
def Coord.HasMatrix (c : Coord i N) (d : Coord j P)
    (v : N.Hom P) (F : Matrix j i X.R0) [Fintype i] : Prop :=
  ∀ s, d.raw (v.rawMap s) = F *ᵥ c.raw s

def Coord.HasMapMatrix (c : Coord i M) (d : Coord j N) {f : X ⟶ Y}
    (v : ModSh.Map f.map𝒪 M N) (F : Matrix j i X.R0) [Fintype i] : Prop :=
  ∀ s, d.raw (v.rawMap s) = F *ᵥ (f.r0 ∘ c.raw s)

/-- Coordinates are a frame at every geometric point. -/
def Coord.IsBC (c : Coord i N) : Prop :=
  ∀ p : X.GeomPt, OAI.NumberTheory.Transcendence.IsBC p.ofOs (c.stalk p)

variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

/-- A vector bundle N with coordinates c presents A. -/
structure Rep (A : X.TB i) (c : Coord i N) : Prop where
  vb : N.VB
  bc : c.IsBC
  reg {U : X.Opens} {s : N.Raw} :
    N.RegOn U s → (A.pull U.ι).Reg (U.ι.r0 ∘ c.raw s)

structure SheafData (A : X.TB i) where
  sheaf : X.Mod
  coords : Coord i sheaf
  is_rep : (∃ (N : X.Mod) (c : Coord i N), A.Rep c) → A.Rep coords

lemma nonempty_sheafData (A : X.TB i) : Nonempty (SheafData A) := by
  by_cases h : ∃ (N : X.Mod) (c : Coord i N), A.Rep c
  · obtain ⟨N,c,h⟩ := h
    exact ⟨⟨N,c,fun _ ↦ h⟩⟩
  · exact ⟨⟨X.𝒪.self, ⟨fun _ ↦ 0⟩, fun e ↦ (h e).elim⟩⟩

def sheafData (A : X.TB i) : SheafData A := Classical.choice A.nonempty_sheafData

/-- Vector bundle of a neutral TB. Unspecified if not neutral. -/
def sheaf (A : X.TB i) : X.Mod := A.sheafData.sheaf

def coords (A : X.TB i) : Coord i A.sheaf := A.sheafData.coords

/-- Raw coordinates in TB. -/
abbrev coord (A : X.TB i) : A.sheaf.Raw →ₛₗ[X.rawR0] (i → X.R0) := A.coords.raw

variable {A : X.TB i} {B : X.TB j} {F : Matrix j i X.R0}

/-- Map on associated sheaves for a morphism of neutral TBs. -/
def Hom.sheaf (_h : A.Hom B F) : A.sheaf.Hom B.sheaf :=
  Classical.epsilon fun v ↦ A.coords.HasMatrix B.coords v F

/-- Pullback on associated sheaves for a neutral TB. -/
def pullSheafMap (A : Y.TB i) (f : X ⟶ Y) :
    ModSh.Map f.map𝒪 A.sheaf (A.pull f).sheaf :=
  have : Nonempty (ModSh.Map f.map𝒪 A.sheaf (A.pull f).sheaf) :=
    ⟨(A.sheaf.unit f).postcomp 0⟩
  Classical.epsilon fun v ↦ A.coords.HasMapMatrix (A.pull f).coords v 1

end TB
end AlgebraicGeometry.Scheme
