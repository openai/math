module

public import OAI.NumberTheory.Langlands.BZCuspidality
public import OAI.NumberTheory.Langlands.BZTwist
public import OAI.NumberTheory.Langlands.MGL.BinaryTop
public import OAI.NumberTheory.Langlands.ContinuousMonoidHom
public import OAI.NumberTheory.Langlands.SmRep.InductionDefs
public import OAI.NumberTheory.Langlands.SmRep.CoinvariantsDefs

/-!
# Binary parabolic induction, Jacquet module, products

We always use **upper** standard parabolics and **normalized**
induction and Jacquet functors. In the two-block case, we identify
the Levi with the ordinary product `MGL a K × MGL b K` in this order.

Category-theoretic constructions here are presented concretely, e.g.
functors are definitions on objects; adjunctions can be used on
individual maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

section Homomorphisms

variable (a b : ℕ) (h : a + b = n)

/-- Block-diagonal embedding, bundled. -/
def blockHom : (MGL a K × MGL b K) →ₜ* MGL n K :=
  ⟨MGL.block₂ a b h, MGL.continuous_block₂ h⟩

/-- Levi projection, bundled. -/
def projHom : ((Blocks.bin a b h).parabolic K) →ₜ* (MGL a K × MGL b K) :=
  ⟨MGL.proj₂ a b h, MGL.continuous_proj₂ h⟩

@[simp] lemma blockHom_apply (m : MGL a K × MGL b K) :
    blockHom a b h m = MGL.block₂ a b h m := rfl
@[simp] lemma projHom_apply (p : (Blocks.bin a b h).parabolic K) :
    projHom a b h p = MGL.proj₂ a b h p := rfl

end Homomorphisms

/-- Total rank of a list. -/
@[instance_reducible]
def totalRank : List (Irr K) → ℕ :=
  List.rec 0 (fun x _ n => x.rank + n)

@[simp] lemma totalRank_nil : totalRank (K := K) [] = 0 := rfl

@[simp] lemma totalRank_cons (x : Irr K) (l : List (Irr K)) :
    totalRank (x :: l) = x.rank + totalRank l := rfl

lemma totalRank_eq_sum (l : List (Irr K)) :
    totalRank l = (l.map Irr.rank).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

@[simp] lemma totalRank_append (l l' : List (Irr K)) :
    totalRank (l ++ l') = totalRank l + totalRank l' := by
  simp [totalRank_eq_sum]

section

variable [LocalFld K] {a b : ℕ}

/-- Levi character: square root of parabolic modulus.
On (g,h) this is |det g|^(b/2) |det h|^(-a/2). -/
def deltaHalf : (MGL a K × MGL b K) →ₜ* ℂˣ :=
  (detChar (.normPow K (b / 2 : ℂ))).comp (.fst _ _) *
  (detChar (.normPow K (- (a : ℂ) / 2))).comp (.snd _ _)

lemma deltaHalf_apply (m : MGL a K × MGL b K) :
    deltaHalf m =
      LocalChar.normPow K (b / 2 : ℂ) (MGL.det m.1) *
      LocalChar.normPow K (- (a : ℂ) / 2) (MGL.det m.2) := rfl

end

variable [LocalFld K] [IsUltrametricDist K] {a b : ℕ}

section

variable (a b) (h : a + b = n) (π : SmRep (MGL n K))

/-- Jacquet module (upper unipotent coinvariants with Levi action
normalized by inverse half modulus). -/
def jacquet : SmRep (MGL a K × MGL b K) :=
  (π.coinv ((Blocks.bin a b h).unipotent K).subtypeₜ 1 (blockHom a b h)).twist
    deltaHalf⁻¹

/-- Projection to the Jacquet module. -/
def jacquetProj : π →ₗ[ℂ] (jacquet a b h π) :=
  (π.coinvProj ((Blocks.bin a b h).unipotent K).subtypeₜ 1 (blockHom a b h)).toLinearMap

end

section

variable (h : a + b = n) (σ : SmRep (MGL a K × MGL b K))

/-- Normalized inflation from Levi to parabolic. -/
@[instance_reducible]
def inflate : SmRep ((Blocks.bin a b h).parabolic K) :=
  (σ.twist deltaHalf).pull (projHom a b h)

variable (a b) in
/-- Normalized induction (upper parabolic). -/
def ind : SmRep (MGL n K) :=
  (inflate h σ).ind ((Blocks.bin a b h).parabolic K).subtypeₜ

/-- Evaluation. -/
def indEval (g : MGL n K) : (ind a b h σ) →ₗ[ℂ] σ :=
  (inflate h σ).evalInd ((Blocks.bin a b h).parabolic K).subtypeₜ g

end

/-- Product (normalized upper induction), at given output rank. -/
@[instance_reducible]
def prodAt (h : a + b = n) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) :
    SmRep (MGL n K) :=
  ind a b h (π.outer τ)

/-- Product (normalized upper induction), at the sum rank. -/
abbrev prod (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) : SmRep (MGL (a+b) K) :=
  prodAt rfl π τ

open scoped TensorProduct

/-- Evaluation for products. -/
def prodEval (h : a + b = n) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) (g : MGL n K) :
    (prodAt h π τ) →ₗ[ℂ] (π.V ⊗[ℂ] τ.V) :=
  indEval h (π.outer τ) g

/-- Induce an ordered list of irreducibles, i.e. iterated product. -/
def induce : (l : List (Irr K)) → SmRep (MGL (totalRank l) K) :=
  List.rec (.trivial _ ℂ) (fun x _ π => prod x.rep π)

lemma induce_nil :
    induce (K := K) [] = .trivial _ ℂ := rfl

lemma induce_cons (x : Irr K) (l : List (Irr K)) :
    induce (x :: l) = prod x.rep (induce l) := rfl

end OAI.NumberTheory.Langlands.BZ
