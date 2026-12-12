module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupProduct
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalAction

/-!
# Block sum of representations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp} {m n : Type}

lemma stdOp_pair (x : G.pair H) (p) :
    stdOp x ((vecSumEquiv G.n H.n ℂ) p) =
      (vecSumEquiv G.n H.n ℂ) (stdOp (fst x) p.1,stdOp (snd x) p.2) := by
  induction x using both_induction with
  | _ x y =>
    erw [fst_both,snd_both,stdOp_eq,stdOp_eq,stdOp_eq]
    exact fromBlocks_mulVec_vecSumEquiv (G.mat x) (H.mat y) p

/-- Defining representation as Hom. -/
def taut (G : QGrp) : G.Rep G.n where
  hom := G.std.codRestrict _ (fun _ => trivial)
  regular := regular_subtype_val.subtype_mk _
  gal _ _ := rfl

lemma taut_inj (G : QGrp) : Function.Injective G.taut :=
  fun _ _ e => Subtype.ext (congrArg (fun x : gl G.n => x.val) e)

lemma twist_sum (p : (m → ℂ) × (n → ℂ)) (σ) :
    twist σ ((vecSumEquiv m n ℂ) p) = (vecSumEquiv m n ℂ) (twist σ p.1,twist σ p.2) := by
  funext i; cases i <;> rfl

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- External sum. -/
def sumRep (f : G.Rep m) (g : H.Rep n) : (G.pair H).Rep (m ⊕ n) :=
  ((gl m).pair (gl n)).taut.comp (f.cross g)

lemma sumRep_apply (f : G.Rep m) (g : H.Rep n) (x) :
    sumRep f g x = ((gl m).pair (gl n)).taut (both (f (fst x)) (g (snd x))) := rfl

lemma stdOp_sumRep (f : G.Rep m) (g : H.Rep n) (x) (p) :
    stdOp (sumRep f g x) ((vecSumEquiv m n ℂ) p) =
      (vecSumEquiv m n ℂ) (stdOp (f (fst x)) p.1,stdOp (g (snd x)) p.2) := by
  change stdOp (f.cross g x) _ = _
  have e := stdOp_pair (f.cross g x) p
  rw [Hom.cross_apply,fst_both,snd_both] at e
  exact e

lemma sumRep_comp {K L : QGrp} (f : G.Rep m) (g : H.Rep n)
    (a : K.Hom G) (b : L.Hom H) :
    (sumRep f g).comp (a.cross b) = sumRep (f.comp a) (g.comp b) := by
  refine Hom.ext_fun fun x => ?_
  rw [Hom.comp_apply,sumRep_apply,sumRep_apply,Hom.cross_apply,fst_both,snd_both]; rfl
