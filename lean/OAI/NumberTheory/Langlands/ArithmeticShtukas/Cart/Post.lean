module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Passage
public import OAI.NumberTheory.Langlands.AF.Scales

/-! # Matching receipts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I J D ι : Type} {M : Machine I} {N : Machine J}

open Supply

/-- Typically the `pass false` of a paid lease. -/
abbrev Allow (M : Machine I) (D : Type) :=
  (p q : Sheet M.N D) → MX M p.box q.box → Prop

/-- When no lease is needed (typically bare viewer). -/
def Allow.all (M : Machine I) (D : Type) : Allow M D := fun _ _ _ => True

structure Desk (M : Machine I) (D ι : Type) where
  st : Station I
  head : Heading D ι
  read : Reader M D
  mark : I → Marker
  allow : Allow M D

structure Desk.On (S : Desk M D ι) (p : Sheet M.N D) : Prop where
  marked : Marked S.st S.mark p
  live : S.head.Live p.tag

variable {κ : Type}

structure Joint (B : Bridge M N) (S : Desk M D ι) (T : Desk N D κ)
    (p : Sheet M.N D) (p' : Sheet N.N D) : Prop where
  pair : B.Pair p p'
  left : S.On p
  right : T.On p'

/-- The receipts match, after posting to a third heart. -/
structure Post (B : Bridge M N) (S : Desk M D ι) (T : Desk N D κ) where
  H : Heart
  L : AF S.read.heart.C H.C
  R : AF T.read.heart.C H.C
  iso {p p'} : Joint B S T p p' → IsoA (L (S.read.obj p)) (R (T.read.obj p'))
  natural {p q p' q'} (hp : Joint B S T p p') (hq : Joint B S T q q') {f f'} :
    S.allow p q f → T.allow p' q' f' → B.Matched f f' →
    L.map (S.read.map p q f) ≫ₐ (iso hq).hom =
      (iso hp).hom ≫ₐ R.map (T.read.map p' q' f')
  mixed {p q r s p' q' r' s'} (hp : Joint B S T p p') (hq : Joint B S T q q')
      (hr : Joint B S T r r') (hs : Joint B S T s s') {f g h k} :
    S.allow p q f → T.allow q' s' g → T.allow p' r' h → S.allow r s k →
    B.Cleared f g h k →
    L.map (S.read.map p q f) ≫ₐ (iso hq).hom ≫ₐ R.map (T.read.map q' s' g) =
      (iso hp).hom ≫ₐ R.map (T.read.map p' r' h) ≫ₐ (iso hr).inv ≫ₐ
        L.map (S.read.map r s k) ≫ₐ (iso hs).hom

def Post.Level {B : Bridge M N} {S : Desk M D ι} {T : Desk N D κ}
    (P : Post B S T) : Prop :=
  P.L.Scales 1 ∧ P.R.Scales 1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
