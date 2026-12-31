module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.TensorTransformations

/-!
# Arithmetic extensions from wire embeddings

Suppose a test category can represent every bundle of the source arithmetic, and
has also a realization in the target arithmetic. Then a wire embedding preserving
degrees of rational cuts suffices to construct the arithmetic map. Its strength
can also be tested on these representatives.

API. Closure `.WireLiftClosure`, `wireLiftAPI`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {C : Ac.{0}} [Tensor C] {R S : Arith} {F : TFun C R.B} {G : TFun C S.B}

/-- A map and a tensor natural isomorphism identifying its action with the prescribed
realization, together inducing the prescribed wire embedding. -/
structure WireLift (e : (R.wireOver F).Emb (S.wireOver G)) where
  m : Map R S
  cmp : TI (F.seq m.bundleT) G
  app_eq {X} (p : (R.wireOver F).pred X) :
    e p = (S.gen.iso (cmp.app X)).hom.push (m.g.sub p)

class WireLiftAPI : Prop where
  lift {C : Ac.{0}} [Tensor C] {R S : Arith} [Trimmed R]
      (F : TFun C R.B) (G : TFun C S.B) (e : (R.wireOver F).Emb (S.wireOver G))
      (hF : F.EssSurj)
      (hd : ∀ {X} (p : (R.wireOver F).pred X), Bundle.d (F X) p ≠ ⊥ →
        Bundle.d (G X) (e p) = Bundle.d (F X) p) :
      Nonempty (WireLift e)

  strong_iff {C : Ac.{0}} [Tensor C] {R S : Arith} {F : TFun C R.B} {G : TFun C S.B}
      {e : (R.wireOver F).Emb (S.wireOver G)}
      (s : WireLift e) (hF : F.EssSurj) :
      s.m.Strong ↔ ∀ X J t,
        Bundle.tiltSup (G X) (List.map (fun p => (p.1, e (X := X) p.2)) J) t =
          Bundle.tiltSup (F X) J t
  zero_iff {C : Ac.{0}} [Tensor C] {R S : Arith} {F : TFun C R.B} {G : TFun C S.B}
      {e : (R.wireOver F).Emb (S.wireOver G)}
      (s : WireLift e) (hF : F.EssSurj) :
      (∀ A t, (s.m.bundle A).tiltSup [] t = A.tiltSup [] t) ↔
        ∀ X t, Bundle.tiltSup (G X) [] t = Bundle.tiltSup (F X) [] t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
