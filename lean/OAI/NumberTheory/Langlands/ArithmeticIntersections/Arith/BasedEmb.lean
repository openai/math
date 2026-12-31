module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
public import OAI.NumberTheory.Langlands.WireSys.PullStrict
public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.TFunAcross

/-!
# Based maps act on predicates

* PP morphisms `cutHom`, `subHom`
* Wire system embeddings `emb`, `embOver`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open WireSys

variable {C D : Ac.{0}} {R S : Arith}

namespace BasedAddMap

variable {F : AF C R.B} {G : AF C S.B} (m : BasedAddMap F G)

/-- PP morphism on generic cuts. -/
@[instance_reducible]
def cutHom : (F.seq R.gen).pp.Hom (G.seq S.gen).pp :=
  m.gAI.across m.exactG

/-- PP morphism on integral subobjects. -/
@[instance_reducible]
def subHom : (F.seq R.obj).pp.Hom (G.seq S.obj).pp :=
  m.cAI.across m.exactC

theorem cutHom_app {X : C} (p : (F.bundle X).Cut) : m.cutHom p = m.cut p := rfl

theorem subHom_app {X : C} (p : Sb (F.bundle X).obj) : m.subHom p = m.sub p := rfl

theorem rank_cut {X : C} (p : (F.bundle X).Cut) :
    S.rank (m.cut p).obj = S.rank (m.g p.obj) :=
  m.gAI.len_across m.exactG p

end BasedAddMap

variable [Tensor C] [Tensor D]

theorem wireOver_seq (R : Arith) (i : TFun C D) (G : TFun D R.B) :
    R.wireOver (i.seq G) = (R.wireOver G).pull i := by
  unfold wireOver TFun.wireSys
  rw [TFun.seq_assoc, pull_seq]

/-- Convert embeddings over a wire functor to embeddings on the source wires. -/
@[instance_reducible]
def embOverToEmb {i : TFun C D} {G : TFun D R.B} {U : WireSys C}
    (e : U.EmbOver i (R.wireOver G)) : U.Emb (R.wireOver (i.seq G)) :=
  (castEmb (R.wireOver_seq i G).symm).comp e.toEmb

/-- Convert embeddings into a composite system to embeddings over a wire functor. -/
@[instance_reducible]
def embToEmbOver {i : TFun C D} {G : TFun D R.B} {U : WireSys C}
    (e : U.Emb (R.wireOver (i.seq G))) : U.EmbOver i (R.wireOver G) :=
  ((castEmb (R.wireOver_seq i G)).comp e).asOver

variable {F : TFun C R.B} {G : TFun C S.B}

theorem BasedTMap.cutHom_compat (m : BasedTMap F G) :
    (R.wireOver F).ten.Compat (S.wireOver G).ten m.cutHom :=
  m.gTI.across_compat m.exactG

/-- Wire embedding of a based tensor map preserving rank. -/
@[instance_reducible]
def BasedTMap.emb (m : BasedTMap F G) (h : ∀ X, S.rank (m.g X) = R.rank X) :
    (R.wireOver F).Emb (S.wireOver G) :=
  m.gTI.wireEmb m.exactG h

/-- Wire embedding of a based map. -/
@[instance_reducible]
def BasedMap.emb (m : BasedMap F G) :
    (R.wireOver F).Emb (S.wireOver G) :=
  m.toBasedTMap.emb m.rank_eq

theorem BasedTMap.emb_app (m : BasedTMap F G) (h : ∀ X, S.rank (m.g X) = R.rank X)
    {X : C} (p : (F.bundle X).Cut) :
    m.emb h p = m.cut p := rfl

theorem BasedMap.emb_app (m : BasedMap F G) {X : C} (p : (F.bundle X).Cut) :
    m.emb p = m.cut p := rfl

section

variable {i : TFun C D} {G : TFun D S.B}

/-- Wire embedding over a functor of a based tensor map preserving rank. -/
@[instance_reducible]
def BasedTMap.embOver (m : BasedTMap F (i.seq G)) (h : ∀ X, S.rank (m.g X) = R.rank X) :
    (R.wireOver F).EmbOver i (S.wireOver G) :=
  embToEmbOver (m.emb h)

/-- Wire embedding over a functor of a based map. -/
@[instance_reducible]
def BasedMap.embOver (m : BasedMap F (i.seq G)) :
    (R.wireOver F).EmbOver i (S.wireOver G) :=
  embToEmbOver m.emb

theorem BasedTMap.embOver_app (m : BasedTMap F (i.seq G))
    (h : ∀ X, S.rank (m.g X) = R.rank X) {X : C} (p : (F.bundle X).Cut) :
    m.embOver h p = m.cut p := rfl

theorem BasedMap.embOver_app (m : BasedMap F (i.seq G))
    {X : C} (p : (F.bundle X).Cut) :
    m.embOver p = m.cut p := rfl

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
