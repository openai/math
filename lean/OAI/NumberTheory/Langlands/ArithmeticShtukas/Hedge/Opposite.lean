module

public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Generate

/-!
# Reversing a spawned system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac

open WireSys

variable {C : Ac} [Tensor C] (S : WireSys C) {X Y Z : C}

lemma toOp_cyl12 (p : S.pred (X ⊗ₒ Y)) (Z : C) :
    S.toOp _ (S.ten.cyl12 Z p) = S.op.ten.cyl12 (X := X.op) (Y := Y.op)
      Z.op (S.toOp (X ⊗ₒ Y) p) :=
  congrArg (S.toOp _) (S.map_hom (tAssoc X Y Z) _)

lemma toOp_cyl13 (p : S.pred (X ⊗ₒ Z)) (Y : C) :
    S.toOp _ (S.ten.cyl13 Y p) = S.op.ten.cyl13 (X := X.op) (Z := Z.op)
      Y.op (S.toOp (X ⊗ₒ Z) p) := by
  unfold TensorPP.cyl13
  rw [← toOp_cyl12]
  exact congrArg (S.toOp _) (S.map_hom ((IsoA.refl X).tensor (tBraid Z Y)) _)

lemma replicaDist_toOp (p : S.pred (X ⊗ₒ Y)) (q : S.pred (X ⊗ₒ Z)) :
    S.op.replicaDist (X := X.op) (Y := Y.op) (Z := Z.op)
      (S.toOp (X ⊗ₒ Y) p) (S.toOp (X ⊗ₒ Z) q) = S.replicaDist p q := by
  unfold WireSys.replicaDist
  rw [← toOp_cyl12, ← toOp_cyl13]
  exact S.dist_toOp _ _

lemma op_attained [S.Attained] : S.op.Attained where
  descend := by
    intro X Y h p
    obtain ⟨p, rfl⟩ := (S.toOp (X.unop ⊗ₒ Y.unop)).surjective p
    obtain ⟨x, hx⟩ := S.descend (by rwa [← S.mass_op]) p
    refine ⟨S.toOp _ x, ?_⟩
    change dist (S.toOp _ (S.ten.cyl Y.unop x)) _ * S.op.mass Y.unop.op ≤ _
    rw [mass_op, dist_toOp]
    exact hx.trans_eq (replicaDist_toOp S p p).symm

variable {S} {A : WireSys C} {J : Type*} {ax : J → A.Emb S}

def unwrap (V : S.op.Sub) : S.Sub where
  mem p := V.mem (S.toOp _ p)
  top := V.bot
  bot := V.top
  sup := V.inf
  inf := V.sup
  map f := V.pre f.op
  pre f := V.map f.op
  cyl Y := V.cyl Y.op

lemma unwrap_closed {V : S.op.Sub} (h : V.AttainClosed) : (unwrap V).AttainClosed := by
  intro X p hp
  apply h
  intro ε pos
  obtain ⟨Y, q, m, v, d⟩ := hp ε pos
  refine ⟨Y.op, S.toOp _ q, (S.mass_op _).symm ▸ m, v, ?_⟩
  rw [mass_op]
  exact (S.dist_toOp (S.ten.cyl Y p) q).trans_lt d

lemma Spawns.op (h : Spawns ax) : Spawns (fun j => (ax j).op) := by
  intro V hv v X p
  exact h (unwrap V) (unwrap_closed hv) (fun j _ q => v j (A.toOp _ q))
    ((S.toOp X.unop).symm p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
