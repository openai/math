module

public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Recognition of the coefficient category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

universe u

open scoped Ac
open WireSys

variable {C D : Ac.{u}} [Tensor C] [Tensor D] {S : WireSys C} {T : WireSys D}

def coalesce {K : Ac.{u}} [Tensor K] (U : WireSys K) (F : TFun C D) (G : TFun D K) :
    ((U.pull G).pull F).Emb (U.pull (F.seq G)) where
  toHom := (Emb.id _).toHom
  app_cyl Y X p :=
    (U.map_seq (G.mul (F X) (F Y)).hom (G.map (F.mul X Y).hom)
      (U.ten.cyl (G (F Y)) p)).symm
  rk_app _ := rfl

/-- Rename a model along a change of wires. -/
@[implicit_reducible]
def rename (F : TFun C D) (hf : ∀ Y, ∃ X, Nonempty (IsoA (F X) Y))
    (e : S.Emb (T.pull F)) (he : e.Surjective) (m : T.Model) : S.Model where
  cat := m.cat
  wire := F.seq m.wire
  dense Z := by
    obtain ⟨Y, P, i, p, hi, hp⟩ := m.dense Z
    obtain ⟨X, ⟨s⟩⟩ := hf Y
    exact ⟨X, P, _, p, hi.seq (m.wire.iso s).inv_monic, hp⟩
  cut := ((coalesce (ofCategory _) F m.wire).comp (m.cut.pull F)).comp e
  surjective := by
    intro X p
    obtain ⟨q, rfl⟩ := m.surjective (X := F X) p
    obtain ⟨s, rfl⟩ := he (X := X) q
    exact ⟨s, rfl⟩

theorem rename_cut (F : TFun C D) (hf : ∀ Y, ∃ X, Nonempty (IsoA (F X) Y))
    (e : S.Emb (T.pull F)) (he : e.Surjective) (m : T.Model) {X : C} (p : S.pred X) :
    (rename F hf e he m).cut p = m.cut (e p) := rfl

variable (F : TFun C.op D) (hf : ∀ Y, ∃ X, Nonempty (IsoA (F X) Y))
variable (e : S.op.Emb (T.pull F)) (he : e.Surjective) (m : T.op.Model)

/-- Given that T.op is a presentation of S via duality F, any model of T.op
is itself a model of S (just name its wires via F). -/
@[implicit_reducible]
def renameDual : S.Model :=
  rename F.op (fun X => by
      obtain ⟨Y, ⟨s⟩⟩ := hf X.unop
      exact ⟨Y.op, ⟨s.symm.op⟩⟩)
    (((T.pullOp F).comp e.op).comp S.opOp)
    (((T.surjective_pullOp F).comp (Emb.surjective_op he)).comp (surjective_opOp S))
    m

theorem renameDual_cut {X : C} (p : S.pred X) :
    (renameDual F hf e he m).cut p =
      m.cut (T.toOp _ (e (S.toOp _ p))) := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
