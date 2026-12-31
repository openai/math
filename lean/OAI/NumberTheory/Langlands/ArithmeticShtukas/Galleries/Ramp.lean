module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Shade
public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Reading a model in the opposite orientation

In particular if a Year uses a model of Y.op, then literally the
opposite category models Y on opposite wires/cuts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open CategoryTheory.Langlands

open scoped Ac
open WireSys
attribute [local instance] measured_op

variable {N : Ac.{0}} [Tensor N] {S : WireSys N}
  (C : Ac.{0}) [Abel C] [Measured C] [Tensor C] [TensorMeasured C]

def reversed : (ofCategory C).op.Emb (ofCategory C.op) where
  app s := Sb.op s
  app_top := Sb.op_bot _
  app_bot := Sb.op_top _
  app_sup := Sb.op_inf
  app_inf := Sb.op_sup
  app_map f s := Sb.op_pull f.unop s
  app_pre f s := Sb.op_push f.unop s
  app_cyl Y X s := (tRight_exact Y.unop).op_sub s
  rk_app {X} s := by
    change (len C.op).sb (Sb.op s) = (ofCategory C).mass X.unop - _
    rw [mass_ofCategory]
    exact len_sb_op _

private theorem shape {D : Ac} [Abel D] {T U Z : D} {i : Mor T Z} {p : Mor U Z}
    (hi : i.Epic) (hp : p.Monic) :
    ∃ (V : D) (f : Mor V T) (g : Mor V U), f.Monic ∧ g.Epic := by
  let s := i.pull p.range
  have he : (s.incl ≫ₐ i).range = p.range := by
    rw [Mor.range_seq, Sb.range_incl, hi.push_pull]
  obtain ⟨g,hg⟩ := hp.exists_lift _ he.le
  refine ⟨_,_,g,s.incl_monic, Mor.epic_iff_range.mpr (hp.push_injective ?_)⟩
  rw [← Mor.range_seq, hg, he, Mor.push_top]

/-- Model in the opposite orientation of a wire system. -/
@[implicit_reducible]
def ramp (m : S.op.Model) : S.Model where
  cat := m.cat.op
  wire := m.wire.op
  dense X := by
    obtain ⟨Y,Z,i,p,hi,hp⟩ := m.dense X.unop
    exact ⟨Y.unop, shape (i.epic_op.mpr hi) (p.monic_op.mpr hp)⟩
  cut := ((reversed m.cat).pull m.wire.op).comp (((ofCategory m.cat).pullOp m.wire).comp
    (m.cut.op.comp S.opOp))
  surjective := by
    intro X s
    obtain ⟨x,h⟩ := m.surjective (X := X.op) (Sb.unop s)
    refine ⟨x, (congrArg Sb.op h).trans (Sb.op_unop _)⟩

theorem ramp_cut (m : S.op.Model) {X : N} (x : S.pred X) :
    (ramp m).cut x = Sb.op (m.cut (S.toOp _ x)) := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
