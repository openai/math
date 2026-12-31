module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat.Unary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Landing
public import OAI.NumberTheory.Langlands.WireSys.Model

/-! Shed the restriction to based generic. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat

open ArithmeticIntersections FundamentalCurve Arith Corner
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {m : T.unary.Model} (g : OldSeat m)

@[instance_reducible]
def shed : WireSquare g.base.wireGen (oldGen B.R) where
  emb := B.R.unbase.gT
  iso := {
    app X := .refl _
    natural {X Y} f := by exact (Mor.seq_aid (B.R.nGen.map f)).trans (Mor.aid_seq _).symm
    mul X Y := by
      change ((aid _ ≫ₐ aid _ ≫ₐ B.R.nGen.map (aid (X ⊗ₒ Y) ≫ₐ aid _)) ≫ₐ aid _) =
        aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ B.R.nGen.map (aid (X ⊗ₒ Y))
      simp
    unit := by
      change ((aid _ ≫ₐ aid _ ≫ₐ B.R.nGen.map (aid (tUnit _) ≫ₐ aid _)) ≫ₐ aid _) =
        aid _ ≫ₐ B.R.nGen.map (aid (tUnit _))
      simp
  }
  scales := advance_generic _

theorem shed_cut {X} (p : Sb (g.base.wireGen X)) :
    g.shed.cut p = B.R.unbase.g.sub p := by
  rw [WireSquare.cut_apply]
  exact Mor.aid_push _

theorem shed_surj : g.shed.cut.Surjective := by
  intro X p
  obtain ⟨q,h⟩ := unbase_subG (g.base.wireGen X) p
  exact ⟨q,(g.shed_cut _).trans h⟩

def dress : B.R.wires.Emb g.base.wireGen.wireSys :=
  g.shed.cut.inv g.shed_surj

@[simp] theorem shed_dress {X} (p : B.R.wires.pred X) :
    g.shed.cut (g.dress p) = p := by
  unfold dress
  simp

theorem dress_compat {X} (p : T.unary.pred X) :
    g.dress (T.D.sub.incl p) =
      (g.base.top g.base_scales).low.cut (m.cut p) := by
  apply g.shed.cut.injective
  rw [shed_dress, shed_cut, WireSquare.cut_apply, ← g.compat]
  erw [B.R.unbase.exactG.sub_push, based_sub g.basedAt, WireSys.Emb.comp_app,
    WireSquare.cut_apply]
  rfl

private theorem d_eq {R : Arith} {A A' : R.Bundle} (h : A = A') {q : A.Cut} {q' : A'.Cut}
    (e : HEq q q') : A.d q = A'.d q' := by cases h; cases e; rfl

theorem d_dress {X} (p : B.R.wires.pred X) :
    (g.base.bund X).d (g.dress p) = B.R.wireDeg p := by
  erw [← unbase_slice.cutExact, ← g.shed_cut, g.shed_dress]
  exact d_eq (based_bundle g.basedAt _) HEq.rfl

variable {g}
    {S : Arith} [S.NeutralTensor] {E : Ac.{0}} [Tensor E] [Abel E]
    [Measured E] [TensorMeasured E]
    [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {a : Map B.R.based S} {ha : a.Strong} {w : TFun S.G E}
    (k : g.base.Landing ha w U)

def rotor :
    WireSys.UL U (fun _ => B.R.wires) (g.base.dest ha w).wireSys :=
  k.ul.preIso (fun _ => g.dress) (fun _ => g.shed.cut.inv_surjective _)

theorem rotor_cls {X} (p : I → T.unary.pred X) :
    (rotor k).cls (fun i => T.D.sub.incl (p i)) =
    (k.u g.base_scales).cut ((m.diagonalUL U).cls p) := by
  change k.via.cut ((U.rankedDiagWireUL g.base.wireGen).cls
    (fun i => g.dress (T.D.sub.incl (p i)))) =
    (k.u g.base_scales).cut ((U.rankedDiagWireUL m.wire).cls (fun i => m.cut (p i)))
  rw [k.u_cut]
  simp_rw [dress_compat]

open scoped Topology in
theorem rotor_mild (h : k.Mild) {X} (p : I → B.R.wires.pred X)
    (hp : Filter.Tendsto (fun i => B.R.wireDeg (p i)) U.f (𝓝 0)) :
    Landing.Caught ((rotor k).cls p) :=
  h (fun i => g.dress (p i)) (hp.congr (fun i => (g.d_dress (p i)).symm))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat
