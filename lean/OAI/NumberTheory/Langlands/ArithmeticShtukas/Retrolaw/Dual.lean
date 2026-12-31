module

public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.CocycleCalculus
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-! Transposing labels by event complement. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

namespace ArithmeticShtukas.Retrolaw

open MeasureTheory.Langlands

open Meter WireSys

/-- A label on the opposite wire system, with the same measure. -/
def turnLabel (m : S.Label X A) : S.op.Label X.op A :=
  Meter.ofCell (fun s => S.toOp X (m.cell sᶜ)) m.measure
    (by simp)
    (by simp)
    (fun hs ht => by rw [Set.compl_inter, m.cell_union hs.compl ht.compl, toOp_sup])
    (fun hs ht => by rw [Set.compl_union, m.cell_inter hs.compl ht.compl, toOp_inf])
    (fun {s} hs => by
      have h := (rk_sup_add_rk_inf (m.cell s) (m.cell sᶜ)).symm
      rw [← m.cell_union hs hs.compl, ← m.cell_inter hs hs.compl,
        Set.union_compl_self, Set.inter_compl_self, cell_empty, cell_univ] at h
      rw [m.measure_apply hs, rk_toOp, ← toOp_top, rk_toOp]
      congr 1
      linarith)

theorem turn_cell (m : S.Label X A) {s : Set A} (hs : MeasurableSet s) :
    (turnLabel m).cell s = S.toOp _ (m.cell sᶜ) :=
  cell_ofCell hs

theorem turn_injective :
    Function.Injective (turnLabel : S.Label X A → _) :=
  fun {_ _} e => Meter.ext fun s hs => by
    replace e := congrArg (fun m => m.cell sᶜ) e
    rw [turn_cell _ hs.compl, turn_cell _ hs.compl, compl_compl] at e
    exact (S.toOp X).injective e

set_option backward.isDefEq.respectTransparency.types false in
theorem turn_surjective :
    Function.Surjective (turnLabel : S.Label X A → _) := by
  intro m
  let v : S.op.op.Label X.op.op A := turnLabel m
  refine ⟨(S.opOp.inv S.surjective_opOp).label (X := X) v, ?_⟩
  refine Meter.ext (fun s hs => ?_)
  rw [turn_cell _ hs]
  change S.toOp X ((S.opOp.inv S.surjective_opOp) (X := X) ((turnLabel m).cell sᶜ)) = _
  rw [turn_cell _ hs.compl, compl_compl]
  exact S.opOp.inv_app (X := X) S.surjective_opOp (m.cell s)

theorem turn_map (m : S.Label X A) (f : A → B) (hf : Measurable f) :
    turnLabel (m.map f hf) = (turnLabel m).map f hf :=
  Meter.ext fun s hs => by
    rw [turn_cell _ hs, cell_map _ hs.compl, cell_map _ hs, turn_cell _ (hf hs)]; rfl

theorem turn_cyl (m : S.Label X A) (Y : C) :
    turnLabel (m.cyl Y) = (turnLabel m).cyl Y.op :=
  Meter.ext fun s hs => by
    rw [turn_cell _ hs]
    exact (S.toOp_cyl _ Y).trans (congrArg _ (turn_cell m hs).symm)

theorem turn_lcyl (m : S.Label Y A) (X : C) :
    turnLabel (m.lcyl X) = (turnLabel m).lcyl X.op :=
  Meter.ext fun s hs => by
    rw [turn_cell _ hs]
    exact (S.toOp_lcyl X _).trans (congrArg _ (turn_cell m hs).symm)

theorem turn_iso (m : S.Label X A) (e : IsoA X Y) :
    turnLabel (m.iso e) = (turnLabel m).iso e.symm.op :=
  Meter.ext fun s hs => by
    rw [turn_cell _ hs]
    change S.toOp Y (S.map e.hom _) = S.op.map e.inv.op ((turnLabel m).cell s)
    rw [turn_cell _ hs, S.map_hom]
    rfl

theorem turn_cyl12 (m : S.Label (X ⊗ₒ Y) A) (Z : C) :
    turnLabel (m.cyl12 Z) =
      (turnLabel m).cyl12 (X := X.op) (Y := Y.op) Z.op := by
  rw [cyl12_eq, turn_iso, turn_cyl]
  exact (cyl12_eq (X := X.op) (Y := Y.op) (turnLabel m) _).symm

theorem turn_cyl13 (m : S.Label (X ⊗ₒ Y) A) (Z : C) :
    turnLabel (m.cyl13 Z) =
      (turnLabel m).cyl13 (X := X.op) (Z := Y.op) Z.op := by
  rw [cyl13_eq, turn_iso, turn_cyl12]
  exact (cyl13_eq (X := X.op) (Y := Y.op) (turnLabel m) _).symm

private theorem turn_read {p : S.Label X A} {m : S.Label X B} {f : A → B}
    (h : p.Read m f) : (turnLabel p).Read (turnLabel m) f :=
  ⟨h.measurable, (turn_map p f h.measurable).symm.trans (congrArg turnLabel h.map_eq)⟩

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

theorem turn_hasMul {x y z : S.Label X G} (h : x.HasMul y z) :
    (turnLabel x).HasMul (turnLabel y) (turnLabel z) := by
  have u := read_fst (x.prod y)
  have v := read_snd (x.prod y)
  rw [h.joint.fst_prod] at u
  rw [h.joint.snd_prod] at v
  have w := u.mul v
  rw [h.eq] at w
  exact (turn_read u).hasMul (turn_read v) (turn_read w) (Filter.Eventually.of_forall fun _ => rfl)

theorem turn_isCocycle {p : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X p) :
    S.op.IsCocycle X.op (turnLabel p) := by
  have ht := turn_hasMul h.triangle
  rw [turn_cyl12, turn_cyl13, turn_lcyl] at ht
  exact ⟨by rw [mass_op]; exact h.pos, ht⟩

theorem turn_edge [S.Complete] [S.Independent] [MeasurableInv G] [StandardBorelSpace G]
    (u : S.Label X G) :
    turnLabel u.edge = (turnLabel u).edge := by
  have h := turn_hasMul (u.hasMul_cross u)
  have inv : turnLabel (u.lcyl X)⁻¹ = (turnLabel (u.lcyl X))⁻¹ :=
    turn_map _ _ measurable_inv
  rw [inv, turn_lcyl, turn_cyl] at h
  exact h.eq.symm

attribute [local instance 90] polishSpace_of_lc

theorem allSplit_of_op [S.Complete] [S.Independent] (h : S.op.AllSplit) :
    S.AllSplit := by
  intro H _ _ _ _ _ X p hp
  obtain ⟨v,hv⟩ := h H X.op _ (turn_isCocycle hp)
  obtain ⟨u,rfl⟩ := turn_surjective v
  exact ⟨u, turn_injective (hv.trans (turn_edge u).symm)⟩

end ArithmeticShtukas.Retrolaw
end OAI.NumberTheory.Langlands
