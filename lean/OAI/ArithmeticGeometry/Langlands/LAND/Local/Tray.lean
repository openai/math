module

public import OAI.NumberTheory.Langlands.RepeatBasic
public import OAI.NumberTheory.Langlands.LMSRegular
public import OAI.NumberTheory.Langlands.BiproData
public import OAI.NumberTheory.Langlands.BiproData.BiproBuild
public import OAI.CategoryTheory.Langlands.TensorUnitCoherence
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.FiniteArrowSums
public import OAI.NumberTheory.Langlands.AcReassociation
public import OAI.NumberTheory.Langlands.LMS.Basic

/-! # From repetition to columns with cells -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open scoped Ac

open Row

variable {C : Ac.{0}} [Tensor C] [Rows C]

/-- Specified row as copies of a cell row. -/
structure Tray (X : Row C) (I : Type) where
  cell : Row C
  leg : I → Mor cell.obj X.obj
  proj : I → Mor X.obj cell.obj
  diag : ∀ i, leg i ≫ₐ proj i = aid _
  off : ∀ {i j}, i ≠ j → leg i ≫ₐ proj j = 0
  ext_out : ∀ {Y} {f g : Mor X.obj Y}, (∀ i, leg i ≫ₐ f = leg i ≫ₐ g) → f = g

namespace Tray

open CategoryTheory.Langlands

variable {X A : Row C} {I : Type} (T : Tray X I)

@[instance_reducible] def ofData (cell : Row C) (p : BiproData (fun _ : I => cell.obj))
    {g} (h : Rows.Active g p.obj) : Tray ⟨_, g, h⟩ I :=
  ⟨cell, p.incl, p.proj, p.diag, p.off, p.ext_out⟩

@[instance_reducible] def data : BiproData (fun _ : I => T.cell.obj) :=
  ⟨_, T.leg, T.proj, T.diag, T.off, T.ext_out⟩

@[instance_reducible] def replace (Y : Row C) (e : Y.Iso T.cell) : Tray X I :=
  ofData Y (T.data.replace fun _ => e.toIsoA) X.active

variable [Finite I]

@[instance_reducible] def pad (A : Row C) : Tray (A * X) I :=
  ofData (A * T.cell) ((tLeft A.obj).mapBipro T.data) (A * X).active

lemma pad_leg (A : Row C) (i : I) : (T.pad A).leg i = A.obj ◁ₐ T.leg i := rfl

variable [Nonempty I]

lemma inc_right_ext (A : Row C) (Z : C) {D : C} {f g : Mor ((A.reps I).obj ⊗ₒ Z) D}
    (h : ∀ i, A.inc i ▷ₐ Z ≫ₐ f = A.inc i ▷ₐ Z ≫ₐ g) : f = g :=
  ((tRight Z).mapBipro (A.repData I)).ext_out h

variable [Rows.Regular C]

def pour (A : Row C) : (A.reps I * T.cell).Iso (A * X) :=
  ⟨((tRight T.cell.obj).mapBipro (A.repData I)).iso.trans (T.pad A).data.iso.symm,
    Row.same _ _⟩

lemma inc_pour (A : Row C) (i : I) :
    A.inc i ▷ₐ T.cell.obj ≫ₐ (T.pour A).hom = A.obj ◁ₐ T.leg i := by
  let d := (tRight T.cell.obj).mapBipro (A.repData I)
  change d.incl i ≫ₐ d.iso.hom ≫ₐ _ = _
  rw [← Mor.seq_assoc, d.incl_iso_hom]
  exact (T.pad A).data.incl_iso_inv i

private def fill : (((1 : Row C).reps I) * T.cell).Iso X :=
  (T.pour 1).trans (.oneMul X)

private lemma inc_fill (i : I) :
    (1 : Row C).inc i ▷ₐ T.cell.obj ≫ₐ T.fill.hom =
      (tLUnit T.cell.obj).hom ≫ₐ T.leg i := by
  change _ ≫ₐ (T.pour 1).hom ≫ₐ (tLUnit X.obj).hom = _
  rw [← Mor.seq_assoc, T.inc_pour]
  exact tLUnit_nat _

private def rip (A : Row C) (I : Type) [Finite I] [Nonempty I] :
    (A * (1 : Row C).reps I).Iso (A.reps I) :=
  (Row.Iso.mulComm ..).trans (A.repsMul I)

omit [Rows.Regular C] in
private lemma inc_rip (A : Row C) (i : I) :
    A.obj ◁ₐ (1 : Row C).inc i ≫ₐ (rip A I).hom =
      (tRUnit A.obj).hom ≫ₐ A.inc i := by
  have h : (tLUnit A.obj).hom ≫ₐ A.inc i =
      (1 : Row C).inc i ▷ₐ A.obj ≫ₐ (A.repsMul I).hom := by
    rw [← Mor.seq_aid (A.inc i), ← (A.repsMul I).toIsoA.inv_hom,
      raₐ% inc_mul_inv, IsoA.hom_inv_seq]
  change _ ≫ₐ (tBraid ..).hom ≫ₐ (A.repsMul I).hom = _
  rw [raₐ% tBraid_nat, ← h]
  erw [raₐ% tBraid_tLUnit]

private lemma fill_pour (A : Row C) :
    ((rip A I).mul (.refl T.cell)).trans (T.pour A) =
      (Row.Iso.mulAssoc ..).trans ((Row.Iso.refl A).mul T.fill) := by
  apply Row.Iso.ext
  let d := (tLeft A.obj).mapBipro ((1 : Row C).repData I)
  refine ((tRight T.cell.obj).mapBipro d).ext_out fun i => ?_
  change (A.obj ◁ₐ (1 : Row C).inc i) ▷ₐ T.cell.obj ≫ₐ
      (rip A I).hom ▷ₐ T.cell.obj ≫ₐ (T.pour A).hom =
    (A.obj ◁ₐ (1 : Row C).inc i) ▷ₐ T.cell.obj ≫ₐ
      (tAssoc ..).hom ≫ₐ A.obj ◁ₐ T.fill.hom
  rw [← raₐ% wr_seq, inc_rip, raₐ% wr_seq, T.inc_pour, raₐ% tAssoc_nat,
    ← wl_seq, T.inc_fill, wl_seq]
  erw [raₐ% tTriangle]

variable {S : LMS C}

def put (x : S (A.reps I)) : S (A * X) :=
  S.act (T.pour A) (S.mul x 0)

lemma put_rep (x : S A) :
    T.put (S.rep I x) = S.mul x (0 : S X) := by
  have h : S.rep I x = S.act (rip A I) (S.mul x 0) := by
    rw [LMS.rep, rip, S.act_trans, S.act_mulComm]
  rw [h, put, ← S.act_refl (0 : S T.cell), ← S.act_mul,
    ← S.act_trans, T.fill_pour, S.act_trans, S.act_mulAssoc,
    S.mul_zero_zero, S.act_mul, S.act_refl, S.act_zero]

lemma chute (x : S A) {D Z : Row C} (e : D.Iso T.cell)
    (k : (A.reps I * D).Iso Z) (g : (A * X).Iso Z)
    (h : ∀ i, A.inc i ▷ₐ D.obj ≫ₐ k.hom = A.obj ◁ₐ (e.hom ≫ₐ T.leg i) ≫ₐ g.hom) :
    S.act k (S.mul (S.rep I x) 0) = S.act g (S.mul x 0) := by
  have eq : k = ((T.replace D e).pour A).trans g :=
    Row.Iso.ext (inc_right_ext _ _ (fun i => (h i).trans (by
      change _ = _ ≫ₐ ((T.replace D e).pour A).hom ≫ₐ _
      erw [raₐ% inc_pour (T.replace D e) A i]
      rfl)))
  rw [eq, S.act_trans]
  exact congrArg (S.act g) ((T.replace D e).put_rep x)

variable {Y Z : Row C}

/-- Join after a fixed spectator. -/
def arch (A : Row C) (d : (X * Y).Iso Z) : ((A * X) * Y).Iso (A * Z) :=
  (Iso.mulAssoc ..).trans (.mul (.refl _) d)

private def pourMore (A : Row C) (d : (X * Y).Iso Z) :
    (A.reps I * (T.cell * Y)).Iso (A * Z) :=
  (Iso.mulAssoc ..).symm.trans (((T.pour A).mul (.refl _)).trans (arch A d))

private lemma inc_more (d : (X * Y).Iso Z) (i : I) :
    A.inc i ▷ₐ _ ≫ₐ (T.pourMore A d).hom = A.obj ◁ₐ (T.leg i ▷ₐ _ ≫ₐ d.hom) := by
  change A.inc i ▷ₐ (T.cell.obj ⊗ₒ Y.obj) ≫ₐ (tAssoc ..).inv ≫ₐ (T.pour A).hom ▷ₐ _ ≫ₐ
    (tAssoc ..).hom ≫ₐ A.obj ◁ₐ d.hom = A.obj ◁ₐ (T.leg i ▷ₐ Y.obj ≫ₐ d.hom)
  rw [← tMap_aid T.cell.obj Y.obj, raₐ% tAssoc_inv_nat, ← raₐ% wr_seq,
    T.inc_pour, raₐ% tAssoc_nat, IsoA.inv_hom_seq]
  exact (wl_seq ..).symm

variable [QLinear C]
    {J K : Type} [Finite J] [Nonempty J] [Finite K] [Nonempty K]
    (U : Tray Y J) (V : Tray Z K)

lemma put_tile (x : S (A.reps I)) (σ : J × I ≃ K) (d : (X * Y).Iso Z)
    (e : (T.cell * U.cell).Iso V.cell)
    (h : ∀ i j, T.leg i ⊗ₐ U.leg j ≫ₐ d.hom = e.hom ≫ₐ V.leg (σ (j,i))) :
    V.put (S.gate (.ofEquiv σ) (S.tile J x)) =
      S.act (arch A d) (S.mul (T.put x) (0 : S Y)) := by
  let f := (A.repsFlat J I).trans (A.gate (.ofEquiv σ))
  let k := (f.mul (.refl V.cell)).trans (V.pour A)
  have lhs : V.put (S.gate (.ofEquiv σ) (S.tile J x)) =
      S.act k (S.mul (S.rep J x) 0) := by
    simp only [put, LMS.gate, LMS.tile, k, f, S.act_trans, S.act_mul, S.act_zero]
  have rhs : S.act (T.pourMore A d) (S.mul x 0) =
      S.act (arch A d) (S.mul (T.put x) 0) := by
    rw [pourMore, S.act_trans, ← S.mul_zero_zero T.cell Y, ← S.act_mulAssoc,
      S.act_symm_act, S.act_trans, S.act_mul, S.act_zero]
    rfl
  rw [lhs, ← rhs]
  refine (U.pad T.cell).chute x e.symm k (T.pourMore A d) ?_
  intro j
  refine inc_right_ext A V.cell.obj fun i => ?_
  have hf : A.inc i ≫ₐ (A.reps I).inc j ≫ₐ f.hom = A.inc (σ (j,i)) := by
    change _ ≫ₐ _ ≫ₐ (A.repsFlat J I).hom ≫ₐ _ = _
    rw [raₐ% inc_flat, inc_gate_eqv]
  change A.inc i ▷ₐ _ ≫ₐ _ ≫ₐ f.hom ▷ₐ V.cell.obj ≫ₐ (V.pour A).hom =
    A.inc i ▷ₐ _ ≫ₐ (A.reps I).obj ◁ₐ (e.inv ≫ₐ T.cell.obj ◁ₐ U.leg j) ≫ₐ (T.pourMore A d).hom
  rw [← raₐ% wr_seq ((A.reps I).inc j), ← raₐ% wr_seq, hf, V.inc_pour,
    raₐ% wr_seq_wl, ← raₐ% wl_seq_wr]
  erw [T.inc_more d i, ← wl_seq,
    Mor.seq_assoc, raₐ% wl_seq_wr, h, IsoA.inv_hom_seq]

omit [Rows C] [Rows.Regular C] [Nonempty I] in
lemma wsum {W Z : C} (q : I → ℚ) (f : I → Mor W Z) (A : C) :
    A ◁ₐ (∑ᶠ i, q i • f i) = ∑ᶠ i, q i • (A ◁ₐ f i) := by
  change (tLeft A).map _ = _
  rw [AF.map_finsum]
  exact finsum_congr fun i => (tLeft A).map_qsmul _ _

omit [Rows C] [Rows.Regular C] [Nonempty I] in
private lemma wsum' {W Z : C} (q : I → ℚ) (f : I → Mor W Z) (A : C) :
    (∑ᶠ i, q i • f i) ▷ₐ A = ∑ᶠ i, q i • (f i ▷ₐ A) := by
  change (tRight A).map _ = _
  rw [AF.map_finsum]
  exact finsum_congr fun i => (tRight A).map_qsmul _ _

lemma put_gate (x : S (A.reps I)) (g : MatIso I J) (d : X.Iso Y)
    (e : T.cell.Iso U.cell)
    (h : ∀ i, T.leg i ≫ₐ d.hom = e.hom ≫ₐ ∑ᶠ j, g.mat j i • U.leg j) :
    U.put (S.gate g x) = S.act (.mul (.refl _) d) (T.put x) := by
  have eq : ((A.gate g).mul e).trans (U.pour A) =
      (T.pour A).trans (.mul (.refl _) d) := by
    apply Iso.ext
    refine inc_right_ext A T.cell.obj fun i => ?_
    change _ ≫ₐ (A.gate g).hom ⊗ₐ e.hom ≫ₐ (U.pour A).hom =
      _ ≫ₐ (T.pour A).hom ≫ₐ A.obj ◁ₐ d.hom
    rw [raₐ% inc_pour, ← wl_seq, h, wl_seq, ← raₐ% tMap_seq, Mor.aid_seq,
      ← raₐ% wl_seq_wr, inc_gate, wsum', Mor.finsum_seq, wsum]
    congr 1
    exact finsum_congr fun j => by rw [Mor.qsmul_seq, U.inc_pour]
  rw [put, put, LMS.gate, ← S.act_zero e, ← S.act_mul, ← S.act_trans, eq, S.act_trans]

end Tray
end OAI.ArithmeticGeometry.Langlands.LAND.Local
