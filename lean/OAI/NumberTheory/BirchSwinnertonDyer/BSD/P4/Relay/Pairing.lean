module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RelayClip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Reports
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# From cube cochains to a paired complex

`pair` assembles our perturbation of the basic pairing; `pairProj` is
the chain projection (onto residuals) from cube cochains to the associated
complex.

A useful property strengthens the observation that the section can be
read off locally on the initial face:

`factor`: Any chain map on cube cochains given by active formulas
on these initial faces factors **on the nose** through `pairProj`,
by precomposing the formulas by the local section.

This is because the chain map property on codimension-one inputs forces
the formula in each degree to kill the boundaries in that layer, i.e. to
read through the layer projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Relay
open SharedCat P3.Paired

/-- Cellular complex shape on ordinary faces, degree = count, including empty face. -/
abbrev cell := cube ℕ

lemma deg_initial {n : ℤ} (h : 0 ≤ n) : cell.deg (initial n) = n := by
  rw [cell, cube_deg, initial_card, Int.toNat_of_nonneg h]

lemma inc_initial {n : ℤ} (h : 0 ≤ n) :
    cell.inc (initial n) (initial (n+1)) = 1 := by
  let e := Recipe.adds n h
  have : (initial n).filter (n.toNat < ·) = ∅ := by
    ext; simp; omega
  rw [← e.insert_eq, cell, cube_inc_insert e.notMem, this, Finset.card_empty, pow_zero]


namespace Packet

variable {C : Type*} [Category* C] [Preadditive C]
variable (R : Packet C) (s : Scale)

/-- The paired complex, padding with basic pairs on complements of residuals. -/
@[instance_reducible] def pair (h : R.FitsRange s) : Pair C ℤ where
  R := R.lane
  blocks := R.blocks s
  isDiff := (R.blockLaws h).isDiff

@[instance_reducible] def residualMap (h : R.FitsRange s) : R.pair s h ⟶ R.pair s h where
  f := R.residual
  comm := (R.blockLaws h).residual_inter

@[instance_reducible] def pairMap {R R' : Packet C}
    (h : R.FitsRange s) (h' : R'.FitsRange s) (m : R.Map R') :
    R.pair s h ⟶ R'.pair s h' where
  f n := m.f (initial n)
  comm := m.inter s

variable [cell.HasCochain C] (h : R.FitsRange s) (d : R.Driver) (S : Sums R.lane)

private lemma proj_comm (n : ℤ) :
    cell.π d.diagram n (initial n) ≫ R.q s S n ≫
        ((R.pair s h).complex' S).d n (n+1) =
    (cell.cochain d.diagram).d n (n+1) ≫
      cell.π d.diagram (n+1) (initial (n+1)) ≫ R.q s S (n+1) := by
  by_cases hn : 0 ≤ n
  · rw [Pair.complex'_d]
    have b := R.blockLaws h
    change _ ≫ _ ≫ (R.blocks s).d S n = _
    rw [← b.q_chain S _ hn]
    symm
    rw [← Category.assoc, cell.d_π, Cell.δ, Preadditive.sum_comp,
      Finset.sum_eq_single (initial n)]
    · let e := Recipe.adds n hn
      rw [cell.edge_of_le _ e.subset, inc_initial hn, one_smul, Category.assoc,
        ← R.unit_q s S (n+1)]
      change _ ≫ d.diagram.map e.hom ≫ _ = _
      rw [d.map_edge_assoc, R.unit_q]
    · intro I hI ne
      obtain ⟨j,hj,eq⟩ := (cube_inc_ne_zero _ _).mp (cell.mem_faces.mp hI)
      have e : Adds j I (initial (n+1)) := eq ▸ Adds.of_notMem hj
      have lt : (j : ℤ) < n+1-1 := by
        have := mem_initial.mp e.mem
        by_contra nope
        obtain rfl : j = n.toNat := by omega
        exact ne (e.src_unique (Recipe.adds n hn))
      rw [cell.edge_of_le _ e.subset, Category.assoc, Preadditive.zsmul_comp,
          ← R.unit_q s S (n+1)]
      rw [d.map_edge_assoc e, b.ins_q S e lt, smul_zero, comp_zero]
    · intro nope
      exact (nope (cell.mem_faces.mpr ((inc_initial hn).symm ▸ one_ne_zero))).elim
  rw [R.q_eq_zero s S (n := n) (by omega), R.q_eq_zero s S (n := n+1) (by omega)]
  simp

/-- Chain projection from cube (onto the residual part). -/
def pairProj : cell.cochain d.diagram ⟶ (R.pair s h).complex' S :=
  CochainComplex.ofHom (fun n => cell.π d.diagram n (initial n) ≫ R.q s S n)
    (fun n => by rw [Category.assoc, proj_comm R s h])

lemma pairProj_f (n : ℤ) :
    (R.pairProj s h d S).f n =
    cell.π d.diagram n (initial n) ≫ R.q s S n := rfl

/-- Any equation out of the residuals can be tested on the image of
the projection. -/
lemma pairProj_epi (n : ℤ) {T : C} (f g : (S n).pt ⟶ T)
    (eq : (R.pairProj s h d S).f n ≫ f = (R.pairProj s h d S).f n ≫ g) :
    R.both S n ≫ f = R.both S n ≫ g := by
  rw [pairProj_f, Category.assoc, Category.assoc] at eq
  rw [← (R.blockLaws h).sec_q, Category.assoc, Category.assoc]
  congr 1
  rcases le_total n 0 with hn|hn
  · rw [R.q_eq_zero s S hn, zero_comp, zero_comp]
  simpa only [cell.ι_π_assoc _ (deg_initial hn), Category.id_comp] using
    congrArg (cell.ι d.diagram n (initial n) ≫ ·) eq


@[reassoc] lemma pairProj_naturality {R R' : Packet C}
    (h : R.FitsRange s) (h' : R'.FitsRange s) (d : R.Driver) (d' : R'.Driver)
    (S : Sums R.lane) (S' : Sums R'.lane) (m : R.Map R') (a : d.diagram ⟶ d'.diagram)
    (eq : ∀ n, a.app (initial n) = m.f (initial n)) :
    R.pairProj s h d S ≫ Pair.complexMap' S S' (pairMap s h h' m) =
    cell.cochainMap a ≫ R'.pairProj s h' d' S' := by
  ext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Pair.complexMap'_f,
    pairProj_f, pairProj_f, cell.cochainMap_π_assoc, eq, Category.assoc, ← m.q_f s S S']
  rfl

/-- Chain maps given by local, active formulas. -/
structure Local (d : R.Driver) {T : CochainComplex C ℤ}
    (φ : cell.cochain d.diagram ⟶ T) (B : ∀ n, R.lane n ⟶ T.X n) : Prop where
  unit (n) : R.unit (initial n) ≫ B n = B n
  read (n) : cell.π d.diagram n (initial n) ≫ B n = φ.f n

namespace Local

variable {R d} {T : CochainComplex C ℤ} {φ : cell.cochain d.diagram ⟶ T}
    {B : ∀ n, R.lane n ⟶ T.X n} (b : R.Local d φ B)
include b


lemma ins_comp_zero {n : ℤ} {I j} (e : Adds j I (initial n)) (hj : (j : ℤ) < n-1) :
    R.ins e ≫ B n = 0 := by
  have hi : cell.deg I = n - 1 := by
    have := e.card_eq
    rw [initial_card] at this
    change (I.card : ℤ) = _
    omega
  have ne : I ≠ initial (n-1) := by
    rintro rfl
    exact e.notMem (mem_initial.mpr hj)
  have hd : cell.edge d.diagram I (initial n) ≫ B n = 0 := by
    rw [← cell.ι_d_π d.diagram hi _ (sub_add_cancel n 1), Category.assoc,
      Category.assoc, b.read, ← φ.comm, ← b.read, Category.assoc,
      cell.ι_π_ne_assoc _ _ ne, zero_comp]
  rw [cell.edge_of_le _ e.subset, Preadditive.zsmul_comp, ← b.unit,
    d.map_edge_assoc e] at hd
  have sign : cell.inc I (initial n) * cell.inc I (initial n) = 1 := by
    rw [cell, cube_inc, ← e.insert_eq, Cube.inc_insert _ _ e.notMem, Cube.sign,
      ← mul_pow, neg_mul_neg, one_mul, one_pow]
  simpa only [← mul_smul, sign, one_smul, smul_zero] using
    congrArg (cell.inc I (initial n) • ·) hd

include h

lemma q_sec_comp (n : ℤ) :
    R.q s S n ≫ R.sec s S n ≫ B n = B n := by
  have laws := R.blockLaws h
  rw [laws.q_sec_assoc]
  exact laws.latch_universal _ (b.unit _) (fun e => b.ins_comp_zero e)

lemma proj_sec_comp (n : ℤ) :
    (R.pairProj s h d S).f n ≫ R.sec s S n ≫ B n = φ.f n := by
  rw [pairProj_f, Category.assoc, b.q_sec_comp s h, b.read]


lemma sec_comp_chain (n : ℤ) :
    (R.sec s S n ≫ B n) ≫ T.d n (n+1) =
      (R.blocks s).d S n ≫ R.sec s S (n+1) ≫ B (n+1) := by
  let p := R.pairProj s h d S
  have bp := b.proj_sec_comp s h S
  have comm : p.f n ≫ (R.blocks s).d S n =
      (cell.cochain d.diagram).d n (n+1) ≫ p.f (n+1) := by
    simpa only [Pair.complex'_d] using! p.comm n (n+1)
  have eq :
      p.f n ≫ (R.sec s S n ≫ B n) ≫ T.d n (n+1) =
      p.f n ≫ (R.blocks s).d S n ≫ R.sec s S (n+1) ≫ B (n+1) := by
    rw [← Category.assoc, bp, φ.comm, ← Category.assoc (p.f n),
        comm, Category.assoc, bp]
  have z := R.pairProj_epi s h d S n _ _ eq
  have laws := R.blockLaws h
  have bi : R.both S n ≫ (R.blocks s).d S n =
      (R.blocks s).d S n ≫ R.both S (n+1) :=
    laws.residual_inter.d ..
  rwa [Category.assoc, laws.both_sec_assoc, ← Category.assoc (R.both S n),
      bi, Category.assoc, laws.both_sec_assoc, ← Category.assoc] at z


/-- Factor a local map through the paired complex. -/
def factor (b : R.Local d φ B) : (R.pair s h).complex' S ⟶ T :=
  CochainComplex.ofHom (fun n => R.sec s S n ≫ B n)
    (fun n => by rw [Pair.complex'_d]; exact b.sec_comp_chain s h S n)

lemma factor_f (n : ℤ) : (b.factor s h S).f n = R.sec s S n ≫ B n := rfl

@[reassoc] lemma pairProj_factor : R.pairProj s h d S ≫ b.factor s h S = φ := by
  ext n
  exact b.proj_sec_comp ..

end Local
end Packet
end BSD.P4.Relay

end OAI.NumberTheory.BirchSwinnertonDyer
