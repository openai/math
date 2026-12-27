module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.HighFill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Deform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Paired cochain complex as a deformation retract, up to padding

The projection `pairProj` has a chain section on the residual cells,
local on the (active) initial faces. This is a homotopy equivalence
even on the padded complex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
open CategoryTheory Preadditive Limits
open SharedCat P3.Paired

variable {C : Type*} [Category* C] [Preadditive C] [cell.HasCochain C]
variable (R : Packet C) (s : Scale) (w : R.FitsRange s) (d : R.Driver) (S : Sums R.lane)

abbrev paired := (R.pair s w).complex' S

/-- Both-lane projection onto residuals. -/
def idempotent : R.paired s w S ⟶ R.paired s w S :=
  Pair.complexMap' S S (R.residualMap s w)

omit [cell.HasCochain C] in
lemma idempotent_f (i : ℤ) : (R.idempotent s w S).f i = R.both S i := rfl

/-- Read active initial face. -/
def read (i : ℤ) : d.source.X i ⟶ R.lane i :=
  cell.π d.diagram i (initial i) ≫ R.unit (initial i)

lemma read_eq {i : ℤ} {T : C} (x : T ⟶ d.source.X i) :
    x ≫ R.read d i = d.low x (initial i) :=
  (Category.assoc ..).symm

lemma pairProj_read (i : ℤ) :
    (R.pairProj s w d S).f i = R.read d i ≫ R.q s S i := by
  rw [pairProj_f, read, Category.assoc, R.unit_q]

variable (E : d.Extra)

lemma fill {i j : ℤ} (e : i+1 = j) {T : C} (x : T ⟶ d.source.X j)
    (hx : x ≫ (R.pairProj s w d S).f j = 0) (hc : x ≫ d.source.d j (j+1) = 0) :
    (x ≫ d.F s E j i e) ≫ d.source.d i j = x ∧
      (x ≫ d.F s E j i e) ≫ R.read d i = 0 := by
  rw [pairProj_read] at hx
  have hz : d.low x (initial j) ≫ R.latch s j = 0 := by
    rw [← (R.blockLaws w).q_sec S, ← R.read_eq d,
      Category.assoc, ← Category.assoc (R.read d j), ← Category.assoc, hx, zero_comp]
  rw [R.read_eq d (x ≫ d.F s E j i e)]
  exact d.F_fills s w E e x hc hz

/-- Tentative graded section. -/
def graded (i : ℤ) : (S i).pt ⟶ d.source.X i :=
  R.sec s S i ≫ cell.ι d.diagram i (initial i)

lemma graded_read (i : ℤ) :
    R.graded s d S i ≫ R.read d i = R.sec s S i := by
  rw [graded, Category.assoc, read]
  rcases le_total 0 i with hi|hi
  · rw [cell.ι_π_assoc _ (deg_initial hi), R.sec_unit]
  · rw [R.sec_eq_zero s S hi, zero_comp]

def deform : Deform (R.pairProj s w d S) (R.idempotent s w S) where
  s := R.graded s d S
  πp i := by rw [pairProj_read, idempotent_f, Category.assoc, (R.blockLaws w).q_both]
  ps i := by rw [graded, idempotent_f, (R.blockLaws w).both_sec_assoc]
  sπ i := by
    rw [pairProj_read, ← Category.assoc, graded_read, (R.blockLaws w).sec_q, idempotent_f]
  F := d.F s E
  fill e _ x hx hc := by
    obtain ⟨hf,hr⟩ := R.fill s w d S E e x hx hc
    rw [pairProj_read]
    exact ⟨hf,by rw [← Category.assoc, hr, zero_comp]⟩

def sectionMap : R.paired s w S ⟶ d.source :=
  (R.deform s w d S E).σ

@[reassoc] lemma section_read (i : ℤ) :
    (R.sectionMap s w d S E).f i ≫ R.read d i = R.sec s S i := by
  let D := R.deform s w d S E
  have hh : D.H (i+1) i rfl ≫ R.read d i = 0 :=
    (R.fill s w d S E rfl (D.Z _) (D.Z_laws _).1 (D.Z_laws _).2).2
  exact (D.σ_local _ hh).trans (R.graded_read ..)

@[reassoc] lemma section_projection :
    R.sectionMap s w d S E ≫ R.pairProj s w d S = R.idempotent s w S :=
  (R.deform s w d S E).σπ

omit [cell.HasCochain C] in
def paddingHomotopy : Homotopy (R.idempotent s w S) (𝟙 _) := by
  let p := R.pair s w
  let e : p ⟶ p := 𝟙 _ - R.residualMap s w
  have hp (i) : e.f i ≫ p.blocks.p i = e.f i := by
    change (𝟙 _ - R.residual i) ≫ (𝟙 _ + (R.delta s).p i) = _
    have he : R.residual i ≫ (R.delta s).p i = (R.delta s).p i :=
      (R.blockLaws w).residual_delta .p i
    rw [comp_add, Category.comp_id, sub_comp, Category.id_comp, he, sub_self, add_zero]
    rfl
  apply Homotopy.symm
  refine Homotopy.equivSubZero.symm ?_
  refine (Homotopy.ofEq ?_).trans (p.nullHomotopy p S S e.f)
  rw [Pair.boundary_eq S e hp]
  ext i
  rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, idempotent_f,
    Pair.complexMap'_f]
  change 𝟙 _ - R.both S i = (S i).map _ (𝟙 _ - _) (𝟙 _ - _)
  rw [BinSum.map_sub, BinSum.map_id]
  rfl

def homotopyEquiv : HomotopyEquiv d.source (R.paired s w S) where
  hom := R.pairProj s w d S
  inv := R.sectionMap s w d S E
  homotopyHomInvId := (R.deform s w d S E).homotopy
  homotopyInvHomId := (Homotopy.ofEq (R.section_projection ..)).trans (R.paddingHomotopy ..)

def homotopyEquivFull (full : R.Full) : HomotopyEquiv d.source (R.paired s w S) :=
  R.homotopyEquiv s w d S (d.extraFull full)

def homotopyEquivClip (w : R.Window s.lo s.hi)
    (full : R.Full) (complete : R.SpanComplete s.horizon) :
    HomotopyEquiv d.source ((R.clip s w).paired s (R.clip_fits s w) S) :=
  (R.clip s w).homotopyEquiv s (R.clip_fits s w) (d.clip s w) S
    (d.extraClip s w full complete)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
