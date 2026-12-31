module

public import OAI.NumberTheory.Langlands.BiAF
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Inserting a unit into coherence diagrams
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable {C : Ac}

/-- Unit data without coherence except agreement at one. -/
structure Once (m : BiAF C C C) (o : C) where
  L (X) : IsoA (m o X) X
  R (X) : IsoA (m X o) X
  Lnat {X Y} (f : Mor X Y) : m.map (aid o) f ≫ₐ (L Y).hom = (L X).hom ≫ₐ f
  Rnat {X Y} (f : Mor X Y) : m.map f (aid o) ≫ₐ (R Y).hom = (R X).hom ≫ₐ f
  once : L o = R o

/-- Pentagon, symmetry and hexagon left to check. -/
structure Half (m : BiAF C C C) (o : C) extends Once m o where
  A (X Y Z) : IsoA (m (m X Y) Z) (m X (m Y Z))
  B (X Y) : IsoA (m X Y) (m Y X)
  an {X X' Y Y' Z Z'} (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    m.map (m.map f g) h ≫ₐ (A _ _ _).hom = (A _ _ _).hom ≫ₐ m.map f (m.map g h)
  bn {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    m.map f g ≫ₐ (B _ _).hom = (B _ _).hom ≫ₐ m.map g f
  a1 (X Y) : (A o X Y).hom ≫ₐ (L _).hom = m.map (L X).hom (aid Y)
  a2 (X Y) : (A X o Y).hom ≫ₐ m.map (aid X) (L Y).hom = m.map (R X).hom (aid Y)
  a3 (X Y) : (A X Y o).hom ≫ₐ m.map (aid X) (R Y).hom = (R _).hom
  b1 (X) : (B o X).hom ≫ₐ (R X).hom = (L X).hom
  b2 (X) : (B X o).hom ≫ₐ (L X).hom = (R X).hom

namespace Half

variable {m : BiAF C C C} {o : C} (d : Half m o)

def Pent (W X Y Z : C) : Prop :=
  m.map (d.A W X Y).hom (aid Z) ≫ₐ (d.A W (m X Y) Z).hom ≫ₐ m.map (aid W) (d.A X Y Z).hom =
    (d.A (m W X) Y Z).hom ≫ₐ (d.A W X (m Y Z)).hom

def Hex (X Y Z : C) : Prop :=
  (d.A X Y Z).hom ≫ₐ (d.B X (m Y Z)).hom ≫ₐ (d.A Y Z X).hom =
    m.map (d.B X Y).hom (aid Z) ≫ₐ (d.A Y X Z).hom ≫ₐ m.map (aid Y) (d.B X Z).hom

def Symm (X Y : C) : Prop :=
  (d.B X Y).hom ≫ₐ (d.B Y X).hom = aid _

structure Full : Prop where
  pent : ∀ W X Y Z, d.Pent W X Y Z
  hex : ∀ X Y Z, d.Hex X Y Z
  symm : ∀ X Y, d.Symm X Y

@[instance_reducible] def tensor (h : d.Full) : Tensor C where
  tObj := m
  tMap := m.map
  tMap_aid := m.map_aid
  tMap_seq := m.map_seq
  add_tMap := m.add_map
  tMap_add := m.map_add
  tAssoc := d.A
  tAssoc_nat := d.an
  tPentagon := h.pent
  tBraid := d.B
  tBraid_nat := d.bn
  tSymmetry := h.symm
  tHexagon := h.hex
  tUnit := o
  tLUnit := d.L
  tRUnit := d.R
  tLUnit_nat := d.Lnat
  tRUnit_nat := d.Rnat
  tTriangle := d.a2

private lemma left (m : BiAF C C C) (X) {Y Z} {f : Mor Y Z} (h : f.IsIso) :
    (m.map (aid X) f).IsIso := (m.left X).map_isIso h

private lemma an1 {X X'} (f : Mor X X') Y Z :
    (d.A X Y Z).hom ≫ₐ m.map f (aid _) =
      m.map (m.map f (aid _)) (aid _) ≫ₐ (d.A X' Y Z).hom := by rw [d.an, m.map_aid]

private lemma an3 X Y {Z Z'} (f : Mor Z Z') :
    (d.A X Y Z).hom ≫ₐ m.map (aid _) (m.map (aid _) f) =
      m.map (aid _) f ≫ₐ (d.A X Y Z').hom := by rw [← d.an, m.map_aid]

lemma pent1 X Y Z : d.Pent o X Y Z := by
  unfold Pent
  apply (d.L _).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [d.Lnat, ← Mor.seq_assoc _ (d.L _).hom, d.a1, ← Mor.seq_assoc, ← m.map_seq,
    d.a1, Mor.aid_seq, d.a1, an1]

lemma pent2 W Y Z : d.Pent W o Y Z := by
  unfold Pent
  apply (left m W (d.L _).hom_isIso).cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [← m.map_seq, d.a1, Mor.aid_seq, ← d.an, ← Mor.seq_assoc, ← m.map_seq,
    d.a2, Mor.aid_seq, d.a2, an1]

lemma pent3 W X Z : d.Pent W X o Z := by
  unfold Pent
  apply (left m W (left m X (d.L _).hom_isIso)).cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [← m.map_seq, d.a2, Mor.aid_seq, ← d.an, ← Mor.seq_assoc, ← m.map_seq,
    d.a3, Mor.aid_seq, an3, ← Mor.seq_assoc (d.A ..).hom, d.a2]

lemma pent4 W X Y : d.Pent W X Y o := by
  unfold Pent
  apply (left m W (left m X (d.R _).hom_isIso)).cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [← m.map_seq, d.a3, Mor.aid_seq, d.a3, d.Rnat, an3, ← Mor.seq_assoc (d.A ..).hom, d.a3]

lemma hex1 Y Z : d.Hex o Y Z := by
  unfold Hex
  apply (left m Y (d.R _).hom_isIso).cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [d.a3, d.b1, d.a1, ← m.map_seq, d.b1, Mor.aid_seq, d.a2, ← m.map_seq, d.b1, Mor.aid_seq]

lemma hex2 X Z : d.Hex X o Z := by
  unfold Hex
  apply (d.L _).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [d.a1, ← d.bn, ← Mor.seq_assoc, d.a2, d.Lnat, ← Mor.seq_assoc _ (d.L _).hom, d.a1,
    ← Mor.seq_assoc (m.map (d.B _ _).hom _), ← m.map_seq, d.b2, Mor.aid_seq]

lemma hex3 X Y : d.Hex X Y o := by
  unfold Hex
  apply (left m Y (d.L _).hom_isIso).cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [d.a2, ← d.bn, ← Mor.seq_assoc, d.a3, ← m.map_seq, d.b2, Mor.aid_seq, d.a3, d.Rnat]

lemma symm1 Y : d.Symm o Y := by
  unfold Symm
  apply (d.L _).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, d.b2, d.b1, Mor.aid_seq]

lemma symm2 X : d.Symm X o := by
  unfold Symm
  apply (d.R _).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, d.b1, d.b2, Mor.aid_seq]

end Half
end OAI.NumberTheory.Langlands.Fock
