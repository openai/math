module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chroma.ChromaJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Blush.Blush

/-!
# The arch prefix test on a deck

Specialize the generic prefix lemma. The Betti frame on each window is raw first;
one applies reduction and uses the column calculation from Blush.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chroma

open _root_.CategoryTheory CategoryTheory Limits
open P3.Raw P4 Wide Pin Spec Blush

variable {C : Context} (D : Sheet C) (a : Wheel C (.laur arch))
  (X Y : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ)

/-- Betti coordinate frame on each window. -/
def chart (k l : ℝ) :
    Frame X.obj.ι ((source D a).B k l) ((target D a X c).B k l) where
  row i := col k l (Ribbon.betaRow_fits (D.valid a.valid) X c i)
  col i := col k l (fits D a X c i)
  diag i t := by
    unfold col column
    rw [Band.Hom.app_app]
    have h := Ribbon.betaCol_row (D.valid a.valid) X c i t
    split at h
    · rw [ite_eq_left ‹_›, Band.Hom.congr_app h, Band.Hom.app_id_self]
      rfl
    · rw [ite_eq_right ‹_›, Band.Hom.congr_app h, Band.Hom.app_zero]
  sum :=
    fills_col _ _ (Ribbon.sum_betaRow_col (D.valid a.valid) X c) k l

abbrev reduced (k l : ℝ) :=
  (chart D a X c k l).map (eval C p n)

abbrev join (k l : ℝ) :=
  D.evalB a.val (flake p n) arch k l

lemma join_col (k l i) :
    (join D a p n k l).hom ≫ (reduced D a X c p n k l).col i =
      col k l (melts D a X c p n i) :=
  melt_col ..

lemma strict [Subsingleton X.obj.ι] (i) : (melt D a X c p n i).StrictIso where
  fits := melts D a X c p n i
  app k l := by
    change IsIso (col k l (melts D a X c p n i))
    rw [← join_col]
    infer_instance

abbrev bandY := haven D a X c p n
abbrev sheetY := (D.insert a.val X c).wide C
abbrev redY := D.deck a.val X c p n

abbrev probe (b : Pole (Place ℚ)) (hb : 0 ≤ -b arch)
    (hx : (sheetY D a X c).High b) :=
  (redY D a X c p n).jetRead arch hx hb

abbrev glance (b : Pole (Place ℚ)) (hb : 0 ≤ -b arch)
    (hx : (sheetY D a X c).High b) (i : X.obj.ι) (k : ℝ) :=
  (eval C p n).map ((sheetY D a X c).read arch k hx hb ≫ (chart D a X c 0 k).row i)

@[reassoc]
lemma probe_row (b hb hx i k) :
    probe D a X c p n b hb hx ≫ (bandY D a X c p n).jetπ 0 k ≫
      (reduced D a X c p n 0 k).row i = glance D a X c p n b hb hx i k := by
  rw [glance, Functor.map_comp]
  exact ((redY D a X c p n).jetRead_π_assoc arch hx hb k _)

abbrev pupil (U : Zones arch) := D.eye a.val (flake p n) arch U

abbrev glimpse (U : Zones arch) (k : ℝ) :=
  let e := join D a p n 0 k
  e.inv ≫ D.shade a.val (flake p n) arch U 0 k ≫ e.hom

abbrev glass (b : Pole (Place ℚ)) (hb : 0 ≤ -b arch)
    (hx : (sheetY D a X c).High b) :=
  probe D a X c p n b hb hx ≫ (bandY D a X c p n).jetι 0

lemma deck [Subsingleton X.obj.ι]
    (b : Pole (Place ℚ)) (hb : 0 ≤ -b arch)
    (hx : (sheetY D a X c).High b) (hy : (sheetY D a Y c).High b)
    (i : X.obj.ι) (j : Y.obj.ι) (U : Zones arch) (k : ℝ)
    (f : (redY D a X c p n).E b ⟶ (redY D a Y c p n).E b) :
    Leans (melt D a X c p n i).mapL ((pupil D a p n U).mapL ≫ (melt D a Y c p n j).mapL)
      ((bandY D a Y c p n).depth k)
      (glass D a X c p n b hb hx) (f ≫ glass D a Y c p n b hb hy) ↔
    ∀ t, f ≫ glance D a Y c p n b hb hy t k =
      if t = j then glance D a X c p n b hb hx i k ≫ glimpse D a p n U k else 0 := by
  unfold glass
  rw [← Category.assoc f]
  refine (test (strict D a X c p n i) (melts D a Y c p n j)
    (D.eye_fits a.val (flake p n) arch U)
    (join D a p n 0 k) (reduced D a X c p n 0 k) (reduced D a Y c p n 0 k) i j
    (join_col ..) (join_col ..) _ _).trans ?_
  refine forall_congr' fun t => ?_
  erw [Category.assoc, probe_row, probe_row_assoc]
  rw [Subsingleton.elim (Classical.propDecidable (t = j)) (inferInstance : Decidable (t = j))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chroma
