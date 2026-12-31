module

public import Mathlib.Order.MinMax
public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.CategoryTheory.Langlands.SeqA.Seq

/-!
# Diagonalizing double sequences
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.SeqA

open NumberTheory.Langlands

open scoped Ac

universe u

variable {C : Ac}

abbrev Double (C : Ac) := SeqA (SeqA C)

namespace Double

abbrev at2 (i j : ℕ) : AF (Double C) C := (ev i).seq (ev j)

variable (X : Double C)

def step2 {i k j l} (h : i ≤ k) (h' : j ≤ l) :
    Mor (at2 i j X) (at2 k l X) :=
  tr (ev i X) h' ≫ₐ (ev l).map (tr X h)

variable {i k m j l n : ℕ}

theorem step_step (h : i ≤ k) (h' : j ≤ l) (g : k ≤ m) (g' : l ≤ n) :
    step2 X h h' ≫ₐ step2 X g g' = step2 X (h.trans g) (h'.trans g') := by
  unfold step2
  rw [Mor.seq_assoc, ← Mor.seq_assoc ((ev l).map _), natural, Mor.seq_assoc,
    ← AF.map_seq,tr_tr,← Mor.seq_assoc,tr_tr]

@[simp] theorem step_h (h : i ≤ k) :
    step2 X h (le_refl j) = (ev j).map (tr X h) := by simp [step2]

@[simp] theorem step_v (h : j ≤ l) :
    step2 X (le_refl i) h = tr (ev i X) h := by simp [step2]

theorem step_isIso (h : i ≤ k) (h' : j ≤ l) (e : i = k) (e' : j = l) :
    (step2 X h h').IsIso := by
  subst e; subst e'
  rw [step_v,tr_refl]
  exact (IsoA.refl _).hom_isIso


theorem natural_step {X Y : Double C} (f : Mor X Y) (h : i ≤ k) (h' : j ≤ l) :
    (at2 i j).map f ≫ₐ step2 Y h h' = step2 X h h' ≫ₐ (at2 k l).map f := by
  unfold step2 at2
  change (ev j).map ((ev i).map f) ≫ₐ _ = _ ≫ₐ (ev l).map ((ev k).map f)
  rw [← Mor.seq_assoc,natural,Mor.seq_assoc,Mor.seq_assoc,
    ← AF.map_seq,natural,AF.map_seq]

def diag (C : Ac) : AF (Double C) (SeqA C) where
  obj X := mk (fun i => at2 i i X)
    (fun i => step2 X (Nat.le_succ i) (Nat.le_succ i))
  map f := shape.hom (fun i => (at2 i i).map f) (fun _ => natural_step ..)
  map_seq _ _ := rfl
  map_add _ _ := rfl
  map_aid _ := rfl

theorem diag_tr (h : i ≤ k) : tr (diag C X) h = step2 X h h := by
  induction h using Nat.leRec with
  | refl => rw [tr_refl,step_v,tr_refl]; rfl
  | le_succ_of_le h ih =>
    rw [tr_succ _ h,ih]
    exact step_step ..

theorem diag_exact [Abel C] : (diag C).Exact :=
  fun _ _ _ _ _ h => shape.short_iff.mpr fun i =>
    shape.short_iff.mp (shape.short_iff.mp h i) i

def corner : Double C := mk
  (fun i => mk (fun j => at2 (min i j) j X)
    (fun _ => step2 X (min_le_min_left _ (Nat.le_succ _)) (Nat.le_succ _)))
  (fun i => shape.hom (fun _ => step2 X (min_le_min_right _ (Nat.le_succ i)) le_rfl)
    (fun _ => (step_step ..).trans (step_step ..).symm))

def out : Mor (corner X) X :=
  shape.hom (fun i =>
    shape.hom (fun _ => step2 X (min_le_left ..) le_rfl) (fun j => by
      change _ ≫ₐ step (ev i X) j = step2 .. ≫ₐ _
      rw [← tr_step, ← step_v]
      exact (step_step ..).trans (step_step ..).symm))
    (fun i => shape.ext fun j => by
      change step2 X _ _ ≫ₐ (ev j).map (step X i) =
        step2 X _ _ ≫ₐ step2 X _ _
      rw [← tr_step, ← step_h]
      exact (step_step ..).trans (step_step ..).symm)

def across : Mor (corner X) (const _ (diag C X)) :=
  shape.hom (fun _ =>
    shape.hom (fun _ => step2 X (min_le_right ..) le_rfl)
      (fun _ => (step_step ..).trans (step_step ..).symm))
    (fun _ => shape.ext fun _ => (Mor.seq_aid _).trans (step_step ..).symm)

theorem across_iso [Abel C] : ((diag C).map (across X)).IsIso :=
  shape.iso_iff.mpr fun i => step_isIso X _ _ (min_self i) rfl

end Double

def pointIso [Abel C] {X Y : SeqA C} (h : ∀ i, IsoA (ev i X) (ev i Y))
    (g : ∀ i, (h i).hom ≫ₐ step Y i = step X i ≫ₐ (h (i+1)).hom) :
    IsoA X Y :=
  Mor.IsIso.iso (f := shape.hom (fun i => (h i).hom) g)
    (shape.iso_iff.mpr fun i => (h i).hom_isIso)

open Double in
def Double.constIso [Abel C] : AI ((const _).seq (diag C)) (.id _) where
  app Y := pointIso (fun _ => IsoA.refl _) (fun i => by
    have : step2 (const _ Y) (Nat.le_succ i) (Nat.le_succ i) = step Y i := by
      unfold step2
      rw [tr_const,tr_step]
      exact Mor.seq_aid _
    exact (Mor.aid_seq _).trans (this.symm.trans (Mor.seq_aid _).symm))
  natural f := shape.ext fun i =>
    (Mor.seq_aid ((ev i).map f)).trans (Mor.aid_seq _).symm

end OAI.CategoryTheory.Langlands.SeqA
