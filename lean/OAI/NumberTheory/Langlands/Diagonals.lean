module

public import OAI.NumberTheory.Langlands.LatticeModifications.Modify
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Scale
public import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.SpanMap

/-! # Diagonal lattices -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma HasRank.piLineFin {R : Type} [CommRing R] {M : Fin n → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, HasRank R (M i) 1) : HasRank R (∀ i, M i) n := by
  induction n with
  | zero =>
    simpa using (pi R (Fin 0)).equiv (N := ∀ i, M i) (.ofSubsingleton ..)
  | succ n ih =>
    simpa only [Nat.add_comm 1] using ((h 0).prod (ih (fun i => h i.succ))).equiv
      (Fin.consLinearEquiv R M)

lemma HasRank.piLine {R : Type} [CommRing R] {I : Type} [Finite I]
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, HasRank R (M i) 1) : HasRank R (∀ i, M i) (Nat.card I) := by
  let e := Finite.equivFin I
  exact (piLineFin (fun i => h (e.symm i))).equiv
    (LinearEquiv.piCongrLeft' R M e).symm

namespace LatticeModifications.Lat
open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {A B : Type} [CommRing A] [CommRing B]

variable (L : Fin n → Lat p 1 A)

def diagSub : Sub p n A where
  carrier := {x | ∀ i, (fun _ => x i) ∈ (L i).sub}
  zero_mem' i := (L i).sub.zero_mem
  add_mem' h g i := (L i).sub.add_mem (h i) (g i)
  smul_mem' r _ h i := (L i).sub.smul_mem r (h i)

lemma eta (x : Vec p 1 A) : (fun _ : Fin 1 => x 0) = x :=
  funext fun _ => congrArg _ (Subsingleton.elim ..)

def diagEquiv : diagSub L ≃ₗ[WittVector p A] (∀ i, (L i).sub) where
  toFun x i := ⟨_, x.2 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨fun i => (x i).1 0, fun i => (eta (x i).1).symm ▸ (x i).2⟩
  left_inv _ := rfl
  right_inv _ := funext fun _ => Subtype.ext (eta _)

def diag : Lat p n A where
  sub := diagSub L
  rank := (HasRank.piLineFin (fun i => (L i).rank)).equiv (diagEquiv L).symm
  isBC := by
    exact (IsBC.piMap (fun i => (IsBC.equiv (LinearEquiv.funUnique _ _ _)).comp
      (L i).isBC)).comp (IsBC.equiv (diagEquiv L))

lemma mem_diag (x : Vec p n A) :
    x ∈ (diag L).sub ↔ ∀ i, (fun _ => x i) ∈ (L i).sub := Iff.rfl

lemma map_diag [ZeroCast B p] [PerfectRing B p] (f : A →+* B) :
    map f (diag L) = diag (fun i => map f (L i)) := by
  apply Lat.ext
  rw [map_sub]
  refine IsBC.spanMap_eq (fun x hx i => (baseMap f _ ⟨_, hx i⟩).2) ?_
  exact (IsBC.equiv (diagEquiv _).symm).comp
    ((IsBC.piMap (fun i => isBC_baseMap f (L i))).comp (IsBC.equiv (diagEquiv L)))

def redDiag : (diag L).Red ≃ₗ[A] (∀ i, (L i).Red) :=
  (diag L).isBC_red.compare ((IsBC.piMap (fun i => (L i).isBC_red)).comp
    (IsBC.equiv (diagEquiv L)))

lemma redDiag_apply (x : (diag L).sub) :
    redDiag L ((diag L).red x) = fun i => (L i).red (diagEquiv L x i) :=
  IsBC.compare_apply ..

variable (s : Finset (Fin n)) {r : ℕ}

def redProj : (diag L).Red →ₗ[A] (∀ i : s, (L i).Red) where
  toFun x i := redDiag L x i
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

lemma redProj_surj : Function.Surjective (redProj L s) := by
  intro x
  obtain ⟨y, e⟩ := (redDiag L).surjective
    (fun i => if h : i ∈ s then x ⟨i,h⟩ else 0)
  exact ⟨y, funext fun i => show redDiag L y i = _ by simp [e]⟩

lemma redProj_rank (h : s.card = r) :
    HasRank A ((diag L).Red ⧸ LinearMap.ker (redProj L s)) r := by
  have rk := HasRank.piLine (fun i : s => (L i).rank_red)
  simpa [h] using rk.equiv ((redProj L s).quotKerEquivOfSurjective (redProj_surj L s)).symm

def redPoint (h : s.card = r) : QuotientPoint A (diag L).Red r :=
  ⟨LinearMap.ker (redProj L s), redProj_rank L s h⟩

variable [ZeroCast A p] [PerfectRing A p]

lemma red_zero_shrink (M : Lat p n A) (x : M.sub) :
    M.red x = 0 ↔ x.1 ∈ (shrinkBy 1 M).sub := by
  let q : QuotientPoint A M.Red n := ⟨_, M.rank_red.equiv (Submodule.quotEquivOfEqBot _ rfl).symm⟩
  rw [← down_full.mp (down_modify q)]
  exact (mem_modify q x).symm

lemma modify_diag (h : s.card = r) (M : Fin n → Lat p 1 A)
    (hm : ∀ i, M i = if i ∈ s then shrinkBy 1 (L i) else L i) :
    (diag L).modify (redPoint L s h) = diag M := by
  have le : (diag M).sub ≤ (diag L).sub := by
    intro x hx i
    have hi := hx i
    rw [hm] at hi
    split at hi
    · exact (down_full.mpr rfl).le hi
    · exact hi
  have hf (x : (diag L).sub) :
      x.1 ∈ ((diag L).modify (redPoint L s h)).sub ↔ x.1 ∈ (diag M).sub := by
    rw [mem_modify, mem_diag]
    change (fun i : s => redDiag L _ i) = 0 ↔ _
    rw [redDiag_apply, funext_iff]
    constructor
    · intro hh i
      rw [hm]
      split
      · next hi => exact (red_zero_shrink ..).mp (hh ⟨i,hi⟩)
      · exact x.2 i
    · intro hh i
      have hi := hh i
      rw [hm, ite_eq_left i.2] at hi
      exact (red_zero_shrink ..).mpr hi
  exact Lat.ext (le_antisymm (fun x hx => (hf ⟨_, (down_modify _).le hx⟩).mp hx)
    (fun x hx => (hf ⟨_, le hx⟩).mpr hx))

lemma shrink_diag (d : ℤ) :
    shrinkBy d (diag L) = diag (fun i => shrinkBy d (L i)) := by
  apply Lat.ext
  ext x
  rw [mem_shrink, mem_diag, mem_diag]
  exact forall_congr' fun i => (mem_shrink ..).symm

end LatticeModifications.Lat
end
end OAI.NumberTheory.Langlands
