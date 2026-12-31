module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Chart.Indexing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Intertwines

/-!
# Words on independent steps

A track uses one step of fixed rank and direction on each factor of a
given subset. The factors index the steps, regardless of the order. Used
for independent Grassmannians in the Hecke calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

variable {n r : ℕ} {E R : Type} [CommRing R] {P : Set E}
variable {A B : Word n E} {b : Bool}

/-- One step per factor in `P`, in some order. -/
structure Track (r : ℕ) (P : Set E) (b : Bool) (A : Word n E) where
  pos : P ≃ Fin A.length
  rank_pos : 0 < r
  rank_le : r ≤ n
  get : ∀ σ : P, A.get (pos σ) = ⟨σ.val, b, r, rank_pos, rank_le⟩

namespace Track

/-- A single step. -/
def single (s : Step n E) : Track s.rank {s.factor} s.down [s] where
  pos := {
    toFun := fun _ => ⟨0, by simp⟩
    invFun := fun _ => ⟨s.factor, rfl⟩
    left_inv := fun ⟨_, he⟩ => Subtype.ext (Eq.symm he)
    right_inv := fun i => Subsingleton.elim (α := Fin 1) _ i
  }
  rank_pos := s.rank_pos
  rank_le := s.rank_le
  get := by
    rintro ⟨e, he⟩
    have : e = s.factor := he
    subst e
    rfl

lemma exists_track (hr : 0 < r) (hrn : r ≤ n) (P : Set E) [Finite P] (b : Bool) :
    ∃ A : Word n E, Nonempty (Track r P b A) := by
  let := Fintype.ofFinite P
  let e := Fintype.equivFin P
  let f (i) : Step n E := ⟨(e.symm i).val, b, r, hr, hrn⟩
  refine ⟨List.ofFn f, ⟨⟨e.trans (finCongr List.length_ofFn.symm), hr, hrn, ?_⟩⟩⟩
  intro σ
  simp [f]

variable (t : Track r P b A)

def step (σ : P) : Step n E := ⟨σ.val, b, r, t.rank_pos, t.rank_le⟩

def chart : Chart A P (Picks n r) where
  pos := t.pos
  step := t.step
  get := t.get
  point _ := Equiv.refl _

def index : (P → Picks n r) ≃ Idxs A := t.chart.index

lemma index_val (x) (σ) : (t.index x (t.pos σ)).val = (x σ).val :=
  t.chart.index_pos_val x σ

lemma rho_index [Fintype P] (g : D n E R) (x y) :
    rho A g (t.index x) (t.index y) =
      ∏ σ : P, compound r (leg b (g σ)) (x σ) (y σ) :=
  t.chart.rho_index g x y

def rev : Track r P (!b) (dual A) where
  pos := (t.pos.trans Fin.revPerm).trans (finCongr (by simp))
  rank_pos := t.rank_pos
  rank_le := t.rank_le
  get σ := by
    have e : A.length - 1 - (A.length - ((t.pos σ).val + 1)) = (t.pos σ).val := by omega
    have h := t.get σ
    rw [List.get_eq_getElem] at h
    simp only [List.get_eq_getElem, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    simp [dual, List.getElem_reverse, e, h]
    rfl

lemma index_rev (x) : Idxs.dual A (t.index x) = t.rev.index x := by
  funext i
  obtain ⟨σ, rfl⟩ := t.rev.pos.surjective i
  apply Subtype.ext
  rw [index_val, ← Idxs.getElem_coords _ (by rw [Idxs.length_coords]; exact Fin.isLt _)]
  simp only [Idxs.coords_dual, List.getElem_reverse, Idxs.length_coords]
  have e : A.length - 1 - (t.rev.pos σ).val = (t.pos σ).val := by
    simp [rev]
    omega
  simp [e, Idxs.getElem_coords, index_val]

section Rename

variable (θ : E → E) (p : Equiv.Perm P) (hp : ∀ σ : P, θ σ.val = (p σ).val)

def rename (hp : ∀ σ : P, θ σ.val = (p σ).val) : Track r P b (relabel θ A) where
  pos := (p.symm.trans t.pos).trans (finCongr (by simp [relabel]))
  rank_pos := t.rank_pos
  rank_le := t.rank_le
  get σ := by
    have h := t.get (p.symm σ)
    rw [List.get_eq_getElem] at h
    simp only [List.get_eq_getElem, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    simp [relabel, h, Step.map, hp]

lemma index_rename (x) :
    Idxs.rename θ A (t.index (x ∘ p)) = (t.rename θ p hp).index x := by
  funext i
  obtain ⟨σ, rfl⟩ := (t.rename θ p hp).pos.surjective i
  apply Subtype.ext
  rw [index_val, ← Idxs.getElem_coords _ (by rw [Idxs.length_coords]; exact Fin.isLt _)]
  simp only [Idxs.coords_rename, rename, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  simp [Idxs.getElem_coords, index_val]

end Rename

section Pairing
open scoped Matrix
variable (u : Track r P b B)

/-- Reordering by color. -/
def reorder : Mat A B R :=
  permMat (t.index.symm.trans u.index)

lemma intertwines_reorder : Intertwines (t.reorder u (R := R)) := by
  let := Fintype.ofEquiv _ t.pos.symm
  intro g
  ext i j
  rw [reorder, mul_permMat_apply]
  obtain ⟨x, rfl⟩ := t.index.surjective j
  obtain ⟨y, rfl⟩ := (t.index.symm.trans u.index).surjective i
  rw [permMat_mul_apply]
  obtain ⟨z, rfl⟩ := t.index.surjective y
  simp [rho_index]

/-- Evaluation in tensor bases, pairing by color. -/
def cap : Mat (B ++ dual A) [] R :=
  (swap (dual A) B *
    (tensor (1 : Mat (dual A) (dual A) R) (t.reorder u) * cup A))ᵀ

lemma intertwines_cap : Intertwines (t.cap u (R := R)) :=
  (intertwines_swap.mul ((intertwines_one.tensor (t.intertwines_reorder u)).mul
    intertwines_cup)).transpose

lemma cap_index [DecidableEq (P → Picks n r)] (i) (x y) :
    t.cap u (R := R) i (u.index x ⊕ₜ t.rev.index y) = if x = y then 1 else 0 := by
  rw [cap, Matrix.transpose_apply, swap_mul_apply, ← index_rev,
    one_tensor_mul_cup_apply, reorder, permMat_apply]
  simp

lemma map_cap {S : Type} [CommRing S] (f : R →+* S) :
    (t.cap u).map f = t.cap u := by
  simp only [cap, reorder, Matrix.transpose_map, Matrix.map_mul, map_tensor, map_cup,
    map_swap, map_permMat]
  rw [Matrix.map_one _ (map_zero f) (map_one f)]

end Pairing

end Track

variable (θ : Equiv.Perm E) (σ : E)

/-- One cycle of colors. -/
def cycleSet : Set E := {τ | θ.SameCycle σ τ}

namespace cycleSet

def base : cycleSet θ σ := ⟨σ, Equiv.Perm.SameCycle.rfl⟩

def step : Equiv.Perm (cycleSet θ σ) :=
  θ.subtypePerm (by intro; simp [cycleSet])

lemma step_val (c) : (step θ σ c).val = θ c := rfl

lemma pow_step_val (c) (i : ℕ) :
    ((step θ σ ^ i) c).val = (θ ^ i) c := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, step_val, ih]; rfl

lemma same (c d : cycleSet θ σ) : θ.SameCycle c d :=
  (Equiv.Perm.SameCycle.symm c.property).trans d.property

/-- Propagate from one base around an orbit. -/
lemma propagate [Finite E] {c : cycleSet θ σ} {P : cycleSet θ σ → Prop}
    (hc : P c) (hs : ∀ d, P d → step θ σ d ≠ c → P (step θ σ d)) :
    ∀ d, P d := by
  intro d
  obtain ⟨i, hi⟩ := (same θ σ c d).exists_nat_pow_eq
  rw [← pow_step_val] at hi
  rw [← Subtype.ext hi]
  clear hi
  induction i with
  | zero => exact hc
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    by_cases h : step θ σ ((step θ σ ^ i) c) = c
    · rwa [h]
    · exact hs _ ih h

end cycleSet

variable {θ σ}

/-- Relabel the track by the cycle shift. -/
def Track.next (t : Track r (cycleSet θ σ) b A) : Track r (cycleSet θ σ) b (relabel θ A) :=
  t.rename θ (cycleSet.step θ σ) fun _ => rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
