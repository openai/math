module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Services
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth
import OAI.NumberTheory.BSD.RADCOM.QMat.Ren.Basic

/-!
# Coordinates for diagonal transfer

`Chart`: matched left-right axes within common ambient axes. The
common choice serves both shorter and longer systems in naturality
comparisons.

We apply a single reflection `J` so that every difference wall
is just a coordinate wall. Eliminating all left axes thus ends up
with determinant profile for `fold`, the collapse.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open QMat
local notation "R" => WallDom.rat

/-- Common coordinates for a comparison.
`P` moves right rows to left rows, preserving color. -/
structure Chart where
  l : Finset ℕ
  r : Finset ℕ
  /-- Ambient non-left axes. -/
  env : Finset ℕ
  sub : r ⊆ env
  disj : Disjoint l env
  P : QMat ℕ ℕ
  rows : P.Rows r
  cols : P.Cols l
  iso : P * P.adj = diagId r
  rat : P.EntriesIn qRat
  allowed : P.Allowed

theorem Pairable.chart {l r t : Finset ℕ} (h : Pairable l r)
    (hs : r ⊆ t) (hd : Disjoint l t) :
    ∃ g : Chart, g.l = l ∧ g.r = r ∧ g.env = t := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, Set.MapsTo f r l ∧ Set.InjOn f r := by
    let e : r ≃ l := Fintype.equivOfCardEq (by simpa using h.card.symm)
    refine ⟨fun i => if hi : i ∈ r then e ⟨i,hi⟩ else i, ?_, ?_⟩
    · intro i hi
      change i ∈ r at hi
      simp [hi]
    · intro i hi j hj
      change i ∈ r at hi
      change j ∈ r at hj
      simp [hi, hj]
  exact ⟨⟨l, r, t, hs, hd, selectOn r f, rows_selectOn .., cols_selectOn hf.1,
      selectOn_mul_adj hf.2, entriesIn_selectOn _ _ _, .selectOn fun _ hi => h.color (hf.1 hi) hi⟩,
    rfl, rfl, rfl⟩

namespace Chart
variable (g : Chart) {p : Finset ℕ} {i : ℕ} {A : HMat ℕ}

theorem disjLR : Disjoint g.l g.r := g.disj.mono_right g.sub

/-- Intermediate non-left axes. -/
structure Scope (p : Finset ℕ) : Prop where
  lower : g.r ⊆ p
  upper : p ⊆ g.env

theorem minScope : g.Scope g.r := ⟨Finset.Subset.refl _, g.sub⟩
theorem maxScope : g.Scope g.env := ⟨g.sub, Finset.Subset.refl _⟩

theorem Scope.disj {g} (h : Scope g p) : Disjoint g.l p := g.disj.mono_right h.upper

theorem p_valid (ha : (R g.r).Valid A) : (R g.l).Valid (A.pull g.P) :=
  ⟨A.on_pull g.cols, ha.entries.pull g.rat⟩

/-- Collapse to non-left axes. -/
def fold : QMat ℕ ℕ := g.P.adj + diagId g.env

/-- Joint reflection (left basis rows go to right minus left). -/
def J : QMat ℕ ℕ := g.fold - diagId g.l

variable {κ : Type} {v : QMat κ ℕ}

theorem mul_fold (h : v.Cols g.env) : v * g.fold = v := by
  rw [fold, QMat.mul_add, h.mul_diagId,
    mul_eq_zero_of_disjoint_support h g.cols.adj g.disj.symm, zero_add]

theorem p_mul_fold : g.P * g.fold = diagId g.r := by
  rw [fold, QMat.mul_add, g.iso,
    mul_eq_zero_of_disjoint_support g.cols (rows_diagId _) g.disj, add_zero]

theorem fold_cols : g.fold.Cols g.env := (g.rows.adj.mono g.sub).add (cols_diagId _)

theorem mul_J (h : v.Cols g.env) : v * g.J = v := by
  rw [J, QMat.mul_sub, g.mul_fold h,
    mul_eq_zero_of_disjoint_support h (rows_diagId _) g.disj.symm, sub_zero]

theorem mul_J_left (h : v.Cols g.l) : v * g.J = v * g.P.adj - v := by
  rw [J, QMat.mul_sub, fold, QMat.mul_add, h.mul_diagId,
    mul_eq_zero_of_disjoint_support h (rows_diagId _) g.disj, add_zero]

theorem pull_J (ha : A.On g.env) : A.pull g.J = A := by
  rw [← ha.pull_diagId, ← HMat.pull_mul, g.mul_J (cols_diagId _)]

theorem pull_fold (ha : A.On g.env) : A.pull g.fold = A := by
  rw [← ha.pull_diagId, ← HMat.pull_mul, g.mul_fold (cols_diagId _)]

theorem restr_pull_J (hp : p ⊆ g.env) :
    (A.pull g.J).restr p = (A.pull g.fold).restr p := by
  have bz := mul_eq_zero_of_disjoint_support (cols_diagId g.l)
    (cols_pick p).adj (g.disj.mono_right hp)
  simp only [HMat.restr_eq, ← HMat.pull_adj, ← HMat.pull_mul, J, QMat.sub_mul, bz, sub_zero]

theorem J_col (hi : i ∈ g.l) : g.J * unitCol i = -unitCol i := by
  rw [J, QMat.sub_mul,
    mul_eq_zero_of_disjoint_support g.fold_cols (rows_unitCol hi) g.disj.symm,
    (rows_unitCol hi).diagId_mul, zero_sub]

/-- The difference row along which to freeze. -/
def delta (i : ℕ) : QRow ℕ := unitRow i * g.J

theorem delta_J (hi : i ∈ g.l) : g.delta i * g.J = unitRow i := by
  have h := cols_unitRow hi
  rw [delta, g.mul_J_left h, QMat.sub_mul, g.mul_J ((g.rows.adj.mono g.sub).mul _),
    g.mul_J_left h, sub_sub_cancel]

theorem delta_ray (hi : i ∈ g.l) : (R (g.l ∪ g.r)).Ray (g.delta i) := by
  have h := WallDom.ray_unitRow false hi
  refine ⟨?_, ?_, fun he => h.ne (by rw [← g.delta_J hi, he, QMat.zero_mul])⟩
  · rw [delta, g.mul_J_left h.cols]
    exact ((g.rows.adj.mono Finset.subset_union_right).mul _).sub
      (h.cols.mono Finset.subset_union_left)
  · rw [delta, g.mul_J_left h.cols]
    exact (h.entries.mul g.rat.adj).sub h.entries

private theorem row_invol (hp : g.Scope p) (hi : i ∈ g.l ∪ p) :
    (unitRow i * g.J).Cols (g.l ∪ p) ∧ unitRow i * g.J * g.J = unitRow i := by
  rcases Finset.mem_union.mp hi with h|h
  · exact ⟨(g.delta_ray h).cols.mono (Finset.union_subset_union_right hp.lower), g.delta_J h⟩
  · rw [g.mul_J (cols_unitRow (hp.upper h))]
    exact ⟨cols_unitRow hi, g.mul_J (cols_unitRow (hp.upper h))⟩

private theorem unitRow_pick {s : Finset ℕ} (i : s) : unitRow i * pick s = unitRow (i : ℕ) := by
  exact QMat.ext fun u j => by simp [pick, select_apply, unitRow_apply, @eq_comm ℕ j]

private theorem J_invol (hp : g.Scope p) :
    let M := pick (g.l ∪ p) * g.J * (pick (g.l ∪ p)).adj
    M * M = 1 := by
  dsimp only
  apply ext_row
  intro i
  obtain ⟨c,h⟩ := g.row_invol hp i.property
  simp only [← QMat.mul_assoc, unitRow_pick]
  rw [QMat.mul_assoc _ (pick _).adj, adj_mul_pick, c.mul_diagId, h,
    ← unitRow_pick i, QMat.mul_assoc, pick_mul_adj]

theorem det_pull_J (hp : g.Scope p) (ha : A.On (g.l ∪ p)) :
    ((A.pull g.J).restr (g.l ∪ p)).detP = (A.restr (g.l ∪ p)).detP := by
  let M := pick (g.l ∪ p) * g.J * (pick (g.l ∪ p)).adj
  have e : (A.pull g.J).restr (g.l ∪ p) = (A.restr (g.l ∪ p)).pull M := by
    rw [HMat.restr_eq, ← HMat.pull_adj]
    dsimp only [M]
    rw [HMat.pull_mul, HMat.pull_mul, ha.restr_pull_pick]
  rw [e, HMat.detP_pull_square, pow_two, ← gdet_mul, g.J_invol hp, gdet_one, _root_.mul_one]

open HMat

theorem diag_pull_J (hi : i ∈ g.l) : (A.pull g.J).diagonal i = A.diagonal i := by
  rw [← quad_unitCol, pull_quad, g.J_col hi]
  rw [← quad_unitCol]
  simp [quad]

/-- A peeled narrow-width determinant vanishes. -/
theorem thin_back {b : HMat ℕ} {s : Finset ℕ} (hi : i ∈ g.l) (his : i ∈ s) (n : ℕ)
    (ha : A.On g.env) (hb : b.On g.env) :
    ((b + (thin g.l n + A - eps n • (g.delta i).sq).pull g.J).restr s).detP = 0 := by
  have hs : (unitRow i).sq.diagonal i = 1 := by
    simp [diagonal, unitCol_mul_unitRow, single_apply]
  have hi' := Finset.disjoint_left.mp g.disj hi
  rw [detP_eq_zero, posDef_restr_iff]
  intro h
  have := h.diagonal_pos his
  rw [diagonal_add, hb.diagonal_eq_zero hi', sub_pull, diagonal_sub, g.diag_pull_J hi,
    diagonal_add, ha.diagonal_eq_zero hi', thin, diagonal_smul, diagonal_diagId, ite_eq_left hi,
    smul_pull, ← QMat.sq_mul, g.delta_J hi, diagonal_smul, hs] at this
  simp at this

end Chart
open HMat

theorem coord_profile {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (A : HMat ℕ) :
    ∃ a, ∀ t : ℝ, ((A + t • (unitRow i).sq).restr s).detP =
      (A.restr (s.erase i)).detP * max (a + t) 0 := by
  let e : (↥(s.erase i) ⊕ Unit) ≃ s :=
    { toFun := Sum.elim (fun j => ⟨j, (Finset.mem_erase.mp j.property).2⟩) (fun _ => ⟨i,hi⟩)
      invFun := fun j => if h : (j : ℕ) = i then .inr ()
        else .inl ⟨j, Finset.mem_erase.mpr ⟨h,j.property⟩⟩
      left_inv := by
        rintro (j|_)
        · simp [(Finset.mem_erase.mp j.property).1]
        · simp
      right_inv := by
        intro j
        dsimp only
        split
        · exact Subtype.ext (by symm; assumption)
        · rfl }
  let x := pick (s.erase i) * A.mat * unitCol i
  refine ⟨A.diagonal i - (A.restr (s.erase i))⁻¹.quad x, fun t => ?_⟩
  rw [sub_add_eq_add_sub, ← detP_aug, ← detP_select _ e]
  congr 1
  have hn (j : s.erase i) := (Finset.mem_erase.mp j.property).1
  apply ext_apply
  rintro (j|_) (k|_) <;>
    rw [HMat.select_apply, restr_apply] <;>
    simp [e, unitCol_mul_unitRow, single_apply, hn, aug, x]

  simp [one_apply]

end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
