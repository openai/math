module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Entries

/-!
# Pseudoinverses

Existence of the Moore–Penrose inverse for finitary quaternion matrices,
via elimination. The algorithmic proof (using only the entries and division
ring operations including star) lets us simultaneously prove preservation
of a class of matrices, abstracting e.g. a star-closed subfield condition.

Basic algebraic rules, projections, fullness and cancellation.
-/

public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ η : Type}

section Elimination

/-- Closure conditions on a predicate for matrices with axes labeled in C.
Sufficient for preservation under pseudoinverse. -/
structure ElimClosed {C : Type}
    (P : ∀ {ι κ : Type}, QMat ι κ → (ι → C) → (κ → C) → Prop) : Prop where
  zero {ι κ : Type} (a : ι → C) (b : κ → C) : P 0 a b
  add {ι κ : Type} {A B : QMat ι κ} {a : ι → C} {b : κ → C} : P A a b → P B a b → P (A + B) a b
  sub {ι κ : Type} {A B : QMat ι κ} {a : ι → C} {b : κ → C} : P A a b → P B a b → P (A - B) a b
  mul {ι κ η : Type} {A : QMat ι κ} {B : QMat κ η} {a : ι → C} {b : κ → C} {c : η → C} :
    P A a b → P B b c → P (A * B) a c
  adj {ι κ : Type} {A : QMat ι κ} {a : ι → C} {b : κ → C} : P A a b → P A.adj b a
  basisRow {ι : Type} (a : ι → C) (i : ι) : P (unitRow i) (fun _ => a i) a
  inv {q : ℍ} {a : Unit → C} : P (scalar q) a a → P (scalar q⁻¹) a a

variable {C : Type} {P : ∀ {ι κ : Type}, QMat ι κ → (ι → C) → (κ → C) → Prop}

private theorem rowGram_ne_zero {v : QRow κ} (hv : v ≠ 0) : v * v.adj ≠ 0 := by
  intro h
  have ht : ((v * v.adj) () ()).re = 0 := by simp [h]
  obtain ⟨s, hs⟩ := v.exists_cols
  rw [mul_apply_of_cols hs, re_sum] at ht
  simp only [adj_apply, Quaternion.self_mul_star, Quaternion.re_coe] at ht
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i => Quaternion.normSq (v () i))
    (fun i _ => Quaternion.normSq_nonneg)).mp ht
  apply hv
  refine ext fun | (), i => ?_
  by_contra hi
  change v () i ≠ 0 at hi
  exact hi (Quaternion.normSq_eq_zero.mp (ht i (hs hi)))

private theorem ElimClosed.singleRow (hp : ElimClosed P)
    {v : QRow κ} {a b} (hv : P v a b) :
    ∃ u : QCol κ, P u b a ∧ (u * v).adj = u * v ∧ v * (u * v) = v := by
  obtain rfl | h := eq_or_ne v 0
  · exact ⟨0, hp.zero .., by simp, by simp⟩
  let q := (v * v.adj) () ()
  have hq : scalar q = v * v.adj := scalar_entry_self _
  have hne : q ≠ 0 := by rw [Ne, ← scalar_eq_zero, hq]; exact rowGram_ne_zero h
  have hs : star q = q := by rw [← scalar_inj, ← adj_scalar, hq, adj_mul, adj_adj]
  refine ⟨v.adj * scalar q⁻¹, hp.mul (hp.adj hv) (hp.inv ?_), ?_, ?_⟩
  · rw [hq]; exact hp.mul hv (hp.adj hv)
  · rw [adj_mul, adj_mul, adj_adj, adj_scalar, star_inv₀, hs, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, ← hq, ← scalar_mul,
      mul_inv_cancel₀ hne, scalar_one, one_mul]

/- Construct X with XA the row-space projector. Split off the projector p
associated to one row; then B=A-Ap has that row zero. By induction,
get Y with YB the projector for B, orthogonal to p. Choose X so XA is
the sum YB+p; it is Hermitian and fixes all rows of A as required. -/
private theorem ElimClosed.elimRows (hp : ElimClosed P)
    {A : QMat ι κ} {a b} (hA : P A a b) :
    ∃ X : QMat κ ι, P X b a ∧ (X * A).adj = X * A ∧ A * (X * A) = A := by
  classical
  obtain ⟨s, hs⟩ := A.exists_rows
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have h := hs.diagId_mul
    rw [diagId_empty, zero_mul] at h
    exact ⟨0, hp.zero .., by simp, by rwa [zero_mul, mul_zero]⟩
  | @insert i s _ ih =>
    have he := hp.basisRow a i
    let v : QRow κ := unitRow i * A
    have hv : P v _ b := hp.mul he hA
    obtain ⟨u, hu, hsymm, hv⟩ := hp.singleRow hv
    let p := u * v
    change p.adj = p at hsymm
    have hidem : p * p = p := (mul_assoc u v p).trans (congrArg (u * ·) hv)
    let B := A - A * p
    have hB : P B a b := hp.sub hA (hp.mul hA (hp.mul hu (hp.mul he hA)))
    have hsB : B.Rows s := by
      have hB' : B.Rows (insert i s) := hs.sub (hs.mul _)
      intro k j hk
      rcases Finset.mem_insert.mp (hB' hk) with rfl | h
      · exfalso
        have hi : unitRow k * B = 0 := by
          unfold B
          rw [mul_sub, ← mul_assoc]
          exact sub_eq_zero.mpr hv.symm
        exact hk (by rw [← unitRow_mul_apply _ _ (), hi, zero_apply])
      · exact h
    obtain ⟨Y, hY, hsymm', hfix⟩ := ih hB hsB
    let Z := u * unitRow i
    have hZ : P Z b a := hp.mul hu he
    have hZA : Z * A = p := mul_assoc u (unitRow i) A
    let X := Y - (Y * A) * Z + Z
    have hX : P X b a := hp.add (hp.sub hY (hp.mul (hp.mul hY hA) hZ)) hZ
    have hXA : X * A = Y * B + p := by
      unfold X B
      rw [add_mul, sub_mul, mul_assoc (Y * A), hZA, mul_sub, mul_assoc]
    refine ⟨X, hX, by rw [hXA, adj_add, hsymm', hsymm], ?_⟩
    have ho : p * (Y * B) = 0 := by
      rw [← adj_eq_iff, adj_mul, hsymm', hsymm, mul_assoc]
      have h : B * p = 0 := by
        unfold B; rw [sub_mul, mul_assoc, hidem, sub_self]
      rw [h, mul_zero, adj_zero]
    have hYA : A * (Y * B) = B := by
      calc
        _ = (B + A * p) * (Y * B) := by rw [show B + A * p = A from sub_add_cancel ..]
        _ = B := by rw [add_mul, hfix, mul_assoc, ho, mul_zero, add_zero]
    rw [hXA, mul_add, hYA]
    exact sub_add_cancel ..

private theorem ElimClosed.exists_isPinv (hp : ElimClosed P)
    {A : QMat ι κ} {a b} (hA : P A a b) :
    ∃ X : QMat κ ι, P X b a ∧ A.IsPinv X := by
  obtain ⟨X, hX, hs, h⟩ := hp.elimRows hA
  obtain ⟨Z, hZ, hsZ, h'⟩ := hp.elimRows (hp.adj hA)
  let Y := Z.adj
  have hsY : (A * Y).adj = A * Y := by
    rw [adj_mul, show Y.adj = Z from adj_adj _]
    rw [adj_mul, adj_adj] at hsZ
    exact hsZ.symm
  have hy : A * Y * A = A := by
    rw [← adj_eq_iff, adj_mul, adj_mul, show Y.adj = Z from adj_adj _]
    exact h'
  let W := X * A * Y
  have ha : A * W = A * Y := by unfold W; rw [← mul_assoc, h]
  have hb : W * A = X * A := by unfold W; rw [mul_assoc X, mul_assoc X, hy]
  refine ⟨W, hp.mul (hp.mul hX hA) (hp.adj hZ), by rw [ha, hy], ?_, by rwa [ha], by rwa [hb]⟩
  rw [hb, mul_assoc, ha]
  exact (mul_assoc X A Y).symm

theorem exists_isPinv (A : QMat ι κ) : ∃ X, A.IsPinv X :=
  have hp : ElimClosed (C := Unit) (fun _ _ _ => True) := by constructor <;> intros <;> trivial
  let ⟨X, _, h⟩ := hp.exists_isPinv (A := A) (a := fun _ => ()) (b := fun _ => ()) trivial
  ⟨X, h⟩

end Elimination

section Pinv

theorem isPinv_pinv (A : QMat ι κ) : A.IsPinv A.pinv := by
  have h := exists_isPinv A
  rw [pinv, dite_eq_left h]
  exact h.choose_spec

variable {A : QMat ι κ} {X Y : QMat κ ι}

theorem IsPinv.unique (hx : A.IsPinv X) (hy : A.IsPinv Y) : X = Y := by
  have h : X * A = Y * A := by
    calc
      _ = (X * A * (Y * A)).adj := by rw [mul_assoc, ← mul_assoc A, hy.aba, hx.adj_ba]
      _ = _ := by rw [adj_mul, hx.adj_ba, hy.adj_ba, mul_assoc, ← mul_assoc A, hx.aba]
  have h' : A * X = A * Y := by
    calc
      _ = (A * Y * (A * X)).adj := by rw [← mul_assoc, hy.aba, hx.adj_ab]
      _ = _ := by rw [adj_mul, hx.adj_ab, hy.adj_ab, ← mul_assoc, hx.aba]
  calc
    X = X * A * X := hx.bab.symm
    _ = Y := by rw [h, mul_assoc, h', ← mul_assoc, hy.bab]

theorem IsPinv.pinv_eq (hx : A.IsPinv X) : A.pinv = X := (isPinv_pinv _).unique hx

theorem isPinv_iff : A.IsPinv X ↔ A.pinv = X :=
  ⟨IsPinv.pinv_eq, fun h => h ▸ isPinv_pinv A⟩

theorem IsPinv.symm (hx : A.IsPinv X) : X.IsPinv A :=
  ⟨hx.bab, hx.aba, hx.adj_ba, hx.adj_ab⟩

theorem IsPinv.adj (hx : A.IsPinv X) : A.adj.IsPinv X.adj := by
  constructor
  · rw [mul_assoc, ← adj_mul, ← adj_mul, hx.aba]
  · rw [mul_assoc, ← adj_mul, ← adj_mul, hx.bab]
  · rw [← adj_mul, hx.adj_ba, hx.adj_ba]
  · rw [← adj_mul, hx.adj_ab, hx.adj_ab]

variable (A)

@[simp] theorem pinv_pinv : A.pinv.pinv = A := (isPinv_pinv _).symm.pinv_eq

@[simp] theorem pinv_adj : A.adj.pinv = A.pinv.adj := (isPinv_pinv _).adj.pinv_eq

@[simp] theorem pinv_zero : (0 : QMat ι κ).pinv = 0 := by
  apply IsPinv.pinv_eq; constructor <;> simp

theorem pinv_of_mul_adj_mul (h : A * A.adj * A = A) : A.pinv = A.adj := by
  refine IsPinv.pinv_eq ⟨h, ?_, by simp, by simp⟩
  rw [← adj_eq_iff, adj_mul, adj_mul, adj_adj, ← mul_assoc, h]

theorem pinv_of_mul_adj [Finite ι] (h : A * A.adj = 1) : A.pinv = A.adj :=
  pinv_of_mul_adj_mul A (by rw [h, one_mul])

theorem pinv_of_adj_mul [Finite κ] (h : A.adj * A = 1) : A.pinv = A.adj :=
  pinv_of_mul_adj_mul A (by rw [mul_assoc, h, mul_one])

@[simp] theorem pinv_one [Finite ι] : (1 : QMat ι ι).pinv = 1 := by
  rw [pinv_of_mul_adj _ (by simp), adj_one]

theorem pinv_of_proj {p : QMat ι ι} (hs : p.adj = p) (hid : p * p = p) : p.pinv = p := by
  rw [pinv_of_mul_adj_mul _ (by rw [hs, hid, hid]), hs]

@[simp] theorem pinv_diagId (s : Finset ι) : (diagId s).pinv = diagId s :=
  pinv_of_proj (adj_diagId _) (diagId_self _)

@[simp] theorem mul_pinv_mul : A * A.pinv * A = A := (isPinv_pinv _).aba

@[simp] theorem pinv_mul_pinv : A.pinv * A * A.pinv = A.pinv := (isPinv_pinv _).bab

@[simp] theorem mul_pinv_mul' : A * (A.pinv * A) = A := by rw [← mul_assoc, mul_pinv_mul]

@[simp] theorem pinv_mul_pinv' : A.pinv * (A * A.pinv) = A.pinv := by
  rw [← mul_assoc, pinv_mul_pinv]

theorem pinv_mul_self : A.pinv * A = A.rowProj := rfl
theorem mul_pinv_self : A * A.pinv = A.colProj := rfl

@[simp] theorem adj_rowProj : A.rowProj.adj = A.rowProj := (isPinv_pinv _).adj_ba

@[simp] theorem adj_colProj : A.colProj.adj = A.colProj := (isPinv_pinv _).adj_ab

@[simp] theorem rowProj_adj : A.adj.rowProj = A.colProj := by
  rw [rowProj, pinv_adj, ← adj_mul, mul_pinv_self, adj_colProj]

@[simp] theorem colProj_adj : A.adj.colProj = A.rowProj := by
  rw [colProj, pinv_adj, ← adj_mul, pinv_mul_self, adj_rowProj]

@[simp] theorem rowProj_pinv : A.pinv.rowProj = A.colProj := by
  rw [rowProj, pinv_pinv, mul_pinv_self]

@[simp] theorem colProj_pinv : A.pinv.colProj = A.rowProj := by
  rw [colProj, pinv_pinv, pinv_mul_self]

@[simp] theorem mul_rowProj : A * A.rowProj = A := mul_pinv_mul' A

@[simp] theorem colProj_mul : A.colProj * A = A := mul_pinv_mul A

@[simp] theorem rowProj_mul_pinv : A.rowProj * A.pinv = A.pinv := pinv_mul_pinv A

@[simp] theorem pinv_mul_colProj : A.pinv * A.colProj = A.pinv := pinv_mul_pinv' A

@[simp] theorem rowProj_zero : (0 : QMat ι κ).rowProj = 0 := by simp [rowProj]

@[simp] theorem rowProj_one [Finite ι] : (1 : QMat ι ι).rowProj = 1 := by simp [rowProj]

@[simp] theorem rowProj_diagId (s : Finset ι) : (diagId s).rowProj = diagId s := by simp [rowProj]

@[simp] theorem rowProj_mul_self : A.rowProj * A.rowProj = A.rowProj := by
  simp [rowProj, mul_assoc]

@[simp] theorem pinv_rowProj : A.rowProj.pinv = A.rowProj :=
  pinv_of_proj (adj_rowProj _) (rowProj_mul_self _)

@[simp] theorem rowProj_rowProj : A.rowProj.rowProj = A.rowProj := by
  rw [rowProj, pinv_rowProj, rowProj_mul_self]

@[simp] theorem colProj_rowProj : A.rowProj.colProj = A.rowProj := by
  rw [colProj, pinv_rowProj, rowProj_mul_self]

@[simp] theorem colProj_zero : (0 : QMat ι κ).colProj = 0 := by simp [colProj]

@[simp] theorem colProj_one [Finite ι] : (1 : QMat ι ι).colProj = 1 := by simp [colProj]

@[simp] theorem colProj_diagId (s : Finset ι) : (diagId s).colProj = diagId s := by simp [colProj]

@[simp] theorem colProj_mul_self : A.colProj * A.colProj = A.colProj := by
  simp [colProj, mul_assoc]

@[simp] theorem pinv_colProj : A.colProj.pinv = A.colProj :=
  pinv_of_proj (adj_colProj _) (colProj_mul_self _)

@[simp] theorem colProj_colProj : A.colProj.colProj = A.colProj := by
  rw [colProj, pinv_colProj, colProj_mul_self]

@[simp] theorem rowProj_colProj : A.colProj.rowProj = A.colProj := by
  rw [rowProj, pinv_colProj, colProj_mul_self]

end Pinv

theorem ElimClosed.pinv {C : Type}
    {P : ∀ {ι κ : Type}, QMat ι κ → (ι → C) → (κ → C) → Prop}
    (hp : ElimClosed P) {A : QMat ι κ} {a b} (hA : P A a b) : P A.pinv b a := by
  obtain ⟨X, hX, h⟩ := hp.exists_isPinv hA
  rw [h.pinv_eq]
  exact hX

section Entries

variable {S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ] [InvMemClass S ℍ]
variable {A : QMat ι κ} {s : S}

theorem EntriesIn.pinv (h : A.EntriesIn s) : A.pinv.EntriesIn s := by
  have hp : ElimClosed (C := Unit) (fun A _ _ => A.EntriesIn s) :=
    { zero := fun _ _ => entriesIn_zero s
      add := EntriesIn.add
      sub := EntriesIn.sub
      mul := EntriesIn.mul
      adj := EntriesIn.adj
      basisRow := fun _ i => entriesIn_unitRow s i
      inv := fun h => entriesIn_scalar.mpr (inv_mem (entriesIn_scalar.mp h)) }
  exact hp.pinv (a := fun _ => ()) (b := fun _ => ()) h

theorem EntriesIn.rowProj (h : A.EntriesIn s) : A.rowProj.EntriesIn s :=
  h.pinv.mul h

theorem EntriesIn.colProj (h : A.EntriesIn s) : A.colProj.EntriesIn s :=
  h.mul h.pinv

end Entries

section Full

variable {A : QMat ι κ}

theorem IsFullRow.cancel (h : A.IsFullRow) {B C : QMat η ι} (he : B * A = C * A) : B = C := by
  refine ext_row fun i => h.injective ?_
  rw [rowMap_apply, rowMap_apply, mul_assoc, mul_assoc, he]

theorem IsFullCol.cancel (h : A.IsFullCol) {B C : QMat κ η} (he : A * B = A * C) : B = C := by
  refine ext_col fun j => h.injective ?_
  rw [colMap_apply, colMap_apply, ← mul_assoc, ← mul_assoc, he]

theorem IsFullRow.mul_eq_iff (h : A.IsFullRow) {B C : QMat η ι} : B * A = C * A ↔ B = C :=
  ⟨h.cancel, fun e => by rw [e]⟩

theorem IsFullCol.mul_eq_iff (h : A.IsFullCol) {B C : QMat κ η} : A * B = A * C ↔ B = C :=
  ⟨h.cancel, fun e => by rw [e]⟩

theorem IsFullRow.mul_eq_zero_iff (h : A.IsFullRow) {B : QMat η ι} : B * A = 0 ↔ B = 0 := by
  rw [← zero_mul (ι := η) A, h.mul_eq_iff]

theorem IsFullCol.mul_eq_zero_iff (h : A.IsFullCol) {B : QMat κ η} : A * B = 0 ↔ B = 0 := by
  rw [← mul_zero (γ := η) A, h.mul_eq_iff]

theorem IsFullRow.row_ne_zero (h : A.IsFullRow) (i : ι) : unitRow i * A ≠ 0 :=
  fun he => one_ne_zero (single_eq_zero.mp (show single () i 1 = 0 from h _ he))

theorem IsFullCol.col_ne_zero (h : A.IsFullCol) (j : κ) : A * unitCol j ≠ 0 :=
  fun he => one_ne_zero (single_eq_zero.mp (show single j () 1 = 0 from h _ he))

theorem IsFullRow.finite (h : A.IsFullRow) : Finite ι := by
  obtain ⟨s, hs⟩ := A.exists_rows
  have h' (i : ι) : i ∈ s := by
    by_contra hi
    exact h.row_ne_zero i (ext fun _ _ => by rw [unitRow_mul_apply, zero_apply, hs.eq_zero hi])
  exact Finite.of_injective (fun i => (⟨i, h' i⟩ : s)) (fun _ _ e => congrArg Subtype.val e)

theorem IsFullCol.finite (h : A.IsFullCol) : Finite κ := h.adj.finite

variable {B : QMat κ η}

theorem IsFullRow.mul (ha : A.IsFullRow) (hb : B.IsFullRow) : (A * B).IsFullRow := by
  intro x hx
  rw [← mul_assoc] at hx
  exact ha _ (hb _ hx)

theorem IsFullCol.mul (ha : A.IsFullCol) (hb : B.IsFullCol) : (A * B).IsFullCol := by
  intro x hx
  rw [mul_assoc] at hx
  exact hb _ (ha _ hx)

theorem IsFullRow.of_mul (h : (A * B).IsFullRow) : A.IsFullRow :=
  fun x hx => h x (by rw [← mul_assoc, hx, zero_mul])

theorem IsFullCol.of_mul (h : (A * B).IsFullCol) : B.IsFullCol :=
  fun x hx => h x (by rw [mul_assoc, hx, mul_zero])

@[simp] theorem isFullRow_one [Finite ι] : (1 : QMat ι ι).IsFullRow := by simp [IsFullRow]

@[simp] theorem isFullCol_one [Finite ι] : (1 : QMat ι ι).IsFullCol := by simp [IsFullCol]

theorem isFullRow_of_mul_eq_one [Finite ι] {X : QMat κ ι} (h : A * X = 1) : A.IsFullRow :=
  IsFullRow.of_mul (show (A * X).IsFullRow by rw [h]; exact isFullRow_one)

theorem isFullCol_of_mul_eq_one [Finite κ] {X : QMat κ ι} (h : X * A = 1) : A.IsFullCol :=
  IsFullCol.of_mul (show (X * A).IsFullCol by rw [h]; exact isFullCol_one)

theorem IsFullRow.mul_pinv_self [Finite ι] (h : A.IsFullRow) : A * A.pinv = 1 :=
  h.cancel (by rw [mul_pinv_mul, one_mul])

theorem IsFullCol.pinv_mul_self [Finite κ] (h : A.IsFullCol) : A.pinv * A = 1 :=
  h.cancel (by rw [mul_pinv_mul', mul_one])

@[simp] theorem colProj_eq_one [Finite ι] : A.colProj = 1 ↔ A.IsFullRow :=
  ⟨fun he => isFullRow_of_mul_eq_one (X := A.pinv) he, IsFullRow.mul_pinv_self⟩

@[simp] theorem rowProj_eq_one [Finite κ] : A.rowProj = 1 ↔ A.IsFullCol :=
  ⟨fun he => isFullCol_of_mul_eq_one (X := A.pinv) he, IsFullCol.pinv_mul_self⟩

theorem IsFullRow.pinv (h : A.IsFullRow) : A.pinv.IsFullCol :=
  have := h.finite
  isFullCol_of_mul_eq_one h.mul_pinv_self

theorem IsFullCol.pinv (h : A.IsFullCol) : A.pinv.IsFullRow :=
  have := h.finite
  isFullRow_of_mul_eq_one h.pinv_mul_self

@[simp] theorem isFullRow_pinv : A.pinv.IsFullRow ↔ A.IsFullCol :=
  ⟨fun h => by simpa only [pinv_pinv] using h.pinv, IsFullCol.pinv⟩

@[simp] theorem isFullCol_pinv : A.pinv.IsFullCol ↔ A.IsFullRow :=
  ⟨fun h => by simpa only [pinv_pinv] using h.pinv, IsFullRow.pinv⟩

theorem isFullRow_select [Finite ι] {f : ι → κ} (hf : Function.Injective f) :
    (select f).IsFullRow :=
  isFullRow_of_mul_eq_one (select_mul_adj hf)

@[simp] theorem isFullRow_pick (s : Finset ι) : (pick s).IsFullRow :=
  isFullRow_of_mul_eq_one (pick_mul_adj s)

@[simp] theorem isFullRow_unitRow (i : ι) : (unitRow i).IsFullRow :=
  isFullRow_of_mul_eq_one (unitRow_mul_unitCol_self i)

@[simp] theorem isFullCol_unitCol (i : ι) : (unitCol i).IsFullCol :=
  isFullCol_of_mul_eq_one (unitRow_mul_unitCol_self i)

theorem IsFullRow.ne_zero [Nonempty ι] (h : A.IsFullRow) : A ≠ 0 :=
  fun he => h.row_ne_zero (Classical.arbitrary _) (by rw [he, mul_zero])

theorem IsFullCol.ne_zero [Nonempty κ] (h : A.IsFullCol) : A ≠ 0 :=
  fun he => h.col_ne_zero (Classical.arbitrary _) (by rw [he, zero_mul])

theorem scalar_mul_eq_zero {q : ℍ} {v : QRow κ} :
    scalar q * v = 0 ↔ q = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_cases hq : q = 0
    · exact Or.inl hq
    right
    have h' : scalar q⁻¹ * (scalar q * v) = 0 := by rw [h, mul_zero]
    rwa [← mul_assoc, ← scalar_mul, inv_mul_cancel₀ hq, scalar_one, one_mul] at h'
  · rintro (rfl | rfl) <;> simp

theorem isFullRow_row {v : QRow κ} : v.IsFullRow ↔ v ≠ 0 := by
  refine ⟨IsFullRow.ne_zero, fun h x hx => ?_⟩
  rw [← scalar_entry_self x] at hx ⊢
  exact scalar_eq_zero.mpr ((scalar_mul_eq_zero.mp hx).resolve_right h)

theorem isFullCol_col {v : QCol ι} : v.IsFullCol ↔ v ≠ 0 := by
  rw [← isFullRow_adj, isFullRow_row]
  exact not_congr (by rw [← adj_zero (ι := ι), adj_eq_iff])

end Full

end OAI.NumberTheory.BSD.RADCOM.QMat
