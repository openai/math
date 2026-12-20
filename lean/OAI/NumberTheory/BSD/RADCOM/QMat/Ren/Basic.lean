module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Ren.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Entries

/-!
# Renaming along injections

Algebraic consequences of injectivity (possibly just on the finite
support under consideration). Also coefficient restrictions under
arbitrary renaming.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ ε : Type}
variable {s : Finset ι} {t : Finset κ} {f : ι → γ} {g : κ → δ}
variable {A B : QMat ι κ}

section Entries

variable {S : Type} [SetLike S ℍ] [SubringClass S ℍ] {u : S}

@[simp] theorem entriesIn_selectOn (u : S) (s : Finset ι) (f : ι → κ) :
    (selectOn s f).EntriesIn u := by
  classical
  intro i j
  rw [selectOn_apply]; split
  · exact one_mem u
  · exact zero_mem u

theorem entriesIn_adj_selectOn (u : S) (s : Finset ι) (f : ι → κ) :
    (selectOn s f).adj.EntriesIn u := by
  classical
  intro i j
  rw [adj_apply, selectOn_apply]; split
  · rw [star_one]; exact one_mem u
  · rw [star_zero]; exact zero_mem u

theorem EntriesIn.renR (h : A.EntriesIn u) (g : κ → δ) :
    (A.renR g).EntriesIn u := by
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [ht.renR_eq]
  exact h.mul (entriesIn_selectOn u _ _)

theorem EntriesIn.renL (h : A.EntriesIn u) (f : ι → γ) :
    (A.renL f).EntriesIn u := by
  obtain ⟨s, hs⟩ := A.exists_rows
  rw [hs.renL_eq]
  exact (entriesIn_adj_selectOn u _ _).mul h

theorem EntriesIn.ren (h : A.EntriesIn u) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).EntriesIn u :=
  (h.renL f).renR g

end Entries

section Misc

theorem mul_adj_selectOn_apply (A : QMat ι δ) (g : κ → δ)
    (i) {j} (hj : j ∈ t) :
    (A * (selectOn t g).adj) i j = A i (g j) := by
  rw [← adj_adj (A * _), adj_mul, adj_adj, adj_apply, selectOn_mul_apply hj,
    adj_apply, star_star]

theorem diagId_mul_selectOn [DecidableEq ι] (s s' : Finset ι) (f : ι → κ) :
    diagId s * selectOn s' f = selectOn (s ∩ s') f := by
  classical
  refine ext fun i j => ?_
  by_cases hi : i ∈ s <;> simp [diagId_mul_apply, selectOn_apply, hi]

@[simp] theorem renR_select [Finite ι] (f : ι → κ) (g : κ → γ) :
    (select f).renR g = select (g ∘ f) := by
  classical
  apply ext_row
  intro i
  have aux {δ : Type} (h : ι → δ) :
      unitRow i * select h = unitRow (h i) :=
    ext fun _ _ => by rw [unitRow_mul_apply, select_apply, unitRow_apply, eq_comm (a := h i)]
  rw [← renR_mul, aux, renR_unitRow, aux]
  rfl

@[simp] theorem renR_selectOn (s : Finset ι) (f : ι → κ) (g : κ → γ) :
    (selectOn s f).renR g = selectOn s (g ∘ f) := by
  unfold selectOn
  rw [renR_mul, renR_select]
  rfl

@[simp] theorem renR_diagId (s : Finset ι) (f : ι → κ) :
    (diagId s).renR f = selectOn s f := by
  rw [← selectOn_id, renR_selectOn, Function.comp_id]

@[simp] theorem renL_diagId (s : Finset ι) (f : ι → κ) :
    (diagId s).renL f = (selectOn s f).adj := by
  rw [renL, adj_diagId, renR_diagId]

@[simp] theorem renR_one [Finite ι] (f : ι → κ) :
    (1 : QMat ι ι).renR f = select f := by
  rw [renR_eq_mul_select, one_mul]

@[simp] theorem renL_one [Finite ι] (f : ι → κ) :
    (1 : QMat ι ι).renL f = (select f).adj := by
  rw [renL_eq_adj_select_mul, mul_one]

@[simp] theorem renR_single (i : ι) (j : κ) (q : ℍ) (g : κ → γ) :
    (single i j q).renR g = single i (g j) q := by
  rw [← ren_id_left, ren_single, id_eq]

@[simp] theorem renL_single (i : ι) (j : κ) (q : ℍ) (f : ι → γ) :
    (single i j q).renL f = single (f i) j q := by
  rw [← ren_id_right, ren_single, id_eq]

end Misc

theorem selectOn_mul_adj (hf : Set.InjOn f s) :
    selectOn s f * (selectOn s f).adj = diagId s := by
  have hinj : Function.Injective (fun i : s => f i) :=
    fun i j h => Subtype.ext (hf i.prop j.prop h)
  rw [selectOn, adj_mul, adj_adj, mul_assoc, ← mul_assoc (select _), select_mul_adj hinj,
    one_mul, adj_mul_pick]

theorem ren_diagId [DecidableEq γ] (hf : Set.InjOn f s) :
    (diagId s).ren f f = diagId (s.image f) := by
  rw [diagId_eq_sum_single, ren_sum, diagId_eq_sum_single, Finset.sum_image hf]
  simp only [ren_single]

theorem adj_mul_selectOn [DecidableEq γ] (hf : Set.InjOn f s) :
    (selectOn s f).adj * selectOn s f = diagId (s.image f) := by
  rw [← ren_diagId hf, (on_diagId s).ren_eq, mul_assoc,
    (rows_selectOn s f).diagId_mul]

theorem Cols.renR_mul_adj_selectOn (h : A.Cols t) (hg : Set.InjOn g t) :
    A.renR g * (selectOn t g).adj = A := by
  rw [h.renR_eq, mul_assoc, selectOn_mul_adj hg, h.mul_diagId]

theorem Rows.selectOn_mul_renL (h : A.Rows s) (hf : Set.InjOn f s) :
    selectOn s f * A.renL f = A := by
  rw [h.renL_eq, ← mul_assoc, selectOn_mul_adj hf, h.diagId_mul]

theorem selectOn_mul_ren_mul_adj_selectOn (h : A.Rows s) (k : A.Cols t)
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) :
    selectOn s f * A.ren f g * (selectOn t g).adj = A := by
  rw [mul_assoc, ren, (k.renL f).renR_mul_adj_selectOn hg, h.selectOn_mul_renL hf]

theorem Cols.renR_apply (h : A.Cols t) (hg : Set.InjOn g t) (i) {j} (hj : j ∈ t) :
    A.renR g i (g j) = A i j := by
  rw [← mul_adj_selectOn_apply _ _ i hj, h.renR_mul_adj_selectOn hg]

theorem Rows.renL_apply (h : A.Rows s) (hf : Set.InjOn f s) {i} (hi : i ∈ s) (j) :
    A.renL f (f i) j = A i j := by
  rw [← selectOn_mul_apply hi, h.selectOn_mul_renL hf]

theorem ren_apply_of_injOn (h : A.Rows s) (k : A.Cols t)
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) {i j} (hi : i ∈ s) (hj : j ∈ t) :
    A.ren f g (f i) (g j) = A i j := by
  rw [ren, (k.renL f).renR_apply hg _ hj, h.renL_apply hf hi]

theorem On.ren_apply {A : QMat ι ι} (h : A.On s) (hf : Set.InjOn f s)
    {i j} (hi : i ∈ s) (hj : j ∈ s) :
    A.ren f f (f i) (f j) = A i j :=
  ren_apply_of_injOn h.1 h.2 hf hf hi hj

open Filter in
theorem renR_apply (A : QMat ι κ) (hg : Function.Injective g) (i j) :
    A.renR g i (g j) = A i j := by
  obtain ⟨t, ht, hj⟩ := (A.eventually_cols.and (eventually_finset_mem_atTop j)).exists
  exact ht.renR_apply hg.injOn _ hj

open Filter in
theorem renL_apply (A : QMat ι κ) (hf : Function.Injective f) (i j) :
    A.renL f (f i) j = A i j := by
  obtain ⟨s, hs, hi⟩ := (A.eventually_rows.and (eventually_finset_mem_atTop i)).exists
  exact hs.renL_apply hf.injOn hi _

theorem ren_apply (A : QMat ι κ) (hf : Function.Injective f) (hg : Function.Injective g)
    (i j) :
    A.ren f g (f i) (g j) = A i j := by
  rw [ren, renR_apply _ hg, renL_apply _ hf]

theorem Cols.renR_eq_zero (h : A.Cols t) (hg : Set.InjOn g t) :
    A.renR g = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rw [← h.renR_mul_adj_selectOn hg, h0, zero_mul]
  · rintro rfl; simp

theorem Rows.renL_eq_zero (h : A.Rows s) (hf : Set.InjOn f s) :
    A.renL f = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rw [← h.selectOn_mul_renL hf, h0, mul_zero]
  · rintro rfl; simp

theorem ren_eq_zero_of_injOn (h : A.Rows s) (k : A.Cols t)
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) :
    A.ren f g = 0 ↔ A = 0 :=
  ((k.renL f).renR_eq_zero hg).trans (h.renL_eq_zero hf)

theorem renR_injective (hg : Function.Injective g) :
    Function.Injective (fun A : QMat ι κ => A.renR g) := by
  intro A B h
  change A.renR g = B.renR g at h
  exact ext fun i j => by rw [← renR_apply _ hg, h, renR_apply _ hg]

theorem renL_injective (hf : Function.Injective f) :
    Function.Injective (fun A : QMat ι κ => A.renL f) := by
  intro A B h
  change A.renL f = B.renL f at h
  exact ext fun i j => by rw [← renL_apply _ hf, h, renL_apply _ hf]

theorem ren_injective (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (fun A : QMat ι κ => A.ren f g) :=
  fun _ _ h => renL_injective hf (renR_injective hg h)

theorem renR_eq_zero (hg : Function.Injective g) :
    A.renR g = 0 ↔ A = 0 :=
  (renR_injective hg).eq_iff' (renR_zero g)

theorem renL_eq_zero (hf : Function.Injective f) :
    A.renL f = 0 ↔ A = 0 :=
  (renL_injective hf).eq_iff' (renL_zero f)

theorem ren_eq_zero (hf : Function.Injective f) (hg : Function.Injective g) :
    A.ren f g = 0 ↔ A = 0 :=
  (ren_injective hf hg).eq_iff' (ren_zero f g)

theorem renR_mul_renL_of_injOn {B : QMat κ γ}
    (h : A.Cols t) (k : B.Rows t) (hg : Set.InjOn g t) :
    A.renR g * B.renL g = A * B := by
  rw [k.renL_eq, ← mul_assoc, h.renR_mul_adj_selectOn hg]

theorem renR_mul_renL (A : QMat ι κ) (B : QMat κ γ) (hg : Function.Injective g) :
    A.renR g * B.renL g = A * B := by
  obtain ⟨t, h, k⟩ := (A.eventually_cols.and B.eventually_rows).exists
  exact renR_mul_renL_of_injOn h k hg.injOn

theorem ren_mul_ren_of_injOn {ζ : Type} {B : QMat κ ε}
    (h : A.Cols t) (k : B.Rows t) (hg : Set.InjOn g t)
    (f : ι → γ) (f' : ε → ζ) :
    A.ren f g * B.ren g f' = (A * B).ren f f' := by
  rw [ren, ← renL_renR, ren_mul]
  exact renR_mul_renL_of_injOn (h.renL f) (k.renR f') hg

theorem ren_mul_ren {ζ : Type} (A : QMat ι κ) (B : QMat κ ε)
    (hg : Function.Injective g) (f : ι → γ) (f' : ε → ζ) :
    A.ren f g * B.ren g f' = (A * B).ren f f' := by
  rw [ren, ← renL_renR, ren_mul, renR_mul_renL _ _ hg]

theorem On.tr_ren {A : QMat ι ι} (h : A.On s) (hf : Set.InjOn f s) :
    (A.ren f f).tr = A.tr := by
  rw [h.ren_eq, tr_mul_comm, ← mul_assoc, selectOn_mul_adj hf, h.1.diagId_mul]

theorem tr_ren (A : QMat ι ι) (hf : Function.Injective f) :
    (A.ren f f).tr = A.tr := by
  obtain ⟨s, h⟩ := A.exists_on
  exact h.tr_ren hf.injOn

section Equiv

def renEquiv (f : ι ≃ γ) (g : κ ≃ δ) : QMat ι κ ≃ₗ[ℝ] QMat γ δ where
  __ := renLinear f g
  invFun B := B.ren f.symm g.symm
  left_inv A := by
    change (A.ren f g).ren _ _ = _
    simp
  right_inv B := by
    change (B.ren _ _).ren f g = _
    simp

@[simp] theorem renEquiv_apply (f : ι ≃ γ) (g : κ ≃ δ) (A) :
    renEquiv f g A = A.ren f g := rfl

@[simp] theorem symm_renEquiv (f : ι ≃ γ) (g : κ ≃ δ) :
    (renEquiv f g).symm = renEquiv f.symm g.symm :=
  LinearEquiv.ext fun _ => rfl

theorem ren_equiv_apply (A : QMat ι κ) (f : ι ≃ γ) (g : κ ≃ δ) (i j) :
    A.ren f g i j = A (f.symm i) (g.symm j) := by
  simpa using A.ren_apply f.injective g.injective (f.symm i) (g.symm j)

theorem ren_one [Finite ι] [Finite γ] (hf : Function.Bijective f) :
    (1 : QMat ι ι).ren f f = 1 := by
  classical
  apply ext
  intro i j
  obtain ⟨i, rfl⟩ := hf.surjective i
  obtain ⟨j, rfl⟩ := hf.surjective j
  rw [ren_apply _ hf.injective hf.injective, one_apply, one_apply, hf.injective.eq_iff]

end Equiv

end OAI.NumberTheory.BSD.RADCOM.QMat
