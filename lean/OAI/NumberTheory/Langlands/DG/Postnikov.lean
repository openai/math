module

public import OAI.NumberTheory.Langlands.DG.Flat
import OAI.NumberTheory.Langlands.DG.Induct

/-!
# Decomposing a complex into layers

For a complex with cells in shifts n to 0, build triangles almost
a ribbon of the layer matrices, with right tip the complex itself.

We iterate cones explicitly and maintain an invariant (`Head`) exhibiting
the current tip as the normalized stupid prefix.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.cpx

open CategoryTheory.Langlands

open _root_.CategoryTheory Preadditive Limits
universe u v
variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  {A B T : (cpx C).Obj}

variable (A)

/-- Normalized prefix: shifts ≥ k desuspended k times. -/
structure Head (k : ℤ) where
  obj : (cpx C).Obj
  ix : obj.idx → A.idx
  inj : Function.Injective ix
  ran (j) : j ∈ Set.range ix ↔ k ≤ A.shift j
  sh (i) : obj.shift i = A.shift (ix i) - k
  iso (i) : obj.cell i ≅ A.cell (ix i)
  comm (i j) : (iso i).hom ≫ A.d (ix i) (ix j) = obj.d i j ≫ (iso j).hom

/-- Enumeration of layer cells (this allows clients to specify indexing). -/
structure Layer (k : ℤ) where
  idx : Fidx
  ix : idx → A.idx
  inj : Function.Injective ix
  ran (j) : j ∈ Set.range ix ↔ A.shift j = k

variable {A}

section

variable {k l : ℤ}

@[instance_reducible] def Layer.cell (L : Layer A k) (i : L.idx) := A.cell (L.ix i)

def Layer.d (K : Layer A k) (L : Layer A l) :
    flat K.cell ⟶ flat L.cell :=
  flatMap _ _ (fun i j => A.d (K.ix i) (L.ix j))

lemma Layer.eq (L : Layer A k) (i) : A.shift (L.ix i) = k :=
  (L.ran _).mp ⟨i, rfl⟩

variable (H : Head A l) (L : Layer A k) (e : l = k + 1)

lemma Head.le (i) : l ≤ A.shift (H.ix i) := (H.ran _).mp ⟨i, rfl⟩

def nextMat (i j) : H.obj.cell i ⟶ A.cell (L.ix j) :=
  (H.iso i).hom ≫ A.d (H.ix i) (L.ix j)

include e

lemma next_grade (i j) (w : H.obj.shift i ≠ 0) : nextMat H L i j = 0 := by
  rw [nextMat, A.d_zero, comp_zero]
  rw [L.eq]
  rw [H.sh] at w
  omega

set_option backward.isDefEq.respectTransparency.types false in
lemma next_chain : ChainMap H.obj (flat L.cell) (nextMat H L) where
  grade := next_grade H L e
  comm i j := by
    change (∑ m, nextMat H L i m ≫ (0 : _ ⟶ A.cell (L.ix j))) =
      ∑ m, H.obj.d i m ≫ nextMat H L m j
    simp only [comp_zero, Finset.sum_const_zero, nextMat]
    have p : ∑ m, A.d (H.ix i) (H.ix m) ≫ A.d (H.ix m) (L.ix j) = 0 := by
      rw [← A.d_sq (H.ix i) (L.ix j)]
      refine Fintype.sum_of_injective _ H.inj _ _ (fun m w => ?_) (fun _ => rfl)
      rw [H.ran] at w
      rw [A.d_zero m _ (by rw [L.eq]; omega), comp_zero]
    rw [← comp_zero (f := (H.iso i).hom), ← p, comp_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Category.assoc, H.comm, Category.assoc]

def nextZ : (cpx C).Z H.obj (flat L.cell) :=
  z _ _ _ (next_chain H L e)

omit e

open CategoryTheory.Linear

def csgn (i) : H.obj.cell i ≅ A.cell (H.ix i) where
  hom := sign (H.obj.shift i) • (H.iso i).hom
  inv := sign (H.obj.shift i) • (H.iso i).inv
  hom_inv_id := by rw [smul_comp, comp_smul, smul_smul, sign_sq, one_smul, Iso.hom_inv_id]
  inv_hom_id := by rw [smul_comp, comp_smul, smul_smul, sign_sq, one_smul, Iso.inv_hom_id]

lemma neg_d (i j) :
    (csgn H i).hom ≫ A.d (H.ix i) (H.ix j) = (-H.obj.d i j) ≫ (csgn H j).hom := by
  dsimp only [csgn]
  rw [smul_comp, H.comm, neg_comp, comp_smul]
  obtain hd | w := eq_or_ne (H.obj.shift i) (H.obj.shift j + 1)
  · rw [hd, sign_add, sign_one, mul_neg_one, neg_smul]
  rw [H.obj.d_zero _ _ w]; simp

include e

lemma csgn_next (i j) :
    (csgn H i).hom ≫ A.d (H.ix i) (L.ix j) = nextMat H L i j ≫ 𝟙 _ := by
  dsimp only [csgn]
  rw [smul_comp, Category.comp_id]
  change _ • nextMat H L i j = _
  obtain g | w := eq_or_ne (H.obj.shift i) 0
  · rw [g, sign_zero, one_smul]
  rw [next_grade H L e _ _ w, smul_zero]

def Head.step : Head A k where
  obj := (tw.coneOf (nextZ H L e)).obj
  ix := Sum.elim H.ix L.ix
  inj := Sum.elim_injective.mpr ⟨H.inj, L.inj, fun i j w => by
    have h := H.le i; rw [w, L.eq] at h; omega⟩
  ran j := by
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact le_trans (by omega) (H.le i)
      · exact (L.eq i).ge
    · intro h
      by_cases w : l ≤ A.shift j
      · obtain ⟨i,rfl⟩ := (H.ran j).mpr w
        exact ⟨Sum.inl i,rfl⟩
      · obtain ⟨i,rfl⟩ := (L.ran j).mpr (by omega)
        exact ⟨Sum.inr i,rfl⟩
  sh := by
    rintro (i|i)
    · change H.obj.shift i + 1 = A.shift (H.ix i) - k
      rw [H.sh]; omega
    · change 0 = A.shift (L.ix i) - k
      rw [L.eq, sub_self]
  iso
    | .inl i => csgn H i
    | .inr _ => Iso.refl _
  comm := by
    rintro (i|i) (j|j)
    · exact neg_d ..
    · exact csgn_next H L e i j
    · change 𝟙 _ ≫ A.d (L.ix i) (H.ix j) = 0 ≫ (csgn H j).hom
      rw [Category.id_comp, zero_comp, A.d_zero _ _ (by rw [L.eq]; have := H.le j; omega)]
    · change 𝟙 _ ≫ A.d (L.ix i) (L.ix j) = 0 ≫ 𝟙 (A.cell (L.ix j))
      rw [Category.id_comp, Category.comp_id, A.d_zero _ _ (by rw [L.eq, L.eq]; omega)]

omit e

lemma ent_insert {B T : (cpx C).Obj} (f : (cpx C).Z A B)
    (g : (cpx C).Z (tw.coneOf f).obj T) (i j) :
    ent ((cpx C).zcomp g (tw.coneOf f).i) i j = ent g (Sum.inr i) j := by
  rw [ent_zcomp, Finset.sum_eq_single_of_mem (ι := (tw.coneOf f).obj.idx) (Sum.inr i) (Finset.mem_univ _)]
  · have : ent (tw.coneOf f).i i (Sum.inr i) = 𝟙 (B.cell i) :=
      tw.ident_diag ..
    exact (congrArg (· ≫ ent g (Sum.inr i) j) this).trans (Category.id_comp _)
  · intro k _ w
    have z : ent (tw.coneOf f).i i k = 0 := by
      cases k with
      | inl _ => rfl
      | inr k => exact tw.ident_off _ (by rintro rfl; exact w rfl)
    rw [z, zero_comp]

def Head.f : H.obj ⟶ flat L.cell :=
  (cpx C).π (nextZ H L e)

def Head.g : flat L.cell ⟶ (H.step L e).obj :=
  (cpx C).π (tw.coneOf (nextZ H L e)).i

include e

lemma Head.tri : (cpx C).Tri (H.f L e) (H.g L e) :=
  (tw.coneOf _).tri

lemma Head.comp {m} (M : Layer A m) (p : k = m + 1) :
    H.g L e ≫ (H.step L e).f M p = L.d M := by
  have h :
      (cpx C).zcomp (nextZ (H.step L e) M p) (tw.coneOf (nextZ H L e)).i =
        flatZ L.cell M.cell (fun i j => A.d (L.ix i) (M.ix j)) := by
    refine ent_ext fun i j => ?_
    exact (ent_insert (nextZ H L e) (nextZ (H.step L e) M p) i j).trans
      (Category.id_comp (A.d (L.ix i) (M.ix j)))
  have t := congrArg (cpx C).π h
  erw [DGCat.π_zcomp] at t
  exact t

omit e

lemma Head.done (hb : ∀ i, 0 ≤ A.shift i) (z : l = 0) : Nonempty (H.obj ≅ A) :=
  let p : H.obj.idx ≃ A.idx := Equiv.ofBijective H.ix
    ⟨H.inj, fun j => (H.ran j).mpr (z ▸ hb j)⟩
  ⟨permIso _ _ p (fun i => (H.sh i).trans (by subst l; exact sub_zero _)) H.iso H.comm⟩

def start (hb : ∀ i, A.shift i < l) : Head A l where
  obj := tw.zero _
  ix := Empty.elim
  inj i := Empty.elim i
  ran j := ⟨fun ⟨i,_⟩ => Empty.elim i, fun h => (not_lt_of_ge h (hb j)).elim⟩
  sh i := Empty.elim i
  iso i := Empty.elim i
  comm i := Empty.elim i

end

private def weight (n : ℕ) : ℕ → ℤ
  | 0 => n + 1
  | r+1 => n - r

private lemma weight_eq (n r) : weight n r = (n : ℤ) - r + 1 := by
  cases r <;> rw [weight] <;> omega

variable (n : ℕ) (L : ∀ r : ℕ, Layer A (n - (r : ℤ)))
  (high : ∀ i, A.shift i ≤ n)

private def heads : ∀ r, Head A (weight n r)
  | 0 => start fun i => by rw [weight]; have := high i; omega
  | r+1 => (heads r).step (L r) (weight_eq n r)

include high in
/-- A stupid Postnikov ribbon, with right tip. -/
theorem postnikov (low : ∀ i, 0 ≤ A.shift i) :
    ∃ (Z : ℕ → (cpx C).Obj)
      (f : ∀ r, Z r ⟶ flat (L r).cell)
      (g : ∀ r, flat (L r).cell ⟶ Z (r+1)),
      IsZero (Z 0) ∧ Nonempty (Z (n+1) ≅ A) ∧
      (∀ r, (cpx C).Tri (f r) (g r)) ∧
      (∀ r, g r ≫ f (r+1) = (L r).d (L (r+1))) := by
  let H := heads n L high
  exact ⟨fun r => (H r).obj, fun r => (H r).f (L r) (weight_eq ..),
    fun r => (H r).g (L r) (weight_eq ..),
    @tw.isZero_of_empty _ _ (show IsEmpty Empty from inferInstance),
    (H (n+1)).done low (by rw [weight, sub_self]),
    fun r => (H r).tri ..,
    fun r => (H r).comp (L r) (weight_eq ..) (L (r+1)) (weight_eq n (r+1))⟩

end OAI.NumberTheory.Langlands.DG.cpx
