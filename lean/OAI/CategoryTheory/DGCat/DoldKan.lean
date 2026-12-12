import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import OAI.CategoryTheory.BigradedDG.Cochain

/-!
The Alexander–Whitney formula gives composition on the simplicial mapping spaces associated to Hom
complexes.
-/

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex
open _root_.CategoryTheory Simplicial Opposite
noncomputable section

namespace DoldKan
open BigradedDG

variable (X : Cochain) (n : SimplexCategory)

/-- The cohomological degree is the negative of the simplex dimension. The second degree is arbitrary. -/
abbrev grade (q : ℤ) (m : ℕ) : Degree := (-(m : ℤ), q)

/-- A family indexed by all simplices of the standard simplex. -/
abbrev Coordinates := ∀ (m : ℕ), (⦋m⦌ ⟶ n) → X

abbrev faceSum (x : Coordinates X n) (m : ℕ) (s : ⦋m+1⦌ ⟶ n) : X :=
  ∑ i : Fin (m+1+1), ((-1 : ℂ)^i.val) • x m (SimplexCategory.δ i ≫ s)

private lemma faceSum_add (x y : Coordinates X n) (m : ℕ) (s : ⦋m+1⦌ ⟶ n) :
    faceSum X n (x+y) m s = faceSum X n x m s + faceSum X n y m s := by
  simp [faceSum, smul_add, Finset.sum_add_distrib]

private lemma faceSum_smul (c : ℂ) (x : Coordinates X n) (m : ℕ) (s : ⦋m+1⦌ ⟶ n) :
    faceSum X n (c • x) m s = c • faceSum X n x m s := by
  simp only [faceSum, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => smul_comm ..)

structure IsNormalizedChainMap (q : ℤ) (x : Coordinates X n) : Prop where
  degree (m : ℕ) (s : ⦋m⦌ ⟶ n) : x m s ∈ X.G (grade q m)
  degenerate (m : ℕ) (s : ⦋m⦌ ⟶ n) (h : ¬ Function.Injective s.toOrderHom) : x m s = 0
  cycles (s : ⦋0⦌ ⟶ n) : X.d (x 0 s) = 0
  map_boundary (m : ℕ) (s : ⦋m+1⦌ ⟶ n) : X.d (x (m+1) s) = faceSum X n x m s

def simplices (q : ℤ) : Submodule ℂ (Coordinates X n) where
  carrier := { x | IsNormalizedChainMap X n q x }
  zero_mem' := ⟨fun _ _ => (X.G _).zero_mem, by intros; rfl, by simp, by simp [faceSum]⟩
  add_mem' := by
    intro x y hx hy; change IsNormalizedChainMap .. at hx hy
    exact ⟨fun m s => (X.G _).add_mem (hx.degree ..) (hy.degree ..),
      by simp +contextual [hx.degenerate, hy.degenerate],
      by simp [hx.cycles, hy.cycles], by simp [hx.map_boundary, hy.map_boundary, faceSum_add]⟩
  smul_mem' := by
    intro c x hx; change IsNormalizedChainMap .. at hx
    exact ⟨fun m s => (X.G _).smul_mem _ (hx.degree ..),
      by simp +contextual [hx.degenerate],
      by simp [hx.cycles],by simp [hx.map_boundary, faceSum_smul]⟩

variable {X} {n n' n'' : SimplexCategory} (q : ℤ)

def restrict (f : n ⟶ n') : simplices X n' q →ₗ[ℂ] simplices X n q where
  toFun x := by
    have h := x.2
    let x0 := x
    change IsNormalizedChainMap .. at h
    refine ⟨fun m s => x.1 m (s ≫ f), ⟨fun m s => h.degree ..,
      ?_, fun s => h.cycles _, fun m s => ?_⟩⟩
    · intro m s hs
      apply h.degenerate
      contrapose! hs
      exact Function.Injective.of_comp hs
    rw [h.map_boundary]; apply Finset.sum_congr rfl
    intro i _; beta_reduce; rw [Category.assoc]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_apply (f : n ⟶ n') (x : simplices X n' q) (m : ℕ) (s : ⦋m⦌ ⟶ n) :
    (restrict q f x).1 m s = x.1 m (s ≫ f) := rfl

@[ext]
lemma simplex_ext {q : ℤ} {x y : simplices X n q} (e : ∀ m s, x.1 m s = y.1 m s) : x = y :=
  Subtype.ext <| funext fun m => funext <| e m

end DoldKan

end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex
open _root_.CategoryTheory Simplicial Opposite SimplexCategory
noncomputable section

namespace DoldKan
open BigradedDG

namespace AlexanderWhitney
variable {U V W : Cochain} {N : SimplexCategory} {m T : ℕ}

/-- Two coordinates of a simplex for a split after vertex i. -/
def frontFace (m i : ℕ) (hl : i ≤ m) : ⦋i⦌ ⟶ ⦋m⦌ := subinterval 0 i (by omega)

def backFace (m i j : ℕ) (h : i+j = m) : ⦋j⦌ ⟶ ⦋m⦌ := subinterval i j (by omega)

lemma frontFace_apply (i) (h : i ≤ m) (x : Fin (i+1)) :
    (frontFace m i h).toOrderHom x = ⟨x.1, by change _ < m+1; omega⟩ := by
  apply Fin.ext; change _+0 = _; simp

lemma backFace_apply (i j) (h : i+j = m) (x : Fin (j+1)) :
    (backFace m i j h).toOrderHom x = ⟨x.1+i, by change _ < m+1; omega⟩ := rfl

lemma face_apply {m} (r : Fin (m+2)) (x : Fin (m+1)) :
    ((SimplexCategory.δ r).toOrderHom x).val = if x.val < r.val then x.val else x.val+1 := by

  change (r.succAbove x).val = _
  split
  next h => rw [Fin.succAbove_of_castSucc_lt]; rfl; exact h
  next h => rw [Fin.succAbove_of_le_castSucc]; rfl; change r.val ≤ x.val; omega

private lemma simplexHom_ext (s t : ⦋T⦌ ⟶ ⦋m⦌) (e : ∀ x : Fin (T+1), (s.toOrderHom x).val =
      (t.toOrderHom x).val) :
    s = t := by
  ext x; exact e _

private abbrev frontIndex (m i : ℕ) (h : i ≤ m) (k : Fin (i+1)) : Fin (m+2) := ⟨k.val, by omega⟩

private abbrev backIndex (m i j : ℕ) (h : i+j = m) (k : Fin (j+1)) : Fin (m+2) :=
  ⟨k.val + i+1, by omega⟩

private lemma face_frontFace (i j) (h : i+j = m) (k : Fin (i+1)) :
    δ (n := i) k.castSucc ≫ frontFace (m+1) (i+1) (by omega) =
      frontFace m i (by omega) ≫ δ (n := m) (frontIndex m i (by omega) k) := by
  apply simplexHom_ext; intro x
  simp [face_apply, frontFace_apply, frontIndex]

lemma backFace_frontIndex (i j) (h : i+j = m) (k : Fin (i+1)) :
    backFace (m+1) (i+1) j (by omega) =
      backFace m i j h ≫ δ (n := m) (frontIndex m i (by omega) k) := by
  apply simplexHom_ext; intro x
  simp [face_apply, backFace_apply, frontIndex]; split <;> omega

private lemma face_backFace (i j) (h : i+j = m) (k : Fin (j+1)) :
    δ (n := j) k.succ ≫ backFace (m+1) i (j+1) (by omega) =
      backFace m i j h ≫ δ (n := m) (backIndex m i j h k) := by
  apply simplexHom_ext; intro x
  simp [face_apply, backFace_apply, backIndex]; split_ifs <;> omega

lemma frontFace_backIndex (i j) (h : i+j = m) (k : Fin (j+1)) :
    frontFace (m+1) i (by omega) =
      frontFace m i (by omega) ≫ δ (n := m) (backIndex m i j h k) := by
  apply simplexHom_ext; intro x
  simp [face_apply, frontFace_apply, backIndex]; omega

lemma last_frontFace (i j) (h : i+j = m) :
    δ (n := i) (Fin.last _) ≫ frontFace (m+1) (i+1) (by omega) = frontFace (m+1) i (by omega) := by
  apply simplexHom_ext; intro x
  simp [face_apply, frontFace_apply]

lemma zero_backFace (i j) (h : i+j = m) :
    δ (n := j) (0 : Fin _) ≫ backFace (m+1) i (j+1) (by omega) = backFace (m+1) (i+1) j
      (by omega) := by
  apply simplexHom_ext; intro x
  simp [face_apply, backFace_apply]; omega

def sumCuts {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ∀ i j : ℕ, i+j = m → M) : M :=
  ∑ p ∈ Finset.antidiagonal m, if h : p.1+p.2 = m then f p.1 p.2 h else 0

lemma cuts_congr {M : Type*} [AddCommMonoid M] (m : ℕ) {f g : ∀ i j : ℕ, i+j = m → M}
    (u : ∀ (i j) (h : i+j = m), f i j h = g i j h) : sumCuts m f = sumCuts m g := by
  unfold sumCuts; apply Finset.sum_congr rfl; intro p v
  rw [dite_eq_left (Finset.mem_antidiagonal.mp v), dite_eq_left (Finset.mem_antidiagonal.mp v), u]

lemma sumCuts_succ_left {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ∀ i j : ℕ, i+j = m+1 → M) :
    sumCuts (m+1) f = f 0 (m+1) (by omega) + sumCuts m (fun i j h => f (i+1) j (by omega)) := by
  unfold sumCuts; rw [Finset.Nat.sum_antidiagonal_succ]; simp only
  rw [dite_eq_left (show 0 + (m+1) = m+1 by omega)]
  congr 1; apply Finset.sum_congr rfl; intro p vp
  have v := Finset.mem_antidiagonal.mp vp
  rw [dite_eq_left v, dite_eq_left (show p.1+1+p.2 = m+1 by omega)]

lemma sumCuts_succ_right {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ∀ i j : ℕ, i+j = m+1 → M) :
    sumCuts (m+1) f = f (m+1) 0 (by omega) + sumCuts m (fun i j h => f i (j+1) (by omega)) := by
  unfold sumCuts; rw [Finset.Nat.sum_antidiagonal_succ']; simp only
  rw [dite_eq_left (show True from trivial)]
  congr 1; apply Finset.sum_congr rfl; intro p vp
  have v := Finset.mem_antidiagonal.mp vp
  rw [dite_eq_left v, dite_eq_left (show p.1+(p.2+1) = m+1 by omega)]

lemma map_cuts {M R : Type*} [AddCommMonoid M] [AddCommMonoid R] (a : M →+ R)
    (m : ℕ) (f : ∀ i j : ℕ, i+j = m → M) :
    a (sumCuts m f) = sumCuts m (fun i j h => a (f i j h)) := by
  unfold sumCuts; rw [map_sum]; apply Finset.sum_congr rfl; intro p v
  rw [dite_eq_left (Finset.mem_antidiagonal.mp v), dite_eq_left (Finset.mem_antidiagonal.mp v)]

lemma lmap_cuts {M R : Type*} [AddCommMonoid M] [Module ℂ M] [AddCommMonoid R] [Module ℂ R]
    (a : M →ₗ[ℂ] R) (m : ℕ) (f : ∀ i j : ℕ, i+j = m → M) :
    a (sumCuts m f) = sumCuts m (fun i j h => a (f i j h)) := map_cuts a.toAddMonoidHom m f

lemma smul_cuts {M : Type*} [AddCommMonoid M] [Module ℂ M] (c : ℂ) (m : ℕ)
    (f : ∀ i j : ℕ, i+j = m → M) :
    c • sumCuts m f = sumCuts m (fun i j h => c • f i j h) := lmap_cuts
      (c • (LinearMap.id : M →ₗ[ℂ] M)) m f

lemma cuts_add {M : Type*} [AddCommMonoid M] (m : ℕ) (f g : ∀ i j : ℕ, i+j = m → M) :
    sumCuts m f + sumCuts m g = sumCuts m (fun i j h => f i j h + g i j h) := by
  unfold sumCuts; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
  intro p v; rw [dite_eq_left (Finset.mem_antidiagonal.mp v), dite_eq_left (Finset.mem_antidiagonal.mp v), dite_eq_left (Finset.mem_antidiagonal.mp v)]

lemma sum_cuts_comm {M α : Type*} [Fintype α] [AddCommMonoid M]
    (f : ∀ (_ : α) (i j : ℕ), i+j = m → M) :
    ∑ b : α, sumCuts m (f b) = sumCuts m (fun i j h => ∑ b : α, f b i j h) := by
  unfold sumCuts; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p v
  simp_rw [dite_eq_left (Finset.mem_antidiagonal.mp v)]

lemma sign_grade (q : ℤ) (m : ℕ) : sign ℂ (grade q m) = (-1 : ℂ)^m := by
  simp [sign]; rw [inv_eq_of_mul_eq_one_left]
  rw [← mul_pow]; ring_nf

variable (a : Pairing U V W) {p q : ℤ} (x : simplices U N p) (y : simplices V N q) (s : ⦋m⦌ ⟶ N)

def term (i j : ℕ) (h : i+j = m) : W :=
  a.e (x.1 i (frontFace m i (by omega) ≫ s)) (y.1 j (backFace m i j h ≫ s))

def diffLeft (i j : ℕ) (h : i+j = m) : W :=
  a.e (U.d <| x.1 i (frontFace m i (by omega) ≫ s)) (y.1 j (backFace m i j h ≫ s))

def diffRight (i j : ℕ) (h : i+j = m) : W :=
  ((-1:ℂ)^i) • a.e (x.1 i (frontFace m i (by omega) ≫ s)) (V.d <| y.1 j (backFace m i j h ≫ s))

lemma d_term (i j : ℕ) (h : i+j = m) : W.d (term a x y s i j h) =
    diffLeft a x y s i j h + diffRight a x y s i j h := by
  rw [term, a.diff ((show IsNormalizedChainMap .. from x.2).degree ..), sign_grade]; rfl

variable (s' : ⦋m + 1⦌ ⟶ N)

private lemma term_frontIndex (i j : ℕ) (h : i+j = m) (k : Fin (i+1)) :
    a.e (x.1 i (δ k.castSucc ≫ frontFace (m+1) (i+1) (by omega) ≫ s'))
      (y.1 j (backFace (m+1) (i+1) j (by omega) ≫ s')) =
        term a x y (δ (frontIndex m i (by omega) k) ≫ s') i j h := by
  rw [← Category.assoc, face_frontFace i j h, Category.assoc, term]
  rw [backFace_frontIndex i j h k, Category.assoc]

private lemma term_backIndex (i j : ℕ) (h : i+j = m) (k : Fin (j+1)) :
    a.e (x.1 i (frontFace (m+1) i (by omega) ≫ s'))
      (y.1 j (δ k.succ ≫ backFace (m+1) i (j+1) (by omega) ≫ s')) =
        term a x y (δ (backIndex m i j h k) ≫ s') i j h := by
  rw [← Category.assoc, face_backFace i j h, Category.assoc, term, frontFace_backIndex i j h k,
      Category.assoc]

private lemma middle_terms_cancel (i j : ℕ) (h : i+j = m) :
  (-1 : ℂ)^(Fin.last (i+1)).val • a.e
    (x.1 i (δ (Fin.last (i+1)) ≫ frontFace (m+1) (i+1) (by omega) ≫ s'))
    (y.1 j (backFace (m+1) (i+1) j (by omega) ≫ s')) +
  (-1 : ℂ)^i • ((-1 : ℂ)^(0 : Fin (j+1+1)).val • a.e
    (x.1 i (frontFace (m+1) i (by omega) ≫ s'))
    (y.1 j (δ (0:Fin (j+1+1)) ≫ backFace (m+1) i (j+1) (by omega) ≫ s'))) = 0 := by
  rw [← Category.assoc _ (frontFace ..), last_frontFace i j h, ← Category.assoc _
      (backFace (m+1) i (j+1) _) _, zero_backFace i j h]
  simp [pow_succ]

private lemma sum_split {M : Type*} [AddCommMonoid M] (i j : ℕ) (h : i+j = m) (f : Fin (m+2) → M) :
    ∑ k, f k = ∑ k, f (frontIndex m i (by omega) k) + ∑ k, f (backIndex m i j h k) := by
  let e : (i+1)+(j+1) = m+2 := by omega
  rw [← Fin.sum_congr' (b := m+2) f e, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl; intro k _; apply congrArg f; rfl
  apply Finset.sum_congr rfl; intro k _; apply congrArg f; apply Fin.ext; change i+1+k.val = k.val+i+1; omega

private lemma diff_eq_faceSum (i j : ℕ) (h : i+j = m) :
    diffLeft a x y s' (i+1) j (by omega) + diffRight a x y s' i (j+1) (by omega) =
      ∑ k : Fin (m+2), (-1 : ℂ)^k.val • term a x y (δ k ≫ s') i j h := by
  rw [diffLeft, (show IsNormalizedChainMap .. from x.2).map_boundary, diffRight,
      (show IsNormalizedChainMap .. from y.2).map_boundary]
  unfold faceSum
  rw [map_sum a.e, LinearMap.sum_apply, map_sum]
  rw [Fin.sum_univ_castSucc (n := i+1), Fin.sum_univ_succ (n := j+1)]
  simp_rw [map_smul (a.e _), map_smul a.e, LinearMap.smul_apply]
  rw [smul_add, Finset.smul_sum]
  let f := fun k : Fin (m+2) => (-1 : ℂ)^k.val • term a x y (δ k ≫ s') i j h
  let left := ∑ k, f (frontIndex m i (by omega) k)
  let right := ∑ k, f (backIndex m i j h k)
  have alf : ∑ k : Fin (i+1), ((-1 : ℂ)^k.castSucc.val) • a.e
    (x.1 i (δ k.castSucc ≫ frontFace (m+1) (i+1) (by omega) ≫ s'))
    (y.1 j (backFace (m+1) (i+1) j (by omega) ≫ s')) = left := by
    apply Finset.sum_congr rfl
    intro k _; rw [term_frontIndex a x y s' i j h k]
    rfl
  have art : ∑ k : Fin (j+1), ((-1 : ℂ)^i) • (((-1 : ℂ)^k.succ.val) • a.e
    (x.1 i (frontFace (m+1) i (by omega) ≫ s'))
    (y.1 j (δ k.succ ≫ backFace (m+1) i (j+1) (by omega) ≫ s'))) = right := by
    apply Finset.sum_congr rfl; intro k _
    rw [term_backIndex a x y s' i j h k, smul_smul]
    change ((-1 : ℂ)^i * (-1 : ℂ)^(k.val+1)) • _ = ((-1 : ℂ)^(k.val+i+1)) • _
    rw [← pow_add, show i+(k.val+1) = k.val+i+1 by omega]
  rw [alf, art];
  have l := middle_terms_cancel a x y s' i j h; calc
    _ = left + (∑ k : Fin (j+1), f (backIndex m i j h k)) := by grind
    _ = _ := (sum_split i j h f).symm

def cupCoords (m : ℕ) (s : ⦋m⦌ ⟶ N) : W := sumCuts m (term a x y s)

lemma cupCoords_diff : W.d (cupCoords a x y (m+1) s') =
    ∑ k : Fin (m+1+1), (-1 : ℂ)^k.val • cupCoords a x y m (SimplexCategory.δ k ≫ s') := by
  unfold cupCoords
  rw [lmap_cuts]
  simp_rw [d_term, smul_cuts]
  rw [← cuts_add, sumCuts_succ_left, sumCuts_succ_right m (diffRight a x y s'), sum_cuts_comm]
  rw [show diffLeft a x y s' 0 (m+1) (by omega) = 0 by rw [diffLeft, (show IsNormalizedChainMap .. from x.2).cycles]; simp,
      show diffRight a x y s' (m+1) 0 (by omega) = 0 by rw [diffRight, (show IsNormalizedChainMap .. from y.2).cycles]; simp,
      zero_add, zero_add, cuts_add]
  exact cuts_congr _ (fun _ _ h => diff_eq_faceSum a x y s' _ _ h)

lemma cupCoords_degree : cupCoords a x y m s ∈ W.G (grade (p+q) m) := by
  unfold cupCoords sumCuts; apply Submodule.sum_mem; intro b v
  rcases b with ⟨i, j⟩
  let h : i+j = m := Finset.mem_antidiagonal.mp v
  simp only
  rw [dite_eq_left h]
  unfold term
  rw [show grade (p+q) m = grade p i + grade q j from Prod.ext (by change -(m : ℤ) = -(i : ℤ) + -(j : ℤ); omega) rfl]
  exact a.deg ((show IsNormalizedChainMap .. from x.2).degree ..)
    ((show IsNormalizedChainMap .. from y.2).degree ..)

lemma injective_of_front_back (i j : ℕ) (h : i+j = m)
    (e : Function.Injective (frontFace m i (by omega) ≫ s).toOrderHom)
    (d : Function.Injective (backFace m i j h ≫ s).toOrderHom) : Function.Injective s.toOrderHom := by
  have K (k k' : Fin (m+1)) (u : k < k') : s.toOrderHom k < s.toOrderHom k' := by
    let X : Fin (m+1) := ⟨i, by omega⟩
    have left (k k' : Fin (m+1)) (u : k < k') (v : k' ≤ X) : s.toOrderHom k < s.toOrderHom k' := by
      change k'.val ≤ i at v
      let b : Fin (i+1) := ⟨k.val, by omega⟩
      let c : Fin (i+1) := ⟨k'.val, by omega⟩
      have l :=
        ((frontFace m i (by omega) ≫ s).toOrderHom.monotone.strictMono_of_injective e)
          (show b < c from u)
      simpa [frontFace_apply, b, c] using l
    have right (k k' : Fin (m+1)) (u : k < k') (v : X ≤ k) : s.toOrderHom k < s.toOrderHom k' := by
      change i ≤ k.val at v
      let b : Fin (j+1) := ⟨k.val-i, by omega⟩
      let c : Fin (j+1) := ⟨k'.val-i, by omega⟩
      have l := ((backFace m i j h ≫ s).toOrderHom.monotone.strictMono_of_injective d)
        (show b < c from (by change k.val-i < k'.val-i; omega))
      change s.toOrderHom ((backFace m i j h).toOrderHom b) < s.toOrderHom
        ((backFace m i j h).toOrderHom c) at l
      rw [backFace_apply, backFace_apply] at l
      rw [show (⟨b.val+i, _⟩ : Fin ⦋m⦌.len.succ) = k from Fin.ext (by change k.val-i+i = k.val; omega),
          show (⟨c.val+i, _⟩ : Fin ⦋m⦌.len.succ) = k' from Fin.ext (by change k'.val-i+i=k'.val; omega)] at l
      exact l
    rcases le_or_gt k' X with v|v
    · exact left _ _ u v
    rcases le_or_gt X k with w|w
    · exact right _ _ u w
    exact lt_trans (left _ _ w le_rfl) (right _ _ v le_rfl)
  exact StrictMono.injective K

lemma cupCoords_degenerate (e : ¬Function.Injective s.toOrderHom) : cupCoords a x y m s = 0 := by
  unfold cupCoords sumCuts
  apply Finset.sum_eq_zero; rintro ⟨i, j⟩ v; let h : i+j = m := Finset.mem_antidiagonal.mp v
  simp only; rw [dite_eq_left h]; unfold term
  by_cases u : Function.Injective (frontFace m i (by omega) ≫ s).toOrderHom
  · rw [(show IsNormalizedChainMap .. from y.2).degenerate j _ (fun v => e (injective_of_front_back s i j h u v))]; simp
  rw [(show IsNormalizedChainMap .. from x.2).degenerate _ _ u]; simp

lemma cupCoords_cycles {s : ⦋0⦌ ⟶ N} : W.d (cupCoords a x y 0 s) = 0 := by
  unfold cupCoords sumCuts
  simp only [Finset.Nat.antidiagonal_zero, Nat.add_zero, Finset.sum_singleton, dite_eq_left]
  rw [d_term]
  unfold diffLeft diffRight
  rw [(show IsNormalizedChainMap .. from x.2).cycles, (show IsNormalizedChainMap .. from y.2).cycles]; simp

def cup : simplices W N (p+q) :=
  ⟨cupCoords a x y, ⟨fun _ => cupCoords_degree a x y, fun _ => cupCoords_degenerate a x y,
        fun _ => cupCoords_cycles a x y,
    fun _ => cupCoords_diff a x y⟩⟩

end AlexanderWhitney
end DoldKan

end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat.DoldKan.AlexanderWhitney

open OAI.Algebra.BigradedComplex _root_.CategoryTheory SimplexCategory Simplicial Opposite
noncomputable section

open BigradedDG

private lemma cuts_zero {M : Type*} [AddCommMonoid M] (f : ∀ i j : ℕ, i+j = 0 → M) :
    sumCuts 0 f = f 0 0 rfl := by simp [sumCuts]

private lemma cuts_zero_all {M : Type*} [AddCommMonoid M] (m : ℕ) :
    sumCuts m (fun _ _ _ => (0 : M)) = 0 := by simp [sumCuts]

/-- Fubini for two ordered cuts. -/
lemma sumCuts_assoc {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ∀ i j k : ℕ, i+j+k = m → M) :
    sumCuts m (fun u k _ => sumCuts u (fun i j _ => f i j k (by omega))) =
    sumCuts m (fun i v _ => sumCuts v (fun j k _ => f i j k (by omega))) := by
  induction m with
  | zero => simp only [cuts_zero]
  | succ m ih =>
    rw [sumCuts_succ_left, sumCuts_succ_left]
    simp only [cuts_zero, sumCuts_succ_left]
    rw [← cuts_add m (fun i j _ => f 0 (i+1) j (by omega))]
    rw [← add_assoc]; exact congrArg (_ + ·) (ih fun i j k h => f (i+1) j k (by omega))

variable {U V W P Q R : Cochain} {N n n' : SimplexCategory} {m T : ℕ}

section clips

private theorem hom_ext (s t : ⦋T⦌ ⟶ ⦋m⦌) (p : ∀ x : Fin (T+1), (s.toOrderHom x).val =
      (t.toOrderHom x).val) :
    s = t := by
  ext x; exact p x

private lemma front_front (u k i j) (h1 : u+k = m) (h : i+j = u) :
    frontFace u i (by omega) ≫ frontFace m u (by omega) = frontFace m i (by omega) := by
  apply hom_ext; intro t; simp [frontFace_apply]

private lemma back_front (u k i j) (h1 : u+k = m) (h : i+j = u) :
    backFace u i j h ≫ frontFace m u (by omega) = subinterval (n := m) i j (by omega) := by
  apply hom_ext; intro t
  change t.val+i+0 = t.val+i; omega

private lemma back_eq_subinterval (u k i j) (h1 : u+k = m) (h : i+j = u) :
    backFace m u k h1 = subinterval (n := m) (i+j) k (by omega) := by
  subst u; rfl

private lemma front_back (i v j k) (h1 : i+v = m) (h : j+k = v) :
    frontFace v j (by omega) ≫ backFace m i v h1 = subinterval (n := m) i j (by omega) := by
  apply hom_ext; intro t; change t.val+0+i = t.val+i; simp

private lemma back_back (i v j k) (h1 : i+v = m) (h : j+k = v) :
    backFace v j k h ≫ backFace m i v h1 = subinterval (n := m) (i+j) k (by omega) := by
  apply hom_ext; intro t; change _+j+_ = _+(i+j); omega

end clips

section
variable {p q r : ℤ} (a : Pairing U V P) (b : Pairing V W Q) (c : Pairing P W R) (d : Pairing U Q R)
  (w : ∀ x y z, c.e (a.e x y) z = d.e x (b.e y z))
  (x : simplices U N p) (y : simplices V N q) (z : simplices W N r)
  (s : ⦋m⦌ ⟶ N)

def tripleTerm (i j k : ℕ) (h : i+j+k = m) : R :=
  c.e (a.e (x.1 i (frontFace m i (by omega) ≫ s)) (y.1 j (subinterval i j (by omega) ≫ s)))
    (z.1 k (subinterval (i+j) k (by omega) ≫ s))

private lemma term_cup_left (u k) (e : u + k = m) : term c (cup a x y) z s u k e =
    sumCuts u fun i j _ => tripleTerm a c x y z s i j k (by omega) := by
  unfold term
  show c.e.flip (z.1 ..) (sumCuts u _) = _
  rw [lmap_cuts]; apply cuts_congr; intro i j h
  simp only [LinearMap.flip_apply]
  unfold term tripleTerm
  rw [← Category.assoc _ (frontFace ..), front_front u k i j e h, ← Category.assoc _ (frontFace ..),
    back_front u k i j e h, back_eq_subinterval u k i j e h]

include w in
private lemma term_cup_right (i v) (e : i + v = m) : term d x (cup b y z) s i v e =
    sumCuts v fun j k _ => tripleTerm a c x y z s i j k (by omega) := by
  unfold term
  show d.e (x.1 i _) (sumCuts v _) = _
  rw [lmap_cuts]; apply cuts_congr; intro j k h
  unfold term tripleTerm
  rw [← Category.assoc _ (backFace ..), front_back i v j k e h, ← Category.assoc _ (backFace ..),
      back_back i v j k e h, w]

include w in
lemma cup_assoc : (cup c (cup a x y) z).1 = (cup d x (cup b y z)).1 := by
  funext t s; change sumCuts t (term c (cup a x y) z s) = sumCuts t (term d x (cup b y z) s)
  exact Eq.trans (cuts_congr t <| term_cup_left a c x y z s)
    ((sumCuts_assoc t (tripleTerm a c x y z s)).trans (cuts_congr t (term_cup_right a b c d w x y z s)).symm)

end

variable (N) {q : ℤ} (u : U) (ue : u ∈ U.G (0, q)) (ud : U.d u = 0)

def constant : simplices U N q := ⟨fun m _ => if m = 0 then u else 0, by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_|m) _
    · simpa [grade] using ue
    · exact (ite_eq_right (Nat.succ_ne_zero m)) ▸ (U.G _).zero_mem
  · intro m s h
    have nh : m ≠ 0 := by
      intro hm; subst m
      exact h fun a b _ => (by change Fin (0+1) at a b; apply Fin.ext; omega)
    exact ite_eq_right nh
  · simp [ud]
  · rintro (_|m) _
    · simp [faceSum]
    · simp [faceSum]⟩

variable {N} {r : ℤ} in
lemma restrict_cup (f : N ⟶ n') (x : simplices U n' q) (y : simplices V n' r) (a : Pairing U V W) :
    restrict (q+r) f (cup a x y) = cup a (restrict q f x) (restrict r f y) := by
  apply simplex_ext; intro m s
  rw [restrict_apply]; apply cuts_congr; intro i j h
  simp [term, Category.assoc, restrict_apply]

private lemma backFace_zero : backFace m 0 m (by omega) = 𝟙 _ := by
  apply hom_ext; intro x; rfl

private lemma frontFace_self : frontFace m m (by omega) = 𝟙 _ := by
  apply hom_ext; intro x; rfl

section latter
variable (a : Pairing U V V) (ua : ∀ x, a.e u x = x)

include ua in
lemma cup_left_unit {p} (x : simplices V N p) :
    (cup a (constant N u ue ud) x).1 = x.1 := by
  funext m s
  change sumCuts m (term a (constant ..) x s) = _
  rcases m with (_|m)
  · rw [cuts_zero, term, backFace_zero, Category.id_comp]; exact ua _
  · rw [sumCuts_succ_left m]
    have w : ∀ i j h, term a (constant N u ue ud) x s (i+1) j h = 0 := by
      intro i j h; simp [term, constant]
    simp_rw [w, cuts_zero_all]
    rw [add_zero, term, backFace_zero, Category.id_comp]
    exact ua _

end latter

variable (a : Pairing V U V) (ua : ∀ x, a.e x u = x)

include ua in
lemma cup_right_unit {p} (x : simplices V N p) : (cup a x (constant N u ue ud)).1 = x.1 := by
  funext m s
  change sumCuts m (term a x (constant ..) s) = _
  rcases m with (_|m)
  · rw [cuts_zero, term, frontFace_self, Category.id_comp]; exact ua _
  · rw [sumCuts_succ_right m]
    have w : ∀ i j h, term a x (constant N u ue ud) s i (j+1) h = 0 := by
      intro i j h; simp [term, constant]
    simp_rw [w, cuts_zero_all]; rw [add_zero, term, frontFace_self, Category.id_comp]
    exact ua _

end

end OAI.CategoryTheory.DGCat.DoldKan.AlexanderWhitney
