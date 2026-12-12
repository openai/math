import OAI.CategoryTheory.TwistedComplex.Generation

/-!
A finite decomposition gives matrix coordinates for morphisms and their differentials. Compatible
choices of decompositions extend functors from the generating objects.
-/

namespace OAI.CategoryTheory.TwistedComplex

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

open DGCat.TwistedComplex

variable {S T U : Morita.BundledCategory} {x y z : S}

structure Decomposition (x : S) {I : Type*} [Fintype I] (base : I → S) (fee : I → Degree) where
  incl : ∀ i, S.homComplex (base i) x
  proj : ∀ i, S.homComplex x (base i)
  degree : ∀ i, Homogeneous (fee i) (incl i)
  degreeProj : ∀ i, Homogeneous (-fee i) (proj i)
  proj_incl_self : ∀ i, proj i ⊚₀ incl i = unit S (base i)
  proj_incl_ne : ∀ {i j}, i ≠ j → proj i ⊚₀ incl j = 0
  sum_id : ∑ i, incl i ⊚₀ proj i = unit S x

lemma sum_mul {I : Type*} (s : Finset I) (f : I → S.homComplex y z) (g : S.homComplex x y) :
    (∑ i ∈ s, f i) ⊚₀ g = ∑ i ∈ s, f i ⊚₀ g :=
  (map_sum (mul.flip g) f s)

lemma smul_mul (r : ℂ) (f : S.homComplex y z) (g : S.homComplex x y) :
    (r • f) ⊚₀ g = r • (f ⊚₀ g) := map_smul (mul.flip g) _ _

lemma zero_mul (g : S.homComplex x y) : (0 : S.homComplex y z) ⊚₀ g = 0 := map_zero (mul.flip g)

namespace Decomposition

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {a : I → S} {b : J → S} {c : K → S}
  {u : I → Degree} {v : J → Degree} {w : K → Degree}
  (A : Decomposition x a u) (B : Decomposition y b v) (C : Decomposition z c w)

lemma sum_incl_proj (f : S.homComplex y x) : (∑ i, A.incl i ⊚₀ A.proj i ⊚₀ f) = f := by
  simp_rw [← assoc]
  rw [← sum_mul, sum_id, left]

lemma incl_ext {f g : S.homComplex x y} (h : ∀ i, f ⊚₀ A.incl i = g ⊚₀ A.incl i) : f = g := by
  rw [← right f, ← right g, ← A.sum_id, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← assoc,h,assoc]

lemma proj_ext {f g : S.homComplex y x} (h : ∀ i, A.proj i ⊚₀ f = A.proj i ⊚₀ g) : f = g := by
  rw [← A.sum_incl_proj f, ← A.sum_incl_proj g]
  simp_rw [h]

def column : (∀ i, S.homComplex (a i) y) →ₗ[ℂ] S.homComplex x y where
  toFun t := ∑ i, t i ⊚₀ A.proj i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

lemma column_incl (t : ∀ i, S.homComplex (a i) y) (i : I) :
    A.column t ⊚₀ A.incl i = t i := by
  simp only [column, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_mul, Fintype.sum_eq_single i]
  · rw [assoc, proj_incl_self, right]
  · intro j h
    rw [assoc, proj_incl_ne A h, map_zero]

def row : (∀ i, S.homComplex y (a i)) →ₗ[ℂ] S.homComplex y x where
  toFun t := ∑ i, A.incl i ⊚₀ t i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

lemma proj_row (t : ∀ i, S.homComplex y (a i)) (i : I) :
    A.proj i ⊚₀ A.row t = t i := by
  simp only [row, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum, Fintype.sum_eq_single i]
  · rw [← assoc, proj_incl_self, left]
  · intro j h
    rw [← assoc, proj_incl_ne A h.symm, zero_mul]

def entry (j : J) (i : I) : S.homComplex x y →ₗ[ℂ] S.homComplex (a i) (b j) :=
  (mul (B.proj j)).comp (mul.flip (A.incl i))

lemma entry_eq (j : J) (i : I) (f : S.homComplex x y) :
    A.entry B j i f = B.proj j ⊚₀ f ⊚₀ A.incl i := rfl

def matrix (t : ∀ j i, S.homComplex (a i) (b j)) : S.homComplex x y :=
  A.column fun i => B.row fun j => t j i

lemma entry_matrix (t : ∀ j i, S.homComplex (a i) (b j)) (j : J) (i : I) :
    A.entry B j i (A.matrix B t) = t j i := by
  rw [entry_eq, matrix, column_incl, proj_row]

lemma entry_ext {f g : S.homComplex x y}
    (h : ∀ j i, A.entry B j i f = A.entry B j i g) : f = g :=
  A.incl_ext fun i => B.proj_ext fun j => h j i

lemma entry_mul (k : K) (i : I) (f : S.homComplex y z) (g : S.homComplex x y) :
    A.entry C k i (f ⊚₀ g) =
      ∑ j, B.entry C k j f ⊚₀ A.entry B j i g := by
  rw [entry_eq, assoc, ← B.sum_incl_proj (g ⊚₀ _), map_sum, map_sum]
  simp_rw [entry_eq, assoc]

lemma mul_incl (i : I) (f : S.homComplex x y) :
    f ⊚₀ A.incl i = ∑ j, B.incl j ⊚₀ A.entry B j i f :=
  (B.sum_incl_proj _).symm

lemma homogeneous_incl_iff {f : S.homComplex x y} {d} :
    Homogeneous d f ↔ ∀ i, Homogeneous (d + u i) (f ⊚₀ A.incl i) := by
  refine ⟨fun hf i => homogeneous_mul hf (A.degree i), fun h => ?_⟩
  rw [← right f, ← A.sum_id, map_sum]
  apply Submodule.sum_mem; intro i _
  rw [← assoc]
  simpa using homogeneous_mul (h i) (A.degreeProj i)

lemma homogeneous_proj_iff {f : S.homComplex y x} {d} :
    Homogeneous d f ↔ ∀ i, Homogeneous (d - u i) (A.proj i ⊚₀ f) := by
  constructor
  · intro hf i
    rw [sub_eq_add_neg, add_comm]
    exact homogeneous_mul (A.degreeProj i) hf
  · intro h
    rw [← A.sum_incl_proj f]
    apply Submodule.sum_mem; intro i _
    simpa using homogeneous_mul (A.degree i) (h i)

lemma homogeneous_entry_iff {f : S.homComplex x y} {d} :
    Homogeneous d f ↔ ∀ j i, Homogeneous (d + u i - v j) (A.entry B j i f) := by
  rw [A.homogeneous_incl_iff]
  exact ⟨fun h j i => B.homogeneous_proj_iff.mp (h i) j,
    fun h i => B.homogeneous_proj_iff.mpr (fun j => h j i)⟩

/-- Differential matrix. -/
def twist (j i : I) : S.homComplex (a i) (a j) :=
  A.proj j ⊚₀ ∂₀ (A.incl i)

lemma d_incl (i : I) : ∂₀ (A.incl i) = ∑ j, A.incl j ⊚₀ A.twist j i :=
  (A.sum_incl_proj _).symm

lemma entry_d (j : J) (i : I) {f : S.homComplex x y} {d} (hf : Homogeneous d f) :
    A.entry B j i (∂₀ f) =
      ((∑ k, B.twist j k ⊚₀ A.entry B k i f) +
        sign ℂ (v j) • ∂₀ (A.entry B j i f)) -
      sign ℂ d • (∑ k, A.entry B j k f ⊚₀ A.twist k i) := by
  have h : B.proj j ⊚₀ ∂₀ (f ⊚₀ A.incl i) =
      (∑ k, B.twist j k ⊚₀ A.entry B k i f) +
        sign ℂ (v j) • ∂₀ (A.entry B j i f) := by
    rw [A.mul_incl B, map_sum, map_sum]
    simp_rw [d_mul (B.degree _), map_add, map_smul, Finset.sum_add_distrib, ← assoc]
    congr 1
    rw [Fintype.sum_eq_single j]
    · rw [proj_incl_self, left]
    · intro k hk
      rw [B.proj_incl_ne hk.symm, zero_mul, smul_zero]
  rw [d_mul hf, map_add, map_smul, A.d_incl, map_sum, map_sum] at h
  rw [← h]
  simp_rw [entry_eq, assoc]
  rw [add_sub_cancel_right]

def reindex (s : J ≃ I) : Decomposition x (fun i => a (s i)) (fun i => u (s i)) where
  incl j := A.incl (s j)
  proj j := A.proj (s j)
  degree j := A.degree (s j)
  degreeProj j := A.degreeProj (s j)
  proj_incl_self j := A.proj_incl_self (s j)
  proj_incl_ne h := A.proj_incl_ne (fun e => h (s.injective e))
  sum_id := (s.sum_comp (fun i => A.incl i ⊚₀ A.proj i)).trans A.sum_id

def refit {u' : I → Degree} (h : ∀ i, u' i = u i) : Decomposition x a u' :=
  { A with degree := fun i => h i ▸ A.degree i
           degreeProj := fun i => h i ▸ A.degreeProj i }

def push (F : S ⥤₀ T) : Decomposition (F.obj x) (fun i => F.obj (a i)) u where
  incl i := map F (A.incl i)
  proj i := map F (A.proj i)
  degree i := homogeneous_map _ (A.degree i)
  degreeProj i := homogeneous_map _ (A.degreeProj i)
  proj_incl_self i := by rw [← map_mul,proj_incl_self,map_unit]
  proj_incl_ne h := by rw [← map_mul,A.proj_incl_ne h,map_zero]
  sum_id := by simp_rw [← map_mul]; rw [← map_sum,sum_id,map_unit]

lemma twist_push (F : S ⥤₀ T) (j i : I) :
    (A.push F).twist j i = map F (A.twist j i) := by
  change map F _ ⊚₀ ∂₀ (map F _) = _
  rw [d_map, ← map_mul]
  rfl

lemma entry_push (F : S ⥤₀ T) (j : J) (i : I) (f : S.homComplex x y) :
    (A.push F).entry (B.push F) j i (map F f) = map F (A.entry B j i f) := by
  rw [A.entry_eq, map_mul, map_mul]
  rfl

open OAI.Geometry.Skein.SignedDisk.ChainIso

variable {a' : I → S} {b' : J → S}

def rebase (p : ∀ i, ChainIso S (a' i) (a i)) : Decomposition x a' u where
  incl i := A.incl i ⊚₀ (p i).val
  proj i := (p i).inv ⊚₀ A.proj i
  degree i := by simpa only [add_zero] using homogeneous_mul (A.degree i) (p i).gr
  degreeProj i := by simpa only [zero_add] using homogeneous_mul (p i).grInv (A.degreeProj i)
  proj_incl_self i := by rw [assoc, ← assoc _ (A.incl _), proj_incl_self, left, inv_val]
  proj_incl_ne h := by rw [assoc, ← assoc _ (A.incl _), A.proj_incl_ne h, zero_mul, map_zero]
  sum_id := by simp_rw [assoc,val_inv_assoc]; exact A.sum_id

lemma twist_rebase (p : ∀ i, ChainIso S (a' i) (a i)) (j i : I) :
    (A.rebase p).twist j i = (p j).inv ⊚₀ A.twist j i ⊚₀ (p i).val := by
  change ((p j).inv ⊚₀ A.proj j) ⊚₀ ∂₀ (A.incl i ⊚₀ (p i).val) = _
  rw [d_mul (A.degree _), d_val, map_zero, smul_zero, add_zero, twist, assoc, assoc]

lemma entry_rebase (p : ∀ i, ChainIso S (a' i) (a i))
    (q : ∀ j, ChainIso S (b' j) (b j)) (j : J) (i : I) (f : S.homComplex x y) :
    (A.rebase p).entry (B.rebase q) j i f =
      (q j).inv ⊚₀ A.entry B j i f ⊚₀ (p i).val := by
  change (_ ⊚₀ _) ⊚₀ _ = _
  rw [entry_eq]
  simp_rw [assoc]
  rfl

variable (D : Decomposition y a u)

private lemma val_degree : Homogeneous 0 (A.column D.incl) := by
  apply A.homogeneous_incl_iff.mpr; intro i
  rw [zero_add, column_incl]
  exact D.degree _

private lemma val_d (h : ∀ j i, A.twist j i = D.twist j i) :
    ∂₀ (A.column D.incl) = 0 := by
  apply A.incl_ext; intro i
  have t := d_mul (val_degree A D) (A.incl i)
  rw [column_incl, A.d_incl, D.d_incl, map_sum] at t
  simp_rw [← assoc, column_incl, h] at t
  rw [Algebra.BigradedComplex.sign_zero, one_smul] at t
  rw [zero_mul]
  exact add_right_cancel (t.symm.trans (zero_add _).symm)

private lemma val_cancel :
    A.column D.incl ⊚₀ D.column A.incl = unit S y := by
  apply D.incl_ext; intro i
  rw [assoc, column_incl, column_incl, left]

def lift (h : ∀ j i, A.twist j i = D.twist j i) : ChainIso S x y :=
  .make (A.column D.incl) (D.column A.incl)
    (val_degree ..) (val_degree ..)
    (val_d _ _ h) (val_d _ _ (fun _ _ => (h _ _).symm))
    (val_cancel ..) (val_cancel ..)

lemma lift_incl (h) (i : I) :
    (A.lift D h).val ⊚₀ A.incl i = D.incl i := A.column_incl ..

end Decomposition

end

end OAI.CategoryTheory.TwistedComplex

/-! Product frames, and formulas for matrix entries on bases supported in cochain degree zero. -/

namespace OAI.CategoryTheory.TwistedComplex

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

/-- Supported in cochain degree zero. -/
def ConcentratedInZero (X : Cochain) : Prop := ∀ {d} (f : X), Homogeneous d f → f ≠ 0 → d.1 = 0

namespace Decomposition

variable {S T U : Morita.BundledCategory} {x z : S} {y r : T}
  {I J : Type*} [Fintype I] [Fintype J]
  {a : I → S} {b : J → T} {u : I → Degree} {v : J → Degree}
  (A : Decomposition x a u) (B : Decomposition y b v)

lemma neg_cross (i j) : koszulSign (-i) j = koszulSign i j := by
  have h := add_koszulSign (-i) i j
  rw [neg_add_cancel, zero_koszulSign] at h
  calc
    _ = koszulSign (-i) j * (koszulSign i j * koszulSign i j) := by rw [koszulSign_sq,mul_one]
    _ = koszulSign i j := by rw [← mul_assoc,← h,one_mul]

lemma cross_neg (i j) : koszulSign i (-j) = koszulSign i j := by
  rw [koszulSign_comm, neg_cross, koszulSign_comm]

def box : Decomposition (S := S.tensorProduct T) (x, y) (fun p : I × J => (a p.1, b p.2))
    (fun p => u p.1 + v p.2) where
  incl p := A.incl p.1 ⊗₀ B.incl p.2
  proj p := koszulSign (v p.2) (u p.1) • (A.proj p.1 ⊗₀ B.proj p.2)
  degree p := homogeneous_tensor (A.degree _) (B.degree _)
  degreeProj p := by
    apply Submodule.smul_mem
    rw [neg_add]
    exact homogeneous_tensor (A.degreeProj _) (B.degreeProj _)
  proj_incl_self p := by
    rw [smul_mul, mul_tensor (B.degreeProj _) (A.degree _), neg_cross, smul_smul, koszulSign_sq,
      one_smul, proj_incl_self, proj_incl_self, tensor_unit]
  proj_incl_ne {p q} h := by
    rw [smul_mul, mul_tensor (B.degreeProj _) (A.degree _)]
    by_cases l : p.1 = q.1
    · rw [B.proj_incl_ne (fun e => h (Prod.ext l e)), map_zero, smul_zero, smul_zero]
    · rw [A.proj_incl_ne l, map_zero, LinearMap.zero_apply, smul_zero, smul_zero]

  sum_id := by
    simp_rw [map_smul, mul_tensor (B.degree _) (A.degreeProj _), cross_neg, smul_smul,
      koszulSign_sq, one_smul]
    rw [Fintype.sum_prod_type, ← tensor_unit, ← A.sum_id, ← B.sum_id, map_sum TwistedComplex.tensor,
      LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_sum]

lemma proj_box (p : I × J) (f : S.homComplex z x) (g : T.homComplex r y)
    (h : ConcentratedInZero (S.homComplex z (a p.1))) :
    (A.box B).proj p ⊚₀ (f ⊗₀ g) =
      (A.proj p.1 ⊚₀ f) ⊗₀ (B.proj p.2 ⊚₀ g) := by
  induction f using (S.homComplex _ _).cx.toGrading.induction with
  | A f f' h h' => simp only [map_add,LinearMap.add_apply,h,h']
  | H d f hf =>
    change (koszulSign _ _ • (_ ⊗₀ _)) ⊚₀ _ = _
    have hf : Homogeneous d f := hf
    rw [smul_mul, mul_tensor (B.degreeProj _) hf, smul_smul, neg_cross]
    by_cases h0 : A.proj p.1 ⊚₀ f = 0
    · rw [h0, map_zero, LinearMap.zero_apply, smul_zero]
    · have l := h _ (homogeneous_mul (A.degreeProj _) hf) h0
      have l' : d.1 = (u p.1).1 := by
        rw [Prod.fst_add, Prod.fst_neg] at l
        omega
      rw [show koszulSign (v p.2) d = koszulSign (v p.2) (u p.1) by simp [koszulSign,l'],
          koszulSign_sq, one_smul]

lemma twist_box (q p : I × J) (h : ConcentratedInZero (S.homComplex (a p.1) (a q.1))) :
    (A.box B).twist q p =
      (A.twist q.1 p.1 ⊗₀ (B.proj q.2 ⊚₀ B.incl p.2)) +
      sign ℂ (u p.1) • ((A.proj q.1 ⊚₀ A.incl p.1) ⊗₀ B.twist q.2 p.2) := by
  change (A.box B).proj q ⊚₀ ∂₀ (_ ⊗₀ _) = _
  rw [d_tensor (A.degree _), map_add, map_smul, proj_box _ _ _ _ _ h, proj_box _ _ _ _ _ h]
  rfl

variable {I' J' : Type*} [Fintype I'] [Fintype J']
  {a' : I' → S} {b' : J' → T} {u' : I' → Degree} {v' : J' → Degree}
  (C : Decomposition z a' u') (D : Decomposition r b' v')

lemma entry_box (q : I' × J') (p : I × J) (f : S.homComplex x z)
    {g : T.homComplex y r} {d} (hg : Homogeneous d g)
    (h : ConcentratedInZero (S.homComplex (a p.1) (a' q.1))) :
    (A.box B).entry (C.box D) q p (f ⊗₀ g) =
      koszulSign d (u p.1) • (A.entry C q.1 p.1 f ⊗₀ B.entry D q.2 p.2 g) := by
  change (C.box D).proj q ⊚₀ _ ⊚₀ (_ ⊗₀ _) = _
  rw [mul_tensor hg (A.degree _), map_smul, proj_box _ _ _ _ _ h]
  rfl

end Decomposition

end

end OAI.CategoryTheory.TwistedComplex

/-! Density by frames. -/

namespace OAI.CategoryTheory.TwistedComplex

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

open DGCat.TwistedComplex

variable {S T : Morita.BundledCategory} {x y z : S} {P Q : Type} {R : P → S}

namespace Decomposition

variable {I J : Type} [Fintype I] [Fintype J] {a : I → S} {b : J → S}
  {u : I → Degree} {v : J → Degree} (A : Decomposition x a u) (B : Decomposition y b v)

def single (S : Morita.BundledCategory) (x : S) :
    Decomposition x (fun _ : Unit => x) (fun _ => 0) where
  incl _ := unit S x
  proj _ := unit S x
  degree _ := homogeneous_unit ..
  degreeProj _ := by rw [neg_zero]; exact homogeneous_unit ..
  proj_incl_self _ := left _
  proj_incl_ne h := (h (Subsingleton.elim ..)).elim
  sum_id := by rw [Fintype.sum_unique,left]

def null (h : unit S x = 0) (a : Empty → S) (fee : Empty → Degree) : Decomposition x a fee where
  incl i := i.elim
  proj i := i.elim
  degree i := i.elim
  degreeProj i := i.elim
  proj_incl_self i := i.elim
  proj_incl_ne {i} := i.elim
  sum_id := by rw [Fintype.sum_empty,h]

def shifted {d} (h : ShiftIso S.underlying.toCategory x y d) :
    Decomposition y (fun _ : Unit => x) (fun _ => d) where
  incl _ := h.hom
  proj _ := h.inv
  degree _ := h.hom_degree
  degreeProj _ := h.inv_degree
  proj_incl_self _ := h.hom_inv
  proj_incl_ne h := (h (Subsingleton.elim ..)).elim
  sum_id := by rw [Fintype.sum_unique]; exact h.inv_hom

def two {f : S.homComplex x y} (h : ExtensionData S.underlying.toCategory x y z f) :
    Decomposition z (fun i : Bool => cond i y x) (fun _ => 0) where
  incl
    | false => h.inl
    | true => h.inr
  proj
    | false => h.fst
    | true => h.snd
  degree
    | false => h.inl_degree
    | true => h.inr_degree
  degreeProj i := by rw [neg_zero]; cases i; exact h.fst_degree; exact h.snd_degree
  proj_incl_self
    | false => h.inl_fst
    | true => h.inr_snd
  proj_incl_ne {i j} w := match i,j,w with
    | false, true, _ => h.inr_fst
    | true, false, _ => h.inl_snd
    | false, false, h => (h rfl).elim
    | true, true, h => (h rfl).elim
  sum_id := by rw [Fintype.sum_bool,add_comm]; exact h.total

def sigma {K : I → Type} [∀ i, Fintype (K i)] {t : ∀ i, K i → S} {fee : ∀ i, K i → Degree}
    (D : ∀ i, Decomposition (a i) (t i) (fee i)) :
    Decomposition x (fun p : Σ i, K i => t p.1 p.2) (fun p => u p.1 + fee p.1 p.2) where
  incl p := A.incl p.1 ⊚₀ (D p.1).incl p.2
  proj p := (D p.1).proj p.2 ⊚₀ A.proj p.1
  degree p := homogeneous_mul (A.degree _) ((D _).degree _)
  degreeProj p := by rw [neg_add_rev]; exact homogeneous_mul ((D _).degreeProj _) (A.degreeProj _)
  proj_incl_self p := by rw [assoc,← assoc (A.proj _),proj_incl_self,left,proj_incl_self]
  proj_incl_ne {p q} h := by
    rw [assoc, ← assoc (A.proj _)]
    by_cases l : p.1 = q.1
    · rcases p with ⟨i, j⟩
      rcases q with ⟨i', j'⟩
      change i = i' at l
      subst i'
      dsimp
      rw [proj_incl_self, left, (D i).proj_incl_ne (fun e => h (by rw [e]))]
    · rw [A.proj_incl_ne l, zero_mul, map_zero]
  sum_id := by
    rw [Fintype.sum_sigma, ← A.sum_id]
    apply Finset.sum_congr rfl; intro i _
    dsimp
    simp_rw [assoc, ← assoc ((D i).incl _)]
    rw [← map_sum, ← sum_mul, sum_id, left]

end Decomposition

/-- Frame based on objects of the form `R p`. -/
structure BasisFrame (R : P → S) (x : S) where
  Index : Type
  [finite : Fintype Index]
  base : Index → P
  shift : Index → Degree
  decomposition : Decomposition x (fun i => R (base i)) shift

attribute [instance] BasisFrame.finite

def FrameDense (R : P → S) : Prop := ∀ x, Nonempty (BasisFrame R x)

def FrameDense.pick (h : FrameDense R) (x : S) : BasisFrame R x := Classical.choice (h x)

lemma basisFrame_decomposition {I : Type} [Fintype I] {a : I → S} {u : I → Degree}
    (A : Decomposition x a u) (h : ∀ i, Nonempty (BasisFrame R (a i))) :
    Nonempty (BasisFrame R x) := by
  let D := fun i => Classical.choice (h i)
  exact ⟨{
    Index := Σ i, (D i).Index
    base := fun p => (D p.1).base p.2
    shift := _
    decomposition := A.sigma (fun i => (D i).decomposition)
  }⟩

def BasisFrame.single (R : P → S) (p : P) : BasisFrame R (R p) where
  Index := Unit
  base _ := p
  shift _ := 0
  decomposition := .single ..

lemma frameDense_singleton (S : Morita.BundledCategory) : FrameDense (singleton (S := S)) := by
  apply induction
  · exact fun x => ⟨.single singleton x⟩
  · intro x h
    exact basisFrame_decomposition (.null h Empty.elim Empty.elim) (fun i => i.elim)
  · intro x y z f h hx hy
    exact basisFrame_decomposition (.two h) (by intro i; cases i; exact hx; exact hy)
  · intro x y d h hx
    exact basisFrame_decomposition (.shifted h) (fun _ => hx)

lemma FrameDense.box {R' : Q → T} (h : FrameDense R) (h' : FrameDense R') :
    FrameDense (S := S.tensorProduct T) (fun p : P × Q => (R p.1, R' p.2)) := by
  rintro ⟨x, y⟩
  obtain ⟨A⟩ := h x
  obtain ⟨B⟩ := h' y
  exact ⟨{
    Index := A.Index × B.Index
    base := fun p => (A.base p.1, B.base p.2)
    shift := _
    decomposition := A.decomposition.box B.decomposition
  }⟩

structure natIsoOn (R : P → S) (F G : S ⥤₀ T) where
  atObj : ∀ p, ChainIso T (F.obj (R p)) (G.obj (R p))
  natural : ∀ {p q} (f : S.homComplex (R p) (R q)),
    (atObj q).val ⊚₀ map F f = map G f ⊚₀ (atObj p).val

namespace natIsoOn

variable {F G : S ⥤₀ T} (a : natIsoOn R F G)

private lemma twist (A : BasisFrame R x) (j i : A.Index) :
    (A.decomposition.push F).twist j i =
      ((A.decomposition.push G).rebase fun i => a.atObj (A.base i)).twist j i := by
  rw [Decomposition.twist_rebase, Decomposition.twist_push, Decomposition.twist_push, ← a.natural,
      ChainIso.inv_val_assoc]

private def adjust (A : BasisFrame R x) : ChainIso T (F.obj x) (G.obj x) :=
  (A.decomposition.push F).lift _ (a.twist A)

private lemma incl (A : BasisFrame R x) (i : A.Index) :
    (a.adjust A).val ⊚₀ map F (A.decomposition.incl i) =
      map G (A.decomposition.incl i) ⊚₀ (a.atObj (A.base i)).val :=
  (A.decomposition.push F).lift_incl _ (a.twist A) i

private lemma adjust_mul (A : BasisFrame R x) {p} (f : S.homComplex (R p) x) :
    (a.adjust A).val ⊚₀ map F f =
      map G f ⊚₀ (a.atObj p).val := by
  rw [← A.decomposition.sum_incl_proj f, map_sum, map_sum, map_sum, sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [map_mul, ← assoc, a.incl, assoc, a.natural, ← assoc, ← map_mul]

/-- Extend a natural isomorphism to all objects by density. -/
def functorExtension (h : FrameDense R) : NatIso F G where
  atObj x := a.adjust (h.pick x)
  natural {x y} f := by
    apply ((h.pick x).decomposition.push F).incl_ext; intro i
    change _ ⊚₀ map F _ = _ ⊚₀ map F _
    rw [assoc, assoc, a.incl, ← map_mul, a.adjust_mul, map_mul, assoc]

lemma functorExtension_atObj (h : FrameDense R) (p : P) :
    (a.functorExtension h).atObj (R p) = a.atObj p := by
  apply ChainIso.ext
  have t := a.adjust_mul (h.pick (R p)) (unit S (R p))
  rw [map_unit, map_unit, right, left] at t
  exact t

end natIsoOn

end

end OAI.CategoryTheory.TwistedComplex
