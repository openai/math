module

public import OAI.NumberTheory.Langlands.Arch.Subrep.ArchIndAPI
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The mixed Casimir and its extremal coefficient

The operator `L` acts on multilinear maps and is equivariant (`L_cov`).
On alternating maps, its extremal coefficient specializes up to lower-root errors.
We use a real basis of columns whose field-dual is normalized as below.
-/

@[expose] public section

noncomputable section

/-!
## Real basis and dual matrices for the coupling
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix Module

variable {K : Type} [RCLike K] {n : ℕ}


abbrev Col (n : ℕ) (K : Type) := Fin n → K

abbrev Dim (K : Type) [RCLike K] := Fin (finrank ℝ K)

abbrev Idx (n : ℕ) (K : Type) [RCLike K] := (_i : Fin n) × Dim K

open scoped ComplexConjugate

variable (K) in
def base : Basis (Dim K) ℝ K := (stdOrthonormalBasis ℝ K).toBasis

def dual (i : Dim K) : K := conj (base K i) / finrank ℝ K

lemma base_repr_mul (i j : Dim K) (x : K) :
    (base K).repr (x * base K i) j = (base K).repr (conj x * base K j) i := by
  simp only [base, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rw [real_inner_comm]
  change RCLike.re (_ * conj (_ * _)) = RCLike.re (_ * conj _)
  rw [map_mul (starRingEnd K), ← mul_assoc, mul_comm _ (conj x)]

lemma dual_cov (j : Dim K) (x : K) :
    ∑ i, (base K).repr (x * base K i) j • dual i = dual j * x := by
  simp_rw [base_repr_mul _ j, dual, ← smul_div_assoc, ← Finset.sum_div]
  simp_rw [← RCLike.conj_smul, ← map_sum, (base K).sum_repr]
  rw [map_mul, starRingEnd_self_apply, mul_comm x, mul_div_right_comm]


lemma base_dual (i : Dim K) :
    base K i * dual i = 1 / finrank ℝ K := by
  rw [dual, ← mul_div_assoc, RCLike.mul_conj, base]
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.norm_eq_one, RCLike.ofReal_one, one_pow]

def frame (n : ℕ) (K : Type) [RCLike K] : Basis (Idx n K) ℝ (Col n K) :=
  Pi.basis fun _ ↦ base K

def rankOne (b : Idx n K) (v : Col n K) : Mat n K :=
  .of fun i j ↦ if b.1 = j then v i * dual b.2 else 0

lemma rankOne_add (b : Idx n K) (u v : Col n K) :
    rankOne b (u + v) = rankOne b u + rankOne b v := by
  ext; simp [rankOne, add_mul]
  split <;> simp

lemma rankOne_smul (b : Idx n K) (r : ℝ) (v : Col n K) :
    rankOne b (r • v) = r • rankOne b v := by
  ext; simp [rankOne]

lemma rankOne_frame (b c : Idx n K) :
    rankOne b (frame n K c) = single c.1 b.1 (base K c.2 * dual b.2) := by
  ext i j
  simp only [rankOne, of_apply, frame, Pi.basis_apply, Pi.single_apply, single]
  split_ifs <;> simp_all


lemma rankOne_mul (g : Mat n K) (c : Idx n K) (v : Col n K) :
    ∑ b : Idx n K, (frame n K).repr (g *ᵥ frame n K b) c • rankOne b v =
      rankOne c v * g := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, mul_apply, rankOne, of_apply,
    Fintype.sum_sigma, frame, Pi.basis_repr, Pi.basis_apply, mulVec_single]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    change (∑ b, (base K).repr (g c.1 j * base K b) c.2 • (v i * dual b)) = _
    simp_rw [← mul_smul_comm _ (v i), ← Finset.mul_sum, dual_cov, ← mul_assoc]
  · intros; simp_all
  · simp

lemma mul_rankOne (g : Mat n K) (c : Idx n K) (v : Col n K) :
    g * rankOne c v = rankOne c (g *ᵥ v) := by
  ext i j
  simp only [mul_apply, rankOne, of_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  split <;> simp_all


abbrev TailIdx (K : Type) [RCLike K] (i : Fin n) := {b : Idx n K // i ≤ b.1}

def tip (i : Fin n) (s : TailIdx K i) : Col n K :=
  frame n K s

lemma sum_rankOne (i : Fin n) :
    ∑ s : TailIdx K i, rankOne s.val (tip i s) = H i := by
  let p := fun s : Idx n K ↦ i ≤ s.1
  simp only [tip]
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp [p])
        (fun s ↦ rankOne s (frame n K s)), Finset.sum_filter, Fintype.sum_sigma]
  ext j k
  rw [Matrix.sum_apply, Finset.sum_eq_single j]
  · have hne : (finrank ℝ K : K) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
    by_cases h : i ≤ j <;> simp [Matrix.sum_apply, rankOne_frame, base_dual, H,
      diagonal_apply, h, single, hne]
  · intro l _ h
    by_cases h' : i ≤ l <;> simp [Matrix.sum_apply, rankOne_frame, single, h', h]
  · simp


end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## The mixed operator
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix Function

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

variable {I : Type} [Fintype I] [dec : DecidableEq I]

abbrev Maps (I : Type) :=
  MultilinearMap ℝ (fun _ : I ↦ Col n K) π.Smooth

def term (f : Maps π I) (i : I) (b : Idx n K) : Maps π I where
  toFun u := D π (rankOne b (u i)) (f (update u i (frame n K b)))
  map_update_add' u j x y := by
    rename_i d
    cases Subsingleton.elim dec d
    by_cases he : j = i
    · subst j; simp [update_idem, rankOne_add]
    · simp only [update_comm he, update_of_ne (Ne.symm he),
        MultilinearMap.map_update_add, map_add]
  map_update_smul' u j c x := by
    rename_i d
    cases Subsingleton.elim dec d
    by_cases he : j = i
    · subst j; simp [update_idem, rankOne_smul]
    · simp only [update_comm he, update_of_ne (Ne.symm he), MultilinearMap.map_update_smul]
      exact map_smul ((D π _).restrictScalars ℝ) _ _

def L : Maps π I →ₗ[ℂ] Maps π I where
  toFun f := ∑ i, ∑ b, term π f i b
  map_add' f g := by ext u : 1; simp [term, Finset.sum_add_distrib]
  map_smul' c f := by ext u : 1; simp [term, Finset.smul_sum]

def Q (l : List ℂ) : Maps π I →ₗ[ℂ] Maps π I := shifts (L π) l

lemma L_apply (f : Maps π I) (u) :
    L π f u = ∑ i, ∑ b, D π (rankOne b (u i)) (f (update u i (frame n K b))) := by
  simp [L, term]


lemma Q_nil (f : Maps π I) : Q π [] f = f := rfl
lemma Q_cons (z l) (f : Maps π I) :
    Q π (z :: l) f = L π (Q π l f) - z • Q π l f := rfl

omit [LocalFld K] [IsArch K] [Fintype I] in
lemma slot_expand (f : Maps π I) (u) (i) (x) :
    f (update u i x) =
      ∑ b, (frame n K).repr x b • f (update u i (frame n K b)) := by
  simpa only [map_sum, map_smul] using!
    congrArg (f.toLinearMap u i) ((frame n K).sum_repr x).symm

lemma map_rankSum (g : MGL n K) (c : Idx n K) (x v) :
    ∑ b : Idx n K,
      D π (g.val * rankOne b x * g⁻¹.val)
        ((frame n K).repr (g.val *ᵥ frame n K b) c • v) =
      D π (rankOne c (g.val *ᵥ x)) v := by
  conv => rhs; rw [← mul_rankOne, ← mul_one (rankOne c x),
    ← Units.mul_inv g, ← mul_assoc (rankOne c x), ← rankOne_mul]
  rw [Finset.sum_mul, Finset.mul_sum, map_sum, _root_.sum_apply]
  simp_rw [smul_mul_assoc, mul_smul_comm, map_smul,
    _root_.smul_apply]

  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc]
  exact map_smul ((D π _).restrictScalars ℝ) _ _

omit [LocalFld K] [IsArch K] [Fintype I] [DecidableEq I] in
def act (g : MGL n K) (u : I → Col n K) := fun i ↦ g.val *ᵥ u i

omit [LocalFld K] [IsArch K] [Fintype I] in
lemma act_update (g : MGL n K) (u : I → Col n K) (i x) :
    act g (update u i x) = update (act g u) i (g.val *ᵥ x) := by
  funext j
  by_cases he : j = i <;> simp [act, he]

lemma L_cov (g : MGL n K) {f f' : Maps π I}
    (hf : ∀ u, π.sρ g (f u) = f' (act g u)) (u) :
    π.sρ g (L π f u) = L π f' (act g u) := by
  simp_rw [L_apply, map_sum, sρ_D, hf, act_update]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv =>
    lhs
    arg 2; ext b; rw [slot_expand, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ map_rankSum π g c (u i) _

lemma Q_cov (g : MGL n K) {f f' : Maps π I}
    (hf : ∀ u, π.sρ g (f u) = f' (act g u)) (l u) :
    π.sρ g (Q π l f u) = Q π l f' (act g u) := by
  induction l generalizing u with
  | nil => exact hf u
  | cons z l ih =>
    simp [Q_cons, L_cov π g ih, ih]

end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## The extremal coefficient
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix Function

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

variable {I : Type} [Fintype I] [DecidableEq I]

def Alt (f : Maps π I) : Prop :=
  ∀ (i j : I), i ≠ j → ∀ u, f (u ∘ Equiv.swap i j) = -f u

variable {π}

omit [LocalFld K] [IsArch K] [Fintype I] in
lemma Alt.vanish {f : Maps π I} (hf : Alt π f) {i j : I} (hne : i ≠ j)
    (u) (he : u i = u j) : f u = 0 := by
  have hu : u ∘ Equiv.swap i j = u := by
    funext k
    by_cases h : k = i
    · simp [h, he]
    by_cases h' : k = j
    · simp [h', he]
    simp [Equiv.swap_apply_of_ne_of_ne h h']
  have ht : (2 : ℂ) • f u = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    simpa only [hu] using hf i j hne u
  exact (smul_eq_zero.mp ht).resolve_left two_ne_zero

lemma alt_L {f : Maps π I} (hf : Alt π f) : Alt π (L π f) := by
  intro i j hne u
  simp_rw [L_apply, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.swap i j) _ _ fun k ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hu (x) :
      update (u ∘ Equiv.swap i j) k x =
      update u (Equiv.swap i j k) x ∘ Equiv.swap i j := by
    funext r; simp [update_apply]
  rw [hu, hf i j hne, map_neg]; rfl


lemma alt_Q {f : Maps π I} (hf : Alt π f) (l) : Alt π (Q π l f) := by
  induction l with
  | nil => exact hf
  | cons z l ih =>
    intro i j hne u
    simp only [Q_cons, _root_.sub_apply, _root_.smul_apply, ih i j hne,
      alt_L ih i j hne, smul_neg]
    abel

def omegaTip (i : Fin n) : Col n K [⋀^TailIdx K i]→ₗ[ℝ] ℝ :=
  detRowAlternating.compLinearMap (LinearMap.pi fun s ↦ (frame n K).coord s)

omit [LocalFld K] [IsArch K] in
lemma omegaTip_tip (i : Fin n) :
    omegaTip i (tip (K := K) i) = 1 := by
  change (of (fun s t : TailIdx K i ↦ (frame n K).coord t (tip i s))).det = _
  rw [← det_one (n := TailIdx K i) (R := ℝ)]
  congr 1
  ext s t
  simp [tip, Finsupp.single_apply, one_apply, Subtype.val_inj]

variable {i : Fin n} {f : Maps π (TailIdx K i)}

lemma tip_L {W : Submodule ℂ π.Smooth} (hf : Alt π f) (hw : ∀ u, f u ∈ W) :
    L π f (tip i) - D π (H i) (f (tip i)) ∈ rootPart π W := by
  rw [L_apply, ← sum_rankOne, map_sum, _root_.sum_apply, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s.val),
      show frame n K s = tip i s from rfl, update_eq_self, add_sub_cancel_right]

  refine Submodule.sum_mem _ fun b hb ↦ ?_
  by_cases he : i ≤ b.1
  · let t : TailIdx K i := ⟨b, he⟩
    have hne : t ≠ s := fun h ↦ (Finset.mem_erase.mp hb).1 (congr_arg Subtype.val h)
    rw [hf.vanish hne _ (by rw [update_of_ne hne, update_self]; rfl), map_zero]
    exact Submodule.zero_mem _
  · rw [tip, rankOne_frame]
    exact root_mem ((lt_of_not_ge he).trans_le s.property) _ (hw _)

lemma Q_mem (F : Fil π) (m) (hw : ∀ u, f u ∈ F.w m) (l u) :
    Q π l f u ∈ F.w (m + l.length) := by
  induction l generalizing u with
  | nil => exact hw u
  | cons z l ih =>
    rw [List.length_cons, ← add_assoc, Q_cons, _root_.sub_apply, L_apply]
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦ F.step _ _ _ (ih _))
      (Submodule.smul_mem _ z (F.mono (Nat.le_succ _) (ih u)))


lemma tip_Q (F : Fil π) (m) (hf : Alt π f) (hw : ∀ u, f u ∈ F.w m) (l) :
    Q π l f (tip i) - poly π i l (f (tip i)) ∈ rootPart π (F.w (m + l.length - 1)) := by
  induction l with
  | nil =>
    rw [Q_nil, poly_nil, sub_self]
    exact Submodule.zero_mem _
  | cons z l ih =>
    have hD :
        D π (H i) (Q π l f (tip i) - poly π i l (f (tip i))) ∈ rootPart π (F.w (m + l.length)) := by
      cases l with
      | nil =>
        rw [Q_nil, poly_nil, sub_self, map_zero]
        exact Submodule.zero_mem _
      | cons => exact F.root_H _ i ih
    have hz := Submodule.smul_mem _ z (rootPart_mono (F.mono (Nat.sub_le _ _)) ih)
    have ht := Submodule.sub_mem _ (Submodule.add_mem _
      (tip_L (alt_Q hf l) (Q_mem F m hw l)) hD) hz
    rw [Q_cons, _root_.sub_apply, _root_.smul_apply, poly_cons]
    rw [map_sub, smul_sub] at ht
    convert! ht using 1
    abel


lemma algebraic_of_Q
    (hQ : ∀ i : Fin n, ∃ l, l ≠ [] ∧
      ∀ (φ : MultilinearMap ℝ (fun _ : TailIdx K i ↦ Col n K) ℝ) (v : π.Smooth),
        Q π l (φ.smulRight v) = 0) :
    Algebraic π := by
  intro i
  obtain ⟨l, hne, hl⟩ := hQ i
  refine ⟨l, hne, fun F m v hv ↦ ?_⟩
  let f := (omegaTip (K := K) i).toMultilinearMap.smulRight v
  have ht : f (tip i) = v := by
    change omegaTip i (tip (K := K) i) • v = v
    rw [omegaTip_tip, one_smul]
  have hf : Alt π f := by
    intro s t hne u
    change omegaTip i _ • v = -(omegaTip i u • v)
    rw [(omegaTip i).map_swap u hne, neg_smul]
  have hm := tip_Q F m hf (fun u ↦ Submodule.smul_of_tower_mem _ (omegaTip i u) hv) l
  rw [hl _ v, _root_.zero_apply, zero_sub, ht] at hm
  exact neg_mem_iff.mp hm

end OAI.NumberTheory.Langlands.Arch.Subrep
