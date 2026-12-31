module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Degree
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Defs
public import Mathlib.Algebra.Polynomial.Monic

public import OAI.AlgebraicGeometry.Langlands.TateEval
import OAI.AlgebraicGeometry.Langlands.FiniteModel
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
import Mathlib.RingTheory.AdjoinRoot

/-!
# Adjoining a root

A map of affinoids universally adjoining a root of a monic polynomial of degree n
is finite flat of degree n; the universal property can be tested just in affinoids.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

section

open Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

@[expose] def Root (p : A[X]) (f : A →ₐ[K] B) (b : B) : Prop :=
  p.eval₂ f.toRingHom b = 0

structure Adjoins (p : A[X]) (f : A →ₐ[K] B) (b : B) : Prop where
  root : Root p f b
  lifts {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C] (g : A →ₐ[K] C) (c : C) : Root p g c →
    ∃! h : B →ₐ[K] C, h.comp f = g ∧ h b = c

lemma Adjoins.degree {p : A[X]} {f : A →ₐ[K] B} {b : B}
    (h : Adjoins p f b) (hp : p.Monic) : Degree f p.natDegree := by
  let g := AdjoinRoot.ofAlgHom K p
  have hd : Degree g p.natDegree := by
    change Degree (IsScalarTower.toAlgHom ..) _
    rw [degree_toAlgHom]
    simpa using DegreeAlg.of_basis (AdjoinRoot.powerBasis' hp).basis
  let M := AffinoidModel.ofFinite g hd.finite
  let := M.normed
  let := M.alg
  have := M.ultra
  have := M.complete
  have := M.aff
  let u := AdjoinRoot.liftAlgHom p f b h.root
  have ug : u.comp g = f := DFunLike.ext _ _ (AdjoinRoot.liftAlgHom_of p f b h.root)
  have ub : u (AdjoinRoot.root p) = b := AdjoinRoot.liftAlgHom_root ..
  obtain ⟨v,vf,vb⟩ := (h.lifts g _ (AdjoinRoot.eval₂_root p)).exists
  rw [←ug]
  refine hd.post (Function.bijective_iff_has_inverse.mpr ⟨v,?_,?_⟩)
  · have e : (v.comp u).toRingHom = RingHom.id _ := by
      apply AdjoinRoot.ringHom_ext
      · have eq := (DFunLike.congr_fun (show (v.comp u).comp g = g by rw [AlgHom.comp_assoc,ug,vf]))
        exact RingHom.ext eq
      · exact (congrArg v ub).trans vb
    exact DFunLike.congr_fun e
  · exact DFunLike.congr_fun (show u.comp v = .id _ _ from
      (h.lifts f b h.root).unique ⟨by rw [AlgHom.comp_assoc,vf,ug], by rw [AlgHom.comp_apply,vb,ub]⟩ ⟨rfl,rfl⟩)


lemma degree_of_power [Nontrivial A] (f : A →ₐ[K] B) (a : A) (b : B)
    {n : ℕ} (hn : 0 < n) (he : f a = b^n)
    (hl : ∀ {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
      [CompleteSpace C] [Affinoid K C] (g : A →ₐ[K] C) (c : C), g a = c^n →
      ∃! h : B →ₐ[K] C, h.comp f = g ∧ h b = c) :
    Degree f n := by
  have h : Adjoins (X^n - Polynomial.C a) f b := by
    refine ⟨by simp [Root,he], fun g c hc => hl g c ?_⟩
    symm
    simpa [Root,sub_eq_zero] using hc
  simpa only [natDegree_X_pow_sub_C] using h.degree (monic_X_pow_sub_C a hn.ne')


end

section Triangular

open TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {σ : Type} [Finite σ]

private lemma disk_ext {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B] {f g : TateAlg σ K →ₐ[K] B}
    (he : ∀ i, f (X i) = g (X i)) : f = g :=
  algHom_ext (continuous _) (continuous _) (by simp) he

@[expose] def Depends (s : Set σ) (t : TateAlg σ K) : Prop :=
  ∀ {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B] (f g : TateAlg σ K →ₐ[K] B),
    (∀ i ∈ s, f (X i) = g (X i)) → f t = g t

lemma Depends.self {s : Set σ} {t : TateAlg σ K} (h : Depends s t)
    (f : TateAlg σ K →ₐ[K] TateAlg σ K) (he : ∀ i ∈ s, f (X i) = X i) :
    f t = t := h _ (.id ..) he

lemma disk_update (i : σ) {s : Set σ} (hi : i ∉ s) {t : TateAlg σ K} (ht : ‖t‖ ≤ 1)
    (hd : Depends s t) {n : ℕ} (hn : 0 < n) :
    ∃ f : TateAlg σ K →ₐ[K] TateAlg σ K,
      Degree f n ∧ f (X i) = X i^n + t ∧ ∀ j ≠ i, f (X j) = X j := by
  classical
  let y := Function.update X i (X i^n + t)
  have py (j) : PowerBounded (y j) := .of_norm_le_one (by
    obtain rfl | h := eq_or_ne j i
    · simp only [y,Function.update_self]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le ((norm_pow_le ..).trans (by simp)) ht)
    · simp [y,h])
  let f := eval K y py
  have fi : f (X i) = X i^n + t := by simp [f,y]
  have fj (j) (h : j ≠ i) : f (X j) = X j := by simp [f,y,h]
  have ft : f t = t := hd.self f fun j hj => fj j (by rintro rfl; contradiction)
  refine ⟨f, degree_of_power _ (X i - t) (X i) hn (by rw [map_sub,ft,fi]; simp) ?_, fi,fj⟩
  intro C _ _ _ _ _ g c he
  have pc : PowerBounded c := by
    rw [powerBounded_iff K]
    intro z
    refine le_of_pow_le_pow_left₀ hn.ne' zero_le_one ?_
    rw [one_pow,←map_pow,←he]
    have : ‖X i - t‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by simp) (by simpa))
    exact (power_map (.of_norm_le_one this) g).le z
  let z := Function.update (fun j => g (X j)) i c
  let w := eval K z (fun j => by
    obtain rfl | h := eq_or_ne j i
    · simpa [z]
    · simpa [z,h] using power_map (powerBounded_X j) g)
  have wi : w (X i) = c := by simp [w,z]
  have wj (j) (h : j ≠ i) : w (X j) = g (X j) := by simp [w,z,h]
  have wt : w t = g t := hd w g fun j hj => wj j (by rintro rfl; contradiction)
  refine ⟨w, ⟨disk_ext (fun j => ?_),wi⟩,?_⟩
  · rw [AlgHom.comp_apply]
    obtain rfl | h := eq_or_ne j i
    · rw [fi,map_add,map_pow,wi,←he,map_sub,wt,sub_add_cancel]
    · rw [fj _ h,wj _ h]
  · rintro u ⟨uf,ui⟩
    refine disk_ext fun j => ?_
    obtain rfl | h := eq_or_ne j i
    · rw [wi,ui]
    · rw [wj _ h,←uf,AlgHom.comp_apply,fj _ h]

private lemma update_set {α : Type*} [LinearOrder α] (r : σ → α)
    (n : σ → ℕ) (hn : ∀ i, 0 < n i) (t : σ → TateAlg σ K) (ht : ∀ i, ‖t i‖ ≤ 1)
    (hd : ∀ i, Depends {j | r j < r i} (t i)) (S : Finset σ) :
    ∃ f : TateAlg σ K →ₐ[K] TateAlg σ K, Degree f (∏ i ∈ S, n i) ∧
      (∀ i ∈ S, f (X i) = X i ^ n i + t i) ∧ ∀ i ∉ S, f (X i) = X i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨.id _ _, by rw [Finset.prod_empty]; exact .bijective Function.bijective_id, by simp, fun _ _ => rfl⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_max_image S r hne
  obtain ⟨f,hf,fin,fout⟩ := ih _ (Finset.erase_ssubset hi)
  obtain ⟨g,hg,gi,gj⟩ := disk_update i (show ¬r i < r i by simp) (ht i) (hd i) (hn i)
  refine ⟨g.comp f, by rw [←Finset.prod_erase_mul _ n hi]; exact hf.trans hg, ?_,?_⟩
  · intro j hj
    obtain rfl | h := eq_or_ne j i
    · rw [AlgHom.comp_apply,fout _ (by simp),gi]
    · have gt := Depends.self (hd j) g fun k hk => gj k (by rintro rfl; exact (he _ hj).not_gt hk)
      rw [AlgHom.comp_apply,fin _ (Finset.mem_erase.mpr ⟨h,hj⟩),map_add,map_pow,gt,gj _ h]
  · intro j hj
    rw [AlgHom.comp_apply,fout _ (fun h => hj (Finset.mem_of_mem_erase h)),gj _ (by rintro rfl; contradiction)]

lemma triangular {α : Type*} [LinearOrder α] (r : σ → α)
    {n : ℕ} (hn : 0 < n) (t : σ → TateAlg σ K) (ht : ∀ i, ‖t i‖ ≤ 1)
    (hd : ∀ i, Depends {j | r j < r i} (t i)) :
    ∃ f : TateAlg σ K →ₐ[K] TateAlg σ K, Degree f (n ^ Nat.card σ) ∧
      ∀ i, f (X i) = X i ^ n + t i := by
  let := Fintype.ofFinite σ
  obtain ⟨f,hf,he,-⟩ := update_set r (fun _ => n) (fun _ => hn) t ht hd Finset.univ
  exact ⟨f, by simpa [Nat.card_eq_fintype_card] using hf, by simpa using he⟩

variable (K σ) in
lemma disk_powers {n : ℕ} (hn : 0 < n) :
    ∃ f : TateAlg σ K →ₐ[K] TateAlg σ K, Degree f (n ^ Nat.card σ) ∧
      ∀ i, f (X i) = X i ^ n := by
  simpa using triangular (K := K) (fun _ : σ => (0:ℕ)) hn (fun _ => 0)
    (by simp) (by intro i _ _ _ _ _ _ f g h; simp)

end Triangular

end OAI.AlgebraicGeometry.Langlands.Affinoid
