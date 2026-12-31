module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Hoop
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import OAI.AlgebraicGeometry.Langlands.DegreeRegular
import OAI.AlgebraicGeometry.Langlands.Affinoid.MonicRoot
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.Affinoid.DegreeBase

/-!
# Isogenies of unit tori
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]


variable {ι : Type} [Fintype ι]

section
variable {F : Type} [Field F] (M N : Matrix ι ι ℤ)

def spoke (x : ι → F) : ι → F := fun i => ∏ j, x j ^ M i j

lemma spoke_mul (x y : ι → F) : spoke M (x * y) = spoke M x * spoke M y := by
  funext i; simp [spoke,mul_zpow,Finset.prod_mul_distrib]

lemma spoke_ne {x : ι → F} (hx : ∀ i, x i ≠ 0) (i) : spoke M x i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hx j)

lemma spoke_comp {x : ι → F} (hx : ∀ i, x i ≠ 0) :
    spoke M (spoke N x) = spoke (M*N) x := by
  funext i
  simp only [spoke,Matrix.mul_apply]
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hs ih =>
    rw [Finset.prod_insert hs,Finset.sum_insert hs,ih,zpow_add₀ (hx _),
      mul_comm (M i k),zpow_mul]

variable [DecidableEq ι]

lemma spoke_power {m : ℕ} (h : M * N = (m : ℤ) • 1) {x : ι → F} (hx : ∀ i, x i ≠ 0) :
    spoke M (spoke N x) = x ^ m := by
  rw [spoke_comp M N hx,h]
  funext i
  simp [spoke, Matrix.one_apply]

lemma spoke_partner (h : M.det ≠ 0) :
    ∃ (m : ℕ) (N : Matrix ι ι ℤ), 0 < m ∧ M * N = (m : ℤ) • 1 ∧ N * M = (m : ℤ) • 1 := by
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (mul_self_nonneg M.det)
  have hp := mul_self_pos.mpr h
  exact ⟨m, M.det • M.adjugate,by omega, by rw [mul_smul_comm,Matrix.mul_adjugate,
    smul_smul,hm], by rw [smul_mul_assoc,Matrix.adjugate_mul,smul_smul,hm]⟩

end

lemma norm_spoke (M : Matrix ι ι ℤ) (x : ι → K) (i) :
    ‖spoke M x i‖ = spoke M (fun j => ‖x j‖) i := by simp [spoke,norm_prod]

lemma Spin.spoke {x : ι → K} (hx : Spin x) (M : Matrix ι ι ℤ) :
    Spin (spoke M x) := by intro i; simp [Affinoid.spoke,norm_prod,hx _]

lemma spoke_family (M : Matrix ι ι ℤ) {x : ι → A}
    (hx : ∀ z : A →ₐ[K] K, ∀ i, z (x i) ≠ 0) :
    ∃ y : ι → A, ∀ z : A →ₐ[K] K, z ∘ y = spoke M (z ∘ x) := by
  choose u hu using fun i => (isUnit_iff K (x i)).mpr (fun z => hx z i)
  use fun i => ∏ j, (↑(u j ^ M i j) : A)
  intro z
  funext i
  rw [Function.comp_apply,map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := map_zpow (Units.map z.toMonoidHom) (u j) (M i j)
  rw [Function.comp_apply,← hu]
  apply (congrArg Units.val h).trans
  simp

lemma spoke_map (M : Matrix ι ι ℤ) {t : ι → K} (ht : Spin t) :
    ∃ f : Hoop K ι →ₐ[K] Hoop K ι, ∀ x : HoopPt K ι,
      x ∘ f ∘ rim K = t * spoke M (x ∘ rim K) := by
  obtain ⟨y,hy⟩ := spoke_family (x := rim K) M (fun z => (hoop_pt_spin z).ne)
  let v i := t i • y i
  have he (x : HoopPt K ι) : x ∘ v = t * spoke M (x ∘ rim K) := by
    rw [←hy]
    ext; simp [v]
  obtain ⟨f,h⟩ := hoop_hom (K := K) v (by
    intro z
    change Spin (z ∘ v)
    rw [he]
    exact ht.mul ((hoop_pt_spin z).spoke M))
  exact ⟨f, fun x => by rw [show f ∘ rim K = v from funext h,he]⟩

variable {m : ℕ} {f : Hoop K ι →ₐ[K] Hoop K ι} {t : ι → K}

open TateAlg

lemma hoop_power_degree (hm : 0 < m) (ht : Spin t)
    (he : ∀ x : HoopPt K ι, x ∘ f ∘ rim K = t * (x ∘ rim K)^m) :
    Degree f (m ^ Nat.card ι) := by
  have := hoop_dom K ι
  have e (i) : f (rim K i) = t i • rim K i ^ m := by
    apply eq_of_pts K
    intro x
    simpa using congrFun (he x) i
  obtain ⟨a,hda,ha⟩ := disk_powers K ι hm
  obtain ⟨b,hb⟩ := disk_hom (K := K) (rim K (ι := ι)) (fun x i => (hoop_norm x i).le)
  obtain ⟨g,hg⟩ := disk_hom (K := K) (fun i => (t i)⁻¹ • rim K i)
    (fun x i => by simp [hoop_norm,ht _])
  have sq : b.comp a = f.comp g := disk_hom_ext fun i => by
    rw [AlgHom.comp_apply,ha,map_pow,hb,AlgHom.comp_apply,hg,map_smul,e,
      inv_smul_smul₀ (ht.ne i)]
  refine hda.base_change (pushout_of_lifts sq ?_)
  intro C _ _ _ _ _ y z hy
  have eq i : y (X i) ^ m = (t i)⁻¹ • z (rim K i) := by
    simpa [ha,hg] using DFunLike.congr_fun hy (X i)
  obtain ⟨w,hw⟩ := hoop_hom (K := K) (fun i => y (X i)) (fun u i => by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp
    rw [← norm_pow,← map_pow,eq,map_smul,norm_smul,norm_inv,ht,inv_one,one_mul]
    exact hoop_norm (u.comp z) i)
  refine ⟨w, ⟨disk_hom_ext (by simp [hb,hw]), hoop_ext (fun i => ?_)⟩, ?_⟩
  · rw [AlgHom.comp_apply,e,map_smul,map_pow,hw,eq,smul_inv_smul₀ (ht.ne i)]
  · rintro w' ⟨h,-⟩
    exact hoop_ext fun i => by rw [hw,← h,AlgHom.comp_apply,hb]

private lemma both {e} {g : Hoop K ι →ₐ[K] Hoop K ι} (h : Degree (g.comp f) e)
    (h' : Degree (f.comp g) e) : ∃ a b, Degree f a ∧ Degree g b ∧ a*b = e := by
  have := hoop_dom K ι
  obtain ⟨a,ha⟩ := degree_exists (hoop_par K ι) (hoop_par K ι) (f := f)
    (RingHom.Finite.of_comp_finite h'.finite)
  obtain ⟨b,hb⟩ := degree_exists (hoop_par K ι) (hoop_par K ι) (f := g)
    (RingHom.Finite.of_comp_finite h.finite)
  exact ⟨a,b,ha,hb,(ha.trans hb).unique h⟩

lemma spoke_degree [DecidableEq ι] {M N : Matrix ι ι ℤ} (hm : 0 < m)
    (h : M*N = (m:ℤ) • 1) (h' : N*M = (m:ℤ) • 1)
    (ht : Spin t)
    (hf : ∀ x : HoopPt K ι, Blur (x ∘ f ∘ rim K) (t * spoke M (x ∘ rim K))) :
    ∃ (g : Hoop K ι →ₐ[K] Hoop K ι) (n e : ℕ), Degree f n ∧ Degree g e ∧
      n * e = m ^ Nat.card ι ∧ ∀ x : HoopPt K ι, x ∘ g ∘ rim K = spoke N (x ∘ rim K) := by
  obtain ⟨u,hu⟩ := spoke_map M ht
  obtain ⟨g,hg⟩ := spoke_map N (t := (1 : ι → K)) (fun i => norm_one)
  simp only [one_mul] at hg
  have he (x : HoopPt K ι) :
      x ∘ (g.comp u) ∘ rim K = t * (x ∘ rim K)^m := by
    rw [show x ∘ (g.comp u) ∘ rim K = (x.comp g) ∘ u ∘ rim K from rfl,
      hu,show (x.comp g) ∘ rim K = _ from hg x, spoke_power _ _ h (hoop_pt_spin x).ne]
  have he' (x : HoopPt K ι) :
      x ∘ (u.comp g) ∘ rim K = spoke N t * (x ∘ rim K)^m := by
    rw [show x ∘ (u.comp g) ∘ rim K = (x.comp u) ∘ g ∘ rim K from rfl,
      hg,show (x.comp u) ∘ rim K = _ from hu x, spoke_mul, spoke_power _ _ h' (hoop_pt_spin x).ne]
  obtain ⟨n,e,hdu,hdg,hne⟩ := both (hoop_power_degree hm ht he)
    (hoop_power_degree hm (ht.spoke N) he')
  refine ⟨g,n,e,hdu.perturb_box (hoop_par K ι) _ ?_,hdg,hne,hg⟩
  apply Polybox.close_pt
  intro z i
  have hblur := (hf z).symm
  rw [← hu z] at hblur
  rw [show ‖z ((u ∘ (hoop K ι).X) i)‖ = 1 from hoop_norm (z.comp u) i,show ‖(hoop K ι).upper i‖ = 1 from norm_one]
  exact ⟨hblur i,fun _ => hblur i⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
