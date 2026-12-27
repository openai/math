module

import Mathlib.Algebra.Module.Submodule.Union

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height.Macaulay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Poly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.GeoAPI

/-!
# Hilbert bound for the embedded abelian variety and finite cuts

`H A d` is the space of degree d evaluations on the variety.
`ev A d x` are evaluations as elements of its dual.

`hilbert`: an upper bound on dimension, proved using the Macaulay lemma
for the g+1 fixed linear forms of a projection.

`independent`: independence of evaluations (as elements of the dual) when
a cut avoids a hyperplane.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height

open Common P2
open MvPolynomial Module

variable (A : Surface)

def val : Poly A.I →ₐ[Qbar] (A.Pt → Qbar) :=
  AlgHom.pi fun x => aeval (A.coords x)

lemma val_apply (f : Poly A.I) (x : A.Pt) :
    val A f x = f.eval (A.coords x) := by
  rw [← aeval_eq_eval]
  rfl

def H (d : ℕ) : Submodule Qbar (A.Pt → Qbar) :=
  (homogeneousSubmodule A.I Qbar d).map (val A).toLinearMap

instance (d : ℕ) : FiniteDimensional Qbar (H A d) := by
  let F : (Index A.I d → Qbar) →ₗ[Qbar] homogeneousSubmodule A.I Qbar d :=
    form.codRestrict _ (fun v => hom_form v)
  have : Module.Finite Qbar (homogeneousSubmodule A.I Qbar d) :=
    Module.Finite.of_surjective F fun p => ⟨_,Subtype.ext (form_coeff p.property)⟩
  exact Module.Finite.map _ _

def ev (d : ℕ) (x : A.Pt) : Dual Qbar (H A d) :=
  (LinearMap.proj x).comp (H A d).subtype

variable {A} {d D : ℕ}

lemma val_mem {f : Poly A.I} (hf : f.IsHomogeneous d) :
    val A f ∈ H A d := ⟨f,hf,rfl⟩

lemma ev_apply (x : A.Pt) (v : H A d) : ev A d x v = v.val x := rfl

variable (E : Equations A)

/-- Macaulay modulo equations of A. -/
lemma generation (hD : E.d * A.n ≤ D)
    (S : ℕ → Poly A.I → Prop)
    (hom : ∀ n f, S n f → f.IsHomogeneous n ∧ n * A.n ≤ D)
    (hne : ∀ x, ∃ n f, S n f ∧ f.eval (A.coords x) ≠ 0)
    (V : Submodule Qbar (A.Pt → Qbar))
    (hv : ∀ n f, S n f → ∀ m : A.I →₀ ℕ, m.degree + n = D →
      val A (monomial m 1 * f) ∈ V) :
    H A D ≤ V := by
  let T (n : ℕ) (f : Poly A.I) := S n f ∨ (n = E.d ∧ f ∈ E.set)
  have hd : Fintype.card A.I * (D / A.n) ≤ D := by
    rw [Fintype.card_fin]
    exact Nat.mul_div_le ..
  apply Submodule.map_le_iff_le_comap.mpr
  refine macaulay_le (S := T) hd ?_ ?_ _ ?_
  · intro n f hf
    rw [Nat.le_div_iff_mul_le A.npos]
    rcases hf with hf|⟨rfl,hf⟩
    · exact hom _ _ hf
    exact ⟨E.hom hf,hD⟩
  · intro z hz
    by_cases h : ∀ f ∈ E.set, f.eval z = 0
    · obtain ⟨x,hx⟩ := (E.locus hz).mp h
      obtain ⟨n,f,hf,ne⟩ := hne x
      exact ⟨n,f,.inl hf,(eval_coords_iff (hom _ _ hf).1 (A.coords_spec x) hx).not.mp ne⟩
    push Not at h
    obtain ⟨f,hf,ne⟩ := h
    exact ⟨E.d,f,.inr ⟨rfl,hf⟩,ne⟩
  · rintro n f (hf|⟨_,hf⟩) m hm
    · exact hv _ _ hf _ hm
    have : val A f = 0 := by
      funext x
      rw [val_apply]
      exact (E.locus (A.coords_spec x).ne_zero).mpr ⟨x,A.coords_spec x⟩ _ hf
    change val A _ ∈ V
    rw [map_mul, this, mul_zero]
    exact V.zero_mem

private lemma index_bound (g l : ℕ) :
    Fintype.card (Index (Fin (g+1)) l) ≤ (l+1)^g := by
  let f : Index (Fin (g+1)) l → Fin g → Fin (l+1) :=
    fun m i => ⟨m.1 i.succ,Nat.lt_succ_of_le ((m.1.le_degree _).trans_eq m.2)⟩
  have hi : Function.Injective f := by
    intro m n h
    have he (i : Fin g) : m.1 i.succ = n.1 i.succ := congrArg Fin.val (congrFun h i)
    have h' := m.2.trans n.2.symm
    simp only [Finsupp.degree_eq_sum] at h'
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h'
    simp only [he] at h'
    exact Subtype.ext (Finsupp.ext (Fin.cases (add_right_cancel h') he))
  simpa using Fintype.card_le_of_injective f hi

private lemma hilbert_le (P : Projection A) (l : ℕ)
    (V : Submodule Qbar (A.Pt → Qbar))
    (hv : ∀ v ∈ H A (E.d * A.n), ∀ m : Fin (A.g+1) →₀ ℕ, m.degree = l →
      v * (∏ i, val A (P.π i) ^ m i) ∈ V) :
    H A (E.d * A.n + l) ≤ V := by
  induction l generalizing V with
  | zero =>
    intro v h
    simpa using hv v h 0 (by simp)
  | succ l ih =>
    refine generation E (by omega) (fun n f => n = 1 ∧ ∃ i, f = P.π i) ?_ ?_ V ?_
    · rintro _ _ ⟨rfl,i,rfl⟩
      exact ⟨P.hom i,(Nat.mul_le_mul_right _ E.pos).trans (by omega)⟩
    · intro x
      obtain ⟨i,hi⟩ := P.free (A.coords_spec x)
      exact ⟨1,_,⟨rfl,i,rfl⟩,hi⟩
    · rintro _ _ ⟨rfl,i,rfl⟩ k hk
      rw [map_mul]
      refine ih (V.comap (LinearMap.mulRight Qbar (val A (P.π i)))) ?_
        (val_mem (hom_monomial (by omega) (1 : Qbar)) : val A (monomial k 1) ∈ H A _)
      intro v h m hm
      change _ * _ ∈ V
      have := hv v h (m + Finsupp.single i 1) (by simp [hm])
      simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib] at this
      simpa [pow_add, Finsupp.single_apply, apply_ite (_ ^ ·), Finset.prod_mul_distrib,
        mul_assoc] using this

lemma hilbert (l : ℕ) :
    finrank Qbar (H A (E.d * A.n + l)) ≤
    finrank Qbar (H A (E.d * A.n)) * (l+1)^A.g := by
  classical
  obtain ⟨P,_⟩ := projection A
  let I := Index (Fin (A.g+1)) l
  let W := H A (E.d * A.n)
  let f (m : I) : W →ₗ[Qbar] (A.Pt → Qbar) :=
    (LinearMap.mulRight Qbar (∏ i, val A (P.π i) ^ m.1 i)).comp W.subtype
  let F : (I → W) →ₗ[Qbar] (A.Pt → Qbar) := ∑ m, (f m).comp (LinearMap.proj m)
  have h : H A (E.d * A.n + l) ≤ LinearMap.range F := by
    apply hilbert_le E P
    intro v hv m hm
    let i : I := ⟨m,hm⟩
    refine ⟨Pi.single i ⟨v,hv⟩, ?_⟩
    unfold F
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
      rfl
    · intro j _ hj; simp [hj]
    · simp
  refine (Submodule.finrank_mono h).trans (F.finrank_range_le.trans ?_)
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (index_bound ..)

def bound (d : ℕ) : ℕ := -- include E
  E.d * A.n + d * A.n

section cuts

variable {Z : Set A.Pt} (h : Cut A d Z)
variable (L : Poly A.I) (hL : L.IsHomogeneous 1)
variable (hne : ∀ x ∈ Z, L.eval (A.coords x) ≠ 0)
include h hL hne

private lemma reduce {u} (hu : u ∈ H A (bound E d + 1)) :
    ∃ v ∈ H A (bound E d), ∀ x ∈ Z, u x = v x * L.eval (A.coords x) := by
  let r : (A.Pt → Qbar) →ₗ[Qbar] (Z → Qbar) := LinearMap.pi fun x => LinearMap.proj x.val
  let m := r.comp (LinearMap.mulRight Qbar (val A L))
  let V := ((H A (bound E d)).map m).comap r
  suffices u ∈ V by
    obtain ⟨v,hv,he⟩ := this
    exact ⟨v,hv,fun x hx => by rw [← val_apply]; exact congrFun he.symm ⟨x,hx⟩⟩
  obtain ⟨S,hs,hZ⟩ := h
  have e x := hZ (A.coords_spec x)
  refine generation E (by unfold bound; omega)
    (fun n f => (n = d ∧ f ∈ S) ∨ (n = 1 ∧ f = L)) ?_ ?_ V ?_ hu
  · rintro n f (⟨rfl,hf⟩|⟨rfl,rfl⟩)
    · exact ⟨hs _ hf, by unfold bound; omega⟩
    exact ⟨hL,(Nat.mul_le_mul_right _ E.pos).trans (by unfold bound; omega)⟩
  · intro x
    by_cases hx : x ∈ Z
    · exact ⟨1,L,.inr ⟨rfl,rfl⟩,hne x hx⟩
    rw [e] at hx
    push Not at hx
    obtain ⟨f,hf,ne⟩ := hx
    exact ⟨d,f,.inl ⟨rfl,hf⟩,ne⟩
  · rintro n f (⟨_,hf⟩|⟨rfl,hf⟩) k hk
    · refine ⟨0,Submodule.zero_mem _, ?_⟩
      rw [map_zero]
      funext x
      change 0 = val A _ x
      rw [val_apply, map_mul, (e x).mp x.property _ hf, mul_zero]
    rw [hf, map_mul]
    exact ⟨_,val_mem (hom_monomial (Nat.add_right_cancel hk) 1),rfl⟩

private lemma interpolate (x : Z) (s : Finset Z) (hs : x ∉ s) :
    ∃ v ∈ H A (bound E d), v x ≠ 0 ∧ ∀ y ∈ s, v y = 0 := by
  classical
  let z (y : Z) := (L.eval (A.coords y))⁻¹ • A.coords y
  have hz (y : Z) : A.Coords y (z y) :=
    (A.coords_spec _).smul (inv_ne_zero (hne _ y.property))
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (A.coords_spec x).ne_zero
    refine ⟨_,val_mem (isHomogeneous_X_pow i _), ?_, by simp⟩
    rw [val_apply, map_pow, eval_X]
    exact pow_ne_zero _ hi
  | @insert y s _ ih =>
    simp only [Finset.mem_insert, not_or] at hs
    obtain ⟨v,hv,hx,hs'⟩ := ih hs.2
    have : z x ≠ z y := fun he =>
      hs.1 (Subtype.ext ((hz x).inj (he.symm ▸ hz y)))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp this
    have hu : v * val A (X i) ∈ H A (bound E d + 1) := by
      obtain ⟨p,hp,rfl⟩ := hv
      change val A p * _ ∈ _
      rw [← map_mul]
      exact val_mem (IsHomogeneous.mul hp (isHomogeneous_X Qbar i))
    obtain ⟨w,hw,e⟩ := reduce E h L hL hne hu
    let t := w - z y i • v
    have he (a : Z) : t a = v a * (z a i - z y i) := by
      change w a - z y i * v a = _
      rw [mul_sub, mul_comm (z y i)]
      congr 1
      have := e a a.property
      rw [Pi.mul_apply, val_apply, eval_X] at this
      change _ = v a * ((L.eval (A.coords a))⁻¹ * A.coords a i)
      rw [mul_comm _ (A.coords a i), ← mul_assoc, this,
        mul_inv_cancel_right₀ (hne a a.property)]
    refine ⟨t,Submodule.sub_mem _ hw (Submodule.smul_mem _ _ hv), ?_, ?_⟩
    · rw [he]
      exact mul_ne_zero hx (sub_ne_zero.mpr hi)
    intro a ha
    rw [he]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simp
    rw [hs' a ha, zero_mul]

lemma independent : LinearIndependent Qbar (fun x : Z => ev A (bound E d) x.val) := by
  classical
  rw [linearIndependent_iff']
  intro s g e x hx
  obtain ⟨v,hv,hx',hs⟩ := interpolate E h L hL hne x (s.erase x) (by simp)
  have := DFunLike.congr_fun e ⟨v,hv⟩
  rw [LinearMap.sum_apply, Finset.sum_eq_single x] at this
  · change g x * v x = 0 at this
    exact (mul_eq_zero.mp this).resolve_right hx'
  · intro y hy hne
    change g y * v y = 0
    rw [hs y (Finset.mem_erase.mpr ⟨hne,hy⟩), mul_zero]
  · simp [hx]

end cuts

lemma cut_finite {Z : Set A.Pt} (h : Cut A d Z)
    (L : Poly A.I) (hL : L.IsHomogeneous 1)
    (hne : ∀ x ∈ Z, L.eval (A.coords x) ≠ 0) : Z.Finite :=
  let ⟨E⟩ := equations A
  Set.finite_coe_iff.mp (independent E h L hL hne).finite

lemma card_le {Z : Set A.Pt} (h : Cut A d Z) (hz : Z.Finite) :
    Z.ncard ≤ finrank Qbar (H A (bound E d)) := by
  let := hz.fintype
  obtain ⟨L,hL,hne⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists
    (homogeneousSubmodule A.I Qbar 1)
    (fun x : Z => (aeval (A.coords x)).toLinearMap) (by
      intro x
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (A.coords_spec x).ne_zero
      refine ⟨X i,isHomogeneous_X Qbar i,?_⟩
      change aeval _ _ ≠ _
      rwa [aeval_X])
  have hne' (x) (hx : x ∈ Z) : L.eval (A.coords x) ≠ 0 := by
    rw [← aeval_eq_eval]
    exact hne ⟨x,hx⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Subspace.dual_finrank_eq]
  exact (independent E h L hL hne').fintype_card_le_finrank

def cost : ℕ := finrank Qbar (H A (E.d * A.n)) * (A.n+1)^A.g

lemma cost_bound {k : ℕ} (hk : 0 < k) (h : d ≤ k) :
    finrank Qbar (H A (bound E d)) ≤ cost E * k^A.g := by
  refine (hilbert E _).trans ?_
  rw [cost, mul_assoc, ← mul_pow]
  have : d * A.n + 1 ≤ (A.n+1) * k := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm A.n]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h) hk
  gcongr

lemma cut_size (A : Surface) : ∃ C : ℕ, ∀ (d : ℕ) Z,
    Cut A d Z → Z.Finite → Z.ncard ≤ C * (d + 1)^A.g :=
  let ⟨E⟩ := equations A
  ⟨cost E,fun d _ h hz =>
    (card_le E h hz).trans (cost_bound E (Nat.succ_pos d) (Nat.le_succ d))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height
