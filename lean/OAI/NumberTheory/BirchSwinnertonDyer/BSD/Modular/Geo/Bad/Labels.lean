module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFree
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Henselian

/-!
# Labelling points by Henselian idempotents

A finite free group scheme over a complete local ring with algebraically closed residue field.

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open IsLocalRing
open scoped Classical

variable {R : Type} [CommRing R]

private lemma congr_map {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) {I : Ideal R} {x y : M} (h : x ≡ y [SMOD I • (⊤ : Submodule R M)]) :
    f x ≡ f y [SMOD I • (⊤ : Submodule R N)] := by
  refine (h.map f).mono ?_
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

lemma complete_ff [Nontrivial R] (I : Ideal R) [IsAdicComplete I R] (M : Type) [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] : IsAdicComplete I M := by
  let b := Module.finBasis R M
  refine { haus' := fun x h => ?_, prec' := fun f h => ?_ }
  · apply b.repr.injective
    ext i
    change b.coord i x = b.coord i 0
    rw [map_zero]
    apply IsHausdorff.haus' (I := I)
    intro n
    simpa only [map_zero] using congr_map (b.coord i) (h n)
  · choose L hL using fun i => IsPrecomplete.prec' (I := I) (fun n => b.coord i (f n))
      (fun hn => congr_map _ (h hn))
    refine ⟨∑ i, L i • b i, fun n => ?_⟩
    rw [← b.sum_repr (f n)]
    exact SModEq.sum fun i _ => congr_map (LinearMap.toSpanSingleton R M (b i)) (hL i n)

variable {k : Type} [Field k]

/-- Closed point of an adically complete base. -/
class Closed (ρ : R →+* k) : Prop where
  surj (ρ) : Function.Surjective ρ
  complete (ρ) : IsAdicComplete (RingHom.ker ρ) R

instance : Closed (.id k) where
  surj := fun x => ⟨x,rfl⟩
  complete := by
    rw [show RingHom.ker (RingHom.id k) = ⊥ by ext; simp]
    infer_instance

variable (ρ : R →+* k) [Closed ρ] [IsAlgClosed k] (G : GS R) [G.FiniteFree]

private lemma vanish_rad {x : G.Func} (h : ∀ P : G.pt ρ, G.eval P x = 0) :
    x ∈ ((RingHom.ker ρ).map (algebraMap R G.Func)).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hJ, _⟩
  let D := G.Func ⧸ J
  have hker : RingHom.ker ρ ≤ RingHom.ker (algebraMap R D) := by
    rw [IsScalarTower.algebraMap_eq R G.Func D]
    exact fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.map_le_iff_le_comap.mp hJ hy)
  let j := ρ.liftOfSurjective (Closed.surj ρ) ⟨_,hker⟩
  have hj : j.comp ρ = algebraMap R D := RingHom.liftOfSurjective_comp ..
  let := j.toAlgebra
  let := ρ.toAlgebra
  have : IsScalarTower R k D := IsScalarTower.of_algebraMap_eq' hj.symm
  have := Module.Finite.of_restrictScalars_finite R k D
  let e : k ≃+* D := RingEquiv.ofBijective (algebraMap k D)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let v := e.symm.toRingHom.comp (algebraMap G.Func D)
  have hv : v.comp (algebraMap R G.Func) = ρ := by
    unfold v
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, ← hj]
    exact RingHom.ext fun r => e.symm_apply_apply (ρ r)
  obtain ⟨P,hP⟩ := GS.eval_surj hv
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply e.symm.injective
  rw [map_zero]
  exact show v x = 0 by rw [← hP]; exact h _

omit [IsAlgClosed k] in
private lemma complete_func :
    IsAdicComplete ((RingHom.ker ρ).map (algebraMap R G.Func)) G.Func := by
  have := ρ.domain_nontrivial
  have := Closed.complete ρ
  rw [IsAdicComplete.map_algebraMap_iff]
  exact complete_ff _ _

lemma idem_ext {x y : G.Func} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : ∀ P : G.pt ρ, G.eval P x = G.eval P y) : x = y := by
  have := complete_func ρ G
  have hj : x-y ∈ (⊥ : Ideal G.Func).jacobson := by
    have hr := vanish_rad ρ G (x := x-y) (fun P => by rw [map_sub,h,sub_self])
    exact Ideal.isRadical_jacobson _ (Ideal.radical_mono (IsAdicComplete.le_jacobson_bot _) hr)
  apply sub_eq_zero.mp
  apply (Ideal.mem_jacobson_bot.mp hj (y-x)).mul_right_cancel
  unfold IsIdempotentElem at hx hy
  linear_combination (-x + 3*y - 1)*hx + (y - 3*x + 1)*hy

open Polynomial in
private lemma idem_hensel (I : Ideal R) [HenselianRing R I]
    (x : R) (hx : x*(x-1) ∈ I.radical) :
    ∃ y, IsIdempotentElem y ∧ y-x ∈ I.radical := by
  obtain ⟨n,hn⟩ := hx
  have hn' : (x*(x-1))^(n+1) ∈ I := by rw [pow_succ]; exact I.mul_mem_right _ hn
  clear hn
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_add,pow_one] at hn'
    obtain ⟨y,hy,h⟩ := HenselianRing.is_henselian (I := I) _
      (monic_X.mul (monic_X_sub_C 1)) x (by simpa using hn') (by
        have he := Ideal.Quotient.eq_zero_iff_mem.mpr hn'
        rw [map_mul,map_sub,map_one] at he
        simp
        refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I x - 1 + Ideal.Quotient.mk I x, ?_⟩
        linear_combination 4*he)
    exact ⟨y, by simpa [IsIdempotentElem, IsRoot, mul_sub,sub_eq_zero] using hy,
      Ideal.le_radical h⟩
  | succ n ih =>
    let z := x + x*(x-1)*(1-2*x)
    have hz : z*(z-1) = (x*(x-1))^2 * ((3-2*x)*(-1-2*x)) := by unfold z; ring
    have hn : (z*(z-1))^(n+1) ∈ I := by
      rw [hz,mul_pow,← pow_mul]
      exact I.mul_mem_right _ (I.mem_of_dvd (pow_dvd_pow _ (by omega)) hn')
    obtain ⟨y,hy,h⟩ := ih z hn
    refine ⟨y,hy, ?_⟩
    rw [show y-x = (y-z)+(z-x) by ring]
    refine I.radical.add_mem h ?_
    rw [show z-x = _ from add_sub_cancel_left x _]
    exact I.radical.mul_mem_right _ ⟨_,hn'⟩

omit [IsAlgClosed k] [Closed ρ] in
lemma finite_pts : Finite (G.pt ρ) := by
  change Finite ((G.bc ρ).pts k)
  exact Finite.of_equiv _ ((G.bc ρ).ptsEquiv k).symm

omit [IsAlgClosed k] in
private lemma separate (P : G.pt ρ) :
    ∃ x, ∀ Q : G.pt ρ, G.eval Q x = if Q = P then 1 else 0 := by
  have := finite_pts ρ G
  let := Fintype.ofFinite (G.pt ρ)
  have h (Q : G.pt ρ) :
      ∃ x, G.eval P x = 1 ∧ (Q ≠ P → G.eval Q x = 0) := by
    by_cases e : Q = P
    · exact ⟨1,map_one _,fun h => (h e).elim⟩
    obtain ⟨y,hy⟩ : ∃ y, G.eval P y ≠ G.eval Q y := by
      by_contra! h
      exact e (GS.eval_injective (RingHom.ext h)).symm
    obtain ⟨a,ha⟩ := Closed.surj ρ (G.eval Q y)
    obtain ⟨b,hb⟩ := Closed.surj ρ (G.eval P y - G.eval Q y)⁻¹
    refine ⟨(y - algebraMap _ _ a) * algebraMap _ _ b, ?_, fun _ => ?_⟩
    · rw [map_mul,map_sub, GS.eval_algebraMap, GS.eval_algebraMap, ha,hb]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr hy)
    · rw [map_mul,map_sub, GS.eval_algebraMap, ha,sub_self,zero_mul]
  choose x h₁ h₂ using h
  refine ⟨∏ Q, x Q, fun Q => ?_⟩
  rw [map_prod]
  split
  · subst Q; simp [h₁]
  · exact Finset.prod_eq_zero (Finset.mem_univ Q) (h₂ Q ‹_›)

private lemma exists_idem (P : G.pt ρ) :
    ∃ x, IsIdempotentElem x ∧ ∀ Q : G.pt ρ, G.eval Q x = if Q = P then 1 else 0 := by
  have := complete_func ρ G
  obtain ⟨x,hx⟩ := separate ρ G P
  have h (Q : G.pt ρ) : G.eval Q (x*(x-1)) = 0 := by
    rw [map_mul,map_sub,map_one,hx]
    split <;> simp
  obtain ⟨y,hy,hm⟩ := idem_hensel _ x (vanish_rad ρ G h)
  refine ⟨y,hy,fun Q => ?_⟩
  rw [← hx, ← sub_eq_zero, ← map_sub]
  refine (RingHom.ker_isPrime (G.eval Q)).radical_le_iff.mpr
    (Ideal.map_le_iff_le_comap.mpr ?_) hm
  intro r hr
  change G.eval Q (algebraMap _ _ r) = 0
  rw [GS.eval_algebraMap]
  exact hr

variable {ρ G}

/-- Idempotents projecting to closed fiber labels. -/
def idem (P : G.pt ρ) : G.Func := (exists_idem ρ G P).choose

lemma idem_sq (P : G.pt ρ) : IsIdempotentElem (idem P) :=
  (exists_idem ρ G P).choose_spec.1

lemma eval_idem (P Q : G.pt ρ) :
    G.eval Q (idem P) = if Q = P then 1 else 0 :=
  (exists_idem ρ G P).choose_spec.2 Q

lemma idem_mul (P Q : G.pt ρ) :
    idem P * idem Q = if P = Q then idem P else 0 := by
  split
  · subst Q; exact idem_sq P
  · apply idem_ext ρ G ((idem_sq P).mul (idem_sq Q)) .zero
    intro T
    rw [map_mul,eval_idem,eval_idem,map_zero]
    split_ifs <;> simp_all

lemma idem_bc (P : G.pt ρ) :
    G.funcBc ρ (idem P) =
      idem (G := G.bc ρ) (ρ := .id k) P := by
  apply idem_ext (.id k) (G.bc ρ) ((idem_sq P).map _) (idem_sq _)
  intro Q
  rw [eval_idem,GS.eval_funcBc]
  exact eval_idem (G := G) (ρ := ρ) P Q

variable (ρ G)

lemma sum_idem [Fintype (G.pt ρ)] :
    (∑ P : G.pt ρ, idem P) = 1 := by
  apply idem_ext ρ G _ .one
  · intro T
    simp [map_sum,eval_idem]
  · simp [IsIdempotentElem, Finset.sum_mul, Finset.mul_sum, idem_mul]

variable {S T : Type} [CommRing S] [CommRing T] [IsLocalRing S] [IsLocalRing T]
  {a : R →+* S} {b : R →+* T}

private lemma exists_tag (x : G.pt a) :
    ∃ P : G.pt ρ, G.eval x (idem P) = 1 := by
  have := finite_pts ρ G
  let := Fintype.ofFinite (G.pt ρ)
  by_contra! h
  apply (maximalIdeal.isMaximal S).ne_top
  rw [Ideal.eq_top_iff_one, ← map_one (G.eval x), ← sum_idem ρ G, map_sum]
  apply Ideal.sum_mem
  intro P _ hu
  exact h P (hu.mul_left_cancel <| by simpa using ((idem_sq P).map (G.eval x)).eq)

private def tag (x : G.pt a) : G.pt ρ := (exists_tag ρ G x).choose

private lemma eval_tag (x : G.pt a) :
    G.eval x (idem (tag ρ G x)) = 1 := (exists_tag ρ G x).choose_spec

private lemma tag_eval (x : G.pt a) (P : G.pt ρ) :
    G.eval x (idem P) = if tag ρ G x = P then 1 else 0 := by
  rw [← one_mul (G.eval x _), ← eval_tag ρ G x, ← map_mul, idem_mul]
  split
  · rfl
  · exact map_zero _

private lemma tag_eq (x : G.pt a) (P : G.pt ρ) (h : G.eval x (idem P) = 1) :
    tag ρ G x = P := by simpa [tag_eval] using h

open CategoryTheory in
private lemma tag_app {H : GS R} [H.FiniteFree] (u : G ⟶ H) (x : G.pt a) :
    tag ρ H (u.app a x) = u.app ρ (tag ρ G x) := by
  have h (P : G.pt ρ) :
      idem P * u.pullFun (idem (u.app ρ P)) = idem P := by
    apply idem_ext ρ G ((idem_sq _).mul ((idem_sq _).map _)) (idem_sq _)
    intro Q
    rw [map_mul, eval_idem, GS.eval_pullFun, eval_idem]
    split
    · subst Q; simp
    · rw [zero_mul]
  apply tag_eq
  have := congrArg (G.eval x) (h (tag ρ G x))
  rwa [map_mul, GS.eval_pullFun, eval_tag, one_mul] at this

private lemma tag_add (x y : G.pt a) :
    tag ρ G (x+y) = tag ρ G x + tag ρ G y := by
  have := tag_app ρ _ (G.prodFst G + G.prodSnd G) (a := a) (x,y)
  rw [GS.add_app,GS.add_app, ← tag_app, ← tag_app] at this
  exact this

/-- The closed-fiber label of a point over any local algebra,
including nonlocal maps from the base. Natural and additive. -/
def label : G.pt a →+ G.pt ρ where
  toFun := tag ρ G
  map_add' := tag_add ρ G
  map_zero' := by simpa using tag_add ρ G (a := a) 0 0

lemma eval_label (x : G.pt a) :
    G.eval x (idem (label ρ G x)) = 1 := eval_tag ρ G x

lemma eval_idem_label (x : G.pt a) (P : G.pt ρ) :
    G.eval x (idem P) = if label ρ G x = P then 1 else 0 :=
  tag_eval ρ G x P

lemma label_eq (x : G.pt a) (P : G.pt ρ) (h : G.eval x (idem P) = 1) :
    label ρ G x = P := tag_eq ρ G x P h

@[simp] lemma label_self (P : G.pt ρ) : label ρ G P = P :=
  label_eq _ _ _ _ (by simp [eval_idem])

@[simp] lemma label_map (f : S →+* T) (hf : f.comp a = b) (x : G.pt a) :
    label ρ G (G.map f hf x) = label ρ G x :=
  label_eq _ _ _ _ (by rw [GS.eval_map_apply,eval_label,map_one])

lemma nilpotent_vanish (G : GS k) [G.FiniteFree] {z : G.Func}
    (hz : ∀ P : G.pt (.id k), G.eval P z = 0) : IsNilpotent z := by
  have := vanish_rad (.id k) G hz
  rw [show RingHom.ker (RingHom.id k) = ⊥ by ext; simp, Ideal.map_bot] at this
  exact this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
