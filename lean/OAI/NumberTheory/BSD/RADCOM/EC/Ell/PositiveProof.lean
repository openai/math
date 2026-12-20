module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Ample
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Basis
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Cartier
import OAI.NumberTheory.BSD.RADCOM.EC.H.Good
import OAI.NumberTheory.BSD.RADCOM.EC.H.Exact

/-!
# Cohomology of powers of theta

In positive twists, the next twist has a monomial section restricting to
a unit on the origin divisor. Thus multiplication by z acts injectively
on higher cohomology by the long exact sequence. On the other hand every
higher class is killed by a power of z (localization). This proves vanishing.

Base change follows using the universal monomial basis for sections.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG Function

variable (E : Curve) (A : Type) [CommRing A]

private theorem surj_origin {n : ℕ} (hn : n ≠ 1) :
    Surjective ((n • E.theta A).Γpull (E.origin A)) := by
  intro s
  have hc : (E.X A).toPt.comap s.val ∈ (0 : Line (E.X A)).sects := by
    have h := Line.comap_mem _ (E.X A).toPt s.property
    simpa only [Line.pull_nsmul, theta_origin, smul_zero, Line.pull_zero] using h
  have hp := Line.mul_mem (E.mono_mem A (.top hn)) hc
  rw [add_zero] at hp
  refine ⟨⟨_, hp⟩, Subtype.ext ?_⟩
  funext R x
  change E.mono A (.top hn) (R := R) 0 * s.val x = s.val x
  simp [mono_origin]

private theorem surj_origin_H {n : ℕ} (hn : n ≠ 1) (i : ℕ) :
    Surjective ((n • E.theta A).Hpull (E.origin A) i) := by
  cases i with
  | zero =>
    intro y
    obtain ⟨s, rfl⟩ := (Line.toH0_bijective _).2 y
    obtain ⟨x, rfl⟩ := E.surj_origin A hn s
    exact ⟨_, Line.Hpull_toH0 ..⟩
  | succ i =>
    intro y
    have := ((n • E.theta A).pull (E.origin A)).acyclic_of_affine (.pt A)
      (i + 1) (Nat.succ_ne_zero _)
    exact ⟨0, this.elim ..⟩

private theorem pow_injective {n : ℕ} (hn : 0 < n)
    (i k : ℕ) (L : Line (E.X A)) (hk : L = k • E.theta A + n • E.theta A)
    (hs : E.sz A ^ k ∈ (L - n • E.theta A).sects)
    (x : (n • E.theta A).H (i+1)) (hx : Line.Hmap hs (i+1) x = 0) :
    x = 0 := by
  induction k generalizing L with
  | zero =>
    rw [zero_smul, zero_add] at hk
    subst L
    rw [← Line.Hmap_one x, Line.Hmap_congr _ hs (pow_zero _).symm]
    exact hx
  | succ k ih =>
    rw [← add_smul] at hk
    subst L
    have hk0 := (n • E.theta A).mem_add_sub (Line.pow_mem (E.sz_mem A) k)
    have hk1 : E.sz A ∈ ((k+1+n) • E.theta A - (k • E.theta A + n • E.theta A)).sects := by
      rw [add_smul, succ_nsmul', add_assoc, add_sub_cancel_right]
      exact E.sz_mem A
    have hzero : Line.Hmap hk1 (i+1) (Line.Hmap hk0 (i+1) x) = 0 := by
      rw [← Line.Hmap_mul, Line.Hmap_congr _ hs (pow_succ' _ _).symm]
      exact hx
    have les := Line.les hk1 (E.divisor_origin A)
    obtain ⟨y,hy⟩ := (les.exact_a i _).mp hzero
    exact ih _ rfl hk0 (hy.symm.trans ((les.exact_c i _).mpr (E.surj_origin_H A (by omega) i y)))

private theorem acyclic {n : ℕ} (hn : 0 < n) : (n • E.theta A).Acyclic := by
  intro i hi
  obtain _|i := i
  · exact (hi rfl).elim
  have hz (x : (n • E.theta A).H (i+1)) : x = 0 := by
    have ss := ((n • E.theta A).pull (E.finiteSub A).ι).acyclic_of_affine
      (E.finiteSub_isAffine A) _ hi
    obtain ⟨k,hk⟩ := (n • E.theta A).kill_pow (E.sz_mem A) x (ss.elim ..)
    exact E.pow_injective A hn i k _ rfl _ x hk
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private theorem bc_of_basis {A B : Type} [CommRing A] [CommRing B]
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {φ : A →+* B} {f : M →ₛₗ[φ] N} {ι : Type*}
    (v : Module.Basis ι A M) (w : Module.Basis ι B N) (h : ∀ i, f (v i) = w i) :
    IsBC f := by
  constructor
  intro alg eq
  subst φ
  let e := (v.baseChange B).equiv w (.refl _)
  have he : e.toLinearMap.comp (IsBC.tensor A B M) = f := by
    apply v.ext
    intro i
    rw [h, LinearMap.comp_apply, IsBC.tensor_apply, ← Module.Basis.baseChange_apply]
    exact Module.Basis.equiv_apply ..
  exact ⟨e, DFunLike.congr_fun he⟩

private theorem good {n : ℕ} (hn : 0 < n) : (n • E.theta A).GoodBaseChange := by
  have free := Module.Free.of_basis ((E.monoBasis A n).map (Line.sectsEquiv _))
  apply Bundle.goodBaseChange_of_acyclic
  · intro B _ φ
    change ((n • E.theta A).base φ).Acyclic
    rw [Line.base_nsmul]
    exact E.acyclic B hn
  · exact Module.Finite.of_basis ((E.monoBasis A n).map (Line.sectsEquiv _))
  · infer_instance
  · intro B _ φ
    have hw : ∃ w : Module.Basis (Pole n) B ((n • E.theta A).base φ).bundle.sects,
        ∀ i a b, (w i).val a b = E.mono B i := by
      rw [Line.base_nsmul]
      change ∃ w : Module.Basis (Pole n) B (n • E.theta B).bundle.sects,
        ∀ i a b, (w i).val a b = E.mono B i
      refine ⟨(E.monoBasis B n).map (Line.sectsEquiv _), fun i a b => ?_⟩
      rw [Module.Basis.map_apply]
      exact E.monoBasis_val B i
    obtain ⟨w,hw⟩ := hw
    refine bc_of_basis ((E.monoBasis A n).map (Line.sectsEquiv _)) w ?_
    intro i
    rw [Module.Basis.map_apply]
    apply Subtype.ext
    ext a b : 1
    change (E.X A).extend φ (E.monoBasis A n i).val = (w i).val a b
    rw [monoBasis_val, hw]
    exact E.extend_mono φ i

public theorem thetaPositive : ThetaPositive where
  positive E A _ _ hn := ⟨E.acyclic A hn, E.good A hn⟩

end OAI.NumberTheory.BSD.RADCOM.Curve
