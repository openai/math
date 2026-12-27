module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilPerfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.TateGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny

/-!
# The Weil pairing on Tate modules

We curry with the *second* variable outermost: a torsion point on
the dual abelian variety induces a character on same-level torsion of the
abelian variety. Our orientation is that of `AV.weil`
(power in the first variable over power in the second).
We pass to the limit and establish perfectness (prime invertible).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

open GS

variable {K : Type} [Field K]

section Characters

variable {L : Type} [Field L] [IsAlgClosed L]
variable {X : Type} [AddCommGroup X] (f : K →+* L)

/-- Cardinal (non-canonical) self-duality of a finite abelian group. -/
lemma GS.Gm.nonempty_char_equiv [Finite X] (n : ℕ) [NeZero (n : K)]
    (h : ∀ x : X, n • x = 0) :
    Nonempty ((X →+ (Gm K).pt f) ≃ X) := by
  let := f.toAlgebra
  have := NeZero.of_faithfulSMul K L n
  have hd : Monoid.exponent (Multiplicative X) ∣ n :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => h x.toAdd)
  have : NeZero n := NeZero.of_neZero_natCast K
  have := HasEnoughRootsOfUnity.of_dvd L hd
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Multiplicative X) L
  exact ⟨AddMonoidHom.toMultiplicative.trans e.toEquiv⟩

end Characters

section Finite

namespace AV

variable (A : AV K) {L : Type} [Field L] (f : K →+* L) (n : ℕ)

/-- Character given by the Weil pairing. -/
def weilChar : ntors (A.dual.pt f) n →+ ntors (A.pt f) n →+ (Gm K).pt f :=
  AddMonoidHom.mk'
    (fun y => AddMonoidHom.mk'
      (fun x => Gm.unit.symm (A.weil f n x y))
      (fun x x' => A.weil_add_left (ntors.smul_val x) (ntors.smul_val x') (ntors.smul_val y)))
    (fun y y' => AddMonoidHom.ext fun x =>
      A.weil_add_right (ntors.smul_val x) (ntors.smul_val y) (ntors.smul_val y'))

lemma unit_weilChar (y) (x) : Gm.unit (A.weilChar f n y x) = A.weil f n x y := rfl

variable [NeZero (n : K)] [IsAlgClosed L]

lemma bijective_weilChar : Function.Bijective (A.weilChar f n) := by
  let := f.toAlgebra
  have := NeZero.of_faithfulSMul K L n
  have h : Function.Injective (A.weilChar f n) := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => Subtype.ext ?_
    refine A.weil_nondeg_right (NeZero.ne _) (ntors.smul_val y) fun x hx => ?_
    exact (A.unit_weilChar f n y ⟨x, hx⟩).symm.trans (by rw [hy]; rfl)
  have h' : Function.Injective (A.weilChar f n).flip := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
    refine A.weil_nondeg_left (NeZero.ne _) (ntors.smul_val x) fun y hy => ?_
    have e := DFunLike.congr_fun hx ⟨y, hy⟩
    rw [AddMonoidHom.flip_apply, AddMonoidHom.zero_apply] at e
    exact (A.unit_weilChar f n ⟨y, hy⟩ x).symm.trans (by rw [e, Gm.unit_zero])
  obtain ⟨e⟩ := Gm.nonempty_char_equiv (X := ntors (A.pt f) n) f n ntors.smul
  obtain ⟨e'⟩ := Gm.nonempty_char_equiv (X := ntors (A.dual.pt f) n) f n ntors.smul
  refine ⟨h, fun χ => ?_⟩
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective
    (e.injective.comp (h.comp (e'.injective.comp h'))) (e χ)
  exact ⟨_, e.injective hx⟩

def weilCharEquiv : ntors (A.dual.pt f) n ≃+ (ntors (A.pt f) n →+ (Gm K).pt f) :=
  AddEquiv.ofBijective _ (A.bijective_weilChar f n)

end AV

end Finite

namespace Tate

open Function

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] {p : Nat.Primes}

lemma proj_zero_eq (x : Tate p X) : proj 0 x = 0 := Subtype.ext x.apply_zero

lemma proj_zp_smul (n : ℕ) (x : Tate p X) (a : ℤ_[p]) :
    proj n (a • x) = (PadicInt.toZModPow n a).val • proj n x := rfl

section

variable (χ : ∀ n : ℕ, ntors X (p.val ^ n) →+ Z)
variable (h : ∀ n (x : Tate p X), p.val • χ (n+1) (proj (n+1) x) = χ n (proj n x))

/-- Character on the Tate module from compatible characters on torsion. -/
def liftChar (h : ∀ n (x : Tate p X), p.val • χ (n+1) (proj (n+1) x) = χ n (proj n x)) :
    Tate p X →ₗ[ℤ_[p]] Tate p Z where
  toFun x := ⟨fun n => χ n (proj n x), by rw [proj_zero_eq, map_zero], fun n => h n x⟩
  map_add' x y := by
    refine ext fun n => ?_
    exact (χ n).map_add (proj n x) (proj n y)
  map_smul' a x := by
    refine ext fun n => ?_
    exact map_nsmul (χ n) (PadicInt.toZModPow n a).val (proj n x)

lemma liftChar_apply (x : Tate p X) (n : ℕ) :
    liftChar χ h x n = χ n (proj n x) := rfl

end

/-- Any character induces a character on each finite level. -/
lemma exists_char (f : Tate p X →ₗ[ℤ_[p]] Tate p Z)
    (n : ℕ) (hn : Surjective (proj (p := p) (A := X) n)) :
    ∃ g : ntors X (p.val ^ n) →+ Z, ∀ x, g (proj n x) = f x n := by
  let u := (eval n).comp f.toAddMonoidHom
  have h : (proj n).ker ≤ u.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff] at hx
    obtain ⟨x, rfl⟩ := (x.apply_eq_zero_iff n).mp hx
    change f (p.val ^ n • x) n = 0
    rw [map_nsmul]
    exact (f x).pow_smul n
  obtain ⟨r, hr⟩ := hn.hasRightInverse
  exact ⟨_, fun x => (proj n).liftOfRightInverse_comp_apply r hr ⟨u, h⟩ x⟩

variable (b : ∀ n : ℕ, ntors Y (p.val ^ n) →+ ntors X (p.val ^ n) →+ Z)

/-- Limit of a system of pairings: the compatibility condition. -/
def PairStep : Prop :=
  ∀ n (x : Tate p X) (y : Tate p Y),
    p.val • b (n+1) (proj (n+1) y) (proj (n+1) x) = b n (proj n y) (proj n x)

def liftPair (h : PairStep b) :
    Tate p Y →ₗ[ℤ_[p]] Tate p X →ₗ[ℤ_[p]] Tate p Z where
  toFun y := liftChar (fun n => b n (proj n y)) (fun n x => h n x y)
  map_add' y y' := by
    refine LinearMap.ext fun x => ext fun n => ?_
    rw [LinearMap.add_apply, add_apply, liftChar_apply, liftChar_apply, liftChar_apply,
        map_add, map_add, AddMonoidHom.add_apply]
  map_smul' a y := by
    refine LinearMap.ext fun x => ext fun n => ?_
    rw [RingHom.id_apply, LinearMap.smul_apply, smul_apply, liftChar_apply, liftChar_apply,
        proj_zp_smul, map_nsmul, AddMonoidHom.smul_apply]

lemma liftPair_apply (h : PairStep b) (y : Tate p Y) (x : Tate p X) (n : ℕ) :
    liftPair b h y x n = b n (proj n y) (proj n x) := rfl

/-- Perfectness passes through the limit if projections are surjective. -/
lemma bijective_liftPair (h : PairStep b) (hb : ∀ n, Bijective (b n))
    (hx : ∀ n, Surjective (proj (p := p) (A := X) n))
    (hy : ∀ n, Surjective (proj (p := p) (A := Y) n)) :
    Bijective (liftPair b h) := by
  constructor
  · intro y y' e
    refine ext fun n => congrArg Subtype.val
      (show proj n y = proj n y' from (hb n).1 (AddMonoidHom.ext ?_))
    intro x
    obtain ⟨x, rfl⟩ := hx n x
    rw [← liftPair_apply b h, ← liftPair_apply b h, e]
  intro f
  have happrox (n : ℕ) : ∃ z : Tate p Y, ∀ x : Tate p X, liftPair b h z x n = f x n := by
    obtain ⟨g, hg⟩ := exists_char f n (hx n)
    obtain ⟨y, rfl⟩ := (hb n).2 g
    obtain ⟨z, rfl⟩ := hy n y
    exact ⟨z, hg⟩
  choose z hz using happrox
  have hstep n : p.val • z (n+1) (n+1) = z n n := by
    rw [step]
    suffices proj n (z (n+1)) = proj n (z n) from congrArg Subtype.val this
    refine (hb n).1 (AddMonoidHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := hx n x
    rw [← liftPair_apply b h, ← liftPair_apply b h, hz n, ← step, hz, step]
  exact ⟨⟨fun n => z n n, apply_zero _, hstep⟩,
    LinearMap.ext fun x => ext fun n => hz n x⟩

end Tate

namespace AV

variable (A : AV K) (p : Nat.Primes)

lemma weil_pairStep :
    Tate.PairStep (p := p) (fun n =>
      A.weilChar (algebraMap K (AlgebraicClosure K)) (p.val ^ n)) := by
  intro n x y
  apply Gm.unit.injective
  rw [Gm.unit_nsmul, unit_weilChar, unit_weilChar, Tate.proj_val, Tate.proj_val,
      Tate.proj_val, Tate.proj_val, ← x.step n, ← y.step n, pow_succ,
      A.weil_level _ (by rw [← pow_succ, x.pow_smul]) (by rw [← pow_succ, y.pow_smul])]

/-- Weil pairing into the Tate module of the multiplicative group. -/
def weilT :
    A.dual.Tp p →ₗ[ℤ_[p]] A.Tp p →ₗ[ℤ_[p]] (Gm K).Tp p :=
  Tate.liftPair _ (A.weil_pairStep p)

lemma weilT_apply (y : A.dual.Tp p) (x : A.Tp p) (n : ℕ) :
    A.weilT p y x n =
      A.weilChar (algebraMap K (AlgebraicClosure K)) (p.val ^ n)
        (Tate.proj n y) (Tate.proj n x) := rfl

lemma unit_weilT (y : A.dual.Tp p) (x : A.Tp p) (n : ℕ) :
    Gm.unit (A.weilT p y x n) =
      A.weil (algebraMap K (AlgebraicClosure K)) (p.val ^ n) (x n) (y n) := by
  rw [weilT_apply, unit_weilChar, Tate.proj_val, Tate.proj_val]

lemma bijective_weilT [NeZero (p.val : K)] : Function.Bijective (A.weilT p) := by
  refine Tate.bijective_liftPair _ (A.weil_pairStep p) ?_
    (A.surjective_proj p) (A.dual.surjective_proj p)
  intro n
  have : NeZero ((p.val ^ n : ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact NeZero.ne _⟩
  exact A.bijective_weilChar _ _

def weilTEquiv [NeZero (p.val : K)] :
    A.dual.Tp p ≃ₗ[ℤ_[p]] (A.Tp p →ₗ[ℤ_[p]] (Gm K).Tp p) :=
  LinearEquiv.ofBijective _ (A.bijective_weilT p)

lemma weilT_gal (g : GalAbs K) (y : A.dual.Tp p) (x : A.Tp p) :
    A.weilT p (A.dual.ρT p g y) (A.ρT p g x) = (Gm K).ρT p g (A.weilT p y x) := by
  refine Tate.ext fun n => Gm.unit.injective ?_
  rw [unit_weilT, ρT_apply_apply, ρT_apply_apply, ρT_apply_apply,
    Gm.unit_galois, unit_weilT]
  exact A.weil_map g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap
    (x.pow_smul n) (y.pow_smul n)

lemma weilT_bidual (y : A.dual.Tp p) (x : A.Tp p) :
    A.dual.weilT p (A.bidual.hom.onTp p x) y = -A.weilT p y x := by
  refine Tate.ext fun n => Gm.unit.injective ?_
  rw [unit_weilT, Tate.neg_apply, Gm.unit_neg, unit_weilT, onTp_apply]
  exact A.weil_bidual (x.pow_smul n) (y.pow_smul n)

variable {A}

lemma weilT_adj {B : AV K} (u : A.Hom B)
    (y : B.dual.Tp p) (x : A.Tp p) :
    B.weilT p y (u.onTp p x) = A.weilT p ((dualHom u).onTp p y) x := by
  refine Tate.ext fun n => Gm.unit.injective ?_
  rw [unit_weilT, unit_weilT, onTp_apply, onTp_apply]
  exact weil_adj u (x.pow_smul n) (y.pow_smul n)

lemma IsPolarization.weilT_skew {u : A.Hom A.dual} (h : IsPolarization u)
    (x y : A.Tp p) :
    A.weilT p (u.onTp p y) x = -A.weilT p (u.onTp p x) y := by
  refine Tate.ext fun n => Gm.unit.injective ?_
  rw [unit_weilT, Tate.neg_apply, Gm.unit_neg, unit_weilT, onTp_apply, onTp_apply]
  exact h.weil_skew (x.pow_smul n) (y.pow_smul n)

end AV

section BaseChange

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
variable (X Y : Type*) [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y]

lemma isBaseChange_linearMap [Module.Finite R X] [Module.Free R X] :
    IsBaseChange S (LinearMap.baseChangeHom R S X Y) := by
  have i := TensorProduct.isBaseChange R X S
  have j := TensorProduct.isBaseChange R Y S
  have he :
    LinearMap.baseChangeHom R S X Y =
      i.linearMapLeftRightHom (TensorProduct.mk R S Y 1) := by
    refine LinearMap.ext fun f => i.algHom_ext _ _ fun x => ?_
    rw [i.linearMapLeftRightHom_comp_apply]
    rfl
  rw [he]
  exact i.linearMapLeftRight j

variable {R S X Y} [Module S Y] [IsScalarTower R S Y]

private lemma bij_liftBaseChange (f : X →ₗ[R] Y) (h : IsBaseChange S f) :
    Function.Bijective (f.liftBaseChange S) := by
  have : f.liftBaseChange S = h.equiv.toLinearMap := by
    refine (TensorProduct.isBaseChange R X S).algHom_ext _ _ fun x => ?_
    rw [TensorProduct.mk_apply, LinearMap.liftBaseChange_tmul,
        LinearEquiv.coe_coe, h.equiv_tmul]
  rw [this]
  exact h.equiv.bijective

end BaseChange

namespace AV

open scoped TensorProduct

variable (A : AV K) (p : Nat.Primes)

/-- Rational Weil pairing. -/
def weilV :
    A.dual.Vp p →ₗ[ℚ_[p]] A.Vp p →ₗ[ℚ_[p]] (Gm K).Vp p :=
  ((LinearMap.baseChangeHom ℤ_[p] ℚ_[p] _ _).comp (A.weilT p)).liftBaseChange ℚ_[p]

lemma weilV_tmul (a : ℚ_[p]) (y : A.dual.Tp p) :
    A.weilV p (a ⊗ₜ[ℤ_[p]] y) = a • (A.weilT p y).baseChange ℚ_[p] := by
  rw [weilV, LinearMap.liftBaseChange_tmul]
  rfl

lemma weilV_tmul_tmul (a b : ℚ_[p]) (y : A.dual.Tp p) (x : A.Tp p) :
    A.weilV p (a ⊗ₜ[ℤ_[p]] y) (b ⊗ₜ[ℤ_[p]] x) = (a * b) ⊗ₜ[ℤ_[p]] (A.weilT p y x) := by
  rw [weilV_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
      smul_eq_mul]

lemma bijective_weilV [NeZero (p.val : K)] : Function.Bijective (A.weilV p) :=
  bij_liftBaseChange _ <| IsBaseChange.comp_equiv (A.weilTEquiv p) _
    (isBaseChange_linearMap ..)

def weilVEquiv [NeZero (p.val : K)] :
    A.dual.Vp p ≃ₗ[ℚ_[p]] (A.Vp p →ₗ[ℚ_[p]] (Gm K).Vp p) :=
  LinearEquiv.ofBijective _ (A.bijective_weilV p)

lemma weilV_gal (g : GalAbs K) (y : A.dual.Vp p) (x : A.Vp p) :
    A.weilV p (A.dual.ρV p g y) (A.ρV p g x) = (Gm K).ρV p g (A.weilV p y x) := by
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul =>
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, h, h']
    | tmul => rw [ρV_tmul, ρV_tmul, weilV_tmul_tmul, weilV_tmul_tmul, ρV_tmul, weilT_gal]

lemma weilV_bidual (y : A.dual.Vp p) (x : A.Vp p) :
    A.dual.weilV p (A.bidual.hom.onVp p x) y = -A.weilV p y x := by
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h', neg_add]
  | tmul =>
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h', neg_add]
    | tmul =>
      rw [onVp_tmul, weilV_tmul_tmul, weilV_tmul_tmul, weilT_bidual,
          TensorProduct.tmul_neg, mul_comm]

variable {A}

lemma weilV_adj {B : AV K} (u : A.Hom B)
    (y : B.dual.Vp p) (x : A.Vp p) :
    B.weilV p y (u.onVp p x) = A.weilV p ((dualHom u).onVp p y) x := by
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul =>
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, h, h']
    | tmul => rw [onVp_tmul, onVp_tmul, weilV_tmul_tmul, weilV_tmul_tmul, weilT_adj]

lemma IsPolarization.weilV_skew {u : A.Hom A.dual} (h : IsPolarization u)
    (x y : A.Vp p) :
    A.weilV p (u.onVp p y) x = -A.weilV p (u.onVp p x) y := by
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ e e' => simp only [map_add, LinearMap.add_apply, e, e', neg_add]
  | tmul =>
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ e e' => simp only [map_add, LinearMap.add_apply, e, e', neg_add]
    | tmul =>
      rw [onVp_tmul, onVp_tmul, weilV_tmul_tmul, weilV_tmul_tmul, h.weilT_skew,
          TensorProduct.tmul_neg, mul_comm]

variable (A)

/-- There is a perfect alternating pairing making the Galois action
by similitudes, with multiplier the cyclotomic character. -/
theorem exists_symplectic [CharZero K] :
    ∃ b : A.Vp p ≃ₗ[ℚ_[p]] (A.Vp p →ₗ[ℚ_[p]] ℚ_[p]),
      (∀ x, b x x = 0) ∧
      ∀ g x y, b (A.ρV p g x) (A.ρV p g y) =
        algebraMap ℤ_[p] ℚ_[p] (cyc K p g).val * b x y := by
  obtain ⟨u, hu⟩ := A.exists_isPolarization
  obtain ⟨z, hz⟩ := Gm.exists_gen K p
  let e := (Gm.genV hz).symm
  let e' := LinearEquiv.ofBijective _ (hu.isIsogeny.bijective_onVp p)
  let b := e'.trans ((A.weilVEquiv p).trans e.congrRight)
  have hb (x y) : b x y = e (A.weilV p (u.onVp p x) y) := rfl
  refine ⟨b, ?_, ?_⟩
  · intro x
    rw [← neg_eq_self, hb, ← map_neg]
    exact congrArg e (hu.weilV_skew p x x).symm
  · intro g x y
    rw [hb, hb, onVp_intertwines, weilV_gal, Gm.ρV_cyc, map_smul, smul_eq_mul]

end AV

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
