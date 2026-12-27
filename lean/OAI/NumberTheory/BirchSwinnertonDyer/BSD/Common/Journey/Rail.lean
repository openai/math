module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArchDual
public import Mathlib.RingTheory.Smooth.StandardSmooth

/-! # A rational line with many branches -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey

open scoped unitInterval DualNumber

variable {k : Type} [Field k]

/-- A smooth line with paths for phase approximation. -/
structure Rail (e : k →+* ℂ) (α : Type) where
  P : Phase α
  S : Type
  [ring : CommRing S]
  [alg : Algebra k S]
  smooth : Algebra.IsStandardSmoothOfRelativeDimension 1 k S
  Z : S
  W : S
  inv : ((1 - Z)^P.n - Z^P.n) * W = 1
  jet : S →+* DualNumber k
  right : S →+* k
  ev : S →+* C(I, α → ℂ)
  jet_const (c : k) : jet (algebraMap k S c) = algebraMap _ _ c
  right_const (c : k) : right (algebraMap k S c) = c
  ev_const (c : k) (t : I) (i : α) : ev (algebraMap k S c) t i = e c
  jet_Z : jet Z = ε
  right_Z : right Z = 1
  ev_Z : ev Z = P.z
  start (s : S) (i : α) : ev s 0 i = e (jet s).fst
  finish (s : S) (i : α) : ev s 1 i = e (right s)

attribute [instance] Rail.ring Rail.alg
attribute [simp] Rail.jet_const Rail.right_const Rail.jet_Z Rail.right_Z

namespace Rail

variable {α : Type} {e : k →+* ℂ} (R : Rail e α)

def left : R.S →+* k := (DualNum.proj k).comp R.jet

lemma ne : R.left ≠ R.right := fun h => by
  simpa [left] using DFunLike.congr_fun h R.Z

lemma ev_W : R.ev R.W = R.P.denomInv := by
  have hi := congrArg R.ev R.inv
  simp only [map_mul, map_sub, map_pow, map_one, R.ev_Z] at hi
  exact left_inv_eq_right_inv ((mul_comm ..).trans hi) R.P.denom_mul

lemma interpolate (v : DualNumber k) (y : k) :
    ∃ s, R.jet s = v ∧ R.right s = y := by
  refine ⟨algebraMap k _ v.fst + algebraMap k _ v.snd * R.Z +
    algebraMap k _ (y - v.fst - v.snd) * R.Z^2, ?_, ?_⟩
  · simp only [map_add, map_mul, map_pow, jet_const, jet_Z]
    ext <;> simp
  · simp only [map_add, map_mul, map_pow, right_const, right_Z]
    ring

lemma approx [Fintype α] (f : C(I, α → ℂ)) (v : DualNumber k) (y : k)
    (h₀ : ∀ i, f 0 i = e v.fst) (h₁ : ∀ i, f 1 i = e y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s, R.jet s = v ∧ R.right s = y ∧ ∀ t i, dist (R.ev s t i) (f t i) < δ := by
  obtain ⟨s, hj, hr⟩ := R.interpolate v y
  let T := -(R.Z^R.P.n * R.W)

  have he : (ε : DualNumber k)^R.P.n = 0 :=
    pow_eq_zero_of_le R.P.bound (by rw [pow_two, DualNumber.eps_mul_eps])
  have hj' : R.jet T = 0 := by simp [T, he]
  have hr' : R.right T = 1 := by
    simpa [T, R.P.npos.ne'] using congrArg R.right R.inv
  have := e.charZero
  let : Algebra ℚ R.S := ((algebraMap k _).comp (Rat.castHom k)).toAlgebra
  have h : f - R.ev s ∈ closure (Set.range fun w => R.ev (T * (1-T) * w)) :=
    R.P.works R.ev _ _ R.ev_Z R.ev_W _ (by ext i : 1; simp [h₀,R.start,hj])
      (by ext i : 1; simp [h₁,R.finish,hr])
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp h δ hδ
  refine ⟨T * (1-T) * w + s, by simp [hj',hj], by simp [hr',hr], fun t => ?_⟩
  rw [← dist_add_right _ _ (R.ev s), sub_add_cancel, ← map_add, dist_comm] at hw
  exact (dist_pi_lt_iff hδ).mp ((ContinuousMap.dist_lt_iff hδ).mp hw t)

-- Standard smoothness of affine space and of principal opens in the line, used in curve slicing.
section
open Algebra

lemma smooth_mvPolynomial (R : Type*) [CommRing R] (ι : Type*) [Finite ι] :
    IsStandardSmoothOfRelativeDimension (Nat.card ι) R (MvPolynomial ι R) := by
  classical
  let P : SubmersivePresentation R (MvPolynomial ι R) ι Empty :=
    { Generators.mvPolynomial R ι with
      relation := Empty.elim
      span_range_relation_eq_ker := by rw [Generators.ker_mvPolynomial]; simp
      map := Empty.elim
      map_inj := Function.injective_of_subsingleton _
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty]
        simp }
  exact P.isStandardSmoothOfRelativeDimension (by simp [Presentation.dimension])

open Polynomial

lemma smooth_away (R : Type*) [CommRing R] (p : R[X]) :
    IsStandardSmoothOfRelativeDimension 1 R (Localization.Away p) := by
  have : IsStandardSmoothOfRelativeDimension 1 R (MvPolynomial Unit R) := by
    simpa using smooth_mvPolynomial R Unit
  have : IsStandardSmoothOfRelativeDimension 1 R R[X] :=
    .of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv R Unit)
  have : IsStandardSmoothOfRelativeDimension 0 R[X] (Localization.Away p) :=
    .localization_away p
  exact IsStandardSmoothOfRelativeDimension.trans 1 0 R R[X] _

end



structure Puncture (k : Type) [Field k] (n : ℕ) where
  S : Type
  [ring : CommRing S]
  [alg : Algebra k S]
  smooth : Algebra.IsStandardSmoothOfRelativeDimension 1 k S
  z : S
  w : S
  inv : ((1 - z)^n - z^n) * w = 1
  lift {A : Type} [CommRing A] (f : k →+* A) (a : A) (ha : IsUnit ((1 - a)^n - a^n)) :
    ∃ g : S →+* A, (∀ c, g (algebraMap k S c) = f c) ∧ g z = a
  ext {A : Type} [CommRing A] (f g : S →+* A)
    (h : ∀ c, f (algebraMap k S c) = g (algebraMap k S c))
    (hz : f z = g z) : f = g

attribute [instance] Puncture.ring Puncture.alg

open Polynomial in
instance (n : ℕ) : Nonempty (Puncture k n) := by
  let p : k[X] := (1 - X)^n - X^n
  let S := Localization.Away p
  have hc := IsScalarTower.algebraMap_eq k k[X] S
  let b := algebraMap k[X] S
  have hb c : algebraMap k S c = b (Polynomial.C c) := DFunLike.congr_fun hc _
  refine ⟨{ S := S
            smooth := smooth_away _ _
            z := b X
            w := IsLocalization.Away.invSelf p
            inv := ?_
            lift := ?_
            ext := ?_ }⟩

  · have : (1 - b X)^n - b X ^ n = b p := by simp [p]
    rw [this]
    apply IsLocalization.Away.mul_invSelf
  · intro A _ f a ha
    let g := eval₂RingHom f a
    have hp : IsUnit (g p) := by
      have hx : g X = a := by simp [g]
      simpa [p,hx] using ha
    refine ⟨IsLocalization.Away.lift p hp, fun c => ?_, ?_⟩
    · rw [hb]; unfold b; rw [IsLocalization.Away.lift_eq]; simp [g]
    · unfold b; rw [IsLocalization.Away.lift_eq]; simp [g]
  · intro A _ f g h hz
    apply IsLocalization.ringHom_ext (Submonoid.powers p)
    exact Polynomial.ringHom_ext' (RingHom.ext fun c => by simpa only [hb] using! h c) hz

instance [Finite α] [Nonempty α] : Nonempty (Rail e α) := by
  obtain ⟨P⟩ : Nonempty (Phase α) := inferInstance
  obtain ⟨B⟩ : Nonempty (Puncture k P.n) := inferInstance
  obtain ⟨j, jc, jz⟩ := B.lift (algebraMap k (DualNumber k)) ε
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by simp [P.npos.ne']))
  obtain ⟨r, rc, rz⟩ := B.lift (.id k) 1 (by simp [P.npos.ne'])
  obtain ⟨ev, ec, ez⟩ := B.lift (ContinuousMap.C.comp e) P.z
    (isUnit_iff_exists_inv.mpr ⟨_, P.denom_mul⟩)
  let E t i := ((Pi.evalRingHom (fun _ : α => ℂ) i).comp
    (ContinuousMap.evalAlgHom ℂ _ t).toRingHom).comp ev
  have cc (c : k) t i : ev (algebraMap k _ c) t i = e c := by rw [ec]; rfl

  refine ⟨{ P := P
            S := B.S
            smooth := B.smooth
            Z := B.z
            W := B.w
            inv := B.inv
            jet := j
            right := r
            ev := ev
            jet_const := jc
            right_const := rc
            ev_const := cc
            jet_Z := jz
            right_Z := rz
            ev_Z := ez
            start := ?_
            finish := ?_ }⟩
  · intro s i
    refine DFunLike.congr_fun (B.ext (E 0 i) (e.comp ((DualNum.proj k).comp j)) ?_ ?_) s
    · intro c
      change ev _ 0 i = e (j (algebraMap k _ c)).fst
      rw [cc,jc]; rfl
    · change ev _ 0 i = e (j _).fst
      rw [ez,P.z_zero,jz]
      exact (map_zero e).symm
  · intro s i
    refine DFunLike.congr_fun (B.ext (E 1 i) (e.comp r) ?_ ?_) s
    · intro c
      change ev _ 1 i = e (r (algebraMap k _ c))
      rw [cc,rc]; rfl
    · change ev _ 1 i = e (r _)
      rw [ez,P.z_one,rz,map_one]

end Rail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey
