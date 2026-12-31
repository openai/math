module

public import OAI.NumberTheory.Langlands.ED.Model.Group
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Rigidity of torsion sections in the special fiber
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory TrivSqZeroExt

variable {A B : CommAlgCat.{0} K0}

public lemma Rep.at_origin {q : C A} {x t y}
    (h : Rep q x t y) :
    q = Model.origin _ ↔ t = 0 ∧ y = 0 := by
  constructor
  · rintro rfl
    obtain ⟨u, rfl, rfl, rfl⟩ := rep_origin.ratio h
    exact ⟨mul_zero _, mul_zero _⟩
  rintro ⟨rfl, rfl⟩
  have hu : IsUnit x := by
    obtain ⟨a, b, k⟩ := h.coprime
    rw [mul_zero, add_zero] at k
    exact (IsUnit.mul_iff.mp (k.symm ▸ isUnit_one)).2
  obtain ⟨u, rfl⟩ := hu
  exact h.eq (by simpa using rep_origin.scale u)

namespace Tangent

def pt (y : A) (hy : y^2=0) : C A := mk 1 0 y ⟨1, 0, by simp⟩ (by simp [hy])

lemma rep (y : A) (hy : y^2=0) : Rep (pt y hy) 1 0 y := rep_mk ..

lemma transport (φ : A ⟶ B) (y : A) (hy) :
    Rep (C.map φ (pt y hy)) 1 0 (φ y) := by simpa using (rep y hy).map φ

abbrev Two := CommAlgCat.of K0 (TrivSqZeroExt K0 (K0 × K0))
abbrev One := CommAlgCat.of K0 (TrivSqZeroExt K0 K0)

local instance : IsLocalRing Two where
  isUnit_or_isUnit_of_add_one {x y} h := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst]
    exact IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg fst h)

def proj (l : K0 × K0 →ₗ[K0] K0) : Two ⟶ One :=
  CommAlgCat.ofHom (TrivSqZeroExt.map l)

lemma jointly (x : Two) (ha : proj (LinearMap.fst ..) x = 0)
    (hb : proj (LinearMap.snd ..) x = 0) : x = 0 := by
  change TrivSqZeroExt.map _ x = _ at ha hb
  have h := congrArg fst ha
  have a := congrArg snd ha
  have b := congrArg snd hb
  rw [fst_map] at h
  rw [snd_map] at a b
  exact TrivSqZeroExt.ext h (Prod.ext a b)

variable [GroupReady]

def addMap (φ : A ⟶ B) : C A →+ C B := AddMonoidHom.mk' _ (map_plus φ)

lemma jointly_two (x : C Two)
    (ha : addMap (proj (LinearMap.fst ..)) x = 0)
    (hb : addMap (proj (LinearMap.snd ..)) x = 0) : x = 0 := by
  obtain ⟨a, b, c, h⟩ := has_rep x
  obtain ⟨ba, ca⟩ := (h.map _).at_origin.mp ha
  obtain ⟨bb, cb⟩ := (h.map _).at_origin.mp hb
  exact h.at_origin.mpr ⟨jointly _ ba bb, jointly _ ca cb⟩

def v (z : K0 × K0) : C Two := pt (inr z) (by rw [sq]; exact inr_mul_inr ..)

lemma rep_proj (l) (z : K0 × K0) :
    Rep (addMap (proj l) (v z)) 1 0 (inr (l z)) := by
  rw [← map_inr]
  exact transport (proj l) _ _

lemma v_split (a b : K0) : v (a, b) = v (a, 0) + v (0, b) := by
  have hz : Rep (0 : C One) 1 0 (inr (0:K0)) := by rw [inr_zero]; exact rep_origin
  apply sub_eq_zero.mp
  apply jointly_two
  · rw [map_sub, map_add, (rep_proj (LinearMap.fst ..) (0, b)).eq hz, add_zero]
    exact sub_eq_zero.mpr ((rep_proj _ _).eq (rep_proj (LinearMap.fst ..) (a, 0)))
  rw [map_sub, map_add, (rep_proj (LinearMap.snd ..) (a, 0)).eq hz, zero_add]
  exact sub_eq_zero.mpr ((rep_proj _ _).eq (rep_proj (LinearMap.snd ..) (0, b)))

lemma collapse (y : A) (hy : y^2=0) :
    ∃ φ : Two ⟶ A, ∀ a b, Rep (addMap φ (v (a, b))) 1 0 (algebraMap K0 A (a+b) * y) := by
  let f := LinearMap.fst K0 K0 K0 + LinearMap.snd K0 K0 K0
  let g := (LinearMap.toSpanSingleton K0 A y).comp f
  have hg (x z) : g x * g z = 0 := by
    change (f x • y) * (f z • y) = _
    rw [Algebra.smul_def, Algebra.smul_def, mul_mul_mul_comm, ←sq, hy, mul_zero]
  let φ := liftEquivOfComm ⟨g, hg⟩
  refine ⟨CommAlgCat.ofHom φ, fun a b => ?_⟩
  have h : φ (inr (a, b)) = algebraMap K0 A (a+b) * y := by
    rw [show φ = _ from liftEquivOfComm_apply _, lift_apply_inr, ← Algebra.smul_def]
    rfl
  rw [← h]
  exact transport (CommAlgCat.ofHom φ) _ _

lemma nsmul {p : C A} {y} (h : Rep p 1 0 y) (n : ℕ) :
    Rep (n • p) 1 0 (n*y) := by
  obtain ⟨φ, f⟩ := collapse y (by simpa using h.eqn)
  have h1 : Rep (addMap φ (v (0, 1))) 1 0 y := by simpa using f 0 1
  induction n with
  | zero =>
    rw [zero_smul, Nat.cast_zero, zero_mul]
    exact rep_origin
  | succ n ih =>
    have hn := f n 0
    rw [add_zero, map_natCast] at hn
    have g := f n 1
    rw [← Nat.cast_succ, map_natCast, v_split, map_add, hn.eq ih, h1.eq h] at g
    rw [succ_nsmul]
    exact g

lemma rigid_inf {p : C A} {y} (h : Rep p 1 0 y) {n : ℕ} (hn : n ≠ 0)
    (hp : n • p = 0) : y = 0 := by
  have hu : IsUnit (n : A) := by
    rw [← map_natCast (algebraMap K0 A)]
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn))
  exact hu.mul_right_eq_zero.mp ((nsmul h n).at_origin.mp hp).2

end Tangent

variable [GroupReady]

lemma rigid_dvd {p : C A} {t y} (h : Rep p 1 t y) {n : ℕ} (hn : n ≠ 0)
    (hp : n • p = 0) : t ∣ y := by
  let I := Ideal.span ({t} : Set A)
  let φ : A ⟶ CommAlgCat.of K0 (A ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ K0 I)
  have ker z : φ z = 0 ↔ t ∣ z := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have e := h.map φ
  rw [map_one, (ker t).mpr dvd_rfl] at e
  exact (ker y).mp (Tangent.rigid_inf e hn (by
    change n • Tangent.addMap φ p = _
    rw [← map_nsmul, hp, map_zero]))

lemma rigid_one [IsLocalRing A] {p : C A} {t y} (h : Rep p 1 t y) (ht : ¬IsUnit t)
    {n : ℕ} (hn : n ≠ 0) (hp : n • p = 0) : p = 0 := by
  obtain ⟨a, rfl⟩ := rigid_dvd h hn hp
  have hu : IsUnit (1-t*(t+a^2)) := by
    apply (IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel 1 (t*(t+a^2)))).resolve_right
    exact fun k => ht (IsUnit.mul_iff.mp k).1
  obtain rfl : t = 0 := by
    apply hu.mul_right_eq_zero.mp
    have e := h.eqn
    unfold branch at e
    linear_combination -e
  exact h.at_origin.mpr ⟨rfl, zero_mul _⟩

public lemma rigid_local [IsLocalRing A] {p : C A} {n : ℕ} (hn : n ≠ 0) (hp : n • p = 0)
    [Nontrivial B] (φ : A ⟶ B) (hφ : C.map φ p = 0) : p = 0 := by
  obtain ⟨x, t, y, h⟩ := has_rep p
  have ht : ¬IsUnit t := fun k => (k.map φ.hom).ne_zero ((h.map φ).at_origin.mp hφ).1
  have hx : IsUnit x := by
    obtain ⟨a, b, e⟩ := h.coprime
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one e with k|k
    · exact (IsUnit.mul_iff.mp k).2
    exact (ht (IsUnit.mul_iff.mp k).2).elim
  obtain ⟨u, rfl⟩ := hx
  have g := h.scale u⁻¹
  rw [Units.inv_mul] at g
  exact rigid_one g (fun k => ht (IsUnit.mul_iff.mp k).2) hn hp

end OAI.NumberTheory.Langlands.ED.Model
