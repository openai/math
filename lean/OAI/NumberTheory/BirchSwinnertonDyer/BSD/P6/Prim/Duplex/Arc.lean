module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Topo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Pro-p coordinates and their deformation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
open Nat (Primes)

namespace Duplex
open Brand PowerSeries
open scoped PowerSeries.WithPiTopology

variable [Plate]
variable (p : Primes)
abbrev O := Gauss ℤ_[p]

section
variable {R : Type*} [CommRing R]
def plain : Rˣ →* (Gauss R)ˣ := Units.map (algebraMap R (Gauss R)).toMonoidHom

@[simp] theorem val_plain (x : Rˣ) : (plain x).val = algebraMap R _ x := rfl

@[simp] theorem star_scalar (x : R) : star (algebraMap R (Gauss R) x) = algebraMap R _ x := by
  ext <;> simp

@[simp] theorem star_plain (x : Rˣ) : star (plain x) = plain x := Units.ext (star_scalar _)

@[simp] theorem plain_neg (x : Rˣ) : plain (-x) = -plain x := Units.ext (map_neg (algebraMap R (Gauss R)) _)

@[simp] theorem gUnits_plain {S : Type*} [CommRing S] (f : R →+* S) (x : Rˣ) :
    gUnits f (plain x) = plain (Units.map f.toMonoidHom x) := Units.ext (gMap_algebraMap _ _)

variable [TopologicalSpace R]
@[fun_prop] theorem continuous_scalar : Continuous (algebraMap R (Gauss R)) := by
  apply continuous_gauss <;> simp <;> fun_prop

@[fun_prop] theorem continuous_plain : Continuous (plain (R := R)) :=
  Units.continuous_map continuous_scalar
end

open Patch in
private theorem linear {R : Type*} [CommRing R] [TopologicalSpace R] [Tight R] :
    IsLinearTopology (Gauss R) (Gauss R) := by
  let I (n : ℕ) : Ideal (Gauss R) :=
    { (Tight.layer R (Gauss R) n).toAddSubmonoid with
      smul_mem' := by
        intro a x hx
        have : Submodule.map (LinearMap.mulLeft R a) (Tight.layer R (Gauss R) n) ≤
            Tight.layer R (Gauss R) n := by
          rw [Tight.layer, Submodule.map_smul'']
          exact Submodule.smul_mono le_rfl le_top
        exact this ⟨x, hx, rfl⟩ }
  exact IsLinearTopology.mk_of_hasBasis _ (s := I) (Tight.basis_module R (Gauss R))

open Patch in
theorem exists_rotate : ∃ f : Λ p →+* Gauss (Λ p), Continuous f ∧
    f X = algebraMap (Λ p) _ X * gI ∧
    ∀ a, f (C a) = algebraMap (Λ p) _ (C a) := by
  let := IsTopologicalAddGroup.rightUniformSpace (Gauss (Λ p))
  let := linear (R := Λ p)
  have hc : Continuous ((algebraMap (Λ p) (Gauss (Λ p))).comp C) :=
    continuous_scalar.comp WithPiTopology.continuous_C
  have hx : HasEval (algebraMap (Λ p) (Gauss (Λ p)) X * gI) :=
    (HasEval.X.map continuous_scalar).mul_right _
  refine ⟨eval₂Hom hc hx, ?_⟩
  rw [coe_eval₂Hom]
  exact ⟨continuous_eval₂ hc hx, eval₂_X _ _, fun _ => eval₂_C ..⟩

def rotate := (exists_rotate p).choose

@[fun_prop] theorem continuous_rotate : Continuous (rotate p) := (exists_rotate p).choose_spec.1
@[simp] theorem rotate_X : rotate p X = algebraMap (Λ p) _ X * gI :=
  (exists_rotate p).choose_spec.2.1
@[simp] theorem rotate_C (a : ℤ_[p]) : rotate p (C a) = algebraMap (Λ p) _ (C a) :=
  (exists_rotate p).choose_spec.2.2 _

omit [Plate] in
theorem unit_two (hp : p.val ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  have : ¬ p.val ∣ 2 := fun hd => hp ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp hd)
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    ← Nat.cast_ofNat, map_natCast, ZMod.natCast_eq_zero_iff]
  exact this

open Multiplicative

/-- The deformed principal unit with coordinates `z`. -/
def arc (z : O p) : (Gauss (Λ p))ˣ :=
  plain (groupLike p (ofAdd z.re)) *
  Units.map (rotate p).toMonoidHom (groupLike p (ofAdd z.im))

@[simp] theorem arc_zero : arc p 0 = 1 := by simp [arc]

theorem arc_add (z w : O p) : arc p (z + w) = arc p z * arc p w := by
  simp [arc]
  ac_rfl

@[fun_prop] theorem continuous_arc : Continuous (arc p) := by
  have hc : Continuous (fun a => groupLike p (ofAdd a)) := continuous_groupLike p
  have h : Continuous (Units.map (rotate p).toMonoidHom) :=
    Units.continuous_map (continuous_rotate p)
  unfold arc
  fun_prop

omit [Plate] in
private theorem groupLike_jet (a : ℤ_[p]) :
    X ^ 2 ∣ (groupLike p (ofAdd a)).val - (1 + X * C a) := by
  have h : coeff 1 (groupLike p (ofAdd a)).val = a := by
    induction a using PadicInt.denseRange_natCast.induction_on with
    | hp =>
      exact isClosed_eq ((WithPiTopology.continuous_coeff _ 1).comp
        (Units.continuous_iff.mp (continuous_groupLike p)).1) continuous_id
    | ih n =>
      induction n with
      | zero => simp [coeff_one]
      | succ n ih =>
        rw [Nat.cast_succ, ofAdd_add, map_mul, Units.val_mul, coeff_one_mul, ih,
          groupLike_constant, groupLike_constant, groupLike_one]
        simp [coeff_one, coeff_X]
  refine X_pow_dvd_iff.mpr fun m hm => ?_
  interval_cases m <;> simp [h, coeff_one, coeff_X]

omit [Plate] in
theorem jet_mul {R : Type*} [CommRing R] {x u v a b : R}
    (hu : x ^ 2 ∣ u - (1 + x * a)) (hv : x ^ 2 ∣ v - (1 + x * b)) :
    x ^ 2 ∣ u * v - (1 + x * (a + b)) := by
  obtain ⟨r, hr⟩ := hu
  obtain ⟨s, hs⟩ := hv
  exact ⟨r*v + (1 + x*a)*s + a*b, by linear_combination v*hr + (1 + x*a)*hs⟩

private theorem jet_rotate (a : ℤ_[p]) :
    (algebraMap (Λ p) (Gauss (Λ p)) X)^2 ∣ rotate p (groupLike p (ofAdd a)).val -
      (1 + algebraMap (Λ p) _ X * (gI * algebraMap (Λ p) _ (C a))) := by
  have h := map_dvd (rotate p) (groupLike_jet p a)
  rw [map_pow, map_sub, map_add, map_one, map_mul, rotate_X, rotate_C, mul_pow, mul_assoc] at h
  exact (dvd_mul_right ..).trans h

theorem arc_jet (z : O p) :
    (algebraMap (Λ p) (Gauss (Λ p)) X)^2 ∣ (arc p z).val -
      (1 + algebraMap (Λ p) _ X * gMap C z) := by
  rw [show gMap C z =
      algebraMap (Λ p) _ (C z.re) +
      gI * algebraMap (Λ p) _ (C z.im) by ext : 1 <;> simp,
    arc, Units.val_mul]
  apply jet_mul _ (jet_rotate p _)
  simpa using map_dvd (algebraMap (Λ p) (Gauss (Λ p))) (groupLike_jet p z.re)

theorem arc_constant (z : O p) :
    gUnits constantCoeff (arc p z) = 1 := by
  refine Units.ext ?_
  simpa [sub_eq_zero] using map_dvd (gMap constantCoeff) (arc_jet p z)


def q0 := p.val * rad p

omit [Plate] in
theorem q0_ne : q0 p ≠ 0 :=
  mul_ne_zero p.prop.ne_zero (by unfold rad; split <;> decide)

omit [Plate] in
theorem red_q0 : red p 1 (q0 p) = 0 := by
  rw [map_natCast, ZMod.natCast_eq_zero_iff, q0, pow_one]
  exact dvd_mul_right ..

def glide := near p (red_q0 p)
/-- The principal unit itself. -/
def enter (z : O p) := gUnits (near p (red_q0 p)) (arc p z)

@[simp] theorem enter_zero : enter p 0 = 1 := by simp [enter]

theorem enter_add (z w : O p) : enter p (z + w) = enter p z * enter p w := by
  rw [enter, arc_add, map_mul]; rfl

theorem enter_nat (z : O p) (n : ℕ) : enter p (n*z) = enter p z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, enter_add, ih, pow_succ]

@[fun_prop] theorem continuous_enter : Continuous (enter p) :=
  (continuous_gUnits (continuous_near p _)).comp (continuous_arc p)

theorem enter_form (z : O p) : ∃ r, (enter p z).val = 1 + q0 p * (z + q0 p * r) := by
  have h := map_dvd (gMap (near p (red_q0 p))) (arc_jet p z)
  have e : gMap (near p (red_q0 p)) (gMap C z) = z := by ext <;> simp
  rw [map_pow, map_sub, map_add, map_one, map_mul (gMap _), gMap_algebraMap, near_X,
    map_natCast, e] at h
  obtain ⟨r, hr⟩ := h
  change (enter p z).val - _ = _ at hr
  exact ⟨r, by linear_combination hr⟩

theorem enter_shape (z : O p) :
    ∃ r, (enter p z).val = 1 + q0 p * (z + p.val * r) := by
  obtain ⟨a,ha⟩ := enter_form p z
  exact ⟨rad p * a, by rw [ha]; simp [q0, mul_assoc]⟩

theorem enter_mod (z : O p) : ∃ r, (enter p z).val = 1 + p.val * r := by
  obtain ⟨r,e⟩ := enter_shape p z
  rw [q0, Nat.cast_mul, mul_assoc] at e
  exact ⟨_,e⟩

theorem enter_gain (z : O p) (n : ℕ) : ∃ r,
    (enter p (p.val^n * z)).val = 1 + p.val^n * q0 p * (z + p.val * r) := by
  obtain ⟨a, ha⟩ := enter_shape p z
  have hu : (p.val : O p) ∣ q0 p := by rw [q0, Nat.cast_mul]; exact dvd_mul_right ..
  obtain ⟨b, hb⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq p.prop hu (by
    rw [q0, Nat.cast_mul, rad]
    split
    · rename_i h
      rw [show (p.val : O p) = (2 : ℕ) by exact_mod_cast h]
      exact (dvd_of_eq (show _ = (_ * _) ^ 2 by ring)).trans (pow_dvd_pow _ p.prop.two_le)
    · rw [Nat.cast_one, mul_one, ← pow_two, ← pow_succ]
      exact pow_dvd_pow _ (by have := p.prop.two_le; omega))
    (z + p.val * a) n
  refine ⟨a + b, ?_⟩
  rw [← Nat.cast_pow, enter_nat, Units.val_pow_eq_pow_val, ha, hb]
  push_cast
  ring

theorem red_enter (z : O p) : redLabelOne p (enter p z) = 1 := by
  obtain ⟨r, hr⟩ := enter_mod p z
  exact Units.ext (by simp [hr])

theorem eq_zero (z : O p) (hz : enter p z = 1) : z = 0 := by
  have h (n : ℕ) : (p.val : O p)^n ∣ z := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨x, rfl⟩ := ih
      obtain ⟨r, hr⟩ := enter_gain p x n
      have ht : ((p.val : ℤ_[p])^n * (q0 p : ℤ_[p])) • (x + p.val * r) = 0 := by
        rw [Algebra.smul_def, map_mul, map_pow, map_natCast, map_natCast]
        apply add_left_cancel (a := 1)
        rw [← hr, hz, add_zero]; rfl
      have hx := (smul_eq_zero.mp ht).resolve_left
        (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero))
          (Nat.cast_ne_zero.mpr (q0_ne p)))
      exact ⟨-r, by rw [pow_succ]; linear_combination (p.val : O p)^n * hx⟩
  refine gRed_ext p fun n => ?_
  obtain ⟨x, rfl⟩ := h n
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, d_in_Gd, zero_mul, map_zero]

theorem enter_injective : Function.Injective (enter p) := by
  intro z w h
  apply sub_eq_zero.mp
  apply eq_zero p
  apply mul_right_cancel (b := enter p w)
  rw [← enter_add, sub_add_cancel, one_mul, h]

theorem red_dvd (z : O p) (hz : gRedOne p z = 0) : (p.val : O p) ∣ z := by
  have e (x : ℤ_[p]) : (p.val : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker]
  obtain ⟨a, ha⟩ := (e z.re).mpr (congrArg QuadraticAlgebra.re hz)
  obtain ⟨b, hb⟩ := (e z.im).mpr (congrArg QuadraticAlgebra.im hz)
  exact ⟨⟨a,b⟩, by ext <;> simp [ha, hb]⟩

theorem enter_exists (u : (O p)ˣ) (hu : (q0 p : O p) ∣ u.val - 1) : ∃ z, enter p z = u := by
  have ha (n : ℕ) : ∃ z, (p.val : O p)^n * q0 p ∣ u.val - (enter p z).val := by
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simpa
    | succ n ih =>
      obtain ⟨z, x, hx⟩ := ih
      obtain ⟨a, ha⟩ := enter_gain p x n
      obtain ⟨b, hb⟩ : ∃ b, (enter p z).val = 1 + p.val * b := enter_mod p z
      refine ⟨z + p.val^n * x, -(b*x + (1 + p.val*b) * a), ?_⟩
      rw [enter_add, Units.val_mul, ha, pow_succ, sub_eq_iff_eq_add.mp hx, hb]
      ring
  let t (n : ℕ) := {z | gRed p n (enter p z).val = gRed p n u.val}
  have hc (n) : IsClosed (t n) :=
    isClosed_eq ((continuous_gRed p n).comp (Units.continuous_iff.mp (continuous_enter p)).1)
      continuous_const
  suffices h : (⋂ i, t i).Nonempty by
    obtain ⟨z, hz⟩ := h
    exact ⟨z, Units.ext (gRed_ext p (Set.mem_iInter.mp hz))⟩
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    ?_ ?_ (hc 0).isCompact hc
  · intro n z hz
    exact (gMod_red p (pow_dvd_pow p.val (Nat.le_succ n)) _).symm.trans
      ((congrArg _ hz).trans (gMod_red ..))
  · intro n
    obtain ⟨z, x, hx⟩ := ha n
    refine ⟨z, Eq.symm ?_⟩
    rw [← sub_eq_zero, ← map_sub, hx, map_mul, map_mul, map_pow, map_natCast,
      ← Nat.cast_pow, d_in_Gd, zero_mul, zero_mul]

end Duplex
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
