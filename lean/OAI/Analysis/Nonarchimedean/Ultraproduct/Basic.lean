module

public import OAI.Analysis.Nonarchimedean.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Metric ultraproduct of normed rings

Given an ultrafilter `U` and a family `R` of seminormed commutative rings
with `‖1‖ ≤ 1`, form the subring of families whose norms are eventually
bounded along `U`. The ultralimit of the norms defines a seminorm on the
subring. Its separation quotient is the metric ultraproduct `Ultraproduct U R`.

The quotient map is `Ultraproduct.mk`. The predicate `Ultraproduct.Represents x a`
asserts that the family `x` is eventually bounded with image `a`. Representative
families respect addition and multiplication, and their norms converge to the
norm of their image. For families of normed fields, inversion transfers when
the image is nonzero, so the ultraproduct itself is a normed field.
-/

noncomputable section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

universe u v

@[expose] public section

namespace Ultraproduct

variable {ι : Type*} {R : ι → Type*} {U : Ultrafilter ι} {x y : ∀ i, R i}

/-- Bounded in norm on some ultrafilter-large set. -/
def EventuallyNormBounded [∀ i, Norm (R i)] (U : Ultrafilter ι) (x : ∀ i, R i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ‖x i‖ ≤ C

namespace EventuallyNormBounded

section Basic

variable [∀ i, SeminormedAddCommGroup (R i)]

lemma congr (hx : EventuallyNormBounded U x) (h : ∀ᶠ i in U, x i = y i) : EventuallyNormBounded U y := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, (hC.and h).mono fun i hi => by rw [← hi.2]; exact hi.1⟩

lemma of_tendsto {r : ℝ} (h : Tendsto (fun i => ‖x i‖) U (𝓝 r)) : EventuallyNormBounded U x := by
  obtain ⟨s, hs⟩ := exists_gt r
  exact ⟨s, ((tendsto_order.mp h).2 s hs).mono fun _ => le_of_lt⟩

lemma zero : EventuallyNormBounded U (fun i => (0 : R i)) :=
  ⟨0, Eventually.of_forall fun _ => (norm_zero).le⟩

lemma add (hx : EventuallyNormBounded U x) (hy : EventuallyNormBounded U y) :
    EventuallyNormBounded U (fun i => x i + y i) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C + D, (hC.and hD).mono fun i hi =>
    (norm_add_le _ _).trans (add_le_add hi.1 hi.2)⟩

lemma neg (hx : EventuallyNormBounded U x) : EventuallyNormBounded U (fun i => -x i) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, hC.mono fun i hi => by rw [norm_neg]; exact hi⟩

lemma sub (hx : EventuallyNormBounded U x) (hy : EventuallyNormBounded U y) :
    EventuallyNormBounded U (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma tendsto (hx : EventuallyNormBounded U x) :
    Tendsto (fun i => ‖x i‖) U (𝓝 (limUnder U (fun i => ‖x i‖))) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨r, -, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := 0) (b := C)) (U.map (fun i => ‖x i‖))
    (le_principal_iff.mpr (mem_map.mpr (hC.mono fun i hi => ⟨norm_nonneg _, hi⟩)))
  exact tendsto_nhds_limUnder ⟨r, hr⟩

end Basic

variable [∀ i, SeminormedRing (R i)]

lemma one [∀ i, NormOneLeOne (R i)] : EventuallyNormBounded U (fun i => (1 : R i)) :=
  ⟨1, Eventually.of_forall fun _ => norm_one_le⟩

lemma mul (hx : EventuallyNormBounded U x) (hy : EventuallyNormBounded U y) :
    EventuallyNormBounded U (fun i => x i * y i) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C * D, (hC.and hD).mono fun i hi => (norm_mul_le _ _).trans
    (mul_le_mul hi.1 hi.2 (norm_nonneg _) ((norm_nonneg _).trans hi.1))⟩

end EventuallyNormBounded

variable (U R) [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

/-- Subring of eventually bounded sequences. -/
def boundedSubring (U : Ultrafilter ι) (R : ι → Type*)
    [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)] : Subring (∀ i, R i) where
  carrier := {x | EventuallyNormBounded U x}
  add_mem' := EventuallyNormBounded.add
  neg_mem' := EventuallyNormBounded.neg
  mul_mem' := EventuallyNormBounded.mul
  zero_mem' := EventuallyNormBounded.zero
  one_mem' := EventuallyNormBounded.one

lemma mem_boundedSubring : x ∈ boundedSubring U R ↔ EventuallyNormBounded U x :=
  Iff.rfl

end Ultraproduct

end

section Quotient

/-- A presentation of a normed quotient. Used to keep the implementation abstract. -/
public structure Ultraproduct.NormedQuotient {A : Type v} [CommRing A] (p : A → ℝ) where
  carrier : Type v
  [normedCommRing : NormedCommRing carrier]
  mkHom : A →+* carrier
  surjective : Function.Surjective mkHom
  norm_mk (x : A) : ‖mkHom x‖ = p x

private def normedQuotient {A : Type v} [CommRing A] (p : RingSeminorm A) :
    Ultraproduct.NormedQuotient (A := A) p :=
  letI : SeminormedCommRing A := { p.toSeminormedRing, ‹CommRing A› with }
  { carrier := SeparationQuotient A
    mkHom := SeparationQuotient.mkRingHom
    surjective := SeparationQuotient.surjective_mk
    norm_mk := fun x => SeparationQuotient.norm_mk _ }

variable {ι : Type u} (U : Ultrafilter ι) (R : ι → Type v)
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

private def limitSeminorm : RingSeminorm (Ultraproduct.boundedSubring U R) := by
  have h (x : Ultraproduct.boundedSubring U R) :
      Tendsto (fun i => ‖x.val i‖) U (𝓝 (limUnder U (fun i => ‖x.val i‖))) :=
    Ultraproduct.EventuallyNormBounded.tendsto x.property
  exact {
    toFun := fun x => limUnder U (fun i => ‖x.val i‖)
    map_zero' := tendsto_nhds_unique (h 0)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => norm_zero.symm))
    add_le' := fun x y => le_of_tendsto_of_tendsto' (h (x+y)) ((h x).add (h y)) fun _ =>
      norm_add_le _ _
    neg' := fun x => tendsto_nhds_unique (h (-x))
      ((h x).congr' (Eventually.of_forall fun _ => (norm_neg _).symm))
    mul_le' := fun x y => le_of_tendsto_of_tendsto' (h (x*y)) ((h x).mul (h y)) fun _ =>
      norm_mul_le _ _
  }

/-- The normed quotient for the ultralimit seminorm on bounded families. -/
public def Ultraproduct.limitQuotient : Ultraproduct.NormedQuotient
    (fun x : Ultraproduct.boundedSubring U R => limUnder U (fun i => ‖x.val i‖)) :=
  normedQuotient (limitSeminorm U R)

/-- Metric ultraproduct. -/
@[expose] public def Ultraproduct : Type (max u v) := (Ultraproduct.limitQuotient U R).carrier

public instance Ultraproduct.instNormedCommRing : NormedCommRing (Ultraproduct U R) :=
  (Ultraproduct.limitQuotient U R).normedCommRing

variable {U R}

/-- The canonical map from eventually bounded sequences. -/
public def Ultraproduct.mk : Ultraproduct.boundedSubring U R →+* Ultraproduct U R :=
  (Ultraproduct.limitQuotient U R).mkHom

public lemma Ultraproduct.mk_surjective : Function.Surjective (mk (U := U) (R := R)) :=
  (Ultraproduct.limitQuotient U R).surjective

public lemma Ultraproduct.norm_mk (x : Ultraproduct.boundedSubring U R) :
    ‖Ultraproduct.mk x‖ = limUnder U (fun i => ‖x.val i‖) :=
  (Ultraproduct.limitQuotient U R).norm_mk x

end Quotient

namespace Ultraproduct

@[expose] public section

section Rep

variable {ι : Type*} {U : Ultrafilter ι} {R : ι → Type*}
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

/-- A sequence represents an element of the metric ultraproduct. -/
def Represents (x : ∀ i, R i) (a : Ultraproduct U R) : Prop :=
  ∃ h : EventuallyNormBounded U x, Ultraproduct.mk ⟨x, h⟩ = a

variable {x y : ∀ i, R i} {a b : Ultraproduct U R}

lemma EventuallyNormBounded.exists_rep (hx : EventuallyNormBounded U x) :
    ∃ a : Ultraproduct U R, Represents x a :=
  ⟨_, hx, rfl⟩

lemma exists_rep (a : Ultraproduct U R) : ∃ x, Represents x a := by
  obtain ⟨⟨x, hx⟩, h⟩ := mk_surjective a
  exact ⟨x, hx, h⟩

/-- A chosen representative sequence. -/
def rep (a : Ultraproduct U R) : ∀ i, R i := (exists_rep a).choose

lemma represents (a : Ultraproduct U R) : Represents a.rep a := (exists_rep a).choose_spec

namespace Represents

lemma mk (x : Ultraproduct.boundedSubring U R) : Represents x.val (Ultraproduct.mk x) :=
  ⟨x.property, rfl⟩

lemma bounded (hx : Represents x a) : EventuallyNormBounded U x := hx.choose

lemma mk_eq (hx : Represents x a) : Ultraproduct.mk ⟨x, hx.bounded⟩ = a := hx.choose_spec

lemma unique (hx : Represents x a) (hy : Represents x b) : a = b :=
  hx.mk_eq.symm.trans hy.mk_eq

private lemma mk_of_eq_val {z : Ultraproduct.boundedSubring U R} (h : x = z.val) :
    Represents x (Ultraproduct.mk z) := h ▸ mk z

lemma zero :
    Represents (U := U) (R := R) (fun _ => 0) 0 := by
  rw [← RingHom.map_zero (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma one :
    Represents (U := U) (R := R) (fun _ => 1) 1 := by
  rw [← RingHom.map_one (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma natCast (n : ℕ) :
    Represents (U := U) (R := R) (fun i => (n : R i)) (n : Ultraproduct U R) := by
  rw [← map_natCast (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma intCast (n : ℤ) :
    Represents (U := U) (R := R) (fun i => (n : R i)) (n : Ultraproduct U R) := by
  rw [← map_intCast (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma neg (hx : Represents x a) :
    Represents (fun i => -x i) (-a) := by
  rw [← hx.mk_eq, ← RingHom.map_neg (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma pow (hx : Represents x a) (n : ℕ) :
    Represents (fun i => x i ^ n) (a ^ n) := by
  rw [← hx.mk_eq, ← RingHom.map_pow (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma add (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i + y i) (a + b) := by
  rw [← hx.mk_eq, ← hy.mk_eq, ← RingHom.map_add (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma sub (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i - y i) (a - b) := by
  rw [← hx.mk_eq, ← hy.mk_eq, ← RingHom.map_sub (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma mul (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i * y i) (a * b) := by
  rw [← hx.mk_eq, ← hy.mk_eq, ← RingHom.map_mul (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma sum {κ : Type*} {s : Finset κ} {x : ∀ i, κ → R i} {a : κ → Ultraproduct U R}
    (h : ∀ j ∈ s, Represents (fun i => x i j) (a j)) :
    Represents (fun i => ∑ j ∈ s, x i j) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact zero
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self ..)).add
        (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma prod {κ : Type*} {s : Finset κ} {x : ∀ i, κ → R i} {a : κ → Ultraproduct U R}
    (h : ∀ j ∈ s, Represents (fun i => x i j) (a j)) :
    Represents (fun i => ∏ j ∈ s, x i j) (∏ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact one
  | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (h j (Finset.mem_insert_self ..)).mul
        (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma norm (hx : Represents x a) : Tendsto (fun i => ‖x i‖) U (𝓝 ‖a‖) := by
  rw [← hx.mk_eq, Ultraproduct.norm_mk]
  exact hx.bounded.tendsto

lemma dist (hx : Represents x a) (hy : Represents y b) :
    Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist a b)) := by
  simp only [dist_eq_norm]
  exact (hx.sub hy).norm

lemma of_tendsto_zero (h : Tendsto (fun i => ‖x i‖) U (𝓝 0)) :
    Represents x (0 : Ultraproduct U R) := by
  obtain ⟨a, hx⟩ := (EventuallyNormBounded.of_tendsto h).exists_rep
  have := norm_eq_zero.mp (tendsto_nhds_unique hx.norm h)
  rwa [← this]

lemma iff_tendsto_zero :
    Represents x (0 : Ultraproduct U R) ↔ Tendsto (fun i => ‖x i‖) U (𝓝 0) :=
  ⟨fun h => by simpa only [norm_zero] using h.norm, of_tendsto_zero⟩

lemma iff_dist_tendsto (hx : Represents x a) :
    Represents y a ↔ Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0) := by
  constructor
  · intro h
    simpa only [dist_self] using hx.dist h
  · intro h
    simp only [dist_eq_norm] at h
    simpa only [sub_sub_cancel, sub_zero] using hx.sub (of_tendsto_zero h)

lemma congr (hx : Represents x a) (h : ∀ᶠ i in U, x i = y i) : Represents y a :=
  hx.iff_dist_tendsto.mpr (tendsto_const_nhds.congr' (h.mono fun i hi => by
    dsimp only
    rw [hi, dist_self]))

lemma eq (hx : Represents x a) (hy : Represents y b) (h : ∀ᶠ i in U, x i = y i) : a = b :=
  (hx.congr h).unique hy

lemma norm_le {r : ℝ} (hx : Represents x a) (h : ∀ᶠ i in U, ‖x i‖ ≤ r) : ‖a‖ ≤ r :=
  le_of_tendsto hx.norm h

lemma eventually_norm_lt {r : ℝ} (hx : Represents x a) (h : ‖a‖ < r) :
    ∀ᶠ i in U, ‖x i‖ < r :=
  (tendsto_order.mp hx.norm).2 _ h

lemma eventually_ne_zero (hx : Represents x a) (ha : a ≠ 0) :
    ∀ᶠ i in U, x i ≠ 0 := by
  filter_upwards [(tendsto_order.mp hx.norm).1 _ (norm_pos_iff.mpr ha)] with i hi h
  rw [h, norm_zero] at hi
  exact lt_irrefl _ hi

end Represents

end Rep

variable {ι : Type*} {U : Ultrafilter ι} {R : ι → Type*}
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

instance : NormOneLeOne (Ultraproduct U R) :=
  ⟨Represents.one.norm_le (Eventually.of_forall fun _ => norm_one_le)⟩

instance [∀ i, NormOneClass (R i)] : NormOneClass (Ultraproduct U R) :=
  ⟨tendsto_nhds_unique Represents.one.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => norm_one.symm))⟩

instance [∀ i, IsUltrametricDist (R i)] : IsUltrametricDist (Ultraproduct U R) where
  dist_triangle_max a b c :=
    le_of_tendsto_of_tendsto' (a.represents.dist c.represents)
      ((a.represents.dist b.represents).max (b.represents.dist c.represents)) fun _ =>
        IsUltrametricDist.dist_triangle_max _ _ _

instance [∀ i, NormMulClass (R i)] : NormMulClass (Ultraproduct U R) :=
  ⟨fun a b => tendsto_nhds_unique (a.represents.mul b.represents).norm
    ((a.represents.norm.mul b.represents.norm).congr'
      (Eventually.of_forall fun _ => (norm_mul _ _).symm))⟩

lemma exists_norm_eq {r : ℝ} (x : ∀ i, R i)
    (h : Tendsto (fun i => ‖x i‖) U (𝓝 r)) : ∃ a : Ultraproduct U R, ‖a‖ = r := by
  obtain ⟨a, hx⟩ := (EventuallyNormBounded.of_tendsto h).exists_rep
  exact ⟨a, tendsto_nhds_unique hx.norm h⟩

instance [∀ i, AllRadii (R i)] : AllRadii (Ultraproduct U R) where
  exists_norm_eq r hr := by
    choose x hx using fun i => AllRadii.exists_norm_eq (R := R i) r hr
    exact Ultraproduct.exists_norm_eq x (by simpa only [hx] using tendsto_const_nhds)

section Field

variable {ι : Type*} {U : Ultrafilter ι} {K : ι → Type*}
  [∀ i, NormedField (K i)]
  {x y : ∀ i, K i} {a b : Ultraproduct U K}

private lemma inv_aux (hx : Represents x a) (ha : a ≠ 0) :
    ∃ b, a * b = 1 ∧ Represents (fun i => (x i)⁻¹) b := by
  have hi : Tendsto (fun i => ‖(x i)⁻¹‖) U (𝓝 (‖a‖⁻¹)) := by
    simpa only [norm_inv] using hx.norm.inv₀ (norm_ne_zero_iff.mpr ha)
  obtain ⟨b, hb⟩ := (EventuallyNormBounded.of_tendsto hi).exists_rep
  exact ⟨b, (hx.mul hb).eq Represents.one
    ((hx.eventually_ne_zero ha).mono fun _ => mul_inv_cancel₀), hb⟩

lemma isField : IsField (Ultraproduct U K) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (α := ℝ) (by
    simpa using (congrArg norm h))⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨b, h, -⟩ := inv_aux a.represents ha
    exact ⟨b, h⟩

instance : NormedField (Ultraproduct U K) where
  toField := { (inferInstance : CommRing (Ultraproduct U K)),
    (Ultraproduct.isField (U := U) (K := K)).toField with }
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul := norm_mul

lemma Represents.inv (hx : Represents x a) (ha : a ≠ 0) :
    Represents (fun i => (x i)⁻¹) a⁻¹ := by
  obtain ⟨b, h, hb⟩ := inv_aux hx ha
  rwa [inv_eq_of_mul_eq_one_right h]

lemma Represents.div (hx : Represents x a) (hy : Represents y b) (hb : b ≠ 0) :
    Represents (fun i => x i / y i) (a / b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)

end Field

end

end Ultraproduct

end OAI.Analysis.Nonarchimedean
