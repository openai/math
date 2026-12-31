module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Asymptotic scalar field

`K.A R` is moderate `R`-valued scalars modulo negligible ones. We use a
total conversion function `K.asc` to pass from scalars to their classes
(junk outside moderate scalars).

See Conv.1. We use this in particular when
reasoning *algebraically* after passage to classes; generally working
with actual sequences and power estimates is simpler.

* Define the field (quotient by a maximal ideal in a subring of
  the ring of sequences).
* API for reasoning in terms of the `asc` (asymptotic class) map;
  specify its behavior e.g. on sums without exposing the implementation.
* Power bounds on classes, via representatives. Provide an API parallel
  to the one upstairs; the transfer via `asc_bd` etc. is immediate.
* Maps of these fields induced by isometric field embeddings; real and
  complex versions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

noncomputable section

variable {K : Scale} {R : Type*} [NormedField R]

private def modRing (K : Scale) (R : Type*) [NormedField R] : Subring (Cur → R) where
  carrier := {x | K.Modt (x inferInstance)}
  zero_mem' := Negl.zero.modt
  one_mem' := (K.const_bd (1 : R)).modt
  add_mem' := Modt.add
  mul_mem' := Modt.mul
  neg_mem' := Modt.neg

private def neglIdeal (K : Scale) (R : Type*) [NormedField R] :
    Ideal (modRing K R) where
  carrier := {x | K.Negl (x.val inferInstance)}
  add_mem' := Negl.add
  zero_mem' := Negl.zero
  smul_mem' x _ hy := Modt.mul_negl x.property hy

private instance : (neglIdeal K R).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨(K.const_mag (one_ne_zero (α := R))).lo.not_negl, ?_⟩
  -- A nonnegligible element has a moderate inverse modulo the ideal.
  intro J x hJ hx hxJ
  change ¬ K.Negl (x.val inferInstance) at hx
  obtain ⟨_, hx⟩ := not_negl_iff.mp hx
  let y : modRing K R := ⟨fun i => (x.val i)⁻¹, hx.inv.modt⟩
  have h : 1 - y * x ∈ J := by
    apply hJ
    change K.Negl (1 - (x.val inferInstance)⁻¹ * x.val inferInstance)
    apply Negl.zero.congr
    evt [hx.ne_zero] with hn
    rw [inv_mul_cancel₀ hn, sub_self]
  simpa only [sub_add_cancel] using (J.add_mem h (J.mul_mem_left y hxJ))

public section

/-- Asymptotic scalar field. -/
def A (K : Scale) (R : Type*) [NormedField R] : Type _ :=
  (modRing K R) ⧸ (neglIdeal K R)

@[no_expose] instance : Field (K.A R) := Ideal.Quotient.field (neglIdeal K R)

private def mkA : modRing K R →+* K.A R := Ideal.Quotient.mk (neglIdeal K R)

/-- Class in the asymptotic scalar field (junk if not moderate). -/
def asc (K : Scale) (x : ℋ R) : K.A R :=
  open Classical in
  if h : K.Modt x then mkA ⟨@x, h⟩ else 0

variable {x y : ℋ R}

private theorem asc_eq_mk (hx : K.Modt x) : K.asc x = mkA ⟨@x, hx⟩ :=
  dite_eq_left hx

theorem asc_eq (hx : K.Modt x) (hy : K.Modt y) :
    K.asc x = K.asc y ↔ K.Negl (x - y) := by
  rw [asc_eq_mk hx, asc_eq_mk hy]
  exact Ideal.Quotient.eq

@[simp] theorem asc_zero (K : Scale) : K.asc (0 : ℋ R) = 0 := by
  rw [asc_eq_mk Negl.zero.modt]
  exact mkA.map_zero

@[simp] theorem asc_one (K : Scale) : K.asc (1 : ℋ R) = 1 := by
  rw [asc_eq_mk (K.const_bd (1 : R)).modt]
  exact mkA.map_one

theorem asc_eq_zero (hx : K.Modt x) : K.asc x = 0 ↔ K.Negl x := by
  rw [← asc_zero, asc_eq hx Negl.zero.modt]
  simp only [sub_zero]

theorem asc_add (hx : K.Modt x) (hy : K.Modt y) :
    K.asc (x + y) = K.asc x + K.asc y := by
  rw [asc_eq_mk (hx.add hy), asc_eq_mk hx, asc_eq_mk hy, ← mkA.map_add]
  rfl

theorem asc_mul (hx : K.Modt x) (hy : K.Modt y) :
    K.asc (x * y) = K.asc x * K.asc y := by
  rw [asc_eq_mk (hx.mul hy), asc_eq_mk hx, asc_eq_mk hy, ← mkA.map_mul]
  rfl

theorem asc_sub (hx : K.Modt x) (hy : K.Modt y) :
    K.asc (x - y) = K.asc x - K.asc y := by
  rw [eq_sub_iff_add_eq, ← asc_add (hx.sub hy) hy]
  simp only [sub_add_cancel]

theorem asc_neg (hx : K.Modt x) :
    K.asc (-x) = -(K.asc x) := by
  simpa only [asc_zero, zero_sub] using asc_sub Negl.zero.modt hx

theorem asc_congr (h : Ev (x = y)) : K.asc x = K.asc y := by
  by_cases hx : K.Modt x
  · refine (asc_eq hx (hx.congr h)).mpr (Negl.zero.congr ?_)
    exact h.mono fun h => (sub_eq_zero.mpr h).symm
  · have hy : ¬ K.Modt y := fun hy => hx (hy.congr (h.mono fun h => h.symm))
    simp only [asc, dite_eq_right hx, dite_eq_right hy]

theorem asc_inv (hx : K.Modt x) (hn : ¬ K.Negl x) :
    K.asc x⁻¹ = (K.asc x)⁻¹ := by
  obtain ⟨_, h⟩ := not_negl_iff.mp hn
  apply eq_inv_of_mul_eq_one_left
  rw [← asc_mul h.inv.modt hx, ← asc_one]
  exact asc_congr (h.ne_zero.mono fun h => inv_mul_cancel₀ h)

theorem asc_div (hx : K.Modt x) (hy : K.Modt y) (hn : ¬ K.Negl y) :
    K.asc (x / y) = K.asc x / K.asc y := by
  obtain ⟨_, h⟩ := not_negl_iff.mp hn
  simp only [div_eq_mul_inv, asc_mul hx h.inv.modt, asc_inv hy hn]

theorem asc_pow (hx : K.Modt x) (n : ℕ) : K.asc (x ^ n) = K.asc x ^ n := by
  obtain ⟨_, hx⟩ := hx
  rw [asc_eq_mk (hx.pow n).modt, asc_eq_mk hx.modt, ← mkA.map_pow]
  rfl

/-- Any sum of finitely many moderates. -/
theorem asc_sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → R)}
    (h : ∀ i ∈ s, K.Modt (f i)) :
    K.asc (∑ i ∈ s, f i) = ∑ i ∈ s, K.asc (f i) := by
  suffices K.Modt (∑ i ∈ s, f i) ∧ K.asc (∑ i ∈ s, f i) = ∑ i ∈ s, K.asc (f i) from this.2
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Negl.zero.modt, asc_zero _⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    obtain ⟨hs, he⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h := h i (Finset.mem_insert_self ..)
    exact ⟨h.add hs, by rw [asc_add h hs, he]⟩

/-- The inclusion of constants. -/
@[expose] def A.const : R →+* K.A R where
  toFun c := K.asc c
  map_zero' := asc_zero _
  map_one' := asc_one _
  map_add' _ _ := asc_add (K.const_bd _).modt (K.const_bd _).modt
  map_mul' _ _ := asc_mul (K.const_bd _).modt (K.const_bd _).modt

theorem asc_const (K : Scale) (c : R) : K.asc c = A.const c := rfl

instance [CharZero R] : CharZero (K.A R) where
  cast_injective n m h := by
    apply (Nat.cast_injective (R := R))
    apply (A.const (K := K)).injective
    simpa only [map_natCast] using h

/-! ## Power bounds on classes -/

namespace A

theorem exists_asc (z : K.A R) : ∃ x : ℋ R, K.Modt x ∧ K.asc x = z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := neglIdeal K R) z
  exact ⟨x.val inferInstance, x.property, asc_eq_mk x.property⟩

/-- A moderate representative. -/
def rep (z : K.A R) : ℋ R := z.exists_asc.choose

theorem rep_modt (z : K.A R) : K.Modt z.rep := z.exists_asc.choose_spec.1

@[simp] theorem asc_rep (z : K.A R) : K.asc z.rep = z := z.exists_asc.choose_spec.2

@[expose] def Bd (b : ℝ) (z : K.A R) : Prop := K.Bd b z.rep
@[expose] def Lo (b : ℝ) (z : K.A R) : Prop := K.Lo b z.rep
@[expose] def Mag (b : ℝ) (z : K.A R) : Prop := K.Mag b z.rep

end A

variable {a b : ℝ} {z w : K.A R}

theorem Bd.asc (hx : K.Bd a x) : A.Bd a (K.asc x) := by
  have h := (asc_eq (K.asc x).rep_modt hx.modt).mp (A.asc_rep _)
  exact ((h a).add hx).congr (Ev.all (sub_add_cancel ..))

theorem asc_bd (hx : K.Modt x) : A.Bd a (K.asc x) ↔ K.Bd a x := by
  refine ⟨fun h => ?_, Bd.asc⟩
  have hn := (asc_eq hx (K.asc x).rep_modt).mp (A.asc_rep _).symm
  exact ((hn a).add h).congr (Ev.all (sub_add_cancel ..))

theorem asc_lo (hx : K.Modt x) : A.Lo a (K.asc x) ↔ K.Lo a x := by
  rw [← not_iff_not, A.Lo, not_lo_iff, not_lo_iff]
  exact exists_congr fun _ => and_congr_right fun _ => asc_bd hx

theorem asc_mag (hx : K.Modt x) : A.Mag a (K.asc x) ↔ K.Mag a x :=
  and_congr (asc_bd hx) (asc_lo hx)

namespace A

theorem Mag.bd (hz : Mag a z) : Bd a z := hz.1
theorem Mag.lo (hz : Mag a z) : Lo a z := hz.2

theorem Bd.mono (hz : Bd a z) (hab : a ≤ b) : Bd b z := Scale.Bd.mono hz hab
theorem Lo.mono (hz : Lo a z) (hba : b ≤ a) : Lo b z := Scale.Lo.mono hz hba
theorem Lo.le (hz : Lo a z) (h : Bd b z) : a ≤ b := Scale.Lo.le hz h
theorem Mag.unique (hz : Mag a z) (h : Mag b z) : a = b := Scale.Mag.unique hz h

theorem Bd.close (hz : ∀ b, a < b → Bd b z) : Bd a z := Scale.Bd.close hz
theorem Lo.close (hz : ∀ b, b < a → Lo b z) : Lo a z := Scale.Lo.close hz

theorem not_bd : ¬ Bd b z ↔ ∃ c > b, Lo c z := not_bd_iff
theorem not_lo : ¬ Lo b z ↔ ∃ c < b, Bd c z := not_lo_iff

theorem eq_zero : z = 0 ↔ ∀ b, Bd b z := by
  change z = 0 ↔ K.Negl z.rep
  simpa only [asc_rep] using asc_eq_zero z.rep_modt

theorem exists_mag (hz : z ≠ 0) : ∃ a, Mag a z :=
  z.rep_modt.mag fun h => hz (eq_zero.mpr h)

theorem Lo.ne_zero (hz : Lo a z) : z ≠ 0 :=
  fun h => Scale.Lo.not_negl hz (eq_zero.mp h)

theorem Bd.zero : Bd a (0 : K.A R) := (eq_zero.mp rfl) a

theorem Bd.const (c : R) : Bd 0 (A.const (K := K) c) := (K.const_bd c).asc

theorem Mag.const {c : R} (hc : c ≠ 0) : Mag 0 (A.const (K := K) c) :=
  (asc_mag (K.const_bd c).modt).mpr (K.const_mag hc)

theorem Mag.one : Mag 0 (1 : K.A R) := by
  rw [← map_one (A.const (K := K) (R := R))]
  exact Mag.const one_ne_zero

theorem Bd.add (hz : Bd a z) (hw : Bd a w) : Bd a (z + w) := by
  simpa only [asc_add z.rep_modt w.rep_modt, asc_rep] using (Scale.Bd.add hz hw).asc

theorem Lo.add (hz : Lo a z) (hw : ¬ Lo a w) : Lo a (z + w) := by
  simpa only [asc_add z.rep_modt w.rep_modt, asc_rep] using
    (asc_lo (z.rep_modt.add w.rep_modt)).mpr (Scale.Lo.add hz hw)

theorem Mag.add (hz : Mag a z) (hw : ¬ Lo a w) : Mag a (z + w) := by
  simpa only [asc_add z.rep_modt w.rep_modt, asc_rep] using
    (asc_mag (z.rep_modt.add w.rep_modt)).mpr (Scale.Mag.add hz hw)

theorem Bd.neg (hz : Bd a z) : Bd a (-z) := by
  simpa only [asc_neg z.rep_modt, asc_rep] using (Scale.Bd.neg hz).asc

theorem Lo.neg (hz : Lo a z) : Lo a (-z) := by
  simpa only [asc_neg z.rep_modt, asc_rep] using
    (asc_lo z.rep_modt.neg).mpr (Scale.Lo.neg hz)

theorem Mag.neg (hz : Mag a z) : Mag a (-z) := ⟨hz.bd.neg, hz.lo.neg⟩

theorem Bd.sub (hz : Bd a z) (hw : Bd a w) : Bd a (z - w) :=
  sub_eq_add_neg z w ▸ hz.add hw.neg

theorem Bd.sum {ι : Type*} (s : Finset ι) {f : ι → K.A R} (h : ∀ i ∈ s, Bd a (f i)) :
    Bd a (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Bd a) (fun _ _ => Bd.add) Bd.zero h

theorem Bd.mul (hz : Bd a z) (hw : Bd b w) : Bd (a + b) (z * w) := by
  simpa only [asc_mul z.rep_modt w.rep_modt, asc_rep] using (Scale.Bd.mul hz hw).asc

theorem Lo.mul (hz : Lo a z) (hw : Lo b w) : Lo (a + b) (z * w) := by
  simpa only [asc_mul z.rep_modt w.rep_modt, asc_rep] using
    (asc_lo (z.rep_modt.mul w.rep_modt)).mpr (Scale.Lo.mul hz hw)

theorem Mag.mul (hz : Mag a z) (hw : Mag b w) : Mag (a + b) (z * w) :=
  ⟨hz.bd.mul hw.bd, hz.lo.mul hw.lo⟩

theorem Bd.pow (hz : Bd a z) (n : ℕ) : Bd (a * n) (z ^ n) := by
  simpa only [asc_pow z.rep_modt, asc_rep] using (Scale.Bd.pow hz n).asc

theorem Lo.pow (hz : Lo a z) (n : ℕ) : Lo (a * n) (z ^ n) := by
  obtain ⟨_, h⟩ := z.rep_modt
  simpa only [asc_pow z.rep_modt, asc_rep] using
    (asc_lo (h.pow n).modt).mpr (Scale.Lo.pow hz n)

theorem Mag.pow (hz : Mag a z) (n : ℕ) : Mag (a * n) (z ^ n) :=
  ⟨hz.bd.pow n, hz.lo.pow n⟩

theorem Lo.inv (hz : Lo a z) : Bd (-a) z⁻¹ := by
  simpa only [asc_inv z.rep_modt (Scale.Lo.not_negl hz), asc_rep] using
    (Scale.Lo.inv hz).asc

theorem Bd.inv (hz : Bd a z) (hn : z ≠ 0) : Lo (-a) z⁻¹ := by
  obtain ⟨_, h⟩ := exists_mag hn
  have hlo := h.lo
  simpa only [asc_inv z.rep_modt (Scale.Lo.not_negl hlo), asc_rep] using
    (asc_lo (Scale.Lo.inv hlo).modt).mpr (Scale.Bd.inv hz (Scale.Lo.ne_zero hlo))

theorem Mag.inv (hz : Mag a z) : Mag (-a) z⁻¹ := ⟨hz.lo.inv, hz.bd.inv hz.lo.ne_zero⟩

end A

/-! ## Induced maps -/

section map
variable {S : Type*} [NormedField S] (f : R →+* S)
variable (hf : ∀ x, ‖f x‖ = ‖x‖)

include hf

private theorem modt_map (hx : K.Modt x) : K.Modt (f x) :=
  hx.elim fun _ hx => (hx.mono_left (Ev.all (hf _).le)).modt

private theorem mapAux (hx : K.Modt x) :
    K.asc (f (K.asc x).rep) = K.asc (f x) := by
  have hm := (K.asc x).rep_modt
  refine (asc_eq (modt_map f hf hm) (modt_map f hf hx)).mpr fun a => ?_
  apply ((asc_eq hm hx).mp (A.asc_rep _) a).mono_left
  evt []
  rw [← map_sub, hf]

/-- Induced map for isometric field embeddings. -/
def A.map : K.A R →+* K.A S where
  toFun z := K.asc (f z.rep)
  map_zero' := by simpa only [asc_zero, map_zero] using mapAux f hf Negl.zero.modt (K := K)
  map_one' := by simpa only [asc_one, map_one] using mapAux f hf (K.const_bd (1 : R)).modt
  map_add' z w := by
    simpa only [asc_add z.rep_modt w.rep_modt, A.asc_rep, map_add,
      asc_add (modt_map f hf z.rep_modt) (modt_map f hf w.rep_modt)] using
        mapAux f hf (z.rep_modt.add w.rep_modt)
  map_mul' z w := by
    simpa only [asc_mul z.rep_modt w.rep_modt, A.asc_rep, map_mul,
      asc_mul (modt_map f hf z.rep_modt) (modt_map f hf w.rep_modt)] using
        mapAux f hf (z.rep_modt.mul w.rep_modt)

theorem asc_map (hx : K.Modt x) : K.asc (f x) = A.map f hf (K.asc x) :=
  (mapAux f hf hx).symm

theorem A.map_const (x : R) : A.map (K := K) f hf (A.const x) = A.const (f x) :=
  (asc_map f hf (K.const_bd x).modt).symm

theorem A.bd_map : A.Bd a (A.map f hf z) ↔ A.Bd a z :=
  (asc_bd (modt_map f hf z.rep_modt)).trans
    ⟨fun h => h.mono_left (Ev.all (hf _).ge), fun h => Scale.Bd.mono_left h (Ev.all (hf _).le)⟩

theorem A.lo_map : A.Lo a (A.map f hf z) ↔ A.Lo a z :=
  (asc_lo (modt_map f hf z.rep_modt)).trans
    ⟨fun h => h.mono_left (Ev.all (hf _).le), fun h => Scale.Lo.mono_left h (Ev.all (hf _).ge)⟩

end map

/-! ## Real and complex scalars -/

instance : Algebra ℝ (K.A ℝ) := A.const.toAlgebra
instance : Algebra ℂ (K.A ℂ) := A.const.toAlgebra
instance : Algebra ℝ (K.A ℂ) := (A.const.comp Complex.ofRealHom).toAlgebra

def A.ofReal : K.A ℝ →+* K.A ℂ := A.map Complex.ofRealHom Complex.norm_real

instance : Algebra (K.A ℝ) (K.A ℂ) := A.ofReal.toAlgebra

theorem asc_ofReal {x : ℋ ℝ} (hx : K.Modt x) :
    K.asc (Complex.ofReal x) = A.ofReal (K.asc x) :=
  asc_map Complex.ofRealHom Complex.norm_real hx

theorem A.ofReal_const (x : ℝ) : A.ofReal (K := K) (A.const x) = A.const (x : ℂ) :=
  A.map_const _ _ _

@[simp] theorem A.bd_ofReal {z : K.A ℝ} : A.Bd a (A.ofReal z) ↔ A.Bd a z :=
  A.bd_map _ _

@[simp] theorem A.lo_ofReal {z : K.A ℝ} : A.Lo a (A.ofReal z) ↔ A.Lo a z :=
  A.lo_map _ _

instance : IsScalarTower ℝ ℂ (K.A ℂ) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance : IsScalarTower ℝ (K.A ℝ) (K.A ℂ) :=
  IsScalarTower.of_algebraMap_eq fun x => (A.ofReal_const x).symm

open scoped ComplexConjugate

def A.conj : K.A ℂ →+* K.A ℂ :=
  A.map (starRingEnd ℂ) Complex.norm_conj

theorem asc_conj {x : ℋ ℂ} (hx : K.Modt x) :
    K.asc (conj x) = A.conj (K.asc x) :=
  asc_map _ Complex.norm_conj hx

@[simp] theorem A.bd_conj {z : K.A ℂ} : A.Bd a (A.conj z) ↔ A.Bd a z :=
  A.bd_map _ _

@[simp] theorem A.lo_conj {z : K.A ℂ} : A.Lo a (A.conj z) ↔ A.Lo a z :=
  A.lo_map _ _

theorem A.conj_const (x : ℂ) : A.conj (K := K) (A.const x) = A.const (conj x) :=
  A.map_const _ _ _

@[simp] theorem A.conj_conj (z : K.A ℂ) : A.conj (A.conj z) = z := by
  obtain ⟨x, hx, rfl⟩ := z.exists_asc
  rw [← asc_conj hx, ← asc_conj (modt_map _ Complex.norm_conj hx)]
  simp only [starRingEnd_self_apply]

@[simp] theorem A.conj_ofReal (z : K.A ℝ) : A.conj (A.ofReal z) = A.ofReal z := by
  obtain ⟨x, hx, rfl⟩ := z.exists_asc
  rw [← asc_ofReal hx, ← asc_conj (x := Complex.ofReal x)
    (modt_map Complex.ofRealHom Complex.norm_real hx)]
  simp only [Complex.conj_ofReal]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
