module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Vista.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

/-!
# Power map and standard complex roots
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open BSD.Common BSD.Plate

namespace BSD.P6.Spray

section Std

variable {m n : ℕ} [NeZero m] [NeZero n]
open ZMod (stdAddChar)
open scoped Real

lemma stdAddChar_one :
    stdAddChar (1 : ZMod n) = Complex.exp (2 * π * Complex.I / n) := by
  simpa using ZMod.stdAddChar_coe (N := n) 1

lemma stdAddChar_mul (a b : ZMod n) :
    stdAddChar (a * b) = stdAddChar b ^ a.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

lemma stdAddChar_pow_eq_one (a : ZMod n) :
    stdAddChar a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]

lemma stdAddChar_castHom (d : m ∣ n) (a : ZMod n) :
    stdAddChar (ZMod.castHom d (ZMod m) a) = stdAddChar a ^ (n / m) := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_nat_mul,
    Nat.cast_div d (NeZero.ne _)]
  congr 1
  field_simp [NeZero.ne (m : ℂ), NeZero.ne (n : ℂ)]

lemma exists_stdAddChar {z : ℂ} (h : z ^ n = 1) :
    ∃ a : ZMod n, stdAddChar a = z := by
  obtain ⟨a,ha⟩ := surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar n
    (rootsOfUnity.mkOfPowEq z h)
  exact ⟨a,congrArg (fun x => x.val.val) ha⟩

lemma lc_of_continuous_stdAddChar {X : Type*} [TopologicalSpace X] {f : X → ZMod n}
    (h : Continuous (stdAddChar ∘ f)) : IsLocallyConstant f := by
  intro S
  rw [← isClosed_compl_iff]
  rw [← Set.preimage_compl]
  rw [← Set.preimage_image_eq Sᶜ ZMod.injective_stdAddChar, ← Set.preimage_comp]
  exact (Set.toFinite _).image _ |>.isClosed.preimage h

lemma stdAddChar_sum {I : Type*} (s : Finset I) (f : I → ZMod n) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddChar.map_add_eq_mul, ih]

lemma stdAddChar_finsum {I : Type*} [Finite I] (f : I → ZMod n) :
    stdAddChar (∑ᶠ i, f i) = ∏ᶠ i, stdAddChar (f i) := by
  cases nonempty_fintype I
  rw [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, stdAddChar_sum]

end Std

section Power

variable (k : Type) [Field k] (n : ℕ)

/-- Natural-power endomorphism. -/
@[instance_reducible]
def gmPower : QP.gm k ⟶ QP.gm k := ⟨(n • 𝟙 (GS.Gm k)).space⟩

open AlgebraicGeometry in
lemma gmPower_etale_finite [NeZero n] [CharZero k] :
    Etale (gmPower k n).hom.scheme.left ∧ IsFinite (gmPower k n).hom.scheme.left :=
  ⟨(GS.Gm k).nsmul_etale n (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))),
   (GS.Gm k).nsmul_finite (Nat.cast_ne_zero.mpr (NeZero.ne n))⟩

end Power

open ZMod (stdAddChar)

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X Y : QP k} {n : ℕ} [NeZero n]

section Cycl

variable [CharZero k] [CharZero l]

/-- Cyclotomic twist. -/
@[instance_reducible]
def cycTw (k : Type) [Field k] [CharZero k] (n : ℕ) [NeZero n] :
    GalAbs k →* ZMod n :=
  (Units.coeHom _).comp (cycMod k n)

lemma cycTw_apply (g) : cycTw k n g = (cycMod k n g).val := rfl

lemma lc_cycTw : IsLocallyConstant (cycTw k n) := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure k) n
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(Vista.lc_res ζ).eventually_eq g] with h e
  exact (cycMod_unique h hζ _).mpr (e.trans (cycMod_spec g hζ.pow_eq_one))

lemma cycTw_res (s : C.Step k) (g : GalAbs l) :
    cycTw k n (s.res g) = cycTw l n g := by
  rw [cycTw_apply, cycTw_apply, cycMod_restrict g (s.res g) s.prolong
    (fun _ => (s.prolong_res ..).symm)]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Vista.Turn.ring_root (t : B.Turn) {z : ℂ} (hz : z ^ n = 1) :
    t.ring z = z ^ (cycTw k n t.res).val := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure k) n
  obtain ⟨j,-,rfl⟩ := (hζ.map_of_injective B.inc.injective).eq_pow_of_pow_eq_one hz
  have hz' : (ζ ^ j) ^ n = 1 := by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  rw [← map_pow, ← t.inc_res, cycMod_spec _ hz', map_pow]
  rfl

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Vista.Turn.ring_stdAddChar (t : B.Turn) (a : ZMod n) :
    t.ring (stdAddChar a) = stdAddChar (cycTw k n t.res * a) := by
  rw [stdAddChar_mul, t.ring_root (stdAddChar_pow_eq_one a)]

end Cycl

open scoped Analytic

section Val

variable (r : k →+* ℂ)

/-- Multiplicative coordinate. -/
@[instance_reducible]
def gmVal : (QP.gm k).space.pt r → ℂ :=
  fun x => (Additive.toMul x).val

lemma gmVal_ne (x) : gmVal r x ≠ 0 := Units.ne_zero _

lemma gmVal_isOpenEmbedding : Topology.IsOpenEmbedding (gmVal r) :=
  GS.Gm.isOpenEmbedding_val r

lemma gmVal_continuous : Continuous (gmVal r) :=
  (gmVal_isOpenEmbedding r).continuous

lemma gmVal_injective : Injective (gmVal r) :=
  (gmVal_isOpenEmbedding r).injective

lemma exists_gmVal {z : ℂ} (hz : z ≠ 0) : ∃ x, gmVal r x = z :=
  ⟨Additive.ofMul (Units.mk0 z hz),rfl⟩

omit [NeZero n] in
lemma gmVal_power (x) :
    gmVal r ((gmPower k n).hom.app r x) = gmVal r x ^ n := rfl

lemma gmVal_turn (t : B.Turn) (x) :
    gmVal B.emb (t.on (QP.gm k) x) = t.ring (gmVal B.emb x) := rfl

lemma gmPower_surj : Surjective ((gmPower k n).hom.app r) := by
  intro x
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (gmVal r x) (NeZero.pos n)
  obtain ⟨y,rfl⟩ := exists_gmVal r (show z ≠ 0 from by
    rintro rfl; rw [zero_pow (NeZero.ne n)] at h; exact gmVal_ne _ _ h.symm)
  exact ⟨y,gmVal_injective r (by rw [gmVal_power, h])⟩

end Val

/-- A continuous, turn-equivariant choice of root. -/
structure Rad (B : Vista k) (n : ℕ) (u : X ⟶ QP.gm k) where
  val : B.pt X → ℂ
  pow (x) : val x ^ n = gmVal B.emb (u.hom.app B.emb x)
  cont : Continuous val
  eqv (t : B.Turn) (x) : val (t.on X x) = t.ring (val x)

namespace Rad

@[instance_reducible]
def taut (B : Vista k) (n : ℕ) [NeZero n] : Rad B n (gmPower k n) where
  val := gmVal B.emb
  pow _ := (gmVal_power ..).symm
  cont := gmVal_continuous _
  eqv _ _ := rfl

variable {m : ℕ} [NeZero m] {u : X ⟶ QP.gm k} (r : Rad B n u)

lemma ne (x) : r.val x ≠ 0 :=
  fun h => gmVal_ne _ _ (by rw [← r.pow x, h, zero_pow (NeZero.ne n)])

/-- Point to the power cover. -/
def up (x : B.pt X) : B.pt (QP.gm k) :=
  Additive.ofMul (Units.mk0 _ (r.ne x))

lemma gmVal_up (x) : gmVal B.emb (r.up x) = r.val x := rfl

lemma up_pow (x) :
    (gmPower k n).hom.app B.emb (r.up x) = u.hom.app B.emb x :=
  gmVal_injective _ (by rw [gmVal_power, gmVal_up, r.pow])

lemma up_continuous : Continuous r.up :=
  (gmVal_isOpenEmbedding _).isInducing.continuous_iff.mpr r.cont

lemma up_eqv (t : B.Turn) (x) :
    r.up (t.on X x) = t.on _ (r.up x) :=
  gmVal_injective _ (r.eqv t x)

def reduce (d : m ∣ n) : Rad B m u where
  val x := r.val x ^ (n / m)
  pow x := by rw [← pow_mul, Nat.div_mul_cancel d, r.pow]
  cont := r.cont.pow _
  eqv t x := by rw [r.eqv, map_pow]

def pullAlong {v : Y ⟶ QP.gm k} (f : B.pt Y → B.pt X)
    (hc : Continuous f) (he : ∀ (t : B.Turn) y, f (t.on Y y) = t.on X (f y))
    (hm : ∀ y, u.hom.app B.emb (f y) = v.hom.app B.emb y) :
    Rad B n v where
  val y := r.val (f y)
  pow y := by rw [r.pow, hm]
  cont := r.cont.comp hc
  eqv t y := by rw [he, r.eqv]

/-- Difference cochain. Used only when powers agree. -/
def gap (x y : B.pt X) : ZMod n :=
  Function.invFun stdAddChar (r.val y / r.val x)

lemma std_gap {x y} (h : u.hom.app B.emb x = u.hom.app B.emb y) :
    stdAddChar (r.gap x y) = r.val y / r.val x := by
  apply Function.invFun_eq
  exact exists_stdAddChar (by rw [div_pow, r.pow, r.pow, h, div_self (gmVal_ne _ _)])

lemma gap_add {x y z}
    (h : u.hom.app B.emb x = u.hom.app B.emb y) (i : u.hom.app B.emb y = u.hom.app B.emb z) :
    r.gap x z = r.gap x y + r.gap y z := by
  apply ZMod.injective_stdAddChar
  rw [std_gap _ (h.trans i), AddChar.map_add_eq_mul, std_gap _ h, std_gap _ i]
  field_simp [r.ne]

lemma gap_lc {I : Type*} [TopologicalSpace I] {x y : I → B.pt X}
    (cx : Continuous x) (cy : Continuous y)
    (h : ∀ i, u.hom.app B.emb (x i) = u.hom.app B.emb (y i)) :
    IsLocallyConstant (fun i => r.gap (x i) (y i)) := by
  apply lc_of_continuous_stdAddChar
  exact ((r.cont.comp cy).div (r.cont.comp cx) (fun _ => r.ne _)).congr
    (fun i => (r.std_gap (h i)).symm)

lemma gap_turn [CharZero k] (t : B.Turn) {x y}
    (h : u.hom.app B.emb x = u.hom.app B.emb y) :
    r.gap (t.on X x) (t.on X y) = cycTw k n t.res * r.gap x y := by
  have hh : u.hom.app B.emb (t.on X x) = u.hom.app B.emb (t.on X y) := by
    rw [← t.on_map, ← t.on_map, h]
  apply ZMod.injective_stdAddChar
  rw [std_gap _ hh, ← t.ring_stdAddChar, std_gap _ h, r.eqv, r.eqv, map_div₀]

lemma gap_reduce (d : m ∣ n) {x y}
    (h : u.hom.app B.emb x = u.hom.app B.emb y) :
    (r.reduce d).gap x y = ZMod.castHom d (ZMod m) (r.gap x y) := by
  apply ZMod.injective_stdAddChar
  rw [std_gap _ h, stdAddChar_castHom, std_gap _ h, div_pow]
  rfl

lemma gap_up (x y) : (taut B n).gap (r.up x) (r.up y) = r.gap x y := rfl

end Rad
end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
