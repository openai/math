module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.PinFixture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Moor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.FontaineActual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Dual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerGeo

/-!
# Kato pin and reading criterion

Equivalence in any pinned Fontaine model via coordinates.

At cyclotomic level n, `Read` asserts that the local cocycle has dual
exponential a·ω, where a lies in the local cyclotomic field. The positive
fundamental boundary and a reference point with nonzero logarithm fix
the normalization of ω. By `Fixture.read_iff`, a is `E.bkScalar` on the
cocycle class. By `Fixture.omega_unique`, an isomorphism of pinned
Fontaine models carries ω to the corresponding ω.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Nat (Primes)
open Common P4 Hodge CRep BSDSpec BSDSpec.Kato
open Filter Topology
open scoped _root_.Matrix

variable (E : EC ℚ) {p : Primes}

namespace Calibration

/-! ## Column dictionary -/

variable {B : Fontaine p (zeta p)} (I : B.Iso (fontaine p))

/-- Express a period column in the spec's model. -/
def col (x : Periods p (E.cofShape → ℚ_[p])) : E.cofShape → B.D :=
  fun i => I.e.symm (Periods.col p x i)

lemma e_col (x i) :
    I.e (col E I x i) = Periods.col p x i :=
  I.e.apply_symm_apply _

lemma col_bijective : Function.Bijective (col E I) := by
  exact ((Equiv.arrowCongr (Equiv.refl E.cofShape) I.e.symm.toEquiv).bijective).comp
    (Periods.colEquiv p E.cofShape).bijective

lemma eq_iff {x y} :
    col E I x = col E I y ↔ x = y :=
  (col_bijective E I).injective.eq_iff

lemma e_scalar (a : ℚ_[p]) :
    I.e (B.scalar a) = algebraMap _ (BDR p) a := by
  rw [IsScalarTower.algebraMap_eq ℚ_[p] (PadicAlgCl p) (BDR p)]
  exact I.ι _

lemma col_pure (v : E.cofShape → ℚ_[p]) (i) :
    col E I (Periods.pure p _ v) i = B.scalar (v i) :=
  I.e.injective (by rw [e_col, Periods.col_pure, e_scalar]; rfl)

lemma col_sub (x y i) :
    col E I (x - y) i = col E I x i - col E I y i :=
  map_sub I.e.symm ..

lemma col_add (x y i) :
    col E I (x + y) i = col E I x i + col E I y i :=
  map_add I.e.symm ..

lemma col_smul (a : ℚ_[p]) (x i) :
    col E I (a • x) i = B.scalar a * col E I x i :=
  I.e.injective (by
    rw [e_col, map_mul, e_scalar, e_col]
    exact Algebra.smul_def a (Periods.col p x i))

variable (K : Base p)

lemma col_smul_K (a : K) (x i) :
    col E I (a • x) i = B.ι (algebraMap K _ a) * col E I x i :=
  I.e.injective (by rw [e_col, map_mul, I.ι, e_col]; exact Algebra.smul_def a (Periods.col p x i))

lemma col_gal (g : GalAbs K) (x i) :
    col E I (Periods.gal K (E.Hull K) g x) i =
      diagonal placesQ (E.cof.act p) B (K.iota g) (col E I x) i := by
  have eq : (E.cof.over p K.orientation).act g = E.cof.act p (placesQ.loc p (K.iota g)) :=
    congrArg (E.cof.act p) (K.restrict_ratProlong_apply g)
  apply I.e.injective
  erw [diagonal, e_col, MatRep.col_gal K (E.cof.over p K.orientation) g x, eq]
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply,
    map_sum, map_mul, e_scalar, I.gal, e_col]
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (BDR p)]
  rfl

lemma col_gal_base (g : Galois ℚ_[p]) (x i) :
    col E I (Periods.gal (base p) (E.Hull (base p)) g x) i =
      diagonal placesQ (E.cof.act p) B g (col E I x) i :=
  col_gal E I (base p) g x i

lemma invariant (x : DR (base p) (E.Hull (base p))) (g : Galois ℚ_[p]) :
    diagonal placesQ (E.cof.act p) B g (col E I x.val) = col E I x.val := by
  ext i
  rw [← col_gal_base, x.property.1 g]

lemma exists_dR (b : E.cofShape → B.D)
    (h : ∀ g, diagonal placesQ (E.cof.act p) B g b = b) :
    ∃ x : DR (base p) (E.Hull (base p)), b = col E I x.val := by
  obtain ⟨x, rfl⟩ := (col_bijective E I).surjective b
  refine ⟨⟨x, fun g => (eq_iff E I).mp ?_, fun _ => trivial⟩, rfl⟩
  funext i
  rw [col_gal_base, h]

lemma plus_iff (x) :
    (∀ i, col E I x i ∈ B.plus) ↔ x ∈ Periods.fil p (E.cofShape → ℚ_[p]) 0 := by
  rw [Periods.mem_fil_iff_col]
  exact forall_congr' fun i => by rw [← I.plus, e_col, BDR.mem_fil_zero]; rfl

lemma φ_iff (x) (i) :
    (col E I x i ∈ B.cris ∧ B.φ (col E I x i) = col E I x i) ↔
      Periods.col p x i ∈ BDR.cris p ∧ BDR.phi (Periods.col p x i) = Periods.col p x i := by
  have m : Periods.col p x i ∈ BDR.cris p ↔ col E I x i ∈ B.cris := by
    rw [← I.cris, e_col]; rfl
  rw [m]
  exact and_congr_right fun h => by rw [← I.e.injective.eq_iff, I.φ _ h, e_col]; rfl

/-! ## Calibration by Kummer -/

def Lifts (x : E.cofShape → B.D) (v : Galois ℚ_[p] → E.cofShape → ℤ_[p]) (s : ℚ_[p]) :=
  ∃ b : E.cofShape → B.D,
    (∀ i, b i ∈ B.cris ∧ B.φ (b i) = b i ∧ b i - B.scalar s * x i ∈ B.plus) ∧
    ∀ g i, diagonal placesQ (E.cof.act p) B g b i - b i = B.scalar (v g i)

lemma lifts_iff (x : DR (base p) (E.Hull (base p)))
    (v : Galois ℚ_[p] → E.cofShape → ℤ_[p]) (s : ℚ_[p]) (u : (E.Hull (base p)).Z1)
    (hu : ∀ g i, u g i = (v g i : ℚ_[p])) :
    Lifts E (col E I x.val) v s ↔
      bkExp (base p) _ (Tangent.mk (base p) _ (-(s • x))) = H1.mk u := by
  rw [Lifts, bkExp_mk_eq_iff, (col_bijective E I).surjective.exists]
  apply exists_congr
  intro y
  simp only [← and_assoc, φ_iff, ← col_smul, ← col_sub, ← col_gal_base, ← hu,
    forall_and, plus_iff, D.val_neg, D.val_smul, ← sub_eq_add_neg]
  constructor
  · rintro ⟨⟨⟨h, hφ⟩, hplus⟩, hz⟩
    refine ⟨⟨⟨(Periods.eval_mem_iff (BDR.cris p).toSubmodule y).mpr h, fun g => ?_⟩,
      Periods.col_injective p _ (funext hφ)⟩, hplus⟩
    apply (col_bijective E I).injective
    funext i
    exact (hz g i).trans (col_pure E I (u g) i).symm
  · rintro ⟨⟨h, hφ⟩, hplus⟩
    refine ⟨⟨⟨fun i => h.coeff _, fun i => congrFun (congrArg (Periods.col p) hφ) i⟩,
      hplus⟩, fun g i => ?_⟩
    rw [h.coboundary]
    exact col_pure E I (u g) i

variable {v : Galois ℚ_[p] → E.cofShape → ℤ_[p]} {s : ℚ_[p]}

lemma calibration (h : Fixture E p v s) (x : DR (base p) (E.Hull (base p))) :
    Lifts E (col E I x.val) v s ↔ E.level (base p) x = -1 := by
  have inj : Function.Injective (bkExp (base p) (E.Hull (base p))) :=
    NoCrisFixed.bkExp_injective (E.cof_noCrisFixed p)
  obtain ⟨hs, w, z, hw, hz, rfl⟩ := h
  obtain ⟨y, hy⟩ := Tangent.mk_surjective (base p) _
    ((E.moor (base p)).symm (E.padicLogOver _ w))
  have ey : E.level (base p) y = s := by
    change E.readingOver _ (E.moor (base p) (Tangent.mk _ _ y)) = s
    rw [hy, LinearEquiv.apply_symm_apply]
    exact hw.symm
  let M := E.cof.over p (base p).orientation
  have hz' : H1.mk (M.inc.Z1 z) = bkExp _ _ (Tangent.mk _ _ y) := by
    rw [hy, E.exp_moor, GS.kummerCofQ_apply, ← M.inc.H1_mk]
    exact congrArg M.inc.H1 hz.symm
  rw [lifts_iff E I x z s (M.inc.Z1 z) (fun _ _ => rfl), hz', inj.eq_iff,
    ← EC.level_eq_iff, map_neg, map_smul, ey]
  change -(s * _) = s ↔ _
  rw [neg_eq_iff_eq_neg, ← mul_right_inj' hs (b := E.level (base p) x), mul_neg_one]

/-! ## The period vector -/

lemma hull_per (x y) :
    (E.hullPair K).per K x y =
      Periods.col p x ⬝ᵥ ((E.luff.map (Int.castRingHom (BDR p))) *ᵥ Periods.col p y) := by
  induction x using Periods.induction with
  | add x x' ih ih' =>
    rw [map_add, LinearMap.add_apply, ih, ih', map_add, add_dotProduct]
  | term c a =>
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_dotProduct]
    congr 1
    induction y using Periods.induction with
    | add y y' ih ih' => rw [map_add, ih, ih', map_add, Matrix.mulVec_add, dotProduct_add]
    | term c' a' =>
      rw [map_smul, map_smul, Matrix.mulVec_smul, dotProduct_smul, Pair.per_pure_left,
        Periods.col_pure]
      erw [Periods.col_pure]
      congr 1
      change algebraMap _ (BDR p) (a ⬝ᵥ (((E.luff.map (Int.castRingHom ℤ_[p])).map
        (algebraMap ℤ_[p] ℚ_[p])) *ᵥ a')) = _
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Function.comp_apply,
        Int.coe_castRingHom, map_sum, map_mul, map_intCast]

lemma e_pair (x y) :
    I.e (col E I x ⬝ᵥ ((E.luff.map (Int.castRingHom B.D)) *ᵥ col E I y)) =
      (E.hullPair K).per K x y := by
  rw [hull_per]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply,
    Int.coe_castRingHom, map_sum, map_mul, map_intCast, e_col]
  rfl

lemma pair_dr (x y : DR K (E.Hull K)) :
    I.e (B.t * (col E I x.val ⬝ᵥ ((E.luff.map (Int.castRingHom B.D)) *ᵥ col E I y.val))) =
      algebraMap _ (BDR p) ((E.hullPair K).dr K x y) := by
  rw [Pair.algebraMap_dr, zpow_one, map_mul, e_pair E I K, I.t, mul_comm]
  rfl

lemma dr_measure (x : DR K (E.Hull K)) (hx : E.level K x = -1)
    (y : DR.fil K (E.Hull K) 0) :
    (E.hullPair K).dr K x y = E.measureD K y := by
  change _ = -((E.hullPair K).dr K (E.exists_level K).choose y)
  rw [← add_eq_zero_iff_eq_neg]
  rw [← LinearMap.add_apply, ← map_add]
  refine Pair.dr_zero _ _ ?_ y.property
  rw [← Tangent.mk_eq_zero, ← map_zero (Tangent.mk K _), ← EC.level_eq_iff,
    map_add, map_zero, hx, (E.exists_level K).choose_spec, neg_add_cancel]

lemma pair_iff (x : DR K (E.Hull K)) (hx : E.level K x = -1)
    (y : DR.fil K (E.Hull K) 0) :
    B.t * (col E I x.val ⬝ᵥ ((E.luff.map (Int.castRingHom B.D)) *ᵥ col E I y.val.val)) = 1 ↔
      E.measureD K y = 1 := by
  rw [← I.e.injective.eq_iff, map_one, pair_dr, dr_measure E K x hx y]
  erw [← map_one (algebraMap K (BDR p)), (algebraMap K (BDR p)).injective.eq_iff]

lemma measure_surjective : Function.Surjective (E.measureD K) := by
  have : Module.Finite K (DR K (E.Hull K)) := D.drFinite
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (E.measureD_injective K)
  have add := (Tangent.mk K (E.Hull K)).finrank_range_add_finrank_ker
  rw [Tangent.ker_mk, LinearMap.range_eq_top.mpr (Tangent.mk_surjective _ _), finrank_top] at add
  rw [(E.moor K).finrank_eq,
    Module.finrank_eq_card_basis (E.lieBasisOver K E.readingBasis), Fintype.card_fin,
    isDR_iff_finrank.mp (E.hullDR K)] at add
  rw [Module.finrank_self, ← Nat.add_right_inj (n := 1), add]
  -- As in [`EC.card_cof`](../../Common/EC/Cof.lean), without importing the determinant calculation.
  change Module.finrank ℚ_[p] (E.cofShape → ℚ_[p]) = 2
  rw [Module.finrank_fintype_fun_eq_card, ← Module.finrank_fintype_fun_eq_card ℤ_[p],
    (E.tateCofEquiv p).finrank_eq, GS.finrank_Tp, E.dim_eq_one, mul_one]

abbrev Standard (v : Galois ℚ_[p] → E.cofShape → ℤ_[p]) (s : ℚ_[p]) :=
  Pin placesQ (cyc ℚ p) (E.cof.act p) E.luff (zeta p) v s

lemma log_spec (g : GalAbs K) :
    let a : ℚ_[p] := ((cyc ℚ p (placesQ.loc p (K.iota g))) : ℤ_[p])
    Tendsto (fun n : ℕ => (a ^ n.factorial - 1) / n.factorial)
      atTop (𝓝 (logChi K g)) := by
  refine ((tateChar_logUnit K 1 g).ulog_tendsto p).congr (fun n => ?_)
  rw [ulogDiff, smul_eq_mul, ← div_eq_inv_mul, tateChar_apply, zpow_one,
    ← K.cyc_iota, cyc_restrict p _ _ (placesQ.ι p) (fun x =>
      (placesQ.restriction ..).symm)]
  rfl

include I in
lemma pin_exists (h : Fixture E p v s) : ∃ d : Standard E v s, d.B = B := by
  let K := base p
  obtain ⟨x, hx⟩ := E.exists_level K
  have hx' : E.level K (-x) = -1 := by rw [map_neg, hx]
  obtain ⟨y, hy⟩ := measure_surjective E K 1
  exact ⟨{
    B := B
    x := col E I (-x).val
    inv_x := invariant E I (-x)
    exp := (calibration E I h (-x)).mpr hx'
    ω := col E I y.val.val
    inv_ω := invariant E I y
    plus_ω := (plus_iff E I _).mpr y.property
    pair := (pair_iff E I K (-x) hx' y).mpr hy
    log := logChi K
    log_spec := log_spec K
  }, rfl⟩

/-- The vector calibrating the period, in the standard period coordinates. -/
public lemma principal (h : Fixture E p v s)
    (d : Pin placesQ (cyc ℚ p) (E.cof.act p) E.luff (zeta p) v s)
    (I : d.B.Iso (fontaine p)) :
    ∃ x : DR K (E.Hull K),
      (d.x = fun i => I.e.symm (Periods.col p x.val i)) ∧ E.level K x = -1 := by
  obtain ⟨x, hx⟩ := exists_dR E I d.x d.inv_x
  have hc : E.level (base p) x = -1 :=
    (calibration E I h x).mp (hx ▸ d.exp)
  refine ⟨E.carry (base p) K K.base_le x, hx, ?_⟩
  rw [E.level_carry_base, hc, map_neg, map_one]

lemma recovered (h : Fixture E p v s) (d : Standard E v s)
    (I : d.B.Iso (fontaine p)) :
    ∃ y : DR.fil K (E.Hull K) 0,
      d.ω = col E I y.val.val ∧ E.measureD K y = 1 := by
  obtain ⟨X, hx, hX⟩ := principal E K h d I
  change d.x = col E I X.val at hx
  obtain ⟨y, hy⟩ := exists_dR E I d.ω d.inv_ω
  let Y : DR.fil K (E.Hull K) 0 :=
    ⟨E.carry (base p) K K.base_le y, (plus_iff E I y.val).mp (hy ▸ d.plus_ω)⟩
  have pair := d.pair
  rw [hx, hy] at pair
  exact ⟨Y, hy, (pair_iff E I K X hX Y).mp pair⟩

/-! ## Reading -/

open scoped IntermediateField

lemma on_subgroup (n : ℕ) (hK : K.range = ℚ_[p]⟮zeta p n⟯)
    (P : Galois ℚ_[p] → Prop) :
    (∀ g, g (zeta p n) = zeta p n → P g) ↔ ∀ g, P (K.iota g) := by
  have e (g : Galois ℚ_[p]) :
      g (zeta p n) = zeta p n ↔ ∃ σ, K.iota σ = g := by
    change _ ↔ g ∈ K.iota.toMonoidHom.range
    rw [K.iota_range, hK]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h x hx => ?_,
      fun h => h _ (IntermediateField.mem_adjoin_simple_self ℚ_[p] (zeta p n))⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => simpa only [Set.mem_singleton_iff.mp hx] using h
    | algebraMap => exact g.commutes _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  refine ⟨fun h σ => h _ ((e _).mpr ⟨σ, rfl⟩), fun h g hg => ?_⟩
  obtain ⟨σ, rfl⟩ := (e _).mp hg
  exact h σ

lemma read_vector (d : Standard E v s)
    (I : d.B.Iso (fontaine p)) (n : ℕ) (hK : K.range = ℚ_[p]⟮zeta p n⟯)
    (z : Galois ℚ_[p] → E.cofShape → ℚ_[p]) (u : (E.Hull K).Z1)
    (hu : ∀ g, z (K.iota g) = u g)
    (a : K) (y : DR K (E.Hull K)) (hy : d.ω = col E I y.val) :
    d.Read n z (algebraMap K _ a) ↔ (bkDual K _ (H1.mk u)).val = a • y := by
  have log (g : GalAbs K) : d.log (K.iota g) = logChi K g :=
    tendsto_nhds_unique (d.log_spec _) (log_spec K g)
  erw [Pin.Read, (col_bijective E I).surjective.exists]
  simp only [on_subgroup K n hK, hu, log, hy]
  constructor
  · rintro ⟨b, -, hb⟩
    refine (bkDual_eq_iff_period (E.hullDR K) ..).mpr ⟨b, fun g => ?_⟩
    apply (col_bijective E I).injective
    funext i
    erw [D.val_smul, col_pure, col_add, col_sub, col_gal, col_smul, col_smul_K]
    exact hb g i
  · intro h
    obtain ⟨b, hb, he⟩ := bkDual_period (E.hullDR K) u
    rw [h, D.val_smul] at he
    refine ⟨b, (plus_iff E I b).mpr hb, fun g i => ?_⟩
    have t := congrFun (congrArg (col E I) (he g)) i
    erw [col_pure, col_add, col_sub, col_gal, col_smul, col_smul_K] at t
    exact t

end Calibration

open Calibration
open scoped IntermediateField

variable {E} {v : Galois ℚ_[p] → E.cofShape → ℤ_[p]} {s : ℚ_[p]}

public theorem Fixture.pin_in (h : Fixture E p v s)
    (B : Fontaine p (zeta p)) :
    ∃ d : Pin placesQ (cyc ℚ p) (E.cof.act p) E.luff (zeta p) v s, d.B = B :=
  let ⟨I⟩ := (B.uniqueness (fontaine p)).1
  pin_exists E I h

public theorem Fixture.pin (h : Fixture E p v s) :
    Nonempty (Pin placesQ (cyc ℚ p) (E.cof.act p) E.luff (zeta p) v s) :=
  (h.pin_in (fontaine p)).nonempty

public theorem Fixture.read_iff (h : Fixture E p v s)
    (d : Pin placesQ (cyc ℚ p) (E.cof.act p) E.luff (zeta p) v s)
    (n : ℕ) (z : Galois ℚ_[p] → E.cofShape → ℚ_[p]) (K : Base p)
    (hK : K.range = ℚ_[p]⟮zeta p n⟯)
    (u : (E.Hull K).Z1) (hu : ∀ g, z (K.iota g) = u g) (a : K) :
    d.Read n z (algebraMap K _ a) ↔ E.bkScalar K (H1.mk u) = a := by
  obtain ⟨I⟩ := (d.B.uniqueness (fontaine p)).1
  obtain ⟨y, hy, hm⟩ := recovered E K h d I
  rw [read_vector E K d I n hK z u hu a y.val hy]
  change _ = (a • y).val ↔ _
  rw [Subtype.val_injective.eq_iff, ← (E.measureD_injective K).eq_iff, map_smul,
    hm, smul_eq_mul, mul_one, EC.bkScalar_def]

private def composite {ζ : ℕ → PadicAlgCl p} {A B C : Fontaine p ζ}
    (I : A.Iso B) (J : B.Iso C) : A.Iso C where
  c := I.c.trans J.c
  isometry := J.isometry.comp I.isometry
  emb x := by rw [RingEquiv.trans_apply, I.emb, J.emb]
  a := I.a.trans J.a
  leg n x := by rw [RingEquiv.trans_apply, I.leg, J.leg]; rfl
  u := by rw [RingEquiv.trans_apply, I.u, J.u]
  ξ := by rw [RingEquiv.trans_apply, I.ξ, J.ξ]
  e := I.e.trans J.e
  plus x := (J.plus _).trans (I.plus _)
  ι x := by rw [RingEquiv.trans_apply, I.ι, J.ι]
  f x := by rw [RingEquiv.trans_apply, I.f, J.f]; rfl
  θ x := by rw [RingEquiv.trans_apply, I.θ, J.θ]; rfl
  t := by rw [RingEquiv.trans_apply, I.t, J.t]
  gal g x := by rw [RingEquiv.trans_apply, I.gal, J.gal]; rfl
  dp x := (J.dp _).trans (I.dp _)
  acris x := (J.acris _).trans (I.acris _)
  cris x := (J.cris _).trans (I.cris _)
  φ x h := by rw [RingEquiv.trans_apply, I.φ x h, J.φ _ ((I.cris _).mpr h)]; rfl

/-- The pinned period doesn't depend on any choices (even of calibrator). -/
public theorem Fixture.omega_unique (h : Fixture E p v s)
    {v' s'} (h' : Fixture E p v' s')
    (d : Pin placesQ (cyc ℚ p) (E.cof.act p) E.luff (zeta p) v s)
    (d' : Pin placesQ (cyc ℚ p) (E.cof.act p) E.luff (zeta p) v' s')
    (I : d.B.Iso d'.B) (i) :
    I.e (d.ω i) = d'.ω i := by
  obtain ⟨J⟩ := (d'.B.uniqueness (fontaine p)).1
  obtain ⟨y, hy, hm⟩ := recovered E (base p) h d (composite I J)
  obtain ⟨y', hy', hm'⟩ := recovered E (base p) h' d' J
  apply J.e.injective
  change (composite I J).e _ = _
  rw [hy, hy', e_col, e_col, E.measureD_injective _ (hm.trans hm'.symm)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
