module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.FontaineActual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRegular

/-!
# SampleSpec exponential columns

The standalone pin iff BK exponential cocycles on some normalized de Rham basis.
Also the single-column criterion for finite conditions.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec

open Module P4 Common Hodge CRep BSDSpec Samples
open scoped _root_.Matrix

/-! ## Transport to any Fontaine rings -/

section Generic
variable {a : Atlas} {V : Ports.Profile} {w : ℕ} {p : Nat.Primes}
variable {u : V.ι → localGal p → V.ι → ℚ_[p]}
variable {B C : Fontaine p (a.zeta p)}

lemma iso_scalar (I : B.Iso C) (x) :
    I.e (B.scalar x) = C.scalar x :=
  I.ι _

lemma iso_diagonal (I : B.Iso C) (g) (d) :
    I.e ∘ diagonal a V B g d = diagonal a V C g (I.e ∘ d) := by
  rw [diagonal, diagonal]
  refine Eq.trans (funext ((I.e : B.D →+* C.D).map_mulVec _ _)) ?_
  exact congrArg₂ Matrix.mulVec
    (Matrix.ext fun _ _ => iso_scalar I _) (funext fun i => I.gal _ _)

lemma iso_column (I : B.Iso C) {d z} (h : ExpColumn a V B d z) :
    ExpColumn a V C (I.e ∘ d) z := by
  obtain ⟨hc, hd, b, hb, hu⟩ := h
  refine ⟨hc, fun g => by rw [← iso_diagonal, hd], I.e ∘ b, ?_, ?_⟩
  · intro i
    obtain ⟨hm, hφ, hplus⟩ := hb i
    rw [Function.comp_apply, Function.comp_apply, I.cris, ← I.φ _ hm, hφ, ← map_add, I.plus]
    exact ⟨hm, rfl, hplus⟩
  · intro g
    rw [← iso_diagonal]
    funext i
    rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← map_sub, ← Pi.sub_apply,
      hu, Function.comp_apply, iso_scalar]
    rfl

lemma exp_in (h : Exp a V w p u) (C : Fontaine p (a.zeta p)) :
    ∃ d : Matrix V.ι V.ι C.D,
      (C.t ^ w * d.det) ^ 4 = 1 ∧ ∀ i, ExpColumn a V C (d.col i) (u i) := by
  obtain ⟨B, d, hdet, hd⟩ := h
  obtain ⟨I⟩ := (B.uniqueness C).1
  refine ⟨d.map I.e, ?_, fun i => iso_column I (hd i)⟩
  have he := congrArg I.e hdet
  rw [map_pow, map_mul, map_pow, I.t, I.e.map_det, map_one] at he
  exact he

end Generic

/-! ## Column dictionary -/

variable (V : Coeff) (w : ℕ) (p : Nat.Primes)

public abbrev actual : Fontaine p (atlas.zeta p) := fontaine p
public lemma scalar_actual : (actual p).scalar = algebraMap _ (BDR p) :=
  (IsScalarTower.algebraMap_eq ℚ_[p] (PadicAlgCl p) (BDR p)).symm

public lemma diagonal_col (g) (x : Periods p (V.localRep p).V) :
    diagonal atlas (profile V) (actual p) g (Periods.col p x) =
      Periods.col p (Periods.gal (base p) (V.localRep p).V g x) := by
  rw [diagonal, scalar_actual, MatRep.col_gal,
    IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (BDR p)]
  rfl

lemma as_DR (v) (hinv : ∀ g, diagonal atlas (profile V) (actual p) g v = v) :
    ∃ x : DR (base p) (V.localRep p).V, Periods.col p x.val = v := by
  obtain ⟨x, rfl⟩ := Periods.col_surjective v
  exact ⟨⟨x, fun g => Periods.col_injective p V.ι (by rw [← diagonal_col, hinv]),
    fun _ => trivial⟩, rfl⟩

lemma exists_basis (d : Matrix V.ι V.ι (BDR p))
    (hinv : ∀ i g, diagonal atlas (profile V) (actual p) g (d.col i) = d.col i)
    (hdet : d.det ≠ 0) :
    ∃ b : Basis V.ι ℚ_[p] (DR (base p) (V.localRep p).V),
      d = (V.localRep p).columns .dr (base p) b := by
  choose x he using fun i => as_DR V p (d.col i) (hinv i)
  obtain rfl : d = (V.localRep p).columns .dr (base p) x :=
    (Matrix.ext_col he).symm
  have : Module.Finite ℚ_[p] (DR (base p) (V.localRep p).V) :=
    D.drFinite (K := base p) (V := (V.localRep p).V)
  have hx : LinearIndependent ℚ_[p] x := (D.linearIndependent_val_iff x).mp
    (.of_comp (Periods.col p) (Matrix.linearIndependent_cols_of_det_ne_zero hdet))
  have he : Fintype.card V.ι = finrank ℚ_[p] (DR (base p) (V.localRep p).V) := by
    refine hx.fintype_card_le_finrank.antisymm
      ((D.finrank_le .dr (base p) (V.localRep p).V).trans ?_)
    exact (finrank_fintype_fun_eq_card ℚ_[p]).le
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' x hx he, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

lemma as_cocycle {K : Base p} {W : CRep ℚ_[p] (GalAbs K)} [Module.Finite ℚ_[p] W]
    {u : GalAbs K → W} {b}
    (h : Primitive .cris K W u b) (hc : Continuous u) :
    ∃ z : W.Z1, u = z := by
  refine ⟨Z1.mk u hc (fun g g' => ?_), rfl⟩
  apply Periods.pure_injective p W
  rw [map_add, ← Periods.gal_pure, ← h.coboundary, ← h.coboundary, ← h.coboundary,
    map_sub, Periods.gal_mul]
  abel

public lemma column_iff (d : DR (base p) (V.localRep p).V)
    (u : localGal p → V.ι → ℚ_[p]) :
    ExpColumn atlas (profile V) (actual p) (Periods.col p d.val) u ↔
    ∃ x : (V.localRep p).V.Z1,
      bkExp (base p) (V.localRep p).V
        (Tangent.mk (base p) (V.localRep p).V d) = H1.mk x ∧
      u = fun g => x g := by
  constructor
  · rintro ⟨hc, _, b, hb, hu⟩
    obtain ⟨b, rfl⟩ := Periods.col_surjective b
    have hp : Primitive .cris (base p) (V.localRep p).V u b := by
      refine ⟨(Periods.eval_mem_iff (BDR.cris p).toSubmodule _).mpr (fun i => (hb i).1),
        fun g => Periods.col_injective p V.ι ?_⟩
      rw [map_sub, ← diagonal_col]
      rw [scalar_actual] at hu
      exact hu g
    obtain ⟨x, rfl⟩ := as_cocycle p hp hc
    exact ⟨x, (bkExp_mk_eq_iff ..).mpr ⟨b, hp,
      Periods.col_injective p V.ι (funext fun i => (hb i).2.1),
      (Periods.mem_fil_iff_col 0 _).mpr fun i =>
        (BDR.mem_fil_zero _).mpr (hb i).2.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, hp, hφ, hplus⟩ := (bkExp_mk_eq_iff ..).mp hx
    refine ⟨x.continuous, fun g => by rw [diagonal_col, d.property.1], Periods.col p b,
      fun i => ⟨hp.coeff _, congrFun (congrArg (Periods.col p) hφ) i,
        (BDR.mem_fil_zero _).mp (hplus _)⟩, fun g => ?_⟩
    rw [diagonal_col, scalar_actual]
    exact congrArg (Periods.col p) (hp.coboundary g)

/-- Single column: in the image iff. -/
public lemma inExp_iff (u : localGal p → V.ι → ℚ_[p]) :
    InExp atlas (profile V) p u ↔
    ∃ x : (V.localRep p).V.Z1,
      H1.mk x ∈ LinearMap.range (bkExp (base p) (V.localRep p).V) ∧
      u = fun g => x g := by
  constructor
  · rintro ⟨B, d, h⟩
    obtain ⟨I⟩ := (B.uniqueness (actual p)).1
    have h' := iso_column I h
    obtain ⟨d', he⟩ := as_DR V p _ h'.2.1
    rw [← he, column_iff] at h'
    obtain ⟨x, hx, h⟩ := h'
    exact ⟨x, ⟨_, hx⟩, h⟩
  · rintro ⟨x, ⟨v, hx⟩, h⟩
    obtain ⟨d, rfl⟩ := Tangent.mk_surjective _ _ v
    exact ⟨_, _, (column_iff ..).mpr ⟨x, hx, h⟩⟩

/-- Exponential columns iff representatives on **some** normalized basis. -/
public lemma exp_iff (u : V.ι → localGal p → V.ι → ℚ_[p]) :
    Exp atlas (profile V) w p u ↔
    ∃ d : Basis V.ι ℚ_[p] (DR (base p) (V.localRep p).V),
      (BDR.t p ^ w * ((V.localRep p).columns .dr (base p) d).det) ^ 4 = 1 ∧
      ∃ x : V.ι → (V.localRep p).V.Z1,
        (∀ i, bkExp (base p) (V.localRep p).V
            (Tangent.mk (base p) (V.localRep p).V (d i)) = H1.mk (x i)) ∧
        u = fun i g => x i g := by
  constructor
  · intro h
    obtain ⟨D, hdet, h⟩ := exp_in h (actual p)
    have hne : D.det ≠ 0 := fun he => by
      rw [he, mul_zero, zero_pow (by decide)] at hdet
      exact zero_ne_one hdet
    obtain ⟨d, rfl⟩ := exists_basis V p D (fun i => (h i).2.1) hne
    choose x hx hu using fun i => (column_iff V p (d i) (u i)).mp (h i)
    exact ⟨d, hdet, x, hx, funext hu⟩
  · rintro ⟨d, hdet, x, hx, rfl⟩
    exact ⟨actual p, _, hdet, fun i => (column_iff V p (d i) _).mpr ⟨x i, hx i, rfl⟩⟩

/-! ## Good-place determinant witness -/

attribute [local instance] D.padicFinite

public lemma crisDet (δ : ℚ)
    (hr : finrank ℚ_[p] (Cris (base p) (V.localRep p).V) = Fintype.card V.ι)
    (hd : LinearMap.det (1 - Cris.phi (base p) (V.localRep p).V) = (δ : ℚ_[p])) :
    CrisDet atlas (profile V) p δ := by
  let b := (finBasisOfFinrankEq _ _ hr).reindex (Fintype.equivFin V.ι).symm
  let φ := Cris.phi (base p) (V.localRep p).V
  refine ⟨actual p, (V.localRep p).columns .cris (base p) b, LinearMap.toMatrix b b φ,
    ?_, ?_, (V.localRep p).columns_mem .cris (base p) b, ?_, ?_⟩
  · let f := D.toDR .cris (base p) (V.localRep p).V
    have h := D.linearIndependent_val (k := .dr) (K := base p) (V := (V.localRep p).V)
      (b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr fun _ _ e =>
        D.ext (congrArg (D.val (k := .dr)) e)))
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp
      (h.map' (Periods.col p) (LinearMap.ker_eq_bot.mpr (Periods.col_injective p _))))).ne_zero
  · intro i g
    exact (diagonal_col V p g (b i).val).trans (congrArg (Periods.col p) ((b i).property.1 g))
  · rw [scalar_actual]
    refine Matrix.ext_col fun j => ?_
    change Periods.col p (φ (b j)).val = _
    conv_lhs => rw [← b.sum_repr (φ (b j)), D.val_sum]
    change _ = (V.localRep p).columns .cris (base p) b *ᵥ
      ((LinearMap.toMatrix b b φ).map (algebraMap _ _)).col j
    rw [← MatRep.col_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.col_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
      IsScalarTower.algebraMap_smul]
    rfl
  · rw [← hd, ← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec
