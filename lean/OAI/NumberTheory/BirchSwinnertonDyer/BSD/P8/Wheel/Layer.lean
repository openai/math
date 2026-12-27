module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Tuple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoQuotient

/-!
# The relative kernel is abelian; the two exact sequences
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

namespace Step

variable {W} {V : Wheel E m} (L : Step W V)

lemma diff_comp : (W.s ^ m - 1) ≫ L.tr = 0 := by
  refine (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr ?_)
  rw [pow_tr, s_pow]
  rfl

lemma Δ_diff : L.Δ ≫ (W.s ^ m - 1) = 0 := by
  refine (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr ?_)
  rw [← pow_Δ, s_pow]
  rfl

private lemma tr_exact' : GS.FpqcExact (GS.kerι L.tr) L.tr := by
  refine GS.FpqcExact.of_bc (f := algebraMap ℚ Ω) (.ker (p := L.tr.bc (algebraMap ℚ Ω)) ?_)
  intro R _ f y
  refine ⟨R, inferInstance, .id R, ff_id _, ?_⟩
  let := (f.comp (algebraMap ℚ Ω)).toAlgebra
  exact L.tr_surjective (R := R) ⟨f, fun _ => rfl⟩ _

private lemma exact_split {R : Type} [CommRing R] [Algebra ℚ R] (ι : Ω →ₐ[ℚ] R) :
    Function.Exact (L.Δ.onPts R) ((GS.kerLift _ L.diff_comp).onPts R) := by
  intro x
  constructor
  · intro h
    have := congrArg Subtype.val h
    exact L.exists_Δ ι x (sub_eq_zero.mp this)
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (congrArg (fun f => f.onPts R y) L.Δ_diff)

private lemma d_surj {R : Type} [CommRing R] [Algebra ℚ R] (ι : Ω →ₐ[ℚ] R) :
    Function.Surjective ((GS.kerLift _ L.diff_comp).onPts R) := by
  intro x
  obtain ⟨z, hz⟩ := L.exists_diff ι x.val x.property
  exact ⟨z, Subtype.ext hz⟩

private lemma d_exact' : GS.FpqcExact L.Δ (GS.kerLift _ L.diff_comp) := by
  refine GS.FpqcExact.of_bc (f := algebraMap ℚ Ω) ⟨?_, ?_, ?_⟩
  · intro R _ f
    let := (f.comp (algebraMap ℚ Ω)).toAlgebra
    exact L.Δ_injective (R := R) ⟨f, fun _ => rfl⟩
  · intro R _ f
    let := (f.comp (algebraMap ℚ Ω)).toAlgebra
    exact L.exact_split (R := R) ⟨f, fun _ => rfl⟩
  · intro R _ f y
    refine ⟨R, inferInstance, .id R, ff_id _, ?_⟩
    let := (f.comp (algebraMap ℚ Ω)).toAlgebra
    exact L.d_surj (R := R) ⟨f, fun _ => rfl⟩ _

lemma ker_isAV : (GS.ker L.tr).IsAV := by
  have := L.tr_exact'.closedImmersion
  have : (GS.ker L.tr).LocallyFiniteType := by
    refine ⟨(GS.ker L.tr).model, ?_⟩
    change AlgebraicGeometry.LocallyOfFiniteType (GS.ker L.tr).scheme.hom
    rw [← Over.w (GS.kerι L.tr).scheme]
    infer_instance
  exact L.d_exact'.isAV

/-- Kernel of the relative trace. -/
@[instance_reducible]
def A : AV ℚ := ⟨_, L.ker_isAV⟩

def i : L.A.Hom W.X := GS.kerι L.tr

/-- Cyclic difference, landing in the kernel. -/
def d : W.X.Hom L.A := GS.kerLift _ L.diff_comp

lemma tr_exact : GS.SmoothExact L.i L.tr := by
  have : GS.FpqcExact L.i L.tr := L.tr_exact'
  exact this.smooth

lemma d_exact : GS.SmoothExact L.Δ L.d := by
  have : GS.FpqcExact L.Δ L.d := L.d_exact'
  exact this.smooth

instance : Mono L.i := L.tr_exact.mono
instance : Mono L.Δ := L.d_exact.mono
instance : Epi L.tr := L.tr_exact.epi
instance : Epi L.d := L.d_exact.epi

@[reassoc]
lemma i_tr : L.i ≫ L.tr = 0 := L.tr_exact.fpqc.comp

@[reassoc]
lemma Δ_d : L.Δ ≫ L.d = 0 := L.d_exact.fpqc.comp

@[reassoc]
lemma d_i : L.d ≫ L.i = (show W.X.toGS ⟶ _ from W.s ^ m) - 𝟙 _ := rfl

lemma s_comp : (L.i ≫ W.s) ≫ L.tr = 0 := by
  rw [Category.assoc, s_tr, i_tr_assoc, Limits.zero_comp]

/-- Shift on the kernel. -/
def sa : End L.A.toGS := GS.kerLift _ L.s_comp

@[reassoc]
lemma sa_i : L.sa ≫ L.i = L.i ≫ W.s := rfl

@[reassoc]
lemma pow_i (a : ℕ) : (L.sa ^ a) ≫ L.i = L.i ≫ (W.s ^ a) := by
  induction a with
  | zero => simp [End.one_def]
  | succ a ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih, sa_i_assoc]

lemma sa_pow : L.sa ^ n = 1 := (cancel_mono L.i).mp (by rw [pow_i, s_pow]; rfl)

@[reassoc]
lemma pow_d (a : ℕ) : (W.s ^ a) ≫ L.d = L.d ≫ (L.sa ^ a) := by
  refine (cancel_mono L.i).mp ?_
  rw [Category.assoc, d_i, Category.assoc, pow_i, d_i_assoc,
    Preadditive.comp_sub, Preadditive.sub_comp, Category.id_comp, Category.comp_id]
  rw [← End.mul_def, ← End.mul_def, ← pow_add, ← pow_add, add_comm]

@[reassoc]
lemma s_d : W.s ≫ L.d = L.d ≫ L.sa := by simpa using L.pow_d 1

lemma i_d : L.i ≫ L.d = (show L.A.toGS ⟶ _ from L.sa ^ m) - 𝟙 _ :=
  (cancel_mono L.i).mp (by rw [Category.assoc, d_i, Preadditive.sub_comp, Preadditive.comp_sub,
    pow_i, Category.comp_id, Category.id_comp])

lemma sa_norm : ∑ k ∈ Finset.range (n / m), (L.sa ^ m) ^ k = 0 := by
  refine (cancel_mono L.i).mp ?_
  have : L.i ≫ (∑ k ∈ Finset.range (n / m), (W.s ^ m) ^ k) = 0 := by
    erw [← L.tr_Δ, i_tr_assoc, Limits.zero_comp]
  erw [Limits.zero_comp, ← this]
  erw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← pow_mul, pow_i, pow_mul]

variable {R : Type} [CommRing R] [Algebra ℚ R]

lemma i_injective : Function.Injective (L.i.onPts R) := L.tr_exact.injective _

lemma Δ_onPts_injective : Function.Injective (L.Δ.onPts R) := L.d_exact.injective _

lemma i_d_onPts (x : W.X.pts R) :
    L.i.onPts R (L.d.onPts R x) = (W.s ^ m).onPts R x - x := rfl

end Step

private lemma isIso_of_pow {G : GS ℚ} {f : End G} (h : f ^ n = 1) : IsIso f :=
  ⟨f ^ (n-1), by rw [← End.mul_def, ← pow_succ, Nat.sub_add_cancel (NeZero.pos n), h]; rfl,
    by rw [← End.mul_def, ← pow_succ', Nat.sub_add_cancel (NeZero.pos n), h]; rfl⟩

instance : IsIso W.s := isIso_of_pow W.s_pow
instance {W : Wheel E n} {V : Wheel E m} (L : Step W V) : IsIso L.sa := isIso_of_pow L.sa_pow

end Wheel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
