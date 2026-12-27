module

public import OAI.NumberTheory.BirchSwinnertonDyer.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PerMatrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PolarisSail

/-!
# Reading in the local arch frames

With pulse compatibility (`Aimed`), the taper rules hold in
those frames, without needing them to be arithmetic.
Specifically we write them on the nose on pages
(before taking rise quotients), with `listen`, `sample`:
the quotient maps followed by the respective local frames.
See `wave_patch`, `wave_column`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.CategoryTheory CategoryTheory Common Log P4 P6.SampleSpec Antenna
open P4.Bead hiding octave
open WX.Radio (ear)
open BSDSpec.Libra P4.Spec

section Patch
open P2 Chroma P3.Spec

open scoped Classical in
/-- A sector indicator in the internal representation. -/
def slat (U : Patch) : LocallyConstant ArchSector ℤ :=
  ⟨fun γ => if U.test γ.gal⁻¹ then 1 else 0,
    (U.lc.comp_continuous continuous_subtype_val.inv).comp
      (fun b => if b then 1 else 0)⟩

lemma slat_apply (U : Patch) (γ) :
    slat U γ = (Globe.area U).1.indicator 1 (γ.gal⁻¹ • PlaceOver.origin north) := by
  classical
  simp [slat, Set.indicator]
  exact if_congr (Globe.mem_area ..).symm rfl rfl

lemma slat_top : slat ⊤ = LocallyConstant.const _ 1 := by
  classical
  ext γ
  simp [slat]
  trivial

end Patch

variable {C : Context} (B : Bead C)

section Scalars

local notation "ℚ̄" => AlgebraicClosure ℚ

lemma theta_sum {ι : Type} (s : Finset ι) (x : ι → LocallyConstant ArchSector ℂ) (τ : ℕ) :
    B.theta (∑ i ∈ s, x i) τ = ∑ i ∈ s, B.theta (x i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, theta_add, ih]

lemma spectrum (U : Patch)
    {ι : Type} [Fintype ι] (r : ι → ℝ) (x : ι → ℚ̄)
    (h : Projects atlas U r x) :
    B.scope (slat U) 2 = ∑ i, r i • (B.alpha (x i) 2).toReal := by
  classical
  have h' : (slat U).map (fun x : ℤ => (x:ℂ)) =
      ∑ i, r i • ArchSector.eval (x i) := by
    ext γ : 1
    change _ = LocallyConstant.evalₗ ℝ γ (∑ i, r i • ArchSector.eval (x i))
    rw [map_sum]
    change (((if U.test γ.gal⁻¹ then (1:ℤ) else 0):ℤ):ℂ) =
      ∑ i, r i • atlas.j ((γ.gal⁻¹).symm (x i))
    rw [h]
    simp [Set.indicator]
  rw [← B.theta_int _ (.inr rfl), h', theta_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [theta_smul, theta_eval]

lemma scope_across (U : Patch) :
    B.scope (slat U) 2 ≫ B.cMass octave 2 =
    B.cMass octave 2 ≫ B.scope (slat U) 2 := by
  rw [← B.theta_int _ (.inr rfl), cMass, ← theta_mul, ← theta_mul, mul_comm]

open Complex in
lemma root_mass :
    B.cMass I = (B.alpha (atlas.root 4)).toReal := by
  have e : atlas.root 4 = iQbar := by
    apply atlas.j.injective
    change atlas.j _ = atlas.j _
    rw [atlas.j_root]
    change _ = qbarComplex iQbar
    rw [qbarComplex_iQbar]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  have h : LocallyConstant.const _ I = ArchSector.eval iQbar :=
    LocallyConstant.ext fun γ => γ.emb_I.symm
  rw [cMass, h, theta_eval, e]

lemma rotate (z : ℂ) :
    B.cMass z = z.re • 𝟙 _ + z.im • (B.alpha (atlas.root 4)).toReal := by
  rw [← root_mass B, ← B.cMass_one (.inl rfl),
    ← cMass_smul, ← cMass_smul, ← cMass_add]
  simp [Complex.real_smul]

lemma octave_across (z : ℂ) :
    B.shortS.real ≫ B.cMass z =
    B.cMass octave 2 ≫ B.shortS.real ≫ B.cMass (z / octave) := by
  have he : octave ≠ 0 := pow_ne_zero _
    (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  erw [B.theta_short_assoc (.const _ octave)]
  erw [B.cMass_mul octave, mul_div_cancel₀ _ he]

end Scalars

abbrev solo := B.psi double () 2

abbrev full := B.cRow double (fun _ => octave) 2

abbrev listen (k : ℕ) := reading B double (full B) k

lemma full_eq : full B = solo B ≫ B.cMass octave 2 := by
  unfold full cRow
  let : Unique double.obj.ι := inferInstanceAs (Unique Unit)
  rw [Fintype.sum_unique]
  rfl

-- Descent through stage isn't needed for the taper estimate;
-- for interpreting via local frames we recall why it holds.
abbrev Descends (Y : Primary) {τ} (dy : Y.height = τ)
    (r : (B.D Y τ).real ⟶ (B.S τ).real) :=
  ∃ s, (B.stageAt Y τ dy).toReal ≫ s = r

lemma double_descends (r) : Descends B double height_double r := by
  have : IsIso ((B.stageAt double 2 height_double).toReal) :=
    let h := B.stage_iso double height_double weight_double
    inferInstanceAs (IsIso ((Raw.baseChange C.R.W.archAQ).map _))
  exact ⟨inv _ ≫ r, IsIso.hom_inv_id_assoc _ _⟩

lemma listen_eq (k) :
    listen B k =
      reading B double (solo B) k ≫ (ear C).map (B.cMass octave 2) := by
  rw [listen, full_eq, reading, ← Category.assoc, Functor.map_comp]

variable {B}

abbrev Aimed {Y : Primary} {test : ArchTest (staff B double) (staff B Y)}
    (t : Taper test) (j : Y.obj.ι) (U : Patch) :=
  ∀ k, Broadcast t.hx t.hy () j (slat U) k (t.f k)

open P3.Vol in
lemma ear_smul (C : Context) {X Y} (r : ℝ) (f : X ⟶ Y) :
    (ear C).map (r • f) = r • (ear C).map f := by
  refine Eq.trans ?_ ((ear C).map_preimage _)
  congr 1
  apply Proj.Hom.ext_matrix
  ext j i : 1
  rw [Ban.matrix_preimage, Proj.Hom.matrix_smul, Matrix.smul_apply,
    Linear.smul_comp, Linear.comp_smul, Ban.evalIncl_map_proj]
  rfl

lemma wave_patch (U : Patch)
    {test : ArchTest (staff B double) (staff B double)}
    (t : Taper test) (aim : Aimed t () U)
    {ι : Type} [Fintype ι] (r : ι → ℝ) (x : ι → AlgebraicClosure ℚ)
    (h : Projects atlas U r x) :
    Dims (B := board C ℝ) fun k =>
      Sub.sub ((t.f k).arch ≫ listen B (2*k.val))
      (listen B (2*k.val) ≫ ∑ i, r i • (ear C).map (B.alpha (x i) 2).toReal) := by
  refine (sweep t (.inr rfl) () () (fun _ => octave)
    (slat U) aim).congr fun k => ?_
  congr 1
  change _ ≫ (ear C).map (_ ≫ 𝟙 _ ≫ _) = _
  rw [Category.id_comp, scope_across, listen_eq, spectrum B U r x h]
  rw [Functor.map_comp (ear C) (B.cMass octave 2), Functor.map_sum]
  erw [← Category.assoc]
  exact congrArg (_ ≫ ·) (Finset.sum_congr rfl fun i _ => ear_smul C ..)

section Lie
variable (B)
variable (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type}
  (b : Module.Basis ι ℚ Y.Lie)

abbrev note (i : ι) := B.cRow Y.primary (Y.perMatrix b i)

abbrev sample (i : ι) (k : ℕ) := reading B Y.primary (note B Y b i) k

lemma row_descends (i) : Descends B Y.primary Y.height_primary (note B Y b i) := by
  have e : (B.projJ Y.primary).real ≫ (B.incJ Y.primary).real ≫ note B Y b i
      = note B Y b i := by
    rw [note, ← B.toRow]
    refine (B.graphBound Y.emptyMotive.primary).through ?_
    rw [Primary.motive_in C]
    exact Bead.period_vanishes Y.emptyMotive ((Y.lieBasisOver ℂ b).coord i)
  obtain ⟨j,hj⟩ := B.stage_proj Y.primary Y.height_primary
  refine ⟨j.hom.toReal ≫ (B.incJ Y.primary).real ≫ note B Y b i, ?_⟩
  rw [← Category.assoc, Proj.Hom.toReal, Proj.Hom.toReal, ← Functor.map_comp,hj]
  exact e

lemma wave_column (j)
    {test : ArchTest (staff B double) (staff B Y.primary)}
    (t : Taper test) (aim : Aimed t j ⊤) (i : ι) :
    Dims (B := board C ℝ) fun k =>
      Sub.sub ((t.f k).arch ≫ sample B Y b i (2*k.val))
      (listen B (2*k.val) ≫ (ear C).map B.shortS.real ≫
        (ear C).map (B.cMass (Y.perMatrix b i j / octave))) := by
  refine (sweep t (.inl rfl) () j (Y.perMatrix b i)
    (slat ⊤) aim).congr fun k => ?_
  congr 1
  rw [slat_top, scope_const, one_zsmul, Category.id_comp]
  change _ ≫ (ear C).map (B.shortS.real ≫ _) = _
  rw [octave_across, listen_eq, Functor.map_comp, Functor.map_comp]
  exact (Category.assoc ..).symm

end Lie
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
