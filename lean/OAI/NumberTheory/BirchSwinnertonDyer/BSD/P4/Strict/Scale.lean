module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Foredeck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Braced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Scalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Tally
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Small

/-!
# Cost and detection through exact amplification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

open Common Probe SharedCat P3.Vol Function

variable (p : Nat.Primes)
local notation "R" => ℤ_[p]

abbrev sprig := ModuleCat.of R R
abbrev grid (ι : Type) := ModuleCat.of R (ι → R)

variable {p} {M N : PMod p}

/-- Decode at one. -/
abbrev bit (x : M) : sprig p ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)

lemma bit_one (x : M) : bit x (1 : R) = x := one_smul R x

lemma bit_ext (f g : sprig p ⟶ M) (h : f (1 : R) = g (1 : R)) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun r => by
    obtain ⟨r, rfl⟩ : ∃ a : R, r = a • (1 : R) := ⟨r, (mul_one r).symm⟩
    rw [map_smul, map_smul]
    exact congrArg (r • ·) h)

lemma bit_comp (x : M) (f : M ⟶ N) : bit x ≫ f = bit (f x) :=
  bit_ext _ _ (by rw [ModuleCat.comp_apply, bit_one, bit_one])

variable {I : Type}

lemma fg_grid [Finite I] : FG (grid p I) :=
  inferInstanceAs (Module.Finite ℤ_[p] (I → ℤ_[p]))

def grid.col (p : Nat.Primes) (i : I) : sprig p ⟶ grid p I := by
  classical exact ModuleCat.ofHom (LinearMap.single ℤ_[p] (fun _ => ℤ_[p]) i)

lemma grid.isIso [Finite I] : IsIso (biproduct.desc (col p (I := I))) := by
  classical
  let f : I → PMod p := fun _ => sprig p
  have h : biproduct.desc (col p (I := I)) ≫ (ModuleCat.biproductIsoPi f).inv = 𝟙 _ := by
    apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_desc_assoc, Category.comp_id]
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc, ModuleCat.biproductIsoPi_inv_comp_π]
    by_cases hij : i = j
    · subst j
      rw [biproduct.ι_π_self]
      ext
      exact Pi.single_eq_same (M := fun _ : I => ℤ_[p]) i 1
    · rw [biproduct.ι_π_ne _ hij]
      ext
      exact Pi.single_eq_of_ne' (M := fun _ : I => ℤ_[p]) hij 1
  rw [Iso.comp_inv_eq, Category.id_comp] at h
  rw [h]
  infer_instance

section
variable {A B : Type*} [Category* A] [Preadditive A] [Category* B] [Preadditive B]
  [HasFiniteBiproducts A] [Finite I]

lemma isIso_desc_map (F : A ⥤ B) [F.Additive] {U : I → A} {L : A}
    {u : ∀ i, U i ⟶ L} (hu : IsIso (biproduct.desc u)) :
    IsIso (biproduct.desc (fun i => F.map (u i))) := by
  rw [← biproduct.mapBiproduct_inv_map_desc]
  exact inferInstanceAs (IsIso ((F.mapBiproduct U).inv ≫ F.map (biproduct.desc u)))

omit [Finite I] [HasFiniteBiproducts A] in
lemma ext_cols {U : I → A} [HasBiproduct U] {L X : A} {u : ∀ i, U i ⟶ L}
    (hu : IsIso (biproduct.desc u)) {f g : L ⟶ X} (h : ∀ i, u i ≫ f = u i ≫ g) : f = g := by
  rw [← cancel_epi (biproduct.desc u)]
  apply biproduct.hom_ext'
  intro i
  simpa using h i

end

section
variable {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A] [Finite I]
  (F : PMod p ⥤ A) [F.Additive] {U L : A} (e : U ≅ F.obj (sprig p))
  (u : I → (U ⟶ L)) (hu : IsIso (biproduct.desc u))

def grid.assemble : L ≅ F.obj (grid p I) :=
  have := hu
  have := isIso_desc_map F (grid.isIso (I := I))
  (asIso (biproduct.desc u)).symm ≪≫
    biproduct.mapIso (fun _ => e) ≪≫
    asIso (biproduct.desc fun i => F.map (col p i))

@[reassoc]
lemma grid.col_assemble (i : I) :
    u i ≫ (assemble F e u hu).hom = e.hom ≫ F.map (col p i) := by
  have := hu
  rw [← biproduct.ι_desc u i]
  rw [Category.assoc, assemble, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    IsIso.hom_inv_id_assoc]
  simp

end

lemma grid.col_one [Finite I] (i : I) : col p i (1 : R) = nail p i := by
  classical
  rw [nail, Pi.basisFun_apply]
  rfl

lemma grid.col_bit [Finite I] (x : I → M) (i : I) :
    grid.col p i ≫ ModuleCat.ofHom (nailgun p x) = bit (x i) := by
  apply bit_ext
  rw [ModuleCat.comp_apply, col_one, bit_one]
  exact pound x i

variable {P : Probe} (φ : PMod p ⥤ P.RAb)

local notation "Q" => Frac.functor (some (p : ℕ)) (C := P.RAb)
local notation "♭" => CategoryTheory.Functor.map Q
local notation "𝒬" => CategoryTheory.Functor.obj Q

open Parity
structure Scale : Prop where
  complete {X : PMod p} (h : FG X) : Adic.Complete p (φ.obj X)
  size {X : PMod p} (h : Finite X) :
    (φ.obj X).entropy = ENNReal.ofReal (alog p X * Real.log p)

lemma finite_kill (h : Finite M) : p.val ^ alog p M • 𝟙 M = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => show p.val ^ alog p M • x = 0 by
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using FGP.pow_alog_smul p x)

lemma amp_kill [φ.Additive] (h : Finite M) : p.val ^ alog p M • 𝟙 (φ.obj M) = 0 := by
  rw [← φ.map_id, ← φ.map_nsmul, finite_kill h, φ.map_zero]

lemma amp_qzero [φ.Additive] (h : Finite M) : IsZero (𝒬 (φ.obj M)) := by
  apply Frac.isZero_of_killed 0 (alog p M)
  rw [Frac.block_some]; exact amp_kill φ h

lemma costSes {f : M ⟶ N} {d : ℤ} (h : Cost f.hom d) :
    IsSES f (ModuleCat.ofHom f.hom.range.mkQ) := by
  refine ⟨⟨?_, (ShortComplex.moduleCat_exact_iff _).mpr ?_⟩,
    (ModuleCat.mono_iff_injective _).mpr h.inj,
    (ModuleCat.epi_iff_surjective _).mpr f.hom.range.mkQ_surjective⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => (exact_mkQ _).apply_apply_eq_zero x)
  · exact fun y => (exact_mkQ _ y).mp

variable (p I) in
lemma grid.diag [Finite I] (n : ℕ) :
    Cost (p.val^n • 𝟙 (grid p I)).hom (Nat.card I * (n : ℤ)) := by
  have h := Keel.cost (f := LinearMap.id) (Keel.bij bijective_id)
    (p.val^n • 𝟙 (grid p I)).hom _ (pow_ne_zero n p.prop.ne_zero) (fun _ => rfl)
  simpa using h

namespace Scale
variable {φ} (s : Scale φ)
include s

lemma measure (h : Finite M) :
    (φ.obj M).entropy.toReal = alog p M * Real.log (p : ℝ) := by
  rw [s.size h, ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast p.prop.one_le))

lemma sep : Adic.Separated p (φ.obj (sprig p)) :=
  (s.complete (inferInstanceAs (Module.Finite R R))).separated

variable [P.Saturated] in
omit s in
private lemma together {X Y : P.RAb} {k : ℕ}
    (hx : PCompact p X) (hk : p.val^k • 𝟙 X = 0)
    (hy : Braced p Y) : Braced p (X ⊞ Y) := by
  refine ⟨hx.biprod hy.pc, hy.moored.retract (k := k) biprod.snd (p.val^k • biprod.inr) ?_⟩
  rw [Preadditive.comp_nsmul]
  apply biprod.hom_ext'
  · simpa using congrArg (· ≫ (biprod.inl : X ⟶ X ⊞ Y)) hk.symm
  · simp

lemma pc_finite [P.Saturated] (h : Finite M) : PCompact p (φ.obj M) := by
  have a : LCFinite (φ.obj M) := by rw [LCFinite, s.size h]; exact ENNReal.ofReal_ne_top
  exact ⟨s.complete Module.Finite.of_finite, fun _ => a.of_epi (Adic.mk _ _)⟩

lemma brace_grid [P.Saturated] [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
    (I : Type) [Finite I] : Braced p (φ.obj (grid p I)) := by
  have c := grid.diag p I 1
  rw [pow_one] at c
  have h := (costSes c).map φ
  rw [φ.map_nsmul, φ.map_id] at h
  refine ⟨PCompact.of_red (s.complete fg_grid) ?_, Moored.of_tf h.mono⟩
  let e := (cokernelIsCokernel _).coconePointUniqueUpToIso h.isCokernel
  exact ((RAb.entropy_iso e).trans (s.size (X := ModuleCat.of R _) c.fin)).trans_ne ENNReal.ofReal_ne_top

variable [P.Saturated] [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]

lemma brace (h : FG M) : Braced p (φ.obj M) := by
  obtain ⟨e⟩ := FGP.splitting p M
  let T := ModuleCat.of R (Submodule.torsion R M)
  have hf : Finite T := inferInstanceAs (Finite (Submodule.torsion R M))
  let I := Fin (Module.finrank R M)
  have := preservesBinaryBiproducts_of_preservesBiproducts φ
  exact (together (s.pc_finite hf) (amp_kill φ hf) (s.brace_grid I)).iso <|
    (φ.mapBiprod T (grid p I)).symm ≪≫
      φ.mapIso (ModuleCat.biprodIsoProd _ _ ≪≫ e.symm.toModuleIso)

lemma adm (h : FG M) : Adm p (φ.obj M) := (s.brace h).adm

lemma cost {f : M ⟶ N} {d : ℤ} (hm : FG M) (hn : FG N) (h : Cost f.hom d) :
    Comparable (♭ (φ.map f)) ∧ index (♭ (φ.map f)) = d * Real.log p := by
  let X := ModuleCat.of R (N ⧸ f.hom.range)
  let g : N ⟶ X := ModuleCat.ofHom f.hom.range.mkQ
  have ses : IsSES f g := costSes h
  have c : Comparable (♭ (φ.map f)) :=
    ⟨s.adm hm, s.adm hn,
      ((ses.map φ).map Q).isIso_f_iff.mpr (amp_qzero φ h.fin)⟩
  refine ⟨c, ?_⟩
  rw [index_ses (ses.map φ) c, s.measure h.fin, ← h.len, Int.cast_natCast]

lemma reflect (hm : FG M) (hz : IsZero (𝒬 (φ.obj M))) : Finite M := by
  obtain ⟨e⟩ := FGP.splitting p M
  let J := Fin (Module.finrank R M)
  let f : M ⟶ grid p J :=
    ModuleCat.ofHom ((LinearMap.snd ..).comp e.toLinearMap)
  have : Epi f := (ModuleCat.epi_iff_surjective _).mpr (by
    change Surjective ((LinearMap.snd R _ _) ∘ ⇑e)
    exact LinearMap.snd_surjective.comp e.surjective)
  have z := hz.of_epi (♭ (φ.map f))
  have h := index_zero (s.adm fg_grid) (s.adm fg_grid) z z (♭ (φ.map (p.val ^ 1 • 𝟙 (grid p J))))
  rw [(s.cost fg_grid fg_grid (grid.diag p J 1)).2, Nat.cast_one, mul_one,
    Nat.card_fin, sub_self, mul_eq_zero] at h
  have hp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  exact (FGP.finite_iff ..).mpr (by exact_mod_cast h.resolve_right hp.ne')

lemma detect [Module.IsTorsionFree ℤ_[p] M] (x : M)
    (h : ♭ (φ.map (bit x)) = 0) : x = 0 := by
  by_contra hx
  have : Mono (bit x) := (ModuleCat.mono_iff_injective _).mpr (smul_left_injective _ hx)
  have f := s.reflect (M := sprig p) (inferInstanceAs (Module.Finite R R)) (by
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (♭ (φ.map (bit x))), zero_comp, Category.id_comp, h])

  have : Finite R := f
  have : Infinite R := Infinite.of_injective _ (Nat.cast_injective («R» := R))
  exact not_finite R

lemma injective (f : grid p I ⟶ M) (h : Mono (♭ (φ.map f))) : Injective f.hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have : Module.IsTorsionFree R (grid p I) := inferInstanceAs (Module.IsTorsionFree R (I → R))
  apply s.detect
  rw [← cancel_mono (♭ (φ.map f)), ← Functor.map_comp, ← Functor.map_comp,
    show bit x ≫ f = 0 by exact bit_ext _ _ (by rw [ModuleCat.comp_apply, bit_one]; exact hx),
    Functor.map_zero, Functor.map_zero, zero_comp]
end Scale

section
open SharedCat.Adic Red

variable [φ.Additive]

private def action (M : PMod p) : R →+* End (φ.obj M) where
  toFun x := φ.map (x • 𝟙 M)
  map_one' := by simp
  map_mul' x y := by
    change _ = _ ≫ _
    rw [← φ.map_comp, Linear.smul_comp, Category.id_comp, mul_comm, mul_smul]
  map_zero' := by change φ.map ((0:R) • 𝟙 M) = (0 : φ.obj M ⟶ φ.obj M); rw [zero_smul, φ.map_zero]
  map_add' x y := by
    change φ.map ((x+y) • 𝟙 M) = φ.map (x • 𝟙 M) + φ.map (y • 𝟙 M)
    rw [add_smul, φ.map_add]

variable {φ} {W : P.RAb}

lemma Scale.intertwine (s : Scale φ) (α : R →+* End W)
    (v : W ⟶ φ.obj (sprig p)) (a : R) :
    α a ≫ v = v ≫ φ.map (a • 𝟙 (sprig p)) := by
  change _ = v ≫ action φ (sprig p) a
  refine s.sep.hom_ext fun n => ?_
  rw [Category.assoc, Category.assoc, action_mk, ← mk_map,
    ← Category.assoc, action_mk, Preadditive.nsmul_comp, Preadditive.comp_nsmul, mk_map]

lemma bit_smul (a : R) (x : M) :
    (a • 𝟙 (sprig p)) ≫ bit x = bit (a • x) := by
  rw [Linear.smul_comp, Category.id_comp]
  apply bit_ext
  change a • bit x _ = _
  rw [bit_one, bit_one]

lemma bit_sum (t : Finset I) (x : I → M) :
    bit (∑ i ∈ t, x i) = ∑ i ∈ t, bit (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact bit_ext _ _ (bit_one _)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    apply bit_ext
    change _ = bit (x i) (1 : R) + bit _ (1 : R)
    rw [bit_one, bit_one, bit_one]

lemma Scale.relation [P.Saturated] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
    [Module.IsTorsionFree ℤ_[p] M]
    (s : Scale φ) (v : W ≅ φ.obj (sprig p)) [Fintype I] (x : I → M)
    (α : R →+* End W) (a : I → R) :
    (∑ i, ♭ (α (a i)) ≫ ♭ v.hom ≫ ♭ (φ.map (bit (x i)))) = 0 ↔
      ∑ i, a i • x i = 0 := by
  have e (i) :
      ♭ (α (a i)) ≫ ♭ v.hom ≫ ♭ (φ.map (bit (x i))) =
      ♭ v.hom ≫ ♭ (φ.map (bit (a i • x i))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Category.assoc, s.intertwine, Category.assoc, ← φ.map_comp, bit_smul]
  simp_rw [e, ← Preadditive.comp_sum, ← Functor.map_sum, ← bit_sum]

  constructor
  · intro h
    exact s.detect _ (by rw [← cancel_epi (♭ v.hom), h, comp_zero])
  · intro h
    rw [h, show bit (0 : M) = 0 from bit_ext _ _ (bit_one _), φ.map_zero, Functor.map_zero, comp_zero]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
