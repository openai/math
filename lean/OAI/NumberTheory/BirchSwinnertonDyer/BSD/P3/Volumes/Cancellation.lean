module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QForm.Defect.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Pointed.Pointed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.StarCapacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.StarExact
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Kernels


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex Probe
open scoped ENNReal

namespace Cancellation

abbrev D := FGModuleCat.{0} ℚ
abbrev C := SmallModel.{0} D

open scoped ZeroObject

def equiv : D ≌ C := equivSmallModel D

def F : C ⥤ ModuleCat.{0} ℚ := equiv.inverse ⋙ forget₂ D _

local instance : HasFiniteLimits C :=
  hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits equiv.inverse

local instance : F.Full := by unfold F; infer_instance
local instance : F.Faithful := by unfold F; infer_instance

local instance : HasZeroMorphisms C := (Functor.FullyFaithful.ofFullyFaithful F).hasZeroMorphisms
local instance : HasZeroObject C := hasZeroObject_of_hasTerminal_object

local instance : PreservesFiniteLimits F := by unfold F; infer_instance

local instance (X : C) : Module.Finite ℚ (F.obj X) :=
  (equiv.inverse.obj X).property

variable {X Y : C}

def dim (X : C) := Module.finrank ℚ (F.obj X)

private lemma range_dim (f : X ⟶ Y) :
    Module.finrank ℚ (LinearMap.range (F.map f).hom) + dim (kernel f) = dim X := by
  have e := asIso (kernelComparison f F) ≪≫ ModuleCat.kernelIsoKer (F.map f)
  rw [dim, e.toLinearEquiv.finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker _

def value : Pointed.Value C where
  δ X := dim X
  nonneg _ := Nat.cast_nonneg _
  iso e := congrArg Nat.cast ((F.mapIso e).toLinearEquiv.finrank_eq)
  prod X Y := by
    norm_cast
    have e := asIso (prodComparison F X Y) ≪≫
      limit.isoLimitCone (ModuleCat.binaryProductLimitCone _ _)
    rw [dim, e.toLinearEquiv.finrank_eq]
    exact Module.finrank_prod
  loss_nonneg f := by
    rw [← range_dim f, Nat.cast_add, ← sub_sub, sub_add_cancel]
    exact sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_le _))

abbrev base := value.realDim.probe

private lemma section_of_small (f : X ⟶ Y) (hf : base.loss f < 1) :
    ∃ g, g ≫ f = 𝟙 Y := by
  have a : Module.finrank ℚ (F.obj Y) ≤ Module.finrank ℚ (LinearMap.range (F.map f).hom) := by
    by_contra! h
    refine hf.not_ge ?_
    rw [value.realDim.probe_loss, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    change (1 : ℝ) ≤ dim Y - dim X + dim (kernel f)
    rw [← range_dim f, Nat.cast_add, ← sub_sub, sub_add_cancel, le_sub_iff_add_le]
    rw [add_comm]
    exact_mod_cast h
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (F.map f).hom
    (Submodule.eq_top_of_finrank_eq (a.antisymm' (Submodule.finrank_le _)))
  refine ⟨F.preimage (ModuleCat.ofHom g), F.map_injective ?_⟩
  rw [F.map_comp, F.map_preimage, F.map_id]
  exact ModuleCat.hom_ext hg

private lemma global {U : base.C} {p : {V : base.C} → (V ⟶ U) → Prop}
    (h : Loc p) : p (𝟙 U) := by
  obtain ⟨V, f, hf, b⟩ := h.persistent.small zero_lt_one
  obtain ⟨g, hg⟩ := section_of_small f b
  exact hg ▸ hf g

lemma sheaf (A : base.Pre) : A.IsSheaf where
  sep h := by simpa only [A.res_id] using global h
  glue p res uniq h := by
    obtain ⟨x, hx⟩ := global h
    exact ⟨x, fun f y => uniq f _ y (by simpa using res _ _ hx f)⟩

/-- Representable sections written via F. -/
def repr (X : C) : base.RAb where
  val U := (F.obj U ⟶ F.obj X)
  res f x := F.map f ≫ x
  res_id _ := by simp
  res_comp _ _ _ := by simp
  addGroup _ := inferInstance
  res_add _ _ _ := by rw [Preadditive.comp_add]
  sheaf := sheaf _
  reduced := by
    intro U h
    change 𝟙 (show C from U) = 0 at h
    have e : 𝟙 (F.obj U) = 0 := by rw [← F.map_id, h, F.map_zero]
    exact ⟨fun x y => (IsZero.iff_id_eq_zero _ |>.mpr e).eq_of_src x y⟩

lemma repr_entropy (X : C) :
    (repr X).entropy = ENNReal.ofReal (value.realDim.δ X) := by
  refine le_antisymm (h_le ?_) ?_
  · intro U x _
    change (F.obj U ⟶ F.obj X) at x
    obtain ⟨f, rfl⟩ := F.map_surjective x
    refine le_trans (b := ENNReal.ofReal (value.realDim.δ U -
      value.realDim.δ ((Pointed.kit C).fiber f))) ?_ ?_
    · rw [← value.realDim.cost_silent_comp f]
      refine cost_mono fun g hg => ?_
      change g ≫ f = (0 : (_ : C) ⟶ X) at hg
      change F.map g ≫ F.map f = 0
      rw [← F.map_comp, hg, F.map_zero]
    · exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr (value.realDim.fiber f))
  · let x : repr X X := 𝟙 (F.obj X)
    refine le_trans ?_ (cost_le_h (x := x) _ trivial)
    rw [← value.realDim.cost_silent X]
    refine cost_mono fun g hg => ?_
    change F.map g ≫ 𝟙 _ = 0 at hg
    change g = (0 : (_ : C) ⟶ X)
    exact F.map_injective (by simpa using hg)

open Filter

def U : Ultrafilter ℕ := Ultrafilter.of atTop

def tests : Probe := value.tests U

instance : tests.Saturated := value.saturated U (Ultrafilter.of_le _)

def line : C := equiv.functor.obj (FGModuleCat.of ℚ ℚ)

def J : tests.RAb := RAb.star U 1 (fun _ => repr line)

lemma J_entropy : J.entropy = 1 := by
  have a : dim line = 1 :=
    ((forget₂ D (ModuleCat ℚ)).mapIso (equiv.unitIso.app _).symm
    ).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  have b : (repr line).entropy = 1 := by
    rw [repr_entropy]
    change ENNReal.ofReal (dim line : ℝ) = 1
    rw [a, Nat.cast_one, ENNReal.ofReal_one]
  unfold J tests
  rw [RAb.entropy_star]
  simp [b, Up.scale]
  exact tendsto_const_nhds.limUnder_eq

open Vol SharedCat

lemma J_mult (n : ℕ) (hn : n ≠ 0) : IsIso (n • 𝟙 J) := by
  have e (m : ℕ) :
      RAb.starMap U 1 (fun _ => m • 𝟙 (repr line)) =
        m • 𝟙 (RAb.star U 1 (fun _ => repr line)) := by
    induction m with
    | zero => simp
    | succ m ih => simp [succ_nsmul, ih]
  unfold J tests
  rw [← e]
  apply RAb.isIso_starMap
  refine Eventually.of_forall fun i => (RAb.isIso_iff _).mpr ?_
  intro X
  simp only [RAb.nsmul_apply, RAb.id_apply]
  change Function.Bijective (fun x : (F.obj X ⟶ F.obj line) => n • x)
  simp only [← Nat.cast_smul_eq_nsmul ℚ n]
  exact (DistribMulAction.toLinearEquiv ℚ _ (Units.mk0 (n : ℚ) (by exact_mod_cast hn))).bijective

lemma J_local : Frac.IsLocal none J := fun _ => J_mult _ (by simp)

lemma exists_J :
    ∃ A : QForm tests, QForm.entropy A = 1 ∧ Nonempty (A.generic ≅ J) := by
  have fin : LCFinite J := (show J.entropy ≠ ∞ by simp [J_entropy])
  obtain ⟨A, _, ⟨e⟩⟩ := QForm.exists_rank_zero J fin J_local
  exact ⟨A, (RAb.entropy_iso e).trans J_entropy, ⟨e⟩⟩

end Cancellation

namespace Cancellation

open scoped ZeroObject
open Filter Vol SharedCat ConeDet
open BSDSpec.Volumes (Bounded Signs)
open QForm.Defect

variable {P : Probe} [P.Saturated] (A : QForm P) (s : Finset ℤ)

def sprite : CochainComplex (QForm P) ℤ where
  X i := if i ∈ s then A else 0
  d _ _ := 0
  shape _ _ _ := rfl

def map : 0 ⟶ sprite A s := 0

def sprite_cohom (i) : (sprite A s).homology i ≅ if i ∈ s then A else 0 :=
  (ShortComplex.LeftHomologyData.ofZeros (S := (sprite A s).sc i) rfl rfl).homologyIso

lemma zero_term (i : ℤ) : IsZero ((0 : CochainComplex (QForm P) ℤ).X i) :=
  (eval _ _ i).map_isZero (Limits.isZero_zero _)

lemma inr_iso : IsIso (homotopyCofiber.inr (map A s)) := by
  have hi (i) : IsIso ((homotopyCofiber.inr (map A s)).f i) :=
    (ses_cone (map A s) i).isIso_f_iff.mpr (zero_term _)
  exact Hom.isIso_of_components _

def cone_cohom (i) :
    (homotopyCofiber (map A s)).homology i ≅ if i ∈ s then A else 0 :=
  have := inr_iso A s
  homologyMapIso (asIso (homotopyCofiber.inr (map A s))).symm i ≪≫ sprite_cohom A s i

def ε (i : ℤ) : ℝ := (-1)^i

lemma signs : Signs ε := by
  refine ⟨zpow_zero _, fun i => ⟨zpow_ne_zero _ (by simp), ?_⟩⟩
  simp [ε, zpow_add₀]

/-- A non-quasi-isomorphism of defect d, into zero-differential complex on s.
Source is the zero complex. -/
def Example (d : ℝ) : Prop :=
  (∀ v, LocalQuasi v (map A s)) ∧
  (¬ QuasiIso (map A s)) ∧
  (∃ (x : Family (0 : CochainComplex (QForm P) ℤ)) (y : Family (sprite A s)),
    BoundedModels x ∧ BoundedModels y) ∧
  ∀ x y, BoundedModels x → BoundedModels y →
    ∑' v, change ε v (map A s) x y = d

lemma example_of_entropy (h : QForm.entropy A = 1) (ne : s.Nonempty) :
    Example A s (∑ i ∈ s, ε i) := by
  have en (i) : QForm.entropy ((homotopyCofiber (map A s)).homology i) =
      if i ∈ s then 1 else 0 :=
    (QForm.entropy.iso' (cone_cohom A s i)).trans (by
      split
      · exact h
      · exact QForm.entropy.zero' (Limits.isZero_zero _))
  have hloc (v) : LocalQuasi v (map A s) := by
    refine (localQuasi_cone v).mpr fun i => (QForm.entropy_ne_top _).mp ?_
    rw [en]
    split <;> simp
  refine ⟨hloc, fun hf => ?_, ?_, fun x y hx hy => ?_⟩
  · obtain ⟨i, hi⟩ := ne
    have hz := (QForm.entropy_eq_zero _).mpr (quasi_iff_cone.mp hf i)
    simp [en, hi] at hz
  · have hz : Bounded (0 : CochainComplex (QForm P) ℤ) :=
      Eventually.of_forall zero_term
    have ha : Bounded (sprite A s) := by
      have e : ∀ᶠ i in cofinite, i ∉ s := by
        rw [eventually_cofinite]
        simp
      filter_upwards [e] with i hi
      simpa [sprite, hi] using Limits.isZero_zero (QForm P)
    obtain ⟨x, hx⟩ := exists_models hz
    obtain ⟨y, hy⟩ := exists_models ha
    exact ⟨x, y, hx, hy⟩
  · rw [(formula signs hx hy (hloc (.infinite default))).tsum_eq, alt, tsum_eq_sum (s := s)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [length, en, hi]
    · intro i hi
      simp [length, en, hi]

end Cancellation

open Cancellation Vol

theorem cancellation :
    ∃ A : QForm tests,
      QForm.entropy A = 1 ∧ Nonempty (A.generic ≅ J) ∧
      Example A {0} 1 ∧ Example A {0, 1} 0 := by
  obtain ⟨A, h, g⟩ := exists_J
  refine ⟨A, h, g, ?_, ?_⟩
  · simpa [ε] using example_of_entropy A {0} h (by simp)
  · simpa [ε] using example_of_entropy A {0, 1} h (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes
