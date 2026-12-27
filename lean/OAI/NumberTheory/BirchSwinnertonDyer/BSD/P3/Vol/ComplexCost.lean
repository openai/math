module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


/-- Doubling, so that `complexify ⋙ forget = forget ⋙ twice`. -/
@[instance_reducible]
def twice (P : Probe.{u}) : P.RAb ⥤ P.RAb where
  obj X := X.prod X
  map f := prodMap f f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem twice_obj (X : P.RAb) : (twice P).obj X = X.prod X := rfl

@[simp] theorem twice_map {X Y : P.RAb} (f : X ⟶ Y) :
    (twice P).map f = prodMap f f := rfl

instance : (twice P).Additive where

instance : (twice P).Faithful where
  map_injective {X Y f g} h := by
    ext U x
    exact congrArg Prod.fst (RAb.congr_apply h (x,0))

def twiceAdjunction (P : Probe.{u}) : twice P ⊣ twice P where
  unit := {
    app := fun X => pair (pair (𝟙 X) 0) (pair 0 (𝟙 X))
    naturality := by intros; ext; simp }
  counit := {
    app := fun X => fst _ _ ≫ fst X X + snd _ _ ≫ snd X X
    naturality := by
      intro X Y f
      ext U x
      exact (f.app_add x.1.1 x.2.2).symm }
  left_triangle_components X := by
    ext U x
    exact Prod.ext (add_zero x.1) (zero_add x.2)
  right_triangle_components X := by
    ext U x
    exact Prod.ext (add_zero x.1) (zero_add x.2)

instance : (twice P).IsLeftAdjoint := (twiceAdjunction P).isLeftAdjoint
instance : (twice P).IsRightAdjoint := (twiceAdjunction P).isRightAdjoint

namespace Ban

variable {X Y Z : Ban ℝ P}

theorem complexify_comp_forget : complexify P ⋙ forget ℂ P = forget ℝ P ⋙ twice P := rfl

theorem exactPair_complex_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    ExactPair f.complex.hom g.complex.hom ↔ ExactPair f.hom g.hom :=
  exactPair_map_iff (twice P)

theorem ses_complex_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsSES f.complex.hom g.complex.hom ↔ IsSES f.hom g.hom :=
  isSES_map_iff (twice P)

variable [P.Saturated]

/-! ### Rank -/

@[simp] theorem rank_complex : X.complex.rank = 2 * X.rank := by
  rw [← real_rank, rank_iso X.complexIso, rank_prod, two_mul]

@[simp] theorem dim_complex : X.complex.dim = 2 * X.dim := by
  rw [← toReal_rank, rank_complex, ENNReal.toReal_mul, toReal_rank]
  simp

@[simp] theorem finite_complex_iff : X.complex.Finite ↔ X.Finite := by
  simp [finite_iff, two_mul]

theorem Finite.complex (hX : X.Finite) : X.complex.Finite :=
  finite_complex_iff.mpr hX

@[simp] theorem rk_complex (f : X ⟶ Y) : rk f.complex = 2 * rk f := by
  rw [← rk_real, ← rk_comp_iso _ Y.complexIso.hom, complex_cIso,
    rk_iso_comp, rk_prodMap, two_mul]

/-! ### Operator cost -/

@[simp] theorem ocost_complexIso_hom : ocost X.complexIso.hom 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  exact fun _ _ hx => X.complex_ball_le _ hx

@[simp] theorem ocost_complexIso_inv : ocost X.complexIso.inv (Real.log 2) = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_log (by norm_num)]
  intro U x hx
  rw [← mul_one (2:ℝ)]
  exact X.le_complex_ball _ hx

@[simp] theorem ocost_re : ocost X.re 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  exact fun _ _ hx => (X.complex_ball_le _ hx).1

@[simp] theorem ocost_im : ocost X.im 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  exact fun _ _ hx => (X.complex_ball_le _ hx).2

@[simp] theorem ocost_ofRe : ocost X.ofRe 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  exact fun _ _ hx => X.cBall_re.mpr hx

@[simp] theorem ocost_ofIm : ocost X.ofIm 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  exact fun _ _ hx => X.cBall_im.mpr hx

theorem ocost_mre (f : X.complex ⟶ Y.complex) (t : ℝ) :
    ocost (mre f) t ≤ ocost f t :=
  calc
    _ ≤ ocost (f.real ≫ Y.re) t := by simpa [mre_eq] using ocost_comp X.ofRe (f.real ≫ Y.re) 0 t
    _ ≤ _ := by simpa using ocost_comp f.real Y.re t 0

theorem ocost_mim (f : X.complex ⟶ Y.complex) (t : ℝ) :
    ocost (mim f) t ≤ ocost f t :=
  calc
    _ ≤ ocost (f.real ≫ Y.im) t := by simpa [mim_eq] using ocost_comp X.ofRe (f.real ≫ Y.im) 0 t
    _ ≤ _ := by simpa using ocost_comp f.real Y.im t 0

theorem ocost_le_complex (f : X ⟶ Y) (t : ℝ) :
    ocost f t ≤ ocost f.complex t := by
  simpa using ocost_mre f.complex t

theorem ocost_complex (f : X ⟶ Y) (t : ℝ) :
    ocost f.complex (t + Real.log 2) ≤ 2 * ocost f t := by
  have e : f.complex.real = (X.complexIso.hom ≫ prodMap f f) ≫ Y.complexIso.inv := rfl
  rw [← ocost_real, e]
  refine (ocost_comp _ _ _ _).trans ?_
  simpa [two_mul, ocost_prodMap] using ocost_comp X.complexIso.hom (prodMap f f) 0 t

theorem twice_ocost_le_complex (f : X ⟶ Y) (t : ℝ) :
    2 * ocost f (t + Real.log 2) ≤ ocost f.complex t := by
  have e : prodMap f f = X.complexIso.inv ≫ f.complex.real ≫ Y.complexIso.hom := rfl
  rw [two_mul, ← ocost_prodMap, e, add_comm]
  refine (ocost_comp _ _ _ _).trans ?_
  simpa using ocost_comp f.complex.real Y.complexIso.hom t 0

@[simp] theorem ocost_complex_zero_iff (f : X ⟶ Y) (t : ℝ) :
    ocost f.complex t = 0 ↔ ocost f t = 0 := by
  refine ⟨fun h => bot_unique ((ocost_le_complex f t).trans_eq h), ?_⟩
  simp only [ocost_eq_zero_iff_forall, complex_ball]
  intro h U x hx a ha
  rw [← Hom.apply_scalar]
  exact h _ (hx a ha)

/-! ### Continuity -/

variable {ι : Type*} {l : Filter ι}

theorem tendsto_real_iff {S T : Ban 𝕜 P} {F : ι → (S ⟶ T)} {f : S ⟶ T} :
    Tendsto (fun i => (F i).real) l (𝓝 f.real) ↔ Tendsto F l (𝓝 f) := by
  simp only [tendsto_iff_ocost, ← sub_real, ocost_real]

theorem continuous_real {S T : Ban 𝕜 P} : Continuous (fun f : S ⟶ T => f.real) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_real_iff.mpr tendsto_id

theorem continuous_mre : Continuous (fun f : X.complex ⟶ Y.complex => mre f) :=
  continuous_cost_comp continuous_const (continuous_cost_comp continuous_real continuous_const)
theorem continuous_mim : Continuous (fun f : X.complex ⟶ Y.complex => mim f) :=
  continuous_cost_comp continuous_const (continuous_cost_comp continuous_real continuous_const)

omit [P.Saturated] in
theorem complex_real_eq (f : X ⟶ Y) :
    f.complex.real = X.re ≫ f ≫ Y.ofRe + X.im ≫ f ≫ Y.ofIm := by
  apply complex_ext <;> simp

theorem tendsto_complex_iff {F : ι → (X ⟶ Y)} {f : X ⟶ Y} :
    Tendsto (fun i => (F i).complex) l (𝓝 f.complex) ↔ Tendsto F l (𝓝 f) := by
  constructor
  · intro h
    simpa [Function.comp_def] using (continuous_mre.tendsto _).comp h
  · intro h
    rw [← tendsto_real_iff]
    simp only [complex_real_eq]
    apply Tendsto.add <;>
      exact tendsto_cost_comp tendsto_const_nhds (tendsto_cost_comp h tendsto_const_nhds)

theorem continuous_complex : Continuous (fun f : X ⟶ Y => f.complex) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_complex_iff.mpr tendsto_id

theorem tendsto_mre_mim_iff {F : ι → (X.complex ⟶ Y.complex)} {f : X.complex ⟶ Y.complex} :
    Tendsto F l (𝓝 f) ↔ Tendsto (fun i => mre (F i)) l (𝓝 (mre f)) ∧
      Tendsto (fun i => mim (F i)) l (𝓝 (mim f)) := by
  constructor
  · exact fun h => ⟨(continuous_mre.tendsto _).comp h, (continuous_mim.tendsto _).comp h⟩
  · rintro ⟨hr, hi⟩
    simpa only [mre_add_I_mim] using
      (tendsto_complex_iff.mpr hr).add ((tendsto_complex_iff.mpr hi).const_smul Complex.I)

/-! ### Weights -/

end Ban

namespace ScaledWeight

variable {ι : Type*} {Q : ι → Probe.{u}} [∀ i, (Q i).Saturated]
variable {u T w : ι → ℝ}

theorem real_iff {X Y : ∀ i, Ban 𝕜 (Q i)} {F : ∀ i, X i ⟶ Y i} :
    ScaledWeight u T w (fun i => (F i).real) ↔ ScaledWeight u T w F := by
  simp [ScaledWeight]

variable {X Y : ∀ i, Ban ℝ (Q i)}
    {F : ∀ i, X i ⟶ Y i} {G : ∀ i, (X i).complex ⟶ (Y i).complex}

theorem mre (h : ScaledWeight u T w G) :
    ScaledWeight u T w (fun i => Ban.mre (G i)) :=
  h.of_ocost_le fun _ => Ban.ocost_mre _

theorem mim (h : ScaledWeight u T w G) :
    ScaledWeight u T w (fun i => Ban.mim (G i)) :=
  h.of_ocost_le fun _ => Ban.ocost_mim _

theorem complex (h : ScaledWeight u T w F) :
    ScaledWeight u T w (fun i => (F i).complex) := by
  rw [← real_iff]
  simp only [Ban.complex_real_eq]
  have h1 : ScaledWeight u T (fun _ => 0) (fun i => (X i).re) := of_ocost_zero (by simp)
  have h2 : ScaledWeight u T (fun _ => 0) (fun i => (X i).im) := of_ocost_zero (by simp)
  have h3 : ScaledWeight u T (fun _ => 0) (fun i => (Y i).ofRe) := of_ocost_zero (by simp)
  have h4 : ScaledWeight u T (fun _ => 0) (fun i => (Y i).ofIm) := of_ocost_zero (by simp)
  simpa using (h1.comp (h.comp h3)).add (h2.comp (h.comp h4))

theorem complex_iff : ScaledWeight u T w (fun i => (F i).complex) ↔ ScaledWeight u T w F :=
  ⟨fun h => h.of_ocost_le fun _ => Ban.ocost_le_complex _, complex⟩

theorem mre_mim_iff :
    ScaledWeight u T w G ↔ ScaledWeight u T w (fun i => Ban.mre (G i)) ∧
      ScaledWeight u T w (fun i => Ban.mim (G i)) := by
  refine ⟨fun h => ⟨h.mre, h.mim⟩, ?_⟩
  rintro ⟨hr, hi⟩
  suffices h : ScaledWeight u T w (fun i => Complex.I • (Ban.mim (G i)).complex) from
    (hr.complex.add h).congr fun _ => Ban.mre_add_I_mim _
  exact hi.complex.of_ocost_le fun _ _ => ocost_smul _ _ (by simp)

end ScaledWeight

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
