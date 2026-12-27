module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortBeacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Eval

/-!
# Clock dials
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Vol

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Topology

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {A B : C} {f g : Series A B}

/-- Drop constant coefficient. -/
def Formal.peel (f : Series A B) : Series A B := fun n => f (n+1)

lemma EWeight.peel {I : Type*} {u w : I → ℝ} {X Y : I → C}
    {F : ∀ i, Series (X i) (Y i)} (h : EWeight u w F) :
    EWeight u w (fun i => Formal.peel (F i)) := by
  intro c
  refine ((h.coeffs |c| |>.reindex (fun i : I × ℕ => (i.1,i.2+1))).mono ?_).of_le ?_
  · exact (Poly.refl _).of_le' fun i => le_add_of_nonneg_right (ell_nonneg _)
  intro i
  push_cast
  gcongr
  · exact le_abs_self _
  · linarith

lemma IsEntire.peel (h : IsEntire f) : IsEntire (Formal.peel f) :=
  (h.eWeight (fun _ => 0)).peel.isEntire ()

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

lemma IsEntire.eval_peel (h : IsEntire f) (z : 𝕜) :
    z • Formal.eval (Formal.peel f) z = Formal.eval f z - f 0 := by
  have h₁ := (h.peel.hasSum_eval z).const_smul z
  refine h₁.unique ?_
  simp only [Formal.peel, ← mul_smul, ← pow_succ']
  rw [hasSum_nat_add_iff (f := fun n => z^n • f n)]
  simpa using h.hasSum_eval z

private lemma peel_zero (hf : IsEntire f) (hg : IsEntire g)
    (h : ∀ z : 𝕜, z ≠ 0 → Formal.eval f z = Formal.eval g z) :
    f 0 = g 0 := by
  rw [← Formal.eval_zero (𝕜 := 𝕜) f, ← Formal.eval_zero (𝕜 := 𝕜) g]
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf.continuous_eval.tendsto _).mono_left nhdsWithin_le_nhds)
    ((hg.continuous_eval.tendsto _).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := {0}ᶜ) h)
lemma IsEntire.ext_eval (hf : IsEntire f) (hg : IsEntire g)
    (he : ∀ z : 𝕜, Formal.eval f z = Formal.eval g z) : f = g := by
  have h : ∀ z : 𝕜, z ≠ 0 → Formal.eval f z = Formal.eval g z := fun z _ => he z
  clear he
  funext n
  induction n generalizing f g with
  | zero => exact peel_zero hf hg h
  | succ n ih =>
    refine ih hf.peel hg.peel ?_
    intro z hz
    rw [← smul_right_inj hz, hf.eval_peel, hg.eval_peel, h z hz, peel_zero hf hg h]

end BSD.P3.Vol

namespace BSD.Depth

open CategoryTheory P3.Vol
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

lemma EntCat.ext_eval {X Y : EntCat C} {f g : X ⟶ Y}
    (h : ∀ z : 𝕜, (EntCat.eval z).map f = (EntCat.eval z).map g) :
    f = g := by
  apply MatSystem.hom_ext
  ext y x : 1
  exact (f.entireEntries y x).ext_eval (g.entireEntries y x)
    fun z : 𝕜 => congrArg (fun a => a.mat y x) (h z)

lemma DWt.eval_sub_head {I : Type*} {u w : I → ℝ} {l : I → Label}
    {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}
    (h : EWt u l w F) {z : I → 𝕜} {R : ℝ} (hz : ∀ i, ‖z i‖ ≤ R)
    {e : I → ℝ} (he : ∀ i, ‖z i‖ ≤ Real.exp (e i)) :
    PWt u l (fun i => w i + e i) (fun i => (F i).eval (z i) - (F i).head) := by
  have k : EWt u l w (fun i => Mat.of fun y x => Formal.peel (F i y x)) :=
    ⟨h.source, h.target, h.regular, h.entries.eweight.peel⟩
  refine (((k.eval_bounded hz).smul he).of_le (fun i => by linarith)).congr fun i => ?_
  ext y x : 1
  exact (h.entireEntries i y x).eval_peel _

end BSD.Depth

namespace BSD.Depth.Clock

open CategoryTheory P3.Vol P4.OpenPort

variable {P : Probe} [P.Saturated] {X Y : PropCat (Ban ℝ P)}
variable (x : Clock X)

local notation "C" => Ban ℂ P
local notation "H" => PropCat.complexify P

/-- Laplace twist by the clock evaluated at a complex point. -/
def wheel (z : ℂ) : (H).obj X ⟶ (H).obj X :=
  (EntCat.eval z).map ((beam P).map x.exp)

private abbrev timeC : End ((H).obj X) := (H).map x.time

private abbrev W : (EntCat.static C).obj ((H).obj X) ⟶ (EntCat.static C).obj ((H).obj X) :=
  (beam P).map x.exp

private lemma series_W :
    (EntCat.forget C).map x.W = Formal.Exp x.timeC := by
  change (Formal.map (H)).map (PMCat.series x.exp) = _
  rw [series_exp, Formal.map_Exp]

private lemma series_center (z : ℂ) :
    (EntCat.forget C).map ((EntCat.center 0 z).map x.W) =
      Formal.Exp (z • x.timeC) := by
  funext n
  have h : (EntCat.forget C).map ((EntCat.center 0 z).map x.W) n =
      z^n • ((EntCat.forget C).map x.W n) := by
    apply MatSystem.hom_ext
    ext y k : 1
    exact Formal.center_zero_apply (x.W.mat y k) z n
  rw [h, series_W]
  change _ • (Formal.Exp _ n : End ((H).obj X)) = Formal.Exp _ n
  rw [Formal.Exp_apply, Formal.Exp_apply, smul_pow]
  -- scalars commute through identity
  generalize z^n = c
  generalize (-1 : ℝ)^n / n.factorial = d
  generalize x.timeC ^ n = f
  calc
    c • d • f = c • ((d • (1 : End ((H).obj X))) * f) := by rw [smul_mul_assoc, one_mul]
    _ = d • c • f := by rw [← mul_smul_comm, smul_mul_assoc, one_mul]

private lemma center_add (z w : ℂ) :
    (EntCat.center 0 (z+w)).map x.W =
      (EntCat.center 0 z).map x.W ≫ (EntCat.center 0 w).map x.W := by
  apply (EntCat.forget C).map_injective
  rw [Functor.map_comp, series_center, series_center, series_center,
    add_comm, add_smul, Formal.Exp_add]
  · rfl
  exact ((Commute.refl x.timeC).smul_left _).smul_right _

lemma wheel_add (z w : ℂ) : x.wheel (z+w) = x.wheel z ≫ x.wheel w := by
  have h := congrArg (EntCat.eval (1:ℂ)).map (x.center_add z w)
  rw [Functor.map_comp] at h
  rw [EntCat.eval_center, EntCat.eval_center, EntCat.eval_center,
    mul_one,mul_one,mul_one,zero_add,zero_add,zero_add] at h
  exact h

private lemma series_const (r : ℝ) :
    (EntCat.forget C).map (const X r).W =
      Formal.time ((H).obj X) r := by
  have hc : (const X r).timeC = r • 1 := by
    unfold timeC
    rw [time_const]
    change (H).map (r • 𝟙 X) = _
    rw [Functor.map_smul, (H).map_id]; rfl
  rw [series_W, hc]
  exact Formal.Exp_smul_one _

lemma wheel_const (r : ℝ) (z : ℂ) :
    (const X r).wheel z = Complex.exp (-r*z) • 𝟙 _ := by
  apply MatSystem.hom_ext
  ext y k : 1
  change Formal.eval ((const X r).W.mat y k) z =
    Complex.exp (-r*z) • (Mat.id ((H).obj X).seq y k)
  rw [← Formal.eval_atom]
  congr 2
  funext n
  exact congrArg (fun f => f.mat y k) (congrFun (series_const r) n)

lemma wheel_zero : x.wheel 0 = 𝟙 _ := by
  have h : IsIso (x.wheel 0) :=
    show IsIso ((EntCat.eval (0:ℂ)).map ((beam P).map x.exp)) from inferInstance
  rw [← cancel_epi (x.wheel 0), ← wheel_add, zero_add, Category.comp_id]

lemma wheel_static (f : X ⟶ Y) (z : ℂ) :
    (EntCat.eval z).map ((beam P).map ((PMCat.static _).map f)) = (H).map f := by
  rw [beam_static]
  exact EntCat.eval_static z ((H).map f)

lemma wheel_square (y : Clock Y) {f : X ⟶ Y} (hxy : x.face = y.face)
    (hf : ∀ n, x.bits.bit n ≫ f = f ≫ y.bits.bit n) (z : ℂ) :
    x.wheel z ≫ (H).map f = (H).map f ≫ y.wheel z := by
  have h := congrArg (fun g => (EntCat.eval z).map ((beam P).map g))
    (x.exp_square y hxy hf)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, wheel_static] at h
  exact h

lemma Carries.wheel {x : Clock X} {f : X ⟶ Y} {y v : Clock Y} {c : ℝ}
    (h : x.Carries f y v c) (hc : y.Sync v) (z : ℂ) :
    x.wheel z ≫ (H).map f ≫ v.wheel z =
      (H).map f ≫ y.wheel z ≫ (const Y c).wheel z := by
  have h := congrArg (fun g => (EntCat.eval z).map ((beam P).map g))
    (h.exp hc)
  iterate 8 rw [Functor.map_comp] at h
  rw [wheel_static] at h
  exact h


lemma wheel_scale (y : Clock X) (r : ℝ) (h : x.time = r • y.time) (z : ℂ) :
    x.wheel z = y.wheel (r*z) := by
  have hc : x.timeC = (r:ℂ) • y.timeC := by
    unfold timeC
    rw [h]
    change (H).map (r • y.time.asHom) = (r:ℂ) • (H).map y.time.asHom
    rw [Functor.map_smul, Complex.coe_smul]
  have e : x.W = (EntCat.center 0 (r:ℂ)).map y.W := by
    apply (EntCat.forget C).map_injective
    rw [series_W, series_center, hc]
  change (EntCat.eval z).map x.W = _
  rw [e, EntCat.eval_center, zero_add]
  rfl

lemma center_exp (z : ℂ) :
    (EntCat.center z 1).map ((beam P).map x.exp) =
      (beam P).map x.exp ≫ (EntCat.static C).map (x.wheel z) := by
  change (EntCat.center z 1).map x.W = x.W ≫ _
  refine EntCat.ext_eval fun w : ℂ => ?_
  rw [Functor.map_comp, EntCat.eval_static, EntCat.eval_center, one_mul, add_comm]
  exact x.wheel_add w z

end BSD.Depth.Clock

end OAI.NumberTheory.BirchSwinnertonDyer
