module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Random
public import OAI.NumberTheory.BSD.C05.Grid.Split.Good
import OAI.NumberTheory.BSD.C05.Grid.Select.Growth
import OAI.NumberTheory.BSD.C04.Herm.Topology
import OAI.NumberTheory.BSD.C04.Face.Eff
import OAI.NumberTheory.BSD.C04.Face.Basis

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select
open ShaFiniteness Stage

variable {M : MarkAlg} {C : Stage} {k : C.Scalars Kalg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {P : Bool → OpenProb} {g : ∀ b, (P b).Ω → DWidth ι} {m : ℝ}
variable {d : ∀ b, (P b).Ω → GDiag M ι C}

variable (M k ι) in
/-- Volume facts used here. -/
structure Bounds : Prop where
  le {m : ℝ} {d : GDiag M ι C} : d.Grid k m → ∀ f W, d.vol f W ≤ m * f.cap W
  full {m : ℝ} {a : FDiag M ι C} : a.Grid k m → ∀ f, a.tiny.FullAt m f
  mono {m : ℝ} {d : GDiag M ι C} : d.Grid k m → Monotone (d.vol ⊥)
  deficit {m : ℝ} {d : GDiag M ι C} : d.Grid k m → Monotone (d.deficit m ⊥)
  tower (m : ℝ) (f : DFace ι) :
    ∃ (q : ℕ → DTest ι) (K : ℝ) (r : ℕ),
      (∀ (d : GDiag M ι C), d.Grid k m → ∀ W,
        Tendsto (fun n => (q n).vol d W) atTop (𝓝 (d.vol f W)) ∧
        ∀ n, (q n).vol d W ≤ K * (1 + ‖W‖) ^ r) ∧
      (∀ R, ∀ᶠ n in atTop, ∀ (d : GDiag M ι C), d.Grid k m →
        ∀ W, ‖W‖ ≤ R → d.vol f W ≤ (q n).vol d W)

namespace Calibrated
variable (hd : Calibrated k m P g d) (B : Bounds M k ι)
variable (hg : ∀ b, Continuous (g b)) (hp : ∀ b, (P b).AllPow (g b))
include hd B

lemma full (x) (f) : (d false x).FullAt m f := by
  obtain ⟨a,h,he⟩ := hd.lane x
  rw [← he]
  exact B.full h f

variable (f : DFace ι) (W : DWidth ι)
include hg hp

lemma volume : Compare P (fun b x => (d b x).vol f (W + g b x)) := by
  obtain ⟨q,K,r,h,-⟩ := B.tower m f
  refine Compare.dct (fun n => hd.compare (q n) W) (fun b => ?_)
    (fun b x => (h _ (hd.grid b x) _).1)
  exact ⟨_, (affinePow (hg b) (hp b) W (.id ℝ _) r).const_mul K, fun x n =>
    (abs_of_nonneg ((q n).vol_nonneg ..)).trans_le ((h _ (hd.grid b x) _).2 n)⟩

omit hp in
lemma deficit_lsc (b) :
    LowerSemicontinuous (fun x => (d b x).deficit m f (W + g b x)) := by
  obtain ⟨q,K,r,h,he⟩ := B.tower m f
  have hc : Continuous (fun x => W + g b x) := continuous_const.add (hg b)
  unfold Rep.deficit
  intro x c hlt
  obtain ⟨R,hR⟩ := exists_gt ‖W + g b x‖
  obtain ⟨n,hn,hx⟩ := ((he R).and
    (((h _ (hd.grid b x) _).1.const_sub _).eventually (lt_mem_nhds hlt))).exists
  have hq : Continuous
      (fun y => m * f.cap (W + g b y) - (q n).vol (d b y) (W + g b y)) :=
    (continuous_const.mul (f.continuous_capacity.comp hc)).sub (hd.continuous ..)
  filter_upwards [(hc.norm.tendsto x).eventually (ge_mem_nhds hR),
    (hq.tendsto x).eventually (lt_mem_nhds hx)] with y hy hy'
  exact hy'.trans_le (sub_le_sub_left (hn _ (hd.grid b y) _ hy) _)

lemma full_mean
    (eq : ∫ x, f.cap (W + g true x) ∂(P true).μ =
      ∫ x, f.cap (W + g false x) ∂(P false).μ) (x) :
    (d true x).deficit m f (W + g true x) = 0 := by
  have hn y : 0 ≤ (d true y).deficit m f (W + g true y) :=
    sub_nonneg.mpr (B.le (hd.grid true y) _ _)
  refine le_antisymm
    (((hd.deficit_lsc B hg f W true).isClosed_preimage 0).closure_subset ?_) (hn x)
  refine Measure.dense_of_ae (μ := (P true).μ) (p := fun y =>
    (d true y).deficit m f (W + g true y) ≤ 0) ?_ x
  obtain ⟨C,hC⟩ := f.capacity_bound
  have hc := affinePow (hg true) (hp true) W (.id ℝ _)
  have hi := (hc.integrable (f.continuous_capacity.comp
    (continuous_const.add (hg true))).aestronglyMeasurable (fun _ => hC _)).const_mul m
  have cmp := hd.volume B hg hp f W
  refine ((integral_eq_zero_iff_of_nonneg hn (hi.sub (cmp.integrable true))).mp
    (le_antisymm ?_ (integral_nonneg hn))).mono (fun y hy => hy.le)
  unfold Rep.deficit
  simp only [Function.comp_apply, Pi.add_apply] at hi
  rw [integral_sub hi (cmp.integrable true), integral_const_mul, eq, ← integral_const_mul]
  simpa only [fun y => (hd.full B y f (W + g false y)), sub_nonpos] using cmp.le
end Calibrated

/-! ### Orthogonal capacity comparisons -/

variable {a : Type} [Fintype a] {G : ∀ b, (P b).Ω → Sh a} {β K : ℝ}
open Matrix

private lemma push_eq {j : Type} [Fintype j] (A : Matrix j a ℝ) (x y : Herm a ℝ)
    (h : ∀ v ∈ Set.range (Aᵀ *ᵥ ·), x.quad v = y.quad v) :
    x.push A = y.push A := by
  apply le_antisymm <;> rw [← sub_nonneg, Herm.nonneg_iff_quad]
  all_goals
    intro v
    rw [Herm.quad_sub, Herm.quad_push, Herm.quad_push, conjTranspose_eq_transpose_of_trivial,
      h _ ⟨v, rfl⟩, sub_self]

private lemma restricted (law : ExactLaw P G β K)
    {j k : Type} [Fintype j] [Fintype k]
    (A : Matrix j a ℝ) (B : Matrix k a ℝ) (ho : A * Bᵀ = 0)
    {F : Sh a → ℝ} (hc : Continuous F)
    (he : ∀ x y, (x false).push A = (y false).push A →
      (x true).push B = (y true).push B → F x = F y) :
    ∫ x, F (G true x) ∂(P true).μ = ∫ x, F (G false x) ∂(P false).μ := by
  refine law.ortho (Bool.rec (Set.range (Aᵀ *ᵥ ·)) (Set.range (Bᵀ *ᵥ ·))) ?_ hc ?_
  · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    rw [dotProduct_mulVec, vecMul_mulVec, transpose_transpose, ho]; simp
  · exact fun x y h => he x y (push_eq _ _ _ (h false)) (push_eq _ _ _ (h true))

omit [∀ b, Finite (ι b)] in
private lemma lift_std (e : DEmb (DPair a a) ι) :
    DPairing.lift (DPairing.std a) e = (e false).M ℝ * ((e true).M ℝ)ᵀ := by
  classical
  unfold DPairing.lift
  calc
    _ = (e false).M ℝ * DPairing.std a * ((e true).M ℝ)ᵀ := by
      congr!
    _ = _ := by rw [DPairing.std_eq, Matrix.mul_one]

private lemma capLaw (law : ExactLaw P G β K) (i : DInc (DPair a a) ι)
    {f : DFace ι} (ho : f.Ortho (DPairing.pad (DPairing.std a) i))
    (W : DWidth ι) :
    ∫ x, f.cap (W + (toWidth (G true x)).pad i) ∂(P true).μ =
    ∫ x, f.cap (W + (toWidth (G false x)).pad i) ∂(P false).μ := by
  let := fun c => Fintype.ofFinite (ι c)
  refine restricted law ((f false).tangent ℝ * (i.toEmb false).M ℝ)
    ((f true).tangent ℝ * (i.toEmb true).M ℝ)
    (F := fun x => f.cap (W + (toWidth x).pad i)) ?_ ?_ ?_
  · rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (f false |>.tangent ℝ),
      ← lift_std]
    exact DFace.ortho_iff.mp ho
  · exact f.continuous_capacity.comp (continuous_const.add
      (((DWidth.padLin i).comp toWidth).continuous_of_finiteDimensional))
  · intro x y h₀ h₁
    rw [← DWidth.lift_pad, ← DWidth.lift_pad]
    unfold DFace.cap
    apply congrArg₂ (· * ·) <;> apply Face.cap_congr <;>
      rw [Pi.add_apply, Pi.add_apply, Face.eff_add, Face.eff_add,
        add_right_inj, DWidth.lift_apply, DWidth.lift_apply,
        Herm.lift, Herm.lift, Face.eff, Face.eff, Herm.push_push, Herm.push_push]
    · exact h₀
    · exact h₁

theorem cap_bot (W : DWidth ι) : (⊥ : DFace ι).cap W = W.delta :=
  congrArg₂ (· * ·) (Face.cap_bot (W false)) (Face.cap_bot (W true))

/-- Good grids almost surely on padded axes. -/
theorem Calibrated.ae_good (i : DInc (DPair a a) ι)
    (law : ExactLaw P G β K)
    (hd : Calibrated k 1 P (fun b x => (toWidth (G b x)).pad i) d)
    (B : Bounds M k ι) :
    ∀ᵐ x ∂(P true).μ, (d true x).Good k 1 (DPairing.pad (DPairing.std a) i) := by
  let e := ((DWidth.padLin i).comp toWidth).toContinuousLinearMap
  have hc b := e.continuous.comp (law.continuous b)
  have hp b := linearPow (law.continuous b) (law.allPow b) e
  have ho x f (hf : f.Ortho (DPairing.pad (DPairing.std a) i)) :
      (d true x).FullAt 1 f := by
    refine Rep.fullAt_iff_deficit.mpr (fun W => ?_)
    nth_rw 1 [← sub_add_cancel W ((toWidth (G true x)).pad i)]
    exact hd.full_mean B hc hp _ _ (capLaw law i hf _) x
  have grows : ∀ᵐ x ∂(P true).μ, (d true x).Grows 1 := by
    simp only [Rep.Grows, Rep.rvol, cap_bot]
    refine Growth.ae (fun _ => Herm.continuous_delta) hc hp ?_
      (fun b x => (d b x).vol ⊥) (hd.volume B hc hp ⊥) ?_ ?_ ?_
    · intro c W
      refine law.color c (f := fun x => (W + e x c).delta)
        (Herm.continuous_delta.comp (continuous_const.add
          ((continuous_apply c).comp e.continuous))) ?_
      intro x y h
      change (W + (toWidth x c).pad (i c)).delta = (W + (toWidth y c).pad (i c)).delta
      have : toWidth x c = toWidth y c := by cases c <;> exact h
      rw [this]
    · intro x U
      simpa only [cap_bot, one_mul] using hd.full B x ⊥ U
    · intro x U
      simpa only [cap_bot, one_mul] using B.le (hd.grid true x) ⊥ U
    · intro x U V h
      simpa only [Rep.deficit, cap_bot, one_mul] using B.deficit (hd.grid true x) h
  exact grows.mono fun x hx => ⟨hd.grid true x, ho x, hx⟩

end OAI.NumberTheory.BSD.C05.Select
