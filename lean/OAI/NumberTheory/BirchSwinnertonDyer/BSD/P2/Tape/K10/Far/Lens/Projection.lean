module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic

/-!
# Projection

Single probe estimates. Projection with compatible local penalties.
We adapt the argument for a single ordinary penalty.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles

variable {A : Arith} {X : A.C}

namespace Lens
variable {T : Tape A} {w : ℝ} {z : TimeAxis} (q : Lens T w z)

abbrev shield (X : A.C) := cylL q.k X

abbrev arrow (X : A.C) : T.obj w ⊗ X ⟶ q.glass ⊗ X := H.faceπ q.k ▷ X

abbrev proj (Y : Cut (T.obj w ⊗ X)) := pushCut (q.arrow X) Y

abbrev pull (V : Cut (q.glass ⊗ X)) := pullCut (q.arrow X) V

/-- Compatible local penalties on the tape and quotient.
Lowering a cut of the shield costs no extra. -/
structure Pair (X : A.C) where
  source : Fees (T.obj w ⊗ X)
  dest : Fees (q.glass ⊗ X)
  bot : dest.due ⊥ = 0
  depth_eq : source.depth = dest.depth
  compat {V} : Rational V → source.due (q.pull V) = dest.due V

instance : Zero (q.Pair X) where
  zero := ⟨0,0,rfl,rfl,fun _ => rfl⟩

def Pair.plus {q : Lens T w z} (p r : q.Pair X) (h : p.dest.depth.Coprm r.dest.depth) :
    q.Pair X :=
  ⟨p.source.plus r.source (by rwa [p.depth_eq, r.depth_eq]), p.dest.plus r.dest h,
    by simp [Fees.plus,p.bot,r.bot], congrArg₂ (· + ·) p.depth_eq r.depth_eq,
    fun hv => congrArg₂ (· + ·) (p.compat hv) (r.compat hv)⟩

lemma shield_rat (X : A.C) : Rational (q.shield X) :=
  q.k_rat.tensor (rational_top X)

lemma pull_bot (X : A.C) : q.pull ⊥ = q.shield X := by
  rw [pull, ← bot_tensorCut _ (⊤ : Cut X), arrow, pullCut_whiskerRight,
      q.k_rat.pull_faceπ_bot]
  rfl

lemma pull_proj (Y : Cut (T.obj w ⊗ X)) :
    q.pull (q.proj Y) = q.shield X ⊔ Y := by
  rw [pull, proj, pullCut_pushCut, ← q.pull_bot]

lemma pull_cyl (x : Cut X) :
    q.pull (cylR _ x) = box q.k x := by
  have e : q.proj (cylR _ x) = cylR _ x := by
    rw [proj, arrow, cylR, cylR, pushCut_whiskerRight, pushCut_top_of_epi]
  rw [← e, pull_proj]
  rfl

lemma dist_box (x : Cut X) (Y : Cut (T.obj w ⊗ X)) :
    dist (box q.k x) (q.shield X ⊔ Y) ≤ dist (cylR _ x) (q.proj Y) := by
  rw [← q.pull_cyl, ← q.pull_proj]
  exact dist_pullCut_le ..

variable [Shifts A] [T.Good] [H.Good A]

def single [Bundle X] (d : Depth A) {x : Cut X} (hx : Visible x) : q.Pair X where
  source := Fees.single d (box q.k x)
  dest := Fees.single d (cylR _ x)
  bot := by simp [Fees.single, d.sp_eq (rational_bot _), Depth.spec_bot]
  depth_eq := rfl
  compat {V} hv := by
    simp only [Fees.single]
    rw [← q.pull_cyl]
    exact d.fee_pull _ hv.visible (((rational_top _).visible).tensor hx)

lemma projected [Neutral X] (p : q.Pair X) {Y : Cut (T.obj w ⊗ X)} (hy : Rational Y) :
    cutDeg Y - p.source.due Y + q.ξ * size (Y ⊓ q.shield X) ≤
      cutDeg (q.proj Y) - p.dest.due (q.proj Y) := by
  have vp (V : Cut (q.glass ⊗ X)) (hv : Rational V) :
      cutDeg (q.pull V) - p.source.due (q.pull V) =
        cutDeg V - p.dest.due V + deg (Limits.kernel (q.arrow X)) := by
    rw [p.compat hv, pull, hv.cutDeg_pull_epi]
    abel
  have c := p.source.super hy (q.shield_rat X)
  have k := vp ⊥ (rational_bot _)
  rw [q.pull_bot, p.bot, cutDeg_bot] at k
  rw [k, sup_comm, ← q.pull_proj Y, vp _ (hy.push _)] at c
  have sl := kernel_chi_cyl T w q.lsc (hy.inf (q.shield_rat X)) inf_le_right
  rw [cutChi] at sl
  linarith only [sl,c,p.source.nonneg (Y ⊓ q.shield X)]


/-- Good probe constants. -/
structure Sharp (X : A.C) (ε : ℝ) : Prop where
  tiny : q.m * mass X + |1 - q.ξ / q.m / z.R| * (w * mass X) ≤ ε
  err : deviation q.glass (z.R*w) / z.R * mass X ≤ q.m * ε
  small : q.m ≤ 1

variable (T w z) in
lemma sharp (X : A.C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in deep T w z, q.Sharp X ε := by
  obtain ⟨F⟩ := (inferInstance : Nonempty Level)
  have a := (tendsto_m T w z F).mono_left (deeper F)
  have b := (ratio T w z F).mono_left (deeper F)
  have c := (deviation_lim T w z F).mono_left (deeper F)
  have h := (a.mul_const (mass X)).add
    (((b.div_const z.R).const_sub 1).abs.mul_const (w * mass X))
  have d := (c.div_const z.R).mul_const (mass X)
  simp only [div_self z.R_pos.ne', sub_self, abs_zero, zero_mul, add_zero] at h
  simp only [zero_div, zero_mul] at d
  filter_upwards [h.eventually (ge_mem_nhds he), d.eventually (ge_mem_nhds he),
    a.eventually (ge_mem_nhds zero_lt_one)] with q t e s
  refine ⟨t, ?_, s⟩
  rw [mul_comm q.m, ← div_le_iff₀ q.pos, mul_div_right_comm, div_right_comm]
  exact e

variable {q} in
lemma Sharp.chi [Neutral X] {ε : ℝ} (hs : q.Sharp X ε) (p : q.Pair X)
    {Y : Cut (T.obj w ⊗ X)} (hy : Rational Y) :
    (cutDeg Y - p.source.due Y) / z.R + q.m * (size Y - ε) ≤
      (cutDeg (q.proj Y) - p.dest.due (q.proj Y)) / z.R := by
  let U := Y ⊓ q.shield X
  have h := size_cut_le (q.proj Y)
  rw [mass_tensor, q.glass_mass, proj, size_pushCut, ← pull, q.pull_bot] at h
  have s := size_cut_le U
  rw [mass_tensor, q.mass_obj] at s
  have l : size Y - ε ≤ q.ξ / q.m / z.R * size U := by
    linarith only [h,hs.tiny,mul_le_mul (le_abs_self (1 - q.ξ / q.m / z.R)) s
      (size_nonneg U) (abs_nonneg _)]
  rw [le_div_iff₀ z.R_pos, add_mul, div_mul_cancel₀ _ z.R_pos.ne']
  refine le_trans (add_le_add le_rfl ?_) (q.projected p hy)
  have := q.pos
  have := z.R_pos
  field_simp at l
  rw [mul_comm q.m]
  exact l

end Lens
end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
