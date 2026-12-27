module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Lens.Mask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.OrCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

open Limits

variable {X Y : A.C}

private lemma inject (i : X ⟶ Y) [Mono i] (sat : Saturated (imageSubobject i))
    {P : Cut X} (h : Rational P) (ξ) :
    cutChi (pushCut i P) ξ = cutChi P ξ := by
  rw [cutChi, h.cutDeg_push_mono i sat, size_pushCut_mono]
  rfl

private lemma restrict (i : X ⟶ Y) [Mono i] (sat : Saturated (imageSubobject i))
    (V : Cut Y) (ξ) :
    Hcut (pullCut i V) ξ = Hcut (pushCut i ⊤ ⊓ V) ξ := by
  apply le_antisymm
  · refine Hcut_le fun P h le => ?_
    rw [← inject i sat h]
    exact (h.push i).le_Hcut (by rw [← pushCut_pullCut]; exact pushCut_mono i le) _
  · refine Hcut_le fun P h le => ?_
    have k := (h.pull i).le_Hcut (pullCut_mono i (le.trans inf_le_right)) ξ
    rwa [← inject i sat (h.pull i), pushCut_pullCut,
      inf_eq_right.mpr (le.trans inf_le_left)] at k

private lemma modulo [Bundle Y] (π : X ⟶ Y) [Epi π] (ξ)
    (ker : ∀ P, Rational P → P ≤ pullCut π ⊥ → cutChi P ξ ≤ 0) (V : Cut Y) :
    Hcut (pullCut π V) ξ ≤ Hcut V ξ ∧
    Hcut V ξ ≤ Hcut (pullCut π V) ξ - cutChi (pullCut π ⊥) ξ := by
  have k := (rational_bot _).pull π
  have e {Q} (h : Rational Q) :
      cutChi (pullCut π Q) ξ = cutChi Q ξ + cutChi (pullCut π ⊥) ξ := by
    unfold cutChi
    rw [h.cutDeg_pull_epi,(rational_bot _).cutDeg_pull_epi,cutDeg_bot,
      size_pullCut_epi,size_pullCut_epi,size_bot]
    ring
  constructor
  · refine Hcut_le fun P h le =>
      le_trans ?_ ((h.push π).le_Hcut (pushCut_le_iff.mpr le) _)
    have c := k.supermodular h
    have s := size_inf_add_size_sup (pullCut π ⊥) P
    have z := ker _ (k.inf h) inf_le_left
    rw [← pullCut_pushCut] at c s
    have d := e (h.push π)
    unfold cutChi at *
    linear_combination c + ξ*(-s) + d + z
  · exact Hcut_le fun P h le => le_sub_iff_add_le.mpr (by
      rw [← e h]
      exact (h.pull π).le_Hcut (pullCut_mono π le) ξ)

private lemma test_square [Shifts A] [H.Good A] [Bundle X] [Bundle Y]
    {B K : Cut X} {M : Cut Y} (V : Cut Y)
    (hb : Rational B) (hk : Rational K) (hm : Rational M) (w ξ : ℝ)
    (nonpos : ∀ P, Rational P → P ≤ cylL K Y → cutChi P ξ ≤ 0) :
    let S := cutGrade (B ⊓ K) B
    |Hcut ((B ⊗ₖ M) ⊓ box K V) ξ - mass S * Hcut (M ⊓ V) (w+ξ)| ≤
      deviation S w * mass Y - cutChi ((B ⊓ K) ⊗ₖ M) ξ := by
  let D := B ⊓ K
  let i := (sat B).arrow
  let j := (sat M).arrow
  let π := (sat D).gradeπ (sat B)
  let S := cutGrade D B
  have hd := hb.inf hk
  have satij : Saturated (imageSubobject (i ⊗ₘ j)) := by
    simpa only [Subobject.tensor_def] using hb.saturated.tensor hm.saturated
  have satj : Saturated (imageSubobject j) := by
    simpa [j,imageSubobject_mono] using hm.saturated
  have topi : pushCut i ⊤ = B := (pushCut_arrow_top _).trans hb.liftCut_sat
  have topj : pushCut j ⊤ = M := (pushCut_arrow_top _).trans hm.liftCut_sat
  have low : pullCut π ⊥ = pullCut i K := by
    calc
      _ = pullCut i D := by
        rw [← pullCut_bot_of_mono ((sat D).gradeι (sat B)), ← pullCut_comp,
          Subobject.gradeπ_gradeι,pullCut_comp,pullCut_proj_bot,hd.liftCut_sat]
      _ = pullCut i K := by
        have k : pullCut i B = ⊤ := by rw [congrArg (pullCut i) topi.symm,pullCut_pushCut,sup_top_eq]
        rw [pullCut_inf,k,top_inf_eq]
  let J := Subobject.underlying.obj (sat M)
  have : Bundle ((sat D).grade (sat B)) := hd.bundle_cutGrade _
  have proj :
      pullCut (π ⊗ₘ 𝟙 J) (cylR S (pullCut j V)) =
        pullCut (i ⊗ₘ j) (box K V) := by
    rw [show cylR S (pullCut j V) = orCut ⊥ (pullCut j V) by simp [orCut,cylR]]
    change _ = pullCut _ (orCut _ _)
    rw [pullCut_orCut,pullCut_orCut,pullCut_id,low]
  have ker : pushCut (i ⊗ₘ j) (pullCut (π ⊗ₘ 𝟙 J) ⊥) = D ⊗ₖ M := by
    rw [pullCut_tensor_bot,pullCut_id,tensorCut_bot,sup_bot_eq,low,
      pushCut_tensor,topj,pushCut_pullCut,topi]
  have h := modulo (π ⊗ₘ 𝟙 J) ξ (by
    intro P r le
    rw [← inject _ satij r]
    refine nonpos _ (r.push _) ((pushCut_mono _ le).trans ?_)
    rw [ker]; exact tensorCut_mono inf_le_right le_top)
    (cylR S (pullCut j V))
  have top : pushCut (i ⊗ₘ j) ⊤ = B ⊗ₖ M :=
    (congrArg _ (tensorCut_top_top _ _).symm).trans (by rw [pushCut_tensor,topi,topj])
  rw [← inject _ satij ((rational_bot _).pull _),ker,proj,restrict _ satij,top] at h
  have jle : mass J ≤ mass Y := by
    simpa only [size_pushCut_mono,size_cut_top] using size_cut_le (pushCut j ⊤)
  have : Bundle S := hd.bundle_cutGrade _
  have g := cap_lift_bound S (pullCut j V) w ξ
  rw [restrict j satj,topj] at g
  dsimp only
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2,(abs_le.mp (g.trans
    (mul_le_mul_of_nonneg_left jle (deviation_nonneg _ _))))]

namespace Lens
variable [Shifts A] [H.Good A] [Neutral X] {T : Tape A} [T.Good]
variable {F : Level} {a : ℝ}

private lemma estimate (q : Lens T a 1)
    {B : Cut (T.obj a)} {M : Cut X} (hb : Rational B) (hm : Rational M)
    (ms : mass (cutGrade (B ⊓ q.k) B) = q.m) (w : ℝ) (V : Cut X) :
    |Hcut ((B ⊗ₖ M) ⊓ box q.k V) q.ξ / q.m - Hcut (M ⊓ V) w| ≤
      (deviation (cutGrade (B ⊓ q.k) B) w - cutChi (B ⊓ q.k) q.ξ) / q.m * mass X -
        mass (T.obj a) * (cutDeg M / q.m) + q.ξ * mass X := by
  have e := test_square V hb q.k_rat hm w q.ξ (fun _ => kernel_chi_cyl T a q.lsc)
  dsimp only at e
  rw [ms] at e
  refine (abs_sub_le _ (Hcut (M ⊓ V) (w+q.ξ)) _).trans (add_le_add ?_ ?_)
  · rw [div_sub' q.pos.ne', abs_div, abs_of_pos q.pos, div_mul_eq_mul_div, ← mul_div_assoc, ← sub_div]
    refine div_le_div_of_nonneg_right (e.trans ?_) q.pos.le
    have r := hb.inf q.k_rat
    have h := kernel_chi T a q.lsc r inf_le_right
    unfold cutChi at h ⊢
    rw [r.cutDeg_tensor hm,size_tensorCut]
    linarith only [mul_le_mul_of_nonpos_left (size_cut_le M) h,
      mul_le_mul_of_nonpos_right (size_cut_le (B ⊓ q.k)) (cutDeg_nonpos M)]
  · rw [← plain_cap, ← plain_cap]
    have k := (offer 1 []).value_bounds (Arena.cap (M ⊓ V)) w
      q.ξpos.le
    rw [abs_of_nonneg k.1]; exact k.2

lemma single_limit {p : Profile} (h : p.Lsc) (l : p.AtLevel F)
    (fr : Free (block T a p)) (ha : p.mu < a)
    {M : ℝ → Cut X} (hm : Free M) (V : Cut X) :
    Tendsto (fun i => Hcut ((block T a p i.2 ⊗ₖ M i.2) ⊓ box i.1.k V) i.1.ξ / i.1.m -
      Hcut (M i.2 ⊓ V) (a-p.mu)) (joining T a 1 F) (𝓝 0) := by
  have g := (((budget (z := 1) h l ha fr).mul_const (mass X)).sub
    ((negligible hm.cheap).const_mul (mass (T.obj a)))).add
      (((tendsto_ξ T a 1 F).comp fst).mul_const (mass X))
  simp only [TimeType.one_R,one_mul,mul_zero,zero_mul,sub_zero,add_zero] at g
  refine squeeze_zero_norm' ?_ g
  filter_upwards [image_size h ha fr] with i e
  rw [Real.norm_eq_abs]
  exact estimate _ (fr.rat _) (hm.rat _) e _ _

end Lens
end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
