module

public import OAI.NumberTheory.BSD.C11.A.Bridge.GradeAPI
import OAI.NumberTheory.BSD.C11.A.Bridge.Basic
import OAI.NumberTheory.BSD.C05.Energy.Grad.Grade
import OAI.NumberTheory.BSD.C05.Energy.Grad.RefineFlag

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.C11

variable {L M : Type*} [RankLat L] [RankLat M]

section Pi
open Degree LatPi

variable {ι : Type*} [Fintype ι]
variable {K K' : ι → Type*} [∀ i, RankLat (K i)] [∀ i, RankLat (K' i)]
variable (D : ∀ i, Degree (K i)) (H : ∀ i, Degree (K' i))
variable {f : ∀ i, K i → K' i}
variable (hf : ∀ i, Embed 1 (f i))
variable (s : ι → ℝ)

private lemma gain_slide (u : ℝ) (A) {J} (hJ : (pi D).Simple J) :
    (pi D).gain u (slide s A) (slide s J) =
      (pi D).gain u A J + (pi D).spread (central s) := by
  rw [gain, gain, spread_slide D hJ, dist_slide]
  ring

private lemma dist_fee (A T : F (LatPi K)) {u : ℝ} (hu : 0 < u) :
    dist A (slide (u • s) T) ^ 2 / (2*u) =
      dist A T ^ 2 / (2*u) - (pair A (central s) - pair T (central s)) +
        u * size (central (M:=K) s) ^ 2 / 2 := by
  rw [dist_sq_eq, dist_sq_eq, pair_slide_right, slide, size_sq_cadd,
    central_smul _ hu.le, size_dil hu.le, pair_dil_right hu.le, pair_dil_right hu.le]
  field_simp
  ring

private lemma gain_tilt {u q : ℝ} (hu : 0 < u) (hq : 0 ≤ q)
    (A) {J} (hJ : (pi D).Simple J) :
    ((pi D).tilt (central s)).gain u (slide (q • s) A) (slide ((u+q) • s) J) =
      (pi D).gain u A J + pair A (central s) + (u+q) * (pi D).spread (central s) +
        (u/2+q) * size (central (M:=K) s) ^ 2 := by
  have h := add_nonneg hu.le hq
  rw [gain, gain, spread_tilt _ (simple_slide D hJ _).regular, spread_slide D hJ,
    pair_slide_left, central_smul _ h, Degree.spread_dil _ _ h, pair_dil_left h, pair_self,
    add_smul, slide_add, dist_slide, dist_comm (slide ..), dist_fee s A J hu,
    dist_comm A]
  ring

include hf

private lemma push_slide (x : F (LatPi K)) :
    pushF (stackCuts f) (slide s x) = slide s (pushF (stackCuts f) x) := by
  have h := (embed_stackCuts hf).toPush
  refine cut_ext fun t => WProd.ext (w := fun _ => ⟨1,one_pos⟩) fun i => ?_
  rw [h.cut_pushF, cut_slide, h.cut_pushF]
  exact congrArg (f i) (cut_slide x s t i)

private lemma push_central :
    pushF (stackCuts f) (central s) = central s := by
  simpa only [slide_zero, (embed_stackCuts hf).toPush.pushF_zero]
    using push_slide hf s 0

variable (he : ∀ i, (H i).d ⊤ = (D i).d ⊤)

omit hf in
private lemma central_agree (he : ∀ i, (H i).d ⊤ = (D i).d ⊤) :
    (pi H).spread (central s) = (pi D).spread (central s) := by
  simp only [spread_central, he]

open Bridge
include he

private lemma target_slide (β c t) {A} (hA : (pi D).Simple A)
    (T) {U} (hU : (pi H).Simple U) :
    target (stackCuts f) (pi D) (pi H) β c t (slide s A) (slide s T) (slide s U) =
      target (stackCuts f) (pi D) (pi H) β c t A T U +
        (1+t) * (pi D).spread (central s) := by
  rw [target, target, spread_slide D hA, push_slide hf, gain_slide H s _ _ hU,
    dist_slide, central_agree D H s he]
  ring

variable {β c c' t : ℝ}
variable (hc : c' = c + (1-β) * (2 * (pi D).spread (central s) + size (central (M:=K) s)^2))
include hc

private lemma target_tilt (hu : 0 < 2*β*t) (hq : t < 1)
    {A} (hA : (pi D).Simple A) (T) {U} (hU : (pi H).Simple U) :
    target (stackCuts f) ((pi D).tilt (central s)) ((pi H).tilt (central s))
        β c' t A (slide ((1-t) • s) T) (slide ((2*β*t+(1-t)) • s) U) =
      target (stackCuts f) (pi D) (pi H) β c t A T U +
        (1+t) * (pair A (central s) + (pi D).spread (central s) + size (central (M:=K) s)^2/2) := by
  have e := embed_stackCuts hf
  rw [target, target, spread_tilt _ hA.regular, push_slide hf,
    gain_tilt H s hu (sub_nonneg.mpr hq.le) _ hU, central_agree D H s he, ← push_central hf s,
    e.pair_pushF, e.toGrade.size_pushF_sq, dist_fee _ _ _ (sub_pos.mpr hq), hc]
  ring

omit hf he hc in
private lemma unslide {x} (hx : (pi D).Simple x) : ∃ y, (pi D).Simple y ∧ slide s y = x :=
  ⟨_, simple_slide D hx (-s), slide_slide_neg x s⟩

private lemma bridge_tilt
    (hb : Bridge (stackCuts f) (pi D).reg (pi D) (pi H) β c) (hβ : 0 < β) :
    Bridge (stackCuts f) ((pi D).tilt (central s)).reg
      ((pi D).tilt (central s)) ((pi H).tilt (central s)) β c' := by
  rw [iff_competitor]
  intro A hA T hts U hus t ht ht' ε hε
  have a : (pi D).Simple A := ⟨hA.1,hA.2⟩
  obtain ⟨T,hT,rfl⟩ := unslide D ((1-t) • s) (x := T) ⟨hts.1,hts.2⟩
  obtain ⟨U,hU,rfl⟩ := unslide H ((2*β*t+(1-t)) • s) (x := U) ⟨hus.1,hus.2⟩
  obtain ⟨J,hJ,r⟩ := hb.competitor a (on_iff.mpr hT) hU ht ht' hε
  have hjs := simple_slide D hJ s
  refine ⟨slide s J, ⟨hjs.1,hjs.2⟩, ?_⟩
  have e := gain_tilt D s zero_lt_one (le_refl 0) A hJ
  rw [zero_smul, slide_zero_left, add_zero, one_smul] at e
  rw [target_tilt D H hf s he hc (by positivity) ht' a T hU, e]
  linear_combination r

end Pi

open Degree LatPi Bridge

variable {i : L → M} {D : Degree L} {H : Degree M} {β c : ℝ}

private lemma lift {g : Grading L} (hg : D.GradingRegular g)
    {A} (hA : (D.graded hg).Simple A) (hA' : g.OrderedF A) :
    ∃ A₀, D.Simple A₀ ∧ g.AlignedF A₀ ∧ A = g.gradeF A₀ := by
  refine ⟨g.concatF A, (D.simple_grade_iff (hg := hg) ?_).mp ?_,
    g.alignedF_concatF hA', (g.gradeF_concatF hA').symm⟩
  · exact g.alignedF_concatF hA'
  rwa [g.gradeF_concatF hA']

private lemma commute (g : Grading L) (hi : Embed 1 i) (T : F L) :
    pushF (g.pieces hi.toPush) (g.gradeF T) =
      (g.image hi.toPush).gradeF (pushF i T) := by
  refine cut_ext fun t => ?_
  rw [(g.pieces_embed hi).toPush.cut_pushF, g.cut_gradeF, Grading.cut_gradeF,
    hi.toPush.cut_pushF, g.pieces_grade hi]

private lemma gain_grade (g : Grading L) (hg : D.GradingRegular g)
    (u A) {J} (hJ : g.AlignedF J) :
    (D.graded hg).gain u (g.gradeF A) (g.gradeF J) = D.gain u A J := by
  rw [gain, gain, D.spread_grade hJ, dist_comm _ (g.gradeF A),
    g.dist_gradeF A hJ, dist_comm]

private lemma ordered {g : Grading L} (hi : Embed 1 i)
    (hg : D.GradingRegular g) (hk : H.GradingRegular (g.image hi.toPush))
    (hb : Bridge i D.reg D H β c)
    {A T U} (hA : (D.graded hg).Simple A) (hT : (D.graded hg).Simple T)
    (hU : (H.graded hk).Simple U)
    (hA' : g.OrderedF A) (hT' : g.OrderedF T) (hU' : (g.image hi.toPush).OrderedF U)
    {t} (ht : 0 < t) (ht' : t < 1) {ε} (hε : 0 < ε) :
    ∃ J, (D.graded hg).Simple J ∧
      target (g.pieces hi.toPush) (D.graded hg) (H.graded hk) β c t A T U ≤
        (1+t) * (D.graded hg).gain 1 A J + ε := by
  obtain ⟨A,ha,ha',rfl⟩ := lift hg hA hA'
  obtain ⟨T,hT₀,hT₀',rfl⟩ := lift hg hT hT'
  obtain ⟨U,hu,hu',rfl⟩ := lift hk hU hU'
  obtain ⟨J,hJ,p⟩ := hb.competitor ha (on_iff.mpr hT₀) hu ht ht' hε
  refine ⟨g.gradeF J, D.simple_grade hg hJ, ?_⟩
  rw [target, commute g hi, gain_grade _ _ _ _ hu', D.spread_grade ha',
    g.dist_gradeF A hT₀']
  refine p.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  rw [gain, gain, g.dist_gradeF J ha']
  exact sub_le_sub ((D.gradeMap_grade hg).spread_le hJ) le_rfl

private lemma grading (hi : Embed 1 i)
    (hb : Bridge i D.reg D H β c)
    {g : Grading L} (hg : D.GradingRegular g)
    (hk : H.GradingRegular (g.image hi.toPush))
    (he : ∀ j, (H.cell hk j).d ⊤ = (D.cell hg j).d ⊤) :
    Bridge (g.pieces hi.toPush) (D.graded hg).reg (D.graded hg) (H.graded hk) β c := by
  rw [iff_competitor]
  intro A hA T hT U hU t ht ht' ε hε
  replace hT := on_iff.mp hT
  obtain ⟨s,hs⟩ : ∃ s : g.I → ℝ, StrictAnti s := by
    let e := (Fintype.orderIsoFinOfCardEq g.I rfl).symm
    exact ⟨fun j => -(e j).val, fun _ _ h =>
      neg_lt_neg (Nat.cast_lt.mpr (Fin.val_strictMono (e.strictMono h)))⟩
  obtain ⟨r,h₁,h₂,h₃⟩ := ((g.eventually_orderedF_slide hs hA.simple).and
    ((g.eventually_orderedF_slide hs hT.simple).and
      ((g.image hi.toPush).eventually_orderedF_slide hs hU.simple))).exists
  let v := r • s
  obtain ⟨K,hK,q⟩ := ordered hi hg hk hb (simple_slide (D.cell hg) hA v)
    (simple_slide (D.cell hg) hT v) (simple_slide (H.cell hk) hU v)
    h₁ h₂ h₃ ht ht' hε
  obtain ⟨J,hJ,rfl⟩ := unslide (D.cell hg) v hK
  refine ⟨J,hJ,?_⟩
  exact cancel q
    (target_slide _ _ (g.partImage_embed hi) v he β c t hA T hU)
    (gain_slide (D.cell hg) v 1 A hJ)
where
  cancel {a x y z u v ε : ℝ} (q : x ≤ a * y + ε)
      (e : x = u + a*z) (d : y = v + z) : u ≤ a*v + ε := by
    rw [e,d,mul_add,add_right_comm] at q
    exact le_of_add_le_add_right q

public theorem Bridge.grade (hb : Bridge i D.reg D H β c) (hi : Embed 1 i)
    (ha : Matches i D H) (hβ : 0 < β)
    {g : Grading L} (hg : D.GradingRegular g) (s : g.I → ℝ) :
    Bridge (g.pieces hi.toPush) (D.gShift hg s).reg
      (D.gShift hg s) (H.gShift (ha.imageRegular hi hg) s) β
      (Bridge.cost D β c g s) := by
  have hk := ha.imageRegular hi hg
  have he j : (H.cell hk j).d ⊤ = (D.cell hg j).d ⊤ := by
    rw [← (g.partImage_embed hi j).top]
    exact (ha.cell hi hg j _ (D.cell hg j).reg_top).2
  have hc : Bridge.cost D β c g s = c + (1 - β) *
      (2 * (pi (D.cell hg)).spread (central s) + size (central (M:=g.Cell) s) ^ 2) := by
    rw [Bridge.cost, spread_central, size_central_sq, Finset.mul_sum _ _ (2 : ℝ), ← Finset.sum_add_distrib]
    refine congrArg (fun x => c + (1-β)*x) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← (D.cell hg j).total_mul_mean, D.mean_cell]
    ring
  have := bridge_tilt _ _ (g.partImage_embed hi) s he hc (grading hi hb hg hk he) hβ
  rw [tilt_central, tilt_central] at this
  exact this

end OAI.NumberTheory.BSD.C11
