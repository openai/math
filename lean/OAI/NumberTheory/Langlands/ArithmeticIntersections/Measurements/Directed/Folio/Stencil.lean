module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Modelability by finite cut grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

variable {R : Arith}

/-- Effectiveness of finitely generating a bundle frame by specified arrows,
one arrow being an identity generically. The input X is any frame bounding
the generators; L is the source of the identity generator. -/
def Span (R : Arith) : Prop :=
  ∀ (X : R.Bundle) (L : Frame X.gen)
    (I : Type) [Finite I] (A : I → R.Bundle) (f : ∀ i, Mor (A i).gen X.gen),
    L.bundle.Integral X (aid _) → (∀ i, (A i).Integral X (f i)) →
    ∃ Z : Frame X.gen,
      L.bundle.Integral Z.bundle (aid _) ∧ (∀ i, (A i).Integral Z.bundle (f i)) ∧
      ∀ (B : R.Bundle) (g : Mor X.gen B.gen),
        L.bundle.Integral B g → (∀ i, (A i).Integral B (f i ≫ₐ g)) → Z.bundle.Integral B g

private theorem stencil [Compatible R] {x : R.Bundle} {F : Badge x}
    (h : F.Bounded) {e : ℝ} (he : 0 < e) :
    ∃ cells : Finset ℝ, ∀ (G : Badge x) (d : ℝ),
      (∀ t ∈ cells, F.ge t ≤ G.ge (t-d) ∧ G.ge (t+d) ≤ F.ge t) →
      Near (.refl _) G F (e+d) := by
  obtain ⟨a,r,h₁,h₂⟩ := h
  obtain ⟨b,hb⟩ := exists_gt r
  have ha : F.ge a = ⊤ := by simpa using h₁ a
  have hb' : F.ge b = ⊥ := by simpa [hb.not_ge] using h₂ b
  let U (t : ℝ) := Set.Ioo t (t+e)
  have hs : Set.Icc a b ⊆ ⋃ t, U t := fun s _ =>
    Set.mem_iUnion.mpr ⟨s-e/2,by constructor <;> linarith⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hs
  refine ⟨insert a (insert b T),fun G d c => ?_⟩
  have ga : G.ge (a-d) = ⊤ := top_unique (ha ▸ (c a (by simp)).1)
  have gb : G.ge (b+d) = ⊥ := bot_unique (hb' ▸ (c b (by simp)).2)
  constructor <;> intro s <;> simp only [IsoA.refl_hom,IsoA.refl_inv,Mor.aid_push]
  · rcases le_or_gt (s-d) a with k|k
    · exact le_trans (ha.symm ▸ le_top) (F.ge_antitone (by linarith))
    rcases le_or_gt b (s-d) with m|m
    · exact (G.ge_antitone (by linarith : b+d ≤ s)).trans (gb.le.trans bot_le)
    obtain ⟨t,w,lt,gt⟩ := Set.mem_iUnion₂.mp (hT ⟨k.le,m.le⟩)
    exact (G.ge_antitone (by linarith : t+d ≤ s)).trans ((c t (by simp [w])).2.trans
      (F.ge_antitone (by linarith)))
  · rcases le_or_gt s a with k|k
    · exact (le_top.trans ga.ge).trans (G.ge_antitone (by linarith))
    rcases le_or_gt b s with m|m
    · exact (F.ge_antitone m).trans (hb'.le.trans bot_le)
    obtain ⟨t,w,lt,gt⟩ := Set.mem_iUnion₂.mp (hT ⟨k.le,m.le⟩)
    exact (F.ge_antitone lt.le).trans ((c t (by simp [w])).1.trans (G.ge_antitone (by linarith)))

variable {W : Set R.Place} {v : R.Place} {x : R.Bundle}

private theorem widened {y : R.Bundle} {f} (h : x.Integral y f) {a b} (k : a ≤ b) :
    (x.twist (v.twist a)).Integral (y.twist (v.twist b)) f := by
  have m := (h.twist _).seq (y.integral_twist_mono (v.twist_mono k))
  erw [Mor.seq_aid] at m
  exact m

private def frame (x : R.Bundle) : Frame x.gen := ⟨x.obj,x.iso,x.isBundle⟩


structure Probe (x : R.Bundle) where
  src : R.Bundle
  tgt : R.Bundle
  inc : Mor src.gen x.gen
  pj : Mor x.gen tgt.gen
  clean : src.Integral x inc
  tested : x.Integral tgt pj
  lower : src.BoundedSlopes
  higher : tgt.BoundedSlopes

private theorem cutFrame (sp : Span R) (v : R.Place)
    {I : Type} [Finite I] (p : I → Probe x) (a b : I → ℝ)
    (h : ∀ i j, b i < a j → (p j).inc.range ≤ (p i).pj.ker) :
    ∃ (z : Frame x.gen) (d c : ℝ),
      z.bundle.Budget x (aid _) (v.twist d) ∧ x.Budget z.bundle (aid _) (v.twist c) ∧
      ∀ i, (((p i).src.twist (v.twist (a i))).Integral z.bundle (p i).inc ∧
            z.bundle.Integral ((p i).tgt.twist (v.twist (b i))) (p i).pj) := by
  obtain ⟨l,hl⟩ := (Set.finite_range b).bddBelow
  obtain ⟨u,hu⟩ := ((Set.finite_range a).insert l).bddAbove
  let B := x.twist (v.twist u)
  let L := x.twist (v.twist l)
  let A (i) := (p i).src.twist (v.twist (a i))
  have low : L.Integral B (aid _) := x.integral_twist_mono
    (v.twist_mono (hu (Set.mem_insert ..)))
  have high (i) : (A i).Integral B (p i).inc :=
    widened (p i).clean (hu (Or.inr (Set.mem_range_self i)))
  obtain ⟨z,in0,gen,out⟩ := sp B (frame L) I A (fun i => (p i).inc) low high
  refine ⟨z,u,-l,?_,?_,fun i => ⟨gen i,?_⟩⟩
  · exact out B _ low fun i => by erw [Mor.seq_aid]; exact high i
  · rw [v.twist_neg, ← zero_sub, ← Bundle.budget_twist_left, Bundle.budget_zero]
    exact in0
  · refine out _ _ (widened (p i).tested (hl (Set.mem_range_self i))) fun j => ?_
    rcases le_or_gt (a j) (b i) with c|c
    · exact widened ((p j).clean.seq (p i).tested) c
    · have e : (p j).inc ≫ₐ (p i).pj = 0 := Mor.range_le_ker_iff.mp (h i j c)
      erw [e]
      exact Bundle.integral_zero ..

variable [Compatible R] [SlideHN R]

omit [SlideHN R] in
private theorem hues {y : R.Bundle} {f} (h : x.Integral y f) (c t) :
    f.push ((hue x c).ge t) ≤ (hue y c).ge t := by
  have e : f.ScoreCost x.hn y.hn 0 := fun s => by rw [sub_zero]; exact h.hn s
  simpa using e.scale c.coe_nonneg t

private theorem level (x : R.Bundle) (n : ℕ) (s t k : ℝ)
    (e : t - s = k * shrink n) :
    (hue (x.twist (v.twist (jump v n s))) (shrink n)).ge t = x.hn.ge k := by
  have p : 0 < (shrink n : ℝ) := by unfold shrink; positivity
  rw [spun, Score.ge_addConst, hue, Score.ge_scale _ p,
    e, mul_div_cancel_right₀ _ p.ne']

omit [SlideHN R] in
private theorem shrink_bounded {n : ℕ} (h : (hue x (shrink n)).Bounded) :
    x.BoundedSlopes := by
  have p : 0 < shrink n := by unfold shrink; positivity
  have k := bounded_scale h ((shrink n)⁻¹).coe_nonneg
  rw [hue_scale, mul_inv_cancel₀ p.ne', hue_one] at k
  exact Bundle.boundedSlopes_iff_bounded.mpr k

/-- Sufficient cut condition (both prefix and quotient); applies also when
there are infinitely many cuts and no common slope bound for them. -/
structure AptCuts (F : Badge x) : Prop where
  bounded : F.Bounded
  rational (s) : x.Rational (F.ge s)
  sub (s) : (rational s).subbundle.BoundedSlopes
  quotient (s) : (rational s).quotBundle.BoundedSlopes

variable {F : Badge x}


/-- Cuts can be sandwiched to any tolerance by generators, and by tests,
from/to bounded-slopes bundles. -/
structure Probeable (F : Badge x) : Prop where
  bounded : F.Bounded
  cut (t : ℝ) {d} : 0 < d → ∃ p : Probe x,
    (F.ge t ≤ p.inc.range ∧ p.inc.range ≤ F.ge (t-d)) ∧
    (F.ge (t+d) ≤ p.pj.ker ∧ p.pj.ker ≤ F.ge t)

omit [SlideHN R] in
private theorem common {I : Type} [Finite I] (p : I → Probe x) :
    ∃ k, ∀ i, (p i).src.hn.ge (-k) = ⊤ ∧ (p i).tgt.hn.ge k = ⊥ := by
  choose a b hb using fun i => (p i).lower
  choose c d hd using fun i => (p i).higher
  obtain ⟨l,hl⟩ := (Set.finite_range a).bddBelow
  obtain ⟨u,hu⟩ := (Set.finite_range d).bddAbove
  obtain ⟨k,hk⟩ := exists_gt (max (-l) u)
  rw [max_lt_iff] at hk
  exact ⟨k,fun i => ⟨(hb i).hn_ge_top ((neg_lt.mp hk.1).le.trans (hl ⟨_,rfl⟩)),
    (hd i).hn_ge_bot ((hu ⟨_,rfl⟩).trans_lt hk.2)⟩⟩

theorem Probeable.span_hues (h : Probeable F) (sp : Span R) (v : R.Place)
    {e : ℝ} (he : 0 < e) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 e) ∧
      ∀ n, ∃ (z : Frame x.gen) (b c : ℝ),
        z.bundle.Budget x (aid _) (v.twist b) ∧
        x.Budget z.bundle (aid _) (v.twist c) ∧
        z.bundle.BoundedSlopes ∧
        Near (.refl _) (hue z.bundle (shrink n)) F (t n) := by
  obtain ⟨T,hT⟩ := stencil h.bounded (half_pos he)
  choose p hc using fun s : T => h.cut s (half_pos he)
  obtain ⟨k,hk⟩ := common p
  refine ⟨fun n => e + k * (shrink n : ℝ), by simpa using (shrink_limit.const_mul k).const_add e,
    fun n => ?_⟩
  let a := fun s : T => jump v n (s-e/2)
  let b := fun s : T => jump v n (s+e/2)
  have chain (s t : T) (l : b s < a t) : (p t).inc.range ≤ (p s).pj.ker := by
    refine (hc t).1.2.trans ((F.ge_antitone ?_).trans (hc s).2.1)
    exact le_of_not_gt fun g => l.not_ge (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right g.le (shrink n).coe_nonneg) v.weight_pos.le)
  obtain ⟨z,u,l,hz,gz,all⟩ := cutFrame sp v p a b chain
  have m : Near (.refl _) (hue z.bundle (shrink n)) F (e + k * shrink n) := by
    rw [show e + _ = e/2 + (e/2 + k * shrink n) by ring]
    apply hT
    suffices ∀ s : T,
        F.ge s ≤ (hue z.bundle (shrink n)).ge (s-(e/2+k*shrink n)) ∧
        (hue z.bundle (shrink n)).ge (s+(e/2+k*shrink n)) ≤ F.ge s from
      fun s hs => this ⟨s,hs⟩
    intro s
    constructor
    · have E := (level (v := v) (p s).src n (s-e/2) (s-(e/2+k*shrink n)) (-k)
        (by ring)).trans (hk s).1
      have hr := hues (all s).1 (shrink n) (s-(e/2+k*shrink n))
      erw [E,Mor.push_top] at hr
      exact (hc s).1.1.trans hr
    · have E := (level (v := v) (p s).tgt n (s+e/2) (s+(e/2+k*shrink n)) k
        (by ring)).trans (hk s).2
      have hr := Mor.push_le_iff.mp ((hues (all s).2 (shrink n) _).trans E.le)
      erw [Mor.pull_bot] at hr
      exact hr.trans (hc s).2.2
  exact ⟨z,u,l,hz,gz,shrink_bounded (m.bounded h.bounded),m⟩

theorem Probeable.modelable (h : Probeable F) (sp : Span R) (hv : Suitable W v) :
    Modelable W F := by
  refine .approx fun _ he => ?_
  obtain ⟨t,lt,k⟩ := h.span_hues sp v he
  refine ⟨t,lt,fun n => ?_⟩
  obtain ⟨z,_,_,hz,gz,hb,m⟩ := k n
  let f : @IsoA (R.boundCat W) z.bundle x := ⟨⟨_,pathBudget hv hz⟩,⟨_,pathBudget hv gz⟩,
    Subtype.ext (Mor.aid_seq _),Subtype.ext (Mor.aid_seq _)⟩
  exact ⟨⟨_,f⟩,hb,m⟩

omit [SlideHN R] in
theorem AptCuts.probe (h : AptCuts F) (s t : ℝ) :
    ∃ p : Probe x, p.inc.range = F.ge s ∧ p.pj.ker = F.ge t := by
  refine ⟨⟨_,_,(F.ge s).incl, (F.ge t).proj, ?_,?_,h.sub s,h.quotient t⟩,
    Sb.range_incl _, Sb.ker_proj _⟩
  · rw [← (h.rational s).subbundle_map]; exact Bundle.integral_map ..
  · rw [← (h.rational t).quotBundle_map]; exact Bundle.integral_map ..

theorem AptCuts.modelable (h : AptCuts F) (sp : Span R) (hv : Suitable W v) :
    Modelable W F := by
  refine Probeable.modelable ⟨h.bounded,?_⟩ sp hv
  intro t d hd
  obtain ⟨p,a,b⟩ := h.probe t t
  exact ⟨p, ⟨a.ge,a.le.trans (F.ge_antitone (sub_le_self _ hd.le))⟩,
    ⟨(F.ge_antitone (le_add_of_nonneg_right hd.le)).trans b.ge,b.le⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
