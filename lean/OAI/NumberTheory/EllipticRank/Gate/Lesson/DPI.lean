module
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.Wings

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

/-! Following OAI.NumberTheory.RankCircuits/Flow/DPI. -/

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env}

variable {A B : Type} {s t : Finset E.Root}

/-- Signal covering root symbols at a clean start. -/
structure Over (s : Finset E.Root) (x : E.Ω → A) : Prop where
  live : L₀ s x
  covers (d) : rootsTest s d ≤ tap x d

namespace Over
variable {x : E.Ω → A} (h : Over s x)
include h

lemma map {z : E.Ω → B}
    (l : ∀ u v, x u = x v → z u = z v) (m : ∀ u v, z u = z v → x u = x v) :
    Over s z :=
  ⟨Live.of h.live l, fun d => (h.covers d).trans
    (Test.exact_le.mpr fun _ _ e => m _ _ (e.eq le_rfl))⟩

lemma pair {z : E.Ω → B} (i : Over t z) (d : Disjoint s t) :
    Over (s ∪ t) (fun u => (x u,z u)) :=
  ⟨Live.pair (L₀_sub Finset.subset_union_left h.live)
      (L₀_sub Finset.subset_union_right i.live), by
    intro b
    rw [rootsTest_union d]
    exact (add_le_add (h.covers _) (i.covers _)).trans (tap_pair_lo _)⟩

lemma good (d) : (start s).Good (tap x d) :=
  (good_roots s 0).transfer (Live.tap h.live _) (.blind (by simpa [tap] using h.covers 0))

lemma price (d) : (start s).p (tap x d) = d * ∑ r ∈ s, r.e := by
  have e : (start s).p (rootsTest s d) = d * ∑ r ∈ s, r.e := by simpa using price_roots s d none
  rw [← e]
  have m := (h.live.at_depth d)
  rw [rootsTest_stamp] at m
  exact (((good_roots ..).bid.free m le_rfl).down Test.snd_le |>.cold (h.good d)).antisymm
    (((h.good d).bid.down (h.covers _)).cold (good_roots ..))

lemma entropy : H₀ s x = ∑ r ∈ s, r.e :=
  ((good_roots ..).read h.live 1).p_congr
    (Test.both (by rw [rootsTest_stamp]; exact (h.covers _).trans (Test.exact_mono zero_le_one)) le_rfl)
    Test.snd_le |>.trans (by rw [h.price,one_mul])

lemma good_past (f : A → B) : (start s).Good (tap x (-1) + tap (f ∘ x)) :=
  (h.good _).tap (Live.map (Knows.blind (by simp [tap])) f) _

lemma past (f : A → B) :
    (start s).p (tap x (-1) + tap (f ∘ x)) ≤ -H₀ s x + H₀ s (f ∘ x) := by
  have b := (h.good (-1)).bid.extend
    (by rw [Test.solid_plain]; exact Live.tap h.live _) (good_roots ..)
    (Live.map h.live f)
    (a := -1) (Test.exact_le.mpr fun _ _ e => congrArg f (e.eq le_rfl)) 0 (by norm_num)
  have c := b.cold (h.good_past _)
  rw [h.entropy]
  simpa [h.price] using c

lemma past_bid {C : Type} {y : E.Ω → C} (l : L₀ t y)
    (d : Disjoint s t) (f : A → B) :
    (start (s ∪ t)).Bid none
      (tap x (-1) + tap (f ∘ x) + rootsTest t 0 + tap y)
      (-H₀ s x + H₀ s (f ∘ x)) := by
  rw [← start_enlarge]
  have g := h.good_past f
  have b := (g.enlarge (good_roots _ 0) d).bid
  rw [g.enlarge_p (good_roots ..) d] at b
  have z := (good_roots t 0).zero
  rw [rootsTest_stamp] at z
  rw [z,add_zero] at b
  have m := l.at_depth 0
  rw [rootsTest_stamp] at m
  exact (b.mono (h.past f)).free (m.persist (extends_right ..)) Test.snd_le

/-- Perturb such a signal from disjoint roots. Additive post-processing
does not increase the entropy gain. -/
lemma dpi [AddCommGroup A] [AddCommGroup B] {y : E.Ω → A} (l : L₀ t y)
    (d : Disjoint s t) (f : A →+ B) :
    H₀ (s ∪ t) (f ∘ (x+y)) ≤ H₀ (s ∪ t) (x+y) - H₀ s x + H₀ s (f ∘ x) := by
  have i := L₀_sub (t := s ∪ t) Finset.subset_union_right l
  have j : L₀ (s ∪ t) (x+y) :=
    Live.map₂ (L₀_sub Finset.subset_union_left h.live) i (·+·)
  have b := ((good_roots ..).H_bid j).free (i.at_depth 0) Test.fst_le
  rw [rootsTest_stamp] at b
  nth_rw 1 [rootsTest_union d] at b
  have c := b.stitch (v := none) (h.past_bid l d f)
    (T := tap (f ∘ (x+y)) 1 + tap (x+y) + rootsTest t 0 + tap y) (by
      refine Test.Stitch.add (.add (.add ?_ ?_) ?_) ?_
      · refine .tap 1 0 ?_ ?_ (by norm_num)
        · exact Test.exact_le.mpr fun _ _ e => congrArg f (e.eq (by skim))
        · refine Test.exact_le.mpr fun _ _ e => ?_
          simp only [Function.comp_apply, Pi.add_apply, map_add]
          exact congrArg₂ (·+·) (e.eq (f := f ∘ x) (by skim))
            (congrArg f (e.eq Test.snd_le))
      · exact .tap 1 (-1) (by skim) (Test.tap_add (by skim) (by skim; norm_num)) (by norm_num)
      · exact .retain_plain (by skim) (by rw [rootsTest_stamp]; skim)
      · skim; norm_num)

  rw [sub_eq_add_neg,add_assoc]
  refine (c.down ?_).boundH (good_roots ..) (Live.map j f)
  rw [rootsTest_stamp,rootsTest_union d]
  exact Test.both (Test.both ((h.covers 0).trans (Test.tap_of_add y (by skim) (by skim)))
    (by skim)) (by skim)
