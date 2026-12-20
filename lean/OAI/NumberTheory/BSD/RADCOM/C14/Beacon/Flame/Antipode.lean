module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Scaled

/-!
# Finite antipode after rounding

Build a simple antipodal flag from a monotone system of complements,
read in reverse order.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

namespace Sheet.NFlag
open Filter Topology Set

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
  {x y : C.NFlag}

theorem strict_score (simple : x.Simple) (t : ℝ) :
    ∃ m, t < m ∧ ∀ u, t < u → x.cut u ≤ x.cut m := by
  have hf : (x.cut '' Ioi t).Finite := simple.step.finite.subset (image_subset_range ..)
  obtain ⟨_,⟨m,hm,rfl⟩,max⟩ := hf.exists_maximal (nonempty_Ioi.image _)
  refine ⟨m,hm,fun u hu => ?_⟩
  rcases le_total u m with h | h
  · exact max (mem_image_of_mem _ hu) (x.anti h)
  · exact x.anti h

/-- Reconstruction criterion from complementary cuts. -/
theorem antipode_eq (hx : x.host = X) (hy : y.host = X) (simple : x.Simple)
    (disj : ∀ s t, 0 < s+t → Disjoint (x.cut s) (y.cut t))
    (spans : ∀ s, ∃ u > s, x.cut u ⊔ y.cut (-s) = X.full) :
    x + y = X.anchor 0 := by
  have lower : X.full ≤ (x+y).cut 0 := by
    by_contra bad
    -- Highest level not already accounted for
    let S : Set ℝ := {s | ¬ x.cut s ≤ (x+y).cut 0}
    have ne : S.Nonempty := by
      obtain ⟨s,hs⟩ := simple.step.top
      rw [hx] at hs
      exact ⟨s,by simpa [S,hs]⟩
    have bd : BddAbove S := by
      obtain ⟨t,ht⟩ := simple.step.bot
      exact ⟨t,fun s hs => le_of_not_ge fun h => hs ((x.anti h).trans (ht ▸ bot_le))⟩
    let s := sSup S
    obtain ⟨a,ha,hleft⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp (simple.step.left s)
    obtain ⟨r,hr,har⟩ := exists_lt_of_lt_csSup ne ha
    apply hr
    rw [show x.cut r = x.cut s from hleft ⟨har, le_csSup bd hr⟩]
    obtain ⟨u,hu,he⟩ := spans s
    have ok : x.cut u ≤ (x+y).cut 0 :=
      of_not_not fun hn => hu.not_ge (le_csSup bd hn)
    rw [← inf_eq_right.mpr (show x.cut s ≤ X.full by wt), ← he,
      sup_inf_assoc_of_le _ (x.anti hu.le), inf_comm]
    exact sup_le ok (le_cut_add (by wt) (by simp))
  refine ext (by wt) (fun t => ?_)
  rw [cut_anchor]
  split_ifs with ht
  · exact le_antisymm (by wt) (lower.trans ((x+y).anti ht))
  · exact bot_unique (simple.cut_add_le (by wt) fun s =>
      (disj s (t-s) (by linarith)).le_bot)


theorem exists_antipode (hx : x.host = X) (simple : x.Simple) (P : C.Cut → Prop)
    (F : C.Cut → C.Cut) (anti : AntitoneOn F (range x.cut))
    (hF : ∀ t, P (F (x.cut t)) ∧ Disjoint (x.cut t) (F (x.cut t)) ∧
      x.cut t ⊔ F (x.cut t) = X.full) :
    ∃ y : C.NFlag, y.host = X ∧ y.Simple ∧ (∀ t, P (y.cut t)) ∧ x + y = X.anchor 0 := by
  choose m hm max using strict_score simple
  let g (t : ℝ) := F (x.cut (m (-t)))
  have step : Step X g := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact fun t => le_sup_right.trans (hF _).2.2.le
    · exact fun s t h => anti (mem_range_self _) (mem_range_self _)
        (max _ _ ((neg_le_neg h).trans_lt (hm _)))
    · intro t
      apply mem_nhdsLE_iff_exists_Ioc_subset.mpr
      refine ⟨-m (-t), neg_lt.mp (hm _), fun s hs => ?_⟩
      apply congrArg F
      exact le_antisymm (max _ _ ((neg_le_neg hs.2).trans_lt (hm _)))
        (max _ _ (neg_lt.mp hs.1))
    · obtain ⟨a,ha⟩ := simple.step.bot
      refine ⟨-a,?_⟩
      rw [← (hF (m (- -a))).2.2]
      have bot := bot_unique ((x.anti (hm a).le).trans ha.le)
      simp [g,bot]
    · obtain ⟨a,ha⟩ := simple.step.top
      rw [hx] at ha
      obtain ⟨b,hb⟩ := exists_lt a
      refine ⟨-b,?_⟩
      simp only [g, neg_neg]
      have le : F (x.cut (m b)) ≤ x.cut (m b) :=
        le_sup_right.trans ((hF _).2.2.le.trans (ha.ge.trans (max b a hb)))
      exact ((hF _).2.1.mono_left le).eq_bot_of_self
    · exact (simple.step.finite.image F).subset
        (by rintro _ ⟨t,rfl⟩; exact ⟨_,mem_range_self _,rfl⟩)
  refine ⟨X.flag g,rfl,step.simple,fun t => ?_,
    antipode_eq hx rfl simple (fun s t h => ?_) (fun s => ?_)⟩
  · rw [step.cut_flag]; exact (hF _).1
  · rw [step.cut_flag]; exact (hF _).2.1.mono_left (max _ _ (by linarith))
  · simp only [step.cut_flag, g, neg_neg]
    exact ⟨_,hm s,(hF _).2.2⟩

end Sheet.NFlag

namespace Coh
open OAI.NumberTheory.ShaFiniteness Sheet NFlag OAI.NumberTheory.HeckeWeil.Information

variable {W : Coh} [W.Metric] [BackAPI]

theorem FreeF.antipode {A : W.C.Ob} {x} (hx : W.FreeF A x)
    (Y : ℝ → W.G.Back.Cut) (mono : Monotone Y)
    (hY : ∀ t, W.Free A (Y t) ∧ Disjoint (x.cut t) (Y t) ∧
      x.cut t ⊔ Y t = (W.H A).full)
    (g : Levels) :
    ∃ y, W.TestF A y ∧ x.rnd g + y = (W.H A).anchor 0 := by
  have test := hx.rnd g
  have choose : ∀ U ∈ Set.range (x.rnd g).cut, ∃ V,
      (W.Free A V ∧ Disjoint U V ∧ U ⊔ V = (W.H A).full) ∧
      ((U = ⊥ ∧ V = (W.H A).full) ∨ (U = (W.H A).full ∧ V = ⊥) ∨
        ∃ t, U = x.cut t ∧ V = Y t) := by
    rintro _ ⟨s,rfl⟩
    rcases cut_rnd g x s with h | h | ⟨t,h⟩
    · rw [h]
      exact ⟨_, ⟨hx.neutral.free_full, by simp⟩, .inl ⟨rfl,rfl⟩⟩
    · rw [h,hx.host]
      exact ⟨_, ⟨hx.neutral.free_bot, by simp⟩, .inr (.inl ⟨rfl,rfl⟩)⟩
    · rw [h]
      exact ⟨_, hY t, .inr (.inr ⟨t,rfl,rfl⟩)⟩
  have : Nonempty W.G.Back.Cut := ⟨⊥⟩
  choose! F hF using choose
  have anti : AntitoneOn F (Set.range (x.rnd g).cut) := by
    intro U hu V hv h
    by_cases he : V ≤ U
    · exact le_of_eq (congrArg F (le_antisymm he h))
    rcases (hF U hu).2 with h0 | h1 | ⟨s,hs,hs'⟩
    · rw [h0.2]
      exact le_sup_right.trans (hF V hv).1.2.2.le
    · exact (he (le_sup_left.trans ((hF V hv).1.2.2.trans h1.1.symm).le)).elim
    rcases (hF V hv).2 with h0 | h1 | ⟨t,ht,ht'⟩
    · exact (he (h0.1.le.trans bot_le)).elim
    · rw [h1.2]; exact bot_le
    rw [hs',ht']
    rw [hs,ht] at he
    exact mono (le_of_not_ge (fun h' => he (x.anti h')))
  obtain ⟨y,t,s,h,e⟩ := exists_antipode test.host test.simple (W.Free A) F anti
    (fun u => (hF _ (Set.mem_range_self u)).1)
  exact ⟨y,⟨⟨t,h⟩,s⟩,e⟩

public theorem Book.Enc.antipode {K : W.Book} [Book.Enc.Laws K] {α γ : Type}
    (e : K.Enc α) (q : Param) {r : α → γ} (hr : Uniform r) (g : Levels) :
    ∃ y, W.TestF e.box y ∧
      (e.scaled q r).rnd g + y = (W.H e.box).anchor 0 := by
  obtain ⟨Y,h,k⟩ := e.compl_scaled q hr
  exact (e.freeF_scaled q hr).antipode Y h k g

end Coh
end OAI.NumberTheory.BSD.RADCOM
