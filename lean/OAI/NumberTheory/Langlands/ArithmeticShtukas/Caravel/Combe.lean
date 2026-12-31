module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Filament

/-! # An anchorage with a spare bank -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open Confluence Diagonal

theorem anchor {S : Store} {b : S.Region} (h : S.Bank b) {t} (ht : S.Tiny t) (le : t ≤ b) :
    ∃ r, t ≤ r ∧ r ≤ b ∧ S.Bank r ∧ S.Bank (b \ r) := by
  obtain ⟨u, v, hu, hv, lu, lv, dis⟩ := (h.sdiff ht).split
  refine ⟨u ⊔ t, le_sup_right, sup_le (lu.trans sdiff_le) le, hu.mono le_sup_left, hv.mono ?_⟩
  exact le_sdiff.mpr ⟨lv.trans sdiff_le, disjoint_sup_right.mpr ⟨dis.symm,
    disjoint_sdiff_self_left.mono_left lv⟩⟩

theorem oar_move {S : Store} {b r : S.Region} (le : r ≤ b) (h : S.Bank (b \ r)) :
    ∃ m, S.act m ⊤ ≤ b ∧ S.Agree r m 1 := by
  obtain ⟨n, hn⟩ := h
  have lt : S.act n rᶜ ≤ b \ r := (S.act_mono n le_top).trans hn
  have dis : Disjoint (S.act 1 r) (S.act n rᶜ) := by
    rw [S.one_act]
    exact (le_sdiff.mp lt).2.symm
  obtain ⟨m, hm, hm'⟩ := S.glue dis
  refine ⟨m, ?_, hm⟩
  rw [← sup_compl_eq_top (x := r), S.act_sup, hm r le_rfl, hm' rᶜ le_rfl, S.one_act]
  exact sup_le le (lt.trans sdiff_le)

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} {t d : ℝ} {j : s.Day t} {R : S.Region} {X Y : K}

/-- Room for moving in and out of a fixed bank. -/
structure Combe (c : Crack j d R X Y) where
  shore : s.D.S.Region
  le : shore ≤ berth s R
  bank : s.D.S.Bank shore
  gap : s.D.S.Bank (berth s R \ shore)
  heldL : s.D.R.stored.Supports shore c.liveL
  heldG : s.D.R.stored.Supports shore c.liveG

theorem combe (c : Crack j d R X Y) (h : s.D.S.Bank (berth s R)) :
    Nonempty (Combe c) := by
  obtain ⟨u, hu, lu, fu⟩ := c.held_liveL.shrink
  obtain ⟨v, hv, lv, fv⟩ := c.held_liveG.shrink
  obtain ⟨r, le, lr, bank, gap⟩ := anchor h (hu.sup hv) (sup_le lu lv)
  exact ⟨⟨r, lr, bank, gap,
    fu.mono (le_sup_left.trans le), fv.mono (le_sup_right.trans le)⟩⟩

theorem Combe.heldR {c : Crack j d R X Y} (u : Combe c)
    {w : Shuttle s.D j.big} (hw : w.Held u.shore) :
    s.D.R.stored.Supports u.shore (c.liveR w) :=
  hw.carry u.heldG

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
