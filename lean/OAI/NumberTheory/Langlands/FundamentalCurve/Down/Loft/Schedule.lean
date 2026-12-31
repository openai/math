module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Studio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.TestShell

/-! Studio fees (minus infinity off regulars) are schedules.
Part of proof of LoftAPI. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft

open Spindle Var Entangle
open scoped Ac Matrix.Norms.Elementwise

noncomputable section

variable {C : Ac.{0}} {M : ModeAlg} {w : Tree} {X : C}

section Permutations

variable {c d : Col}

theorem sw_inc (e : c.pos ≃ d.pos) (i : c.pos) :
    (c.pack X).inc i ≫ₐ (Col.swap e X).hom = (d.pack X).inc (e i) :=
  ((c.pack X).inc_map ((d.pack X).re e) (aid X) i).trans (Mor.aid_seq _)

theorem sw_symm (e : c.pos ≃ d.pos) :
    (Col.swap e X).hom ≫ₐ (Col.swap e.symm X).hom = aid _ := by
  apply (c.pack X).ext_out
  intro i
  rw [← Mor.seq_assoc, sw_inc, sw_inc, Equiv.symm_apply_apply, Mor.seq_aid]

theorem sw_comm :
    (Col.swap (c := c.plus d) (d := d.plus c) (Equiv.sumComm _ _) X).hom =
      (bip.swap (c.eval X) (d.eval X)).hom := by
  apply ((c.plus d).pack X).ext_out
  intro i
  rw [sw_inc]
  obtain (i|i) := i <;> simp [Col.pack, Col.eval, Col.pos, Pack.plus, bip.swap]
    <;> (repeat' apply bip.ext_in) <;> simp

theorem sw_assoc {e : Col} :
    (Col.swap (c := .plus (.plus c d) e) (d := .plus c (.plus d e)) (Equiv.sumAssoc ..) X).hom =
      (bip.assoc (c.eval X) (d.eval X) (e.eval X)).hom := by
  apply (((c.plus d).plus e).pack X).ext_out
  intro i
  rw [sw_inc]
  obtain ((i|i)|i) := i <;> simp [Col.pack, Col.eval, Col.pos, Pack.plus, bip.assoc]
    <;> (repeat' apply bip.ext_in) <;> simp

end Permutations

variable [Abel C] [Tensor C] [Measured C] [LengthComplete C]
  (s : Studio M X) (p : Phase M w) (Y : Test w.channel)

open Classical in
/-- Fee on all Studio cuts. -/
def tab (c : Col) (U : Studio.cut X w c) : EReal :=
  if s.reg w c U then (s.d w c p).deg U Y else ⊥

theorem tab_ne (c U) : tab s p Y c U ≠ ⊥ ↔ s.reg w c U := by simp [tab]

variable {s} (hs : s.Valid)
include hs

theorem tab_swap {c d : Col} (e : c.pos ≃ d.pos) (U) :
    tab s p Y d ((Col.swap e _).hom.push U) = tab s p Y c U := by
  by_cases h : s.reg w c U
  · simp [tab, h, (hs.swap e h).1, (hs.swap e h).2 p Y]
  have hh : ¬s.reg w d ((Col.swap e _).hom.push U) := by
    intro hh
    apply h
    have := (hs.swap e.symm hh).1
    rwa [← Mor.seq_push, sw_symm, Mor.aid_push] at this
  simp [tab, hh, h]

theorem tab_top (c) : tab s p Y c ⊤ = 0 := by
  have h := (s.d w c p).reg_top
  rw [hs.common] at h
  simp [tab, h, hs.top]

theorem schedule (hY : Y ∈ tests _) : Schedule (tab s p Y) where
  finite c U := by unfold tab; split <;> simp
  bot c := by
    have h := (s.d w c p).reg_bot
    rw [hs.common] at h
    simp [tab, h, Chart.deg_bot]
  top c := by simp [tab_top p Y hs]
  super c U V := by
    unfold tab
    rw [← hs.common w c p]
    split
    · split
      · rename_i h k
        rw [ite_eq_left ((s.d w c p).reg_sup h k), ite_eq_left ((s.d w c p).reg_inf h k)]
        exact_mod_cast (s.d w c p).supermod Y hY h k
      · simp
    · simp
  prod c d U V := by
    by_cases h : s.reg w (c.plus d) (U.prod V)
    · obtain ⟨k,l⟩ := hs.factors U V h
      simp [tab, h, k, l, (hs.prod k l).2 p Y]
    by_cases k : s.reg w c U
    · have l : ¬s.reg w d V := fun l => h (hs.prod k l).1
      simp [tab, h, l]
    · simp [tab, h, k]
  swap c d U := by rw [← sw_comm]; apply tab_swap; exact hs
  assoc c d e U := by rw [← sw_assoc]; apply tab_swap; exact hs
  diag c := by
    rw [tab_top p Y hs]
    simp [tab, (hs.diagonal w c).1, (hs.diagonal w c).2 p Y]

theorem shell [ShellAPI.{0}] {D : Ac.{0}} [Abel D] [Measured D] {a : AF D C} {Y : D}
    (j : Lens a Y (w.eval X)) (ha : TightAF a)
    (clear : ∀ c U, s.reg w c U → ∃ V, (j.col c).cut V = U) :
    ∃ (G : Ac.{0}) (_ : Abel G) (_ : Measured G) (g : AF G D) (Z : G) (i : Lens g Z Y),
      TightAF g ∧ Shell (i.seq j) (s.reg w) := by
  obtain ⟨G,_,_,g,Z,i,hi⟩ := ShellAPI.has
    ((schedule (w := w) 1 _ hs (probe_mem 0 0)).lift j ha.exact)
  simp only [tab_ne] at hi
  exact ⟨_,_,_,_,_,_,hi.toTightAF,hi.seq j ha clear⟩

variable {G : Ac.{0}} [Abel G] [Measured G] {Z : G} {g : AF G C} {i : Lens g Z (w.eval X)}
    (hi : Shell i (s.reg w))

include hi
omit hs in
theorem reg_cut (c U) : s.reg w c ((i.col c).cut U) :=
  (hi.iff_range ..).mpr ⟨_, rfl⟩

theorem schedule_cut (hY : Y ∈ tests _) :
    Schedule (fun c U => ↑((s.d w c p).deg ((i.col c).cut U) Y)) := by
  convert (schedule p Y hs hY).lift i hi.exact using 1
  ext c U
  simp [tab, reg_cut hi]
