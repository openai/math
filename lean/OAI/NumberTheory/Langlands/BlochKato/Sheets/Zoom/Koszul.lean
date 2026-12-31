module

public import OAI.NumberTheory.Langlands.BlochKato.Sideways

/-!
# Koszul matching in the workspace
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace Zoom
open Fam

/-- Clean meets of the two cut axes, and of disjoint parts on the same axis. -/
structure Crossed (U : F) : Prop where
  pair (i : Bool) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) : Across U (B.ax i a) (B.ax (!i) b)
  same (i : Bool) {a b} (e : a ⊓ b = 0) : Across U (B.ax i a) (B.ax i b)

variable {p : Nat.Primes}

abbrev up (c : Corner F p) (M : F.Model) (x y : F.Generic) :=
  c.inc.hom (M.sect x y)

/-- sw:X2:koszul in this setting. -/
structure Koszul (c : Corner F p) : Prop where
  axis (M : F.Model) (x y) : Crossed (up c M x y)
  kernel {a : B.D.pr} {d} (e : (a : B.D) ⊓ d = 0)
      {M N : F.Model} (mn : M ≤ N) (nm : N ≤ twist d M)
      {b} (hb : 0 ≤ b) (ba : b ≤ B.pushP p a) (x y) :
    up c M x y ⊓ c.world.cut b (up c N x y) = c.world.cut b (up c M x y)

private lemma split {D : DivSys} {F : Fam D}
    {U : F} {a b d : D.pr} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Across U d (a+b)) (s : ShiftSplit (fun p => F.cut p) d a b) :
    Across U a b := by
  refine le_antisymm ?_
    (le_inf (F.cut_anti (le_add_of_nonneg_right hb) U) (F.cut_anti (le_add_of_nonneg_left ha) U))
  rw [← (F.cut d).le_iff_le, ← F.cut_add, ← h]
  refine le_inf ((F.cut d).monotone (inf_le_left.trans (F.cut_le ha _))) ((s _).trans ?_)
  exact sup_le (by rw [F.cut_add]; exact (F.cut a).monotone inf_le_right)
    (by rw [add_comm, F.cut_add]; exact (F.cut b).monotone inf_le_left)

variable [F.Sound] [AxisAPI]

theorem crossed (M : F.Model) (x y) : Crossed (M.sect x y) where
  pair i a b ha hb := M.across (by
    change B.axis _ _ ⊓ _ = _
    apply B.extDiv
    · simp
    intro j
    rcases show j = i ∨ j = (!i) from by cases i <;> cases j <;> simp with rfl | rfl
    · simpa using ha
    · simpa using hb) _ _
  same i a b e := M.across (by
    change B.axis _ _ ⊓ B.axis _ _ = _
    rw [← InfHomClass.map_inf,e,map_zero]) _ _

local notation "C" => B.corner p

omit [AxisAPI] in
private lemma cover (a : (C).Axis) : ∃ a', 0 ≤ a' ∧ a ≤ B.pushSide p a' := by
  obtain ⟨x,h⟩ := B.pushSide_exists_le p (-a)
  exact ⟨-x ⊔ 0, le_sup_right, LE.le.trans
    (by simpa using neg_le_neg h : a ≤ B.pushSide p (-x))
    ((B.pushSide p).monotone le_sup_left)⟩

private theorem cornerCrossed (c : Corner F p) (M : F.Model) (x y) :
    Crossed (up c M x y) where
  pair i a b ha hb := by
    obtain ⟨u,hu,he⟩ := cover a
    obtain ⟨v,hv,hf⟩ := cover b
    have := ((crossed M x y).pair i hu hv).extend c.inc
    rw [B.pushP_ax,B.pushP_ax] at this
    exact this.shrink (((C).ax_nonneg _).mpr ha) (((C).ax_nonneg _).mpr hb)
      ((C).ax_mono i he) ((C).ax_mono _ hf)
  same i a b e := by
    have ha := e.symm.trans_le inf_le_left
    have hb := e.symm.trans_le inf_le_right
    obtain ⟨u,hu,he⟩ := cover (a+b)
    obtain ⟨d,hd,k,t⟩ := B.fresh_axis hu (show 0 ≤ (C).mass a + (C).mass b + 1 from
      add_nonneg (add_nonneg ((C).mass_nonneg ha) ((C).mass_nonneg hb)) zero_le_one)
    have g := ((crossed M x y).same i k).extend c.inc
    rw [B.pushP_ax,B.pushP_ax] at g
    have l := (B.pushSide p).nonneg hd
    have da := ((C).ax_nonneg i).mpr ha
    have db := ((C).ax_nonneg i).mpr hb
    refine split da db ?_ (c.split.axis i l ha hb e (by rw [B.mass_pushSide,t]; linarith))
    exact (g.shrink_left (add_nonneg da db) (((C).ax_nonneg i).mpr l)
      (by rw [← map_add]; exact (C).ax_mono i he)).swap

theorem kernel {a : B.D.pr} {d} (e : (a : B.D) ⊓ d = 0)
    {M N : F.Model} (mn : M ≤ N) (nm : N ≤ twist d M) (x y) :
    M.sect x y ⊓ F.cut a (N.sect x y) = F.cut a (M.sect x y) := by
  have ha : 0 ≤ a := e.symm.trans_le inf_le_left
  refine le_antisymm ((inf_le_inf le_rfl ((F.cut a).monotone
    (Model.sect_mono nm le_rfl le_rfl))).trans ?_)
    (le_inf (F.cut_le ha _) ((F.cut a).monotone (Model.sect_mono mn le_rfl le_rfl)))
  rw [F.ax.cut_sect,F.ax.cut_sect, ← twist_add]
  nth_rw 1 [← twist_zero M]
  rw [F.ax.koszul, show (0 : B.D) ⊓ (-(a:B.D) + d) = -a by
    rw [show (0 : B.D) = -(a:B.D)+a by simp, ← add_inf, e, add_zero]]

theorem koszul (c : Corner F p) : Koszul c where
  axis := cornerCrossed c
  kernel {_ _} e {_ _} mn nm {b} hb ba x y := by
    refine le_antisymm ?_ (le_inf (c.world.cut_le hb _) ((c.world.cut b).monotone
      (c.inc.le_iff.mpr (Model.sect_mono mn le_rfl le_rfl))))
    have h := congrArg c.inc.hom (kernel e mn nm x y)
    rw [InfHomClass.map_inf,c.inc.cut,c.inc.cut] at h
    rw [← (c.world.cut (_ - b)).le_iff_le, OrderIso.map_inf,
      ← c.world.cut_add, ← c.world.cut_add, sub_add_cancel]
    exact (inf_le_inf (c.world.cut_le (sub_nonneg.mpr ba) _) le_rfl).trans_eq h

end Zoom

end OAI.NumberTheory.Langlands.BlochKato.Sheets
