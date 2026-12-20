module
public import OAI.NumberTheory.EllipticRank.Rebase.Slit
public import OAI.NumberTheory.EllipticRank.Rebase.Glaze

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

section
open Classical

/-- Pair the chosen sector quotient with its descent relation. -/
def tablet (h : L ≤ U) : Σ Y, Trace X Y :=
  let s : X.Sector := ⟨L,U,h⟩
  ⟨s.obj,stone s⟩

def emptyTablet (X : C.Obj) : Σ Y, Trace X Y :=
  ⟨(⊥ : X.Sub).obj,⊥⟩

@[legal] theorem legal_tablet : Legal (@tablet G κ C) := by unfold tablet; legal
@[legal] theorem legal_emptyTablet : Legal (@emptyTablet G κ C) := by unfold emptyTablet; legal

theorem tablet_frames (h : L ≤ U) : Frames (tablet h).2 L U :=
  stone_frames (X := X) ⟨L,U,h⟩
theorem dim_empty : (emptyTablet X).1.dim = 0 :=
  Sub.dim_bot

end

@[internal] def Params.Wraps (z : Params) (s t p) := ∃ k, z.Pairing s t p k

@[legal] theorem Params.legal_wraps (z : Params) : Legal z.Wraps := by
  legal_intro I s hs t ht p hp
  obtain ⟨_,rfl⟩ := hs.internal
  obtain ⟨_,rfl⟩ := ht.internal
  obtain ⟨_,rfl⟩ := hp.internal
  apply (plot_prop _).mpr
  unfold IsPredicate
  standardize; exact ⟨_,fun _ => Iff.rfl⟩

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
set_option linter.unusedSectionVars false
variable {z : Plates true} [Rooted z] (b : Span z)

open Classical

/-- Single-bar slot rule. If live with selected prime, sector quotient for
all modes. If not live, take the rebased middle section here instead. -/
def yTab (s p m) : Σ W, Trace (z.Y s p m) W :=
  if z.Live s then
    if z.Has p then tablet (z.knot_mono b.le ..) else emptyTablet _
  else ⟨b.sheets.Vy s.mu p,⊥⟩

/-- Double-bar slot rule. -/
def y₂Tab (s p) : Σ W, Trace (z.Y₂ s p) W :=
  if z.Live s ∧ z.Has p then tablet (z.knot₂_mono b.le ..) else emptyTablet _

/-- Lens rule. -/
def lensTab (s t p) : Σ W, Trace (z.Lens s t p) W :=
  if z.Wraps s t p then tablet (z.glaze_mono b.le ..) else emptyTablet _

abbrev hot (s p m) := (b.yTab s p m).1
abbrev hot₂ (s p) := (b.y₂Tab s p).1
abbrev lens (s t p) := (b.lensTab s t p).1

abbrev ry (s p m) : Trace (z.Y s p m) (b.hot s p m) := (b.yTab s p m).2
abbrev ry₂ (s p) : Trace (z.Y₂ s p) (b.hot₂ s p) := (b.y₂Tab s p).2
abbrev rl (s t p) : Trace (z.Lens s t p) (b.lens s t p) := (b.lensTab s t p).2

@[legal] theorem legal_yTab : Legal b.yTab := by unfold yTab; legal
@[legal] theorem legal_y₂Tab : Legal b.y₂Tab := by unfold y₂Tab; legal
@[legal] theorem legal_lensTab : Legal b.lensTab := by unfold lensTab; legal
@[legal] theorem legal_hot : Legal b.hot := by unfold hot; legal
@[legal] theorem legal_hot₂ : Legal b.hot₂ := by unfold hot₂; legal
@[legal] theorem legal_lens : Legal b.lens := by unfold lens; legal
@[legal] theorem legal_ry : Legal b.ry := by unfold ry; legal
@[legal] theorem legal_ry₂ : Legal b.ry₂ := by unfold ry₂; legal
@[legal] theorem legal_rl : Legal b.rl := by unfold rl; legal

theorem fy {s p} (hs : z.Live s) (hp : z.Has p) (m) :
    Frames (b.ry s p m) (z.knot b.L s p m) (z.knot b.U s p m) := by
  unfold ry hot yTab
  rw [ite_eq_left hs,ite_eq_left hp]
  exact tablet_frames _

theorem fy₂ {s p} (hs : z.Live s) (hp : z.Has p) :
    Frames (b.ry₂ s p) (z.knot₂ b.L s p) (z.knot₂ b.U s p) := by
  unfold ry₂ hot₂ y₂Tab
  rw [ite_eq_left (And.intro hs hp)]
  exact tablet_frames _

theorem fl {s t p k} (h : z.Pairing s t p k) :
    Frames (b.rl s t p) (z.glaze b.L s t p) (z.glaze b.U s t p) := by
  unfold rl lens lensTab
  rw [ite_eq_left (show z.Wraps s t p from ⟨_,h⟩)]
  exact tablet_frames _

end Span

end OAI.NumberTheory.RankCircuits.Square
