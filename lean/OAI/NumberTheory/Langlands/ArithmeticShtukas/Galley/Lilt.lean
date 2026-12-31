module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup.CupLeft
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Focus
import OAI.NumberTheory.Langlands.Probe.Show

/-!
# Slice prices at a cup

Independent of coverage of the *slice*. Any ticket taking compressed
ink to full-bay ink also registers slice prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open LatticeModifications Emission PIT Supply Probe _root_.CategoryTheory DG AxisSum

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {F : Face} {L : Layout S}
  {σ τ : Type} [Fintype σ] [Fintype τ] {d : σ → ℕ} {e : τ → ℕ}
  {s : Lab.Stencil (σ ⊕ τ) F} {l : Lab.Stencil σ F}
  [Db.Law]

namespace Aperture

variable {z : Bow x} {w : S.Move} {b : Dock z F L}

section
variable {A : Aperture z F d}

theorem Ticket.light (h : A.Ticket b w) :
    Light.post (A.light b w) (DMap.mk (x.haul w).stir) = A.light b 1 := by
  rw [Light.post, DMap.diag_mk]
  have t := DMap.mk_eq.mpr ⟨h.iso⟩
  rw [DMap.mk_comp, lamp,lamp,DMap.mk_rep,DMap.mk_rep] at t
  exact t

end

variable {A : Aperture z F (Sum.elim d e)}

/-- The literal restricted light's representative (not choosing a new one). -/
abbrev lilt (A : Aperture z F (Sum.elim d e)) (b : Dock z F L) (w : S.Move) (y : τ → ℚ) :=
  (resL d e y x.C).enh.comp (A.lamp b w)

variable (y : τ → ℚ)

abbrev tune (A : Aperture z F (Sum.elim d e)) (b : Dock z F L) (w : S.Move) (y : τ → ℚ) :
    Light b.D x.metal d :=
  DMap.mk (A.lilt b w y)

theorem tune_def :
    A.tune b w y = A.light b w ≫ (resL d e y x.C).arr := by
  rw [tune,lilt,DMap.mk_comp,lamp,DMap.mk_rep]
  rfl

theorem Ticket.tune (h : A.Ticket b w) :
    Light.post (A.tune b w y) (DMap.mk (x.haul w).stir) = A.tune b 1 y := by
  rw [tune_def,tune_def,← h.light,Light.post,Light.post,Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (DMap.diag_pull _ _).symm

theorem Ticket.of_tune [ComparisonAPI] (h : A.Ticket b w)
    (hfull : Light.Shines (A.tune b 1 y) F.cone l b.price 1) :
    Light.Shines (A.tune b w y) F.cone l b.price 1 := by
  rw [← h.tune y] at hfull
  intro z m n
  refine ⟨fun g => ?_⟩
  apply DMap.shows_of_trans (shows_diag d g.complete g.complete (x.shows_haul w) m)
  rw [one_mul]
  exact (hfull m n).shows g

end Aperture

namespace Cup.Good
variable {T : Theme I} {p : Port x T} {m : T.Records} {s' : Lab.Stencil σ F}
  [BrewLaw] [InkLaw] [U.CI] [Rollout.Tools] [RoofLaw] [SealLaw] [PrismLaw] [PricingAPI]
  (age : p.Ripe m F L)
include age
local notation "b" => p.dock m F L

theorem top_eq {a : Cup p m F s' d} (g : a.Good L) (wash : Wash s') (c) :
    a.aperture.light (b c) 1 = g.lamp c x.mint := by
  obtain ⟨t⟩ := (age.brewed c).sightline (InkLaw.good x)
  obtain ⟨i⟩ := g.focus t age wash
  exact (DMap.mk_rep _).symm.trans ((DMap.mk_eq.mpr ⟨i.iso⟩).trans (DMap.mk_rep _))

variable {a : Cup p m F s (Sum.elim d e)} (g : a.Good L) (wash : Wash s)
    (y : τ → ℚ) (k : s.EdgeL l y)
include g wash k

/-- Slice full ink is the studio lamp at the restricted pencil. -/
theorem tune_eq (c) :
    a.aperture.tune (b c) 1 y = (g.left y k).lamp c x.mint := by
  rw [Aperture.tune_def, g.top_eq age wash]
  exact ((p.bill m F L).studio.lamp_left F.cone c x.mint g.pencil y k).symm

/-- Slice price display. -/
theorem tune_shines (c) :
    Light.Shines (a.aperture.tune (b c) 1 y) F.cone l (b c).price 1 := by
  rw [g.tune_eq age wash y k]
  exact ((age.brewed c).steeped _ _).shines (InkLaw.good x)

theorem tune_shines_bay [S.Pulls] [ComparisonAPI] {w : S.Move} (bay : Bay L w) (c) :
    Light.Shines (a.aperture.tune (b c) w y) F.cone l (b c).price 1 :=
  ((g.opens age wash c).ticket (age.brewed c).ready bay).of_tune y (g.tune_shines age wash y k c)

end Cup.Good

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
