module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stage.Run.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Query
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stage.Deal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Core.Seat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Query.Divide

/-!
# Trials with the cameo axis

A `Cameo` solves (approximately) the three unary queries
after tensoring with the z coupon, for tip windows.
Here also transfer lemmas for these questions:
it suffices to solve in isomorphic coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Double.CoverM.Query

open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I J K : Type} {b : Budget α} {R : Realization} [R.World]
variable {B : α → AxBlock ℝ I} {Z : α → AxBlock ℝ J} {U : α → AxBlock ℝ K}

def sectionQ (X Y : Token R b B) (g : Y.obj ⟶ X.obj) : Query R b B :=
  ⟨X, X, Y, X, 𝟙 _, g, 𝟙 _⟩

def retractionQ (X Y : Token R b B) (g : Y.obj ⟶ X.obj) : Query R b B :=
  ⟨Y, X, Y, Y, g, 𝟙 _, 𝟙 _⟩

def exactQ (X Y : Token R b B) (g : X.obj ⟶ Y.obj) : Query R b B :=
  ⟨X, X, Y, Y, 𝟙 _, 𝟙 _, g⟩

variable {p : ∀ i, Forked (Z i).s (B i).s (U i).s} {H : Token R b Z}
variable {X Y : Token R b B}
variable {e : α → ℝ}

private lemma tid {T : Seen R b Z} {X : Seen R b B} {W : Seen R b U}
    (i : (Seen.tensor p).obj T X ≅ W) :
    (Seen.tensor p).map (𝟙 T) (𝟙 X) ≫ i.hom = i.hom ≫ 𝟙 _ := by
  rw [BiAdd.map_id,Category.id_comp,Category.comp_id]

lemma tensor_section {g : Y.obj ⟶ X.obj}
    (X' Y' : Token R b U) (g' : Y'.obj ⟶ X'.obj)
    (x : (Seen.tensor p).obj H.obj X.obj ≅ X'.obj)
    (y : (Seen.tensor p).obj H.obj Y.obj ≅ Y'.obj)
    (lx : (H.rig.times p X.rig).LIso X'.rig x)
    (ly : (H.rig.times p Y.rig).LIso Y'.rig y)
    (sq : (Seen.tensor p).map (𝟙 H.obj) g ≫ x.hom = y.hom ≫ g')
    (h : ∃ f, X'.rig.Lift Y'.rig f ∧ ∀ s : Sonde R b U,
      s.sense.len.rk ((𝟙 X'.obj - f ≫ g') s) ≤ ENNReal.ofReal (e s.i)) :
    ((sectionQ X Y g).tensor p H).Approx e := by
  refine (via_iso ((sectionQ X Y g).tensor p H) (sectionQ X' Y' g') x x y x lx ly
    (tid x) sq (tid x)).1.approx ?_
  simp only [Approx, sectionQ, Category.id_comp]
  exact h

lemma tensor_retraction {g : Y.obj ⟶ X.obj}
    (X' Y' : Token R b U) (g' : Y'.obj ⟶ X'.obj)
    (x : (Seen.tensor p).obj H.obj X.obj ≅ X'.obj)
    (y : (Seen.tensor p).obj H.obj Y.obj ≅ Y'.obj)
    (lx : (H.rig.times p X.rig).LIso X'.rig x)
    (ly : (H.rig.times p Y.rig).LIso Y'.rig y)
    (sq : (Seen.tensor p).map (𝟙 H.obj) g ≫ x.hom = y.hom ≫ g')
    (h : ∃ f, X'.rig.Lift Y'.rig f ∧ ∀ s : Sonde R b U,
      s.sense.len.rk ((𝟙 Y'.obj - g' ≫ f) s) ≤ ENNReal.ofReal (e s.i)) :
    ((retractionQ X Y g).tensor p H).Approx e := by
  refine (via_iso ((retractionQ X Y g).tensor p H) (retractionQ X' Y' g') y x y y lx ly
    sq (tid y) (tid y)).1.approx ?_
  simp only [Approx, retractionQ, Category.comp_id]
  exact h

lemma tensor_exact {g : X.obj ⟶ Y.obj}
    (X' Y' : Token R b U) (g' : X'.obj ⟶ Y'.obj)
    (x : (Seen.tensor p).obj H.obj X.obj ≅ X'.obj)
    (y : (Seen.tensor p).obj H.obj Y.obj ≅ Y'.obj)
    (lx : (H.rig.times p X.rig).LIso X'.rig x)
    (ly : (H.rig.times p Y.rig).LIso Y'.rig y)
    (sq : (Seen.tensor p).map (𝟙 H.obj) g ≫ y.hom = x.hom ≫ g')
    (h : ∃ f, X'.rig.Lift Y'.rig f ∧ ∀ s : Sonde R b U,
      s.sense.len.rk ((g' - f) s) ≤ ENNReal.ofReal (e s.i)) :
    ((exactQ X Y g).tensor p H).Approx e := by
  refine (via_iso ((exactQ X Y g).tensor p H) (exactQ X' Y' g') x x y y lx ly
    (tid x) (tid y) sq).1.approx ?_
  simp only [Approx, exactQ, Category.id_comp, Category.comp_id]
  exact h

end BSD.P4.Double.CoverM.Query

namespace BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat Short
open Germ

variable {R : Realization} [R.World] {N : Model R} {P : Stage N}
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit}

namespace Stage

namespace Run

variable (r : P.Run b B)

abbrev tokenY : Token R b B := ⟨_, r.rigY, r.dirY.wire_repr r.costY⟩
abbrev tokenC : Token R b B := ⟨_, r.rigC, r.dirC.wire_repr r.costC⟩
abbrev tokenE : Token R b B := ⟨_, r.rigE, r.dirE.wire_repr r.costE⟩
abbrev tokenP (t : Cut ℝ) : Token R b B := ⟨_, r.rigP t, r.dirY.pin_repr ..⟩

abbrev qShort := Query.sectionQ (r.tokenP P.short) r.tokenY (r.readY P.short)
abbrev qMid := Query.retractionQ (r.tokenP P.mid) r.tokenY (r.readY P.mid)
abbrev qComparator (g : r.wireE ⟶ r.wireC) := Query.exactQ r.tokenE r.tokenC g

structure Trials {Z D} (f : Foyer Z B D) (H : Token R b Z) (err : α → ℝ) : Prop where
  short : (r.qShort.tensor (Core.Paired.fork f) H).Approx err
  mid : (r.qMid.tensor (Core.Paired.fork f) H).Approx err
  comparator (g) (hg : r.Compatible g) : ((r.qComparator g).tensor (Core.Paired.fork f) H).Approx err

end Run

variable (P) in
structure Cameo where
  deal : P.Deal
  trials {α : Type} {b : Budget α} {B Z D} (r : P.Run b B) (s : Seat N b Z)
      (joint : Foyer Z B D) (sd : Seat N b D) (t : P.Tip b) :
    r.Trials joint (deal.coupon s t.toWindow) (t.error r.c.val)

end Stage
end BSD.P4.Double.CoverM

end OAI.NumberTheory.BirchSwinnertonDyer
