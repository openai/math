module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet.Works
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Outfit
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Engine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Engine.Listen
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Contact

/-!
Upper Movement criterion.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter Scale CX

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)} {a : Dust F}

namespace Engine

variable (G : Engine a)

def Connects (spin : a.X.Spin) : Prop :=
  ∀ z h, ∃ v : Aqp I, G.coef v = spin.single z h ∧ ∀ n i, v.val n i = (z n i : ℝ)

variable {spin : a.X.Spin}
  (glyph : GlyphAPI K) (links : G.Connects spin)
  (st : G.m.Stirs spin)

variable {p : ℕ} [Fact p.Prime] {D J : Type}
  [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J]

include glyph

def dress {R : Rotor K p J} (s : R.Sound) (b : R.Lesser G.l) :
    Worn (style G.m) G.S R.X (G.fleet.roll R) :=
  outfit G.hall G.ok G.guides s (glyph.letter s b)

lemma calm {r} {op : a.X.Op a.X ∅ r} (inter : G.m.Inter op) :
    G.fleet.Calm G.S G.l op :=
  fun s b _ _ _ _ e i j =>
    calm_move G.hall G.guides inter (glyph.letter s b i j) e

include st in
lemma league {R : Rotor K p J} (s : R.Sound) (b : R.Lesser G.l) :
    (G.fleet.roll R).League G.S spin where
  glides := (G.dress glyph s b).glides G.hall
  stirs := fun _ _ _ _ e _ _ _ i j => stir_move G.hall G.guides st (glyph.letter s b i j) e _
  triangle {x y z E P H _ _ _} e g h t := by
    apply (G.dress glyph s b).triangle G.hall h.ne
    have u := G.hall.triangle e.turn.ne g.ne h.ne e.turn.nonneg g.nonneg h.nonneg
      e.turn.short g.short h.short t
    rwa [seam_turn, Set.pair_comm] at u

include links in
lemma turns {R : Rotor K p (D × J)} {w : Wind J}
    (s : R.Sound) (b : R.Lesser G.l)
    (xat : ∀ q, (Wind.place q).toPlace ∉ G.S → w.XAt R q (Wind.Hit G.l q)) :
    (G.fleet.roll R).Turns G.S spin w := by
  have rc := G.recital R (glyph.letter s b)
  have batch (q : Bells I) (tick : Tick G.S q) :=
    tick.outside.mono fun _ h i => xat _ (h i)
  refine ⟨⟨?_⟩, ?_⟩
  · intro x y E P r v q j t e g tick foll nn ce cg nz i k qp
    obtain ⟨z, l, tr⟩ := links _ qp
    have g' : a.X.Covers {seam x y P} (Roll.traceCut x y E P q t) := by rwa [seam_turn] at cg
    rw [← l]
    exact rc.trace G.hall tick (batch _ tick) s e g foll ce g'
      (a := ⟨t, nn⟩) (a.X.covers_subset (Set.singleton_subset_iff.mpr (.inl rfl))) i k z tr
  · intro x y E r c q t e tick notch nn ce i k hd hc
    obtain ⟨z, l, hz⟩ := links _ hd
    choose u m hu using fun j => links _ (hc j)
    simp only [← l, ← m]
    refine rc.recurs G.hall tick (batch _ tick) e notch ce (a := ⟨t, nn⟩)
      (a.X.covers_subset (Set.singleton_subset_iff.mpr (.inl rfl))) i k z u ?_ hu
    intro n i
    simp [hz, Roll.denomRow]

include links st

theorem works : G.fleet.Works G.S G.l G.coef spin where
  one := G.one
  snip := G.snip
  league := G.league glyph st
  turns := G.turns glyph links
  pass s b t c := (G.dress glyph s b).pass G.hall (G.dress glyph t c)
  calm z := G.calm glyph (coef_inter G.pay z)
  intertwine s b t c rel := (G.dress glyph s b).braid G.hall
    (G.dress glyph t c) rel (fun P _ _ u i j => P.rel_const G.pay u _)
  factors {p _ J _ _ R} n s b := by
    have rs := s.twist n
    have rb : (R.twist n).Lesser G.l := (Rotor.lesser_twist_iff ..).2 b
    have ts : (Rotor.tate K p MonoT n).Sound := Rotor.sound_tate ..
    have tb : (Rotor.tate K p MonoT n).Lesser G.l := Rotor.lesser_tate n G.l
    apply (G.dress glyph rs rb).factors G.hall (G.dress glyph ts tb) (G.dress glyph s b)
    intro z i j
    simp [Rotor.twist, Rotor.tate, Rotor.trivial, inv_pow, TimeGroup.scale_ne_zero]

end Engine

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
