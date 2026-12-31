module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Reach
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Ports

/-!
# Crossings on windows

For any two chart slots there is *at most* one arrow between them on this
window compatible with all coordinates (because coordinates are eventually
monic). Call them crossed when `crossing` (choice by that criterion) is
such an arrow. The reach test shows that slots are crossed for the duration
claimed. This gives the actual window arrows and even their local meaning;
one can read these arrows via the entry pictures in any sufficiently precise
coordinate (there they are just inclusions).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed Price
open scoped Ac

set_option autoImplicit false

namespace Yoke
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
  {W U : o.Width}
local notation "K" => T.K n

section
variable (v : FinPlace (T.K n)) {a b : ℝ}

open Classical in
/-- Arrow on the window if crossed (otherwise dummy). -/
@[no_expose] def crossing (hab : a ≤ b) (c d : Chart K) :
    Mor (y.L.winAt v a b (y.slot c)) (y.L.winAt v a b (y.slot d)) :=
  if h : ∃ f, ∀ U, f ≫ₐ y.pool v hab d U = y.pool v hab c U then h.choose else 0

/-- Crossed: `crossing` carries coordinates to coordinates on this window. -/
def Crossed (hab : a ≤ b) (c d : Chart K) : Prop :=
  ∀ U, y.crossing v hab c d ≫ₐ y.pool v hab d U = y.pool v hab c U

private lemma narrow (hab : a ≤ b) (c d : Chart K) {f}
    (e : f ≫ₐ y.pool v hab d U = y.pool v hab c U) (h : W.w ≤ U.w) :
    f ≫ₐ y.pool v hab d W = y.pool v hab c W := by
  rw [← y.pool_zoom _ _ _ h, ← Mor.seq_assoc, e, y.pool_zoom _ _ _ h]

end

variable {y} {v : FinPlace (T.K n)} {a b : ℝ} {c d c' d' : Chart (T.K n)}

/-- Reach test gives the crossing. -/
theorem Reach.crossed {D : ℝ} (h : y.Reach v D c.p.f d.p.f)
    (hab : a ≤ b) (hD : b - a ≤ D) :
    y.Crossed v hab c d := by
  obtain ⟨W, hw⟩ := higher o (max c.p.f.mass d.p.f.mass)
  obtain ⟨hc, hd⟩ := max_le_iff.mp hw
  have lift (V : o.Width) (hle : W.w ≤ V.w) :
      ∃ f, f ≫ₐ y.pool v hab d V = y.pool v hab c V := by
    apply (y.pool_monic v hab (hd.trans hle)).exists_lift
    rw [y.pool_strip _ _ (hc.trans hle), y.pool_strip _ _ (hd.trans hle)]
    exact h V (hc.trans hle) a b hab hD
  have all : ∃ f, ∀ U, f ≫ₐ y.pool v hab d U = y.pool v hab c U := by
    obtain ⟨f, hf⟩ := lift W le_rfl
    refine ⟨f, fun U => ?_⟩
    rcases le_total U.w W.w with he|he
    · exact y.narrow v hab _ _ hf he
    obtain ⟨g, hg⟩ := lift U he
    have eq : f = g := (y.pool_monic v hab hd).cancel.mp
      (hf.trans (y.narrow v hab _ _ hg he).symm)
    exact eq.symm ▸ hg
  intro U
  rw [crossing, dite_eq_left all]
  exact all.choose_spec U

variable {hab : a ≤ b}

theorem Crossed.monic (h : y.Crossed v hab c d) :
    (y.crossing v hab c d).Monic := by
  obtain ⟨W, hw⟩ := higher o c.p.f.mass
  apply Mor.Monic.of_seq (g := y.pool v hab d W)
  rw [h W]
  exact y.pool_monic v hab hw

theorem Crossed.eval (h : y.Crossed v hab c d) (hc : W.w = c.w) (hd : W.w = d.w) :
    y.crossing v hab c d ≫ₐ (y.L.winAt v a b).map (y.ev d W) =
      (y.L.winAt v a b).map (y.ev c W) := by
  rw [← y.pool_ev v hab hd, h W, y.pool_ev v hab hc]

/-- Cutting and translating (or more generally along any tide). -/
theorem Crossed.tide (h : y.Crossed v hab c d)
    {s t : ℝ} {hst : s ≤ t} (h' : y.Crossed v hst c d)
    (T' : y.Tide v a b s t) :
    T'.F.map (y.crossing v hab c d) ≫ₐ T'.ch (y.slot d) =
      T'.ch (y.slot c) ≫ₐ y.crossing v hst c d := by
  obtain ⟨W, hw⟩ := higher o d.p.f.mass
  apply (y.pool_monic v hst hw).cancel.mp
  rw [Mor.seq_assoc, ← y.pool_tide v hab hst, ← Mor.seq_assoc,
    ← AF.map_seq, h W, Mor.seq_assoc, h' W, y.pool_tide v hab hst]

/-- Slot stationarity used for translation. -/
def crossingClock (y : Yoke o T n) : y.L.Stationary := (y.M.shift n).loose .all

theorem Crossed.cut (h : y.Crossed v hab c d)
    {s t : ℝ} {hst : s ≤ t} (h' : y.Crossed v hst c d)
    (ha : a ≤ s) (hb : b ≤ t) :
    y.crossing v hab c d ≫ₐ (y.L.win v (y.slot d)).ch a b s t =
      (y.L.win v (y.slot c)).ch a b s t ≫ₐ y.crossing v hst c d :=
  h.tide h' (y.cutTide v ha hb)

theorem Crossed.translate (h : y.Crossed v hab c d)
    {t : ℝ} {ht : a + t ≤ b + t} (h' : y.Crossed v ht c d) :
    let s := y.crossingClock
    let tr X := ((s.iso v t).app X).hom.seg a b
    (s.shift v t).map (y.crossing v hab c d) ≫ₐ tr (y.slot d) =
      tr (y.slot c) ≫ₐ y.crossing v ht c d :=
  h.tide h' (y.shiftTide v y.crossingClock t a b)

/-- Crossing plays the identity cue. Here we spell this out with the axes
overridden by `m`, so composition across different axes works directly. -/
theorem crossing_plays (y : Yoke o T n) (m : o.Axes)
    (h : (y.atAxes m).Crossed v hab c d) :
    Plays (y.port (.seg v a b hab) m c) (y.port (.seg v a b hab) m d)
      ((y.atAxes m).crossing v hab c d) (pause K m) := by
  intro W _
  refine ⟨W, trivial, Fits.id le_rfl, ?_⟩
  rw [y.act_id, AF.map_aid, Mor.seq_aid]
  exact h W

/-- In particular the square commutes for two arrows playing a common cue. -/
theorem crossing_square (y : Yoke o T n) {m l : o.Axes} {f g} {z : Cue K m l}
    (h : (y.atAxes m).Crossed v hab c d)
    (h' : (y.atAxes l).Crossed v hab c' d')
    (hf : Plays (y.port (.seg v a b hab) m c) (y.port (.seg v a b hab) l c') f z)
    (hg : Plays (y.port (.seg v a b hab) m d) (y.port (.seg v a b hab) l d') g z) :
    (y.atAxes m).crossing v hab c d ≫ₐ g =
      f ≫ₐ (y.atAxes l).crossing v hab c' d' :=
  ((y.crossing_plays m h).seq hg).agree (hf.seq (y.crossing_plays l h'))
    (.of_forall (fun _ => rfl))

/-- In particular, commuting square with restrictions, chart changes and
radices. -/
theorem Crossed.square (h : y.Crossed v hab c d) (h' : y.Crossed v hab c' d')
    {i : Ix} (hc : Move c c' i) (hd : Move d d' i) :
    y.crossing v hab c d ≫ₐ (y.L.winAt v a b).map (y.shuttle d d' i) =
      (y.L.winAt v a b).map (y.shuttle c c' i) ≫ₐ y.crossing v hab c' d' :=
  y.crossing_square h h' (y.shuttle_plays _ y.m hc) (y.shuttle_plays _ y.m hd)

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
