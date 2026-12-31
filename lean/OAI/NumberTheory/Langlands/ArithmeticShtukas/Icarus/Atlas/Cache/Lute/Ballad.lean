module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Lyre

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Polish

/-!
# Epic triangle via an actual Route

For a bare Epic pose, we must ultimately activate the hypotheses
below for the chosen crossing: the Trip uses the prescribed Lute Post,
and the crossing is a Route on the Rein of this trip.

Crucially we do **not** need the sparse PG pair (denominator, numerator)
to count as some preferred paired match on the crossing; the Route
assertion is sufficiently flexible to compare it via Concord.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac
open _root_.CategoryTheory DG Emission
open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}
namespace Cache.Lute

variable [Horizon]
variable {z : Cache k n T} {f : Face} (l : z.Lute f c)

abbrev Arrow :=
  (hall (z.noonScene f l.way)).C ⟶ (hall (x.horn f c l.e)).C

abbrev Yd :=
  tag (z.noonScene f l.way) l.X.widen

abbrev Ya :=
  tag (x.horn f c l.e) (.id _)

abbrev Routed {a} (t : l.Trip a) (p : l.Arrow) :=
  ∃ μ : Filter l.b.line, Nonempty (t.rein.Route l.Yd l.Ya μ p.h)

abbrev Played (p : l.Arrow) : Prop :=
  ∃ (a : l.Honors) (t : l.Trip a), t.post = l.post ∧ l.Routed t p

variable {l} {a : l.Honors} {t : l.Trip a} {μ : Filter l.b.line} {p : l.Arrow}
variable (r : (l.fixed t).rein.Route l.Yd l.Ya μ p.h)
variable (u : Window k f l.e) (b : Wick.Bleach (x.finish l.e) f)

-- Shoot.mx_id, as in ../../../../../LatticeModifications/Emission/IdScan (without its import).
set_option backward.isDefEq.respectTransparency.types false in
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [Horizon] in
private lemma id_shoot {I : Type} {M : Machine I} (g : Grain M.N) :
    (Shoot.id M g).mx = MX.id M g.box := by
  funext _ _ i j
  cases i; cases j
  simp [MX.id,Mat.id,Mat.rows]
  rfl

private lemma idmatch {x' : Grain _} {y' : Grain _}
    (h : l.trail.passer.Wrapped x'.box y'.box) :
    l.trail.passer.Matched (Shoot.id _ x').mx (Shoot.id _ y').mx := by
  rw [id_shoot, id_shoot]
  exact h.mono fun _ => Cart.Enamel.Matched.id

theorem holds (j : Cart.Sparse l.X.hedge) {s v} (e : (mapKey f).edge s v) :
    r.Carries
      (l.Yd.map (.vertical (G := l.X.short.grove.graph) j e))
      (l.Ya.map (.vertical (G := l.Y.full.grove.graph) (a.vertex j) e)) :=
  r.carries_tuned ((l.fixed t).direct _ _ (idmatch (t.seed (j,s)).wrapped))

def finale : Address (l.m.pigeon c) (tag (z.noonScene f l.way) (.id _))
    u.pigeon (tag (x.horn f c l.e) (b.aperture (c.fstBurst V))) p.h
    (J := mapKey f) where
  iso i s := r.app (l.entry i s)
  vert i _ _ e := holds r (l.pin i) e

theorem ratios (gr : Verdant n f c) (h : l.Sound) :
    (finale r u b).Ratios := by
  intro i j g q s
  refine ⟨(),?_⟩
  intro ed ea gD gA d e
  have : IsIso (l.Yd.map (l.ld g q s)) := ed
  have : IsIso (l.Ya.map (l.rd u b g a s)) := ea
  have w : r.Carries (x := l.entry i s) (y := l.entry j s) gD gA :=
    r.carries_ratio (q := l.ld g q s) (p := l.ln g q s)
      (q' := l.rd u b g a s) (p' := l.rn u b g a s)
      d e
      (.of_forall fun _ => l.concord u b g q t gr h)
  exact w

theorem relay (gr : Verdant n f c) (h : l.Sound) (hp : l.Played p) :
    Nonempty (Relay (l.m.signal c) (tag (z.noonScene f l.way) (.id _))
      u.signal (tag (x.horn f c l.e) (b.aperture (c.fstBurst V))) p.h) := by
  obtain ⟨a,t,post,g⟩ := hp
  have e : t = l.fixed t := by cases t; cases post.symm; rfl
  rw [e] at g
  obtain ⟨_,⟨r⟩⟩ := g
  exact ⟨(finale r u b).relay (ratios r u b gr h)⟩

end Cache.Lute
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
