module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Turnout
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Trio.Rounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Backstage.OnAir.AirCheck
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Foliage
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.TuneClean
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.API
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Consonant
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.ShaderQuotes

/-!
# Combining racks, short cells and casts

Launching the kernel theorem. `Gig` collects the assumptions that don't
involve movement formulas on trios: rack properties at all fees to
install depth; short-cell detect/match; full and dotted venues fit;
critical isomorphism to dotted channels (`BandSet.cool`, using that
the dotted mass is one). Combined with movement formulas per trio,
we achieve the pilot's `Eye`. Also, we see how to use the quote formula to
obtain the movement formulas needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

open Studio CMP Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Channel

namespace BandSet

lemma cool (B : BandSet U p ι) (e : Edge B.J) (w : Win) (mass : w.mass = 1)
    (season : ∀ n, ∃ t : Season K, Canopy (U.F n) t {e.x.val} ∧
      t.b e.y = 1 ∧ t.rug e.y = 0) :
    Function.Bijective (wire (left (B.view e w) (a := 0) le_rfl)) := by
  apply Tower.Hom.L_bijective
  intro n
  obtain ⟨_, c, one, free⟩ := season n
  let l := LoomTree.nil (a := shortRoad K) (P := Pole K) e.x
  have l' := e.loom K w
  rw [Finset.pair_comm] at l'
  have hy : e.y.val ∉ ({e.x.val} : Finset ℕ) := by simpa using e.val_ne.symm
  have hx := Finset.mem_singleton_self e.x.val
  have edge : {e.cut K w} = insert (seam e.y.val e.x.val (w.run K)) (∅ : Set (Paint K)) := by
    simp [Edge.cut, side_root]
  exact c.critical_cap l hy hx free (by rw [Win.run_mass, mass, one])
    .zero l' edge (tuner p) hx (Set.empty_subset _)

end BandSet

structure BandSet.Gig (B : BandSet U p ι) (b : Board) : Prop where
  sound : B.wing.Sound.{0}
  card : B.J.card = 4
  rider : Rider p b
  racks : B.Racks b
  cool (e : Edge B.J) (n : ℕ) : ∃ t : Season K, Canopy (U.F n) t {e.x.val} ∧
      t.b e.y = 1 ∧ t.rug e.y = 0
  full (e) : Cast.Full B b e
  thin (e) : Cast B b e (b.dot e 0) (dotHeight b)
  starts (d : Holes) (T : Trio B b d) (w) :
    0 < w → w ≤ B.kit.w → T.Starts rider w

namespace BandSet.Gig

variable {B : BandSet U p ι} {b : Board} (g : B.Gig b)

include g
lemma nonempty : Nonempty ↥B.J :=
  (Finset.card_pos.mp (by rw [g.card]; decide)).to_subtype

lemma dots : Trio.Dots g.rider B := by
  intro e he
  exact ⟨Trio.dot_wire g.rider g.card e, (g.thin e).y 0,
    B.cool e _ (g.rider.toReady.dot_spec e 0).1 (g.cool e),
    fun _ hi => (g.thin e).dots _ he g.rider.coversDot hi⟩

variable {d : Holes} (T : Trio B b d)

lemma accord (w) (hw : 0 < w) (le : w ≤ B.kit.w) :
    T.mix.Accord (panel p b) w :=
  T.roundtable g.rider g.card g.racks w g.dots (g.starts d T w hw le)

lemma air (h : ∀ e, (g.full e).Hooks T) :
    T.mix.OnAir (panel p b) B.wing where
  toBase := T.base g.racks fun e => ((g.full e).atlas 0).some
  sound := g.sound
  nonempty := g.nonempty
  fast := T.fast g.racks
  wx := T.mix_wx
  receives e := (g.full e).receives T g.sound g.card (h e)
  accord := g.accord T

theorem eye (h : ∀ e, (g.full e).Hooks T) :
    T.pilot.Eye (panel p b) :=
  (g.air T h).eye

end BandSet.Gig

open ENV

lemma Tile.quotes {A : Type} [CommRing A] {I : Kit p ι} (t : Tile p A)
    (b : I.Basic) (g : t.Good) {N F} (m : t.Marked I N F)
    (i) (d : t.d = -i) :
    (Shader.ofKit I).Quotes t.T i t.b t.u t.v t.v (t.T.Z ^ N) (t.cInt I F) := by
  obtain ⟨M, h, e⟩ := m.clears
  have z := Shader.quotes_of_moves (i := i) b (WithBot.coe_le_coe.mpr g.qb)
    (WithBot.coe_le_coe.mpr g.uq) h.moves e
  have eq : t.q + i = t.v := by rw [q, d, neg_add_cancel_right]
  rw [eq] at z
  have mat : (jump p t.u t.q ^ I.n • I.up t.q t.b).map t.T.x =
      t.T.x (jump p t.u t.q) ^ I.n • (I.up t.q t.b).map t.T.x := by
    ext
    simp [smul_eq_mul]
  rwa [mat] at z

variable {B : BandSet U p ι} {b : Board} {e : Edge B.J}

lemma Cast.tests {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {I : Kit p ι'} (k : Cast.Full B b e) {d : Paint K}
    {M : Matrix ι' ι' ((B.edge b e 0).line ⟶l (B.edge b e d).line)}
    (card : B.J.card = 4) (basic : I.Basic)
    (h : (Shader.ofKit I).Hop (B.house b e) b.B b.C b.C b.C M) :
    k.Tests I ((B.house b e).towerUp h.le) M := by
  intro c g t N F tile m
  have fx : ∀ z ∈ c.x.gap.zone, ix p b.B z = tile.b := fun _ hz =>
    (g.x b.B (by simp [Mic.fullCuts]) _ hz).trans (k.rider.placed.high _)
  have cx : ∀ z ∈ c.x.gap.zone, ix p b.C z = tile.u := fun _ hz =>
    (g.x b.C (by simp [Mic.fullCuts]) _ hz).trans (k.rider.placed.mid _)
  have cy : ∀ z ∈ c.y.gap.zone, ix p b.C z = tile.v := fun _ hz =>
    (g.y b.C (by simp [Mic.fullCuts]) _ hz).trans (k.rider.placed.mid _)
  have good := (k.lit d c t g card k.rider.coversFull).good
  exact h.formula t (k.over d) fx cx cy cy (tile.quotes basic good m _ rfl)

lemma BandSet.Gig.played (g : B.Gig b) : B.Played b where
  counter := (panel p b).counter g.sound.under.toBasic
  eye T v := g.eye T fun e => by
    let k := g.full e
    obtain ⟨M, h, agree⟩ := v.agrees e
    exact ⟨k.tests g.card g.sound.upper.toBasic (v.flapHop e),
      M, k.tests g.card g.sound.under.toBasic h, agree⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
