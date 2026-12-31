module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lodging
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Thermos
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord.Retune

/-!
# Eligibility of actual caps

`Rig` collects the elementary geometric conditions on a patch staff:
covers, chord, polishing, ability to charge fares. D-independent.
`Cool` adds a sufficiently large depth.

We use only explicitly finitely many geometric configurations (`Room`).
No need to quantify coupons or cross travel on general syntax.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open Board Filter
open scoped NNReal

def Board.part (b : Board) (K : Type) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {J : Finset ℕ} (e : Edge J) (p : Board.Pane) : Set (Paint K) :=
  {e.cut K (b.pane e p)}

namespace Bench

variable (Q : Bench A p I)

/-- Member of the near edge pane in a triangle cut set. -/
lemma near_member (t : Triangle Q.J) :
    t.i.cut K (Q.b.pane t.i t.p) ∈ (t.tree Q.b).cut K := by
  rw [t.cut K]; exact Set.mem_insert ..

abbrev tc (t : Triangle Q.J) := Q.socket t.i.y Q.b.C ((t.tree Q.b).cut K)
abbrev tb (t : Triangle Q.J) := Q.socket t.i.x Q.b.B ((t.tree Q.b).cut K)

/-- From near leaf on the triangle, using the actual subpane. -/
def veer (t : Triangle Q.J) (d d') : Beam (Q.tc t) d (Q.tb t) d' :=
  .op ((Q.tier.move t.i.x t.i.y (side K (Q.b.pane t.i t.p))
    Q.b.B Q.b.C Q.b.C Q.b.C (fare K t.i.x t.i.y d d')).cut
    (Set.singleton_subset_iff.mpr (Q.near_member t))) (fare_le ..)


/-- Half-coupon on full y edges, with loss at most l. -/
def Slip (l : ℝ) : Prop :=
  ∀ (e : Edge Q.J), ∃ f : Holes, 0 ≤ f ∧ (∀ v, f v ≤ l) ∧
    ∀ (u : Tuner) (r : ℝ), 0 ≤ r → ∀ m, ∃ B,
      Coupon ((Q.y e).W.F m)
        ((Q.y e).panes u e.x r)
        (Local.panes [u.trig K e.x] (Q.b.part K e (.half false)) r)
        (Local.panes [u.trig K e.x] (Q.b.part K e (.half true)) r)
        B (drip K e.x f)

lemma Slip.mono {Q : Bench A p I} {l r} (s : Q.Slip l) (e : l ≤ r) : Q.Slip r :=
  fun x => let ⟨f,h,a,b⟩ := s x; ⟨f,h,fun v => (a v).trans e,b⟩

/-- Static law. -/
structure Rig (ok : Holes → Holes → Prop) : Prop where
  infinity : arch ∈ Q.S
  hp : (tuner p).v ∈ Q.S
  cardS : 1 < Q.S.card
  card : Q.J.card = 4
  ready : Q.b.Ready

  vital {x r} : x ∈ Q.J → Level Q.b r →
    Vital (Q.tier.patch x r Q.b.C) p Q.J {x}
  shiny {x r} : x ∈ Q.J → Level Q.b r → ∀ m, ((Q.tier.patch x r Q.b.C).F m).Polished
  chord {x r} : x ∈ Q.J → Level Q.b r → ∀ m, ((Q.tier.patch x r Q.b.C).F m).Chord


  converts {X Y : Fan} : Room Q.b Q.J X → Room Q.b Q.J Y → X ≤ Y →
    ∀ {x r}, x ∈ Y.face → Level Q.b r → (Q.socket x r (Y.cut K)).Crop (X.cut K)
  slip : ∃ l, Q.Slip l
  fits (e) {d d' w w'} : ok d d' → ok w w' →
    (Q.travel e d d').Fits (Q.travel e w w')
  fits_tri (t) {d d' w w'} : ok d d' → ok w w' →
    (Q.veer t d d').Fits (Q.veer t w w')
  tickets : Tickets Q.S ok (4*p)

/-- At all places large enough. -/
structure Cool (ok : Holes → Holes → Prop) : Prop extends Q.Rig ok where
  pos : 0 < (Q.D : ℝ)
  cold {X : Fan} : Room Q.b Q.J X → ∀ {r}, Level Q.b r →
    (Q.socket X.root r (X.cut K)).Focus Q.cold 1
  frost : Q.Color Q.cold 1
  day : Q.Color Q.day 1
  paid : Q.Slip Q.D
  access : Access Q.toRoute ok (4*p)

namespace Rig

variable {Q} {ok} (g : Q.Rig ok)
include g

lemma vary (d) : (Q.vary d).Rig ok :=
  ⟨g.infinity,g.hp,g.cardS,g.card,g.ready,
   g.vital,g.shiny,g.chord,g.converts,g.slip,g.fits,g.fits_tri,g.tickets⟩

lemma handle {X : Fan} (m : Room Q.b Q.J X)
    {x} (hx : x ∈ X.face) {r} (hr : Level Q.b r)
    {L} (eq : X.cut K = L) :
    (Q.socket x r L).Handle p X.face :=
  ⟨((g.vital (m.sub hx) hr).mono (by simpa)).green, eq ▸ fan_loom K X,hx⟩


lemma root {X : Fan} (m : Room Q.b Q.J X) {r} (hr : Level Q.b r)
    {L} (eq : X.cut K = L) :
    (Q.socket X.root r L).Handle p X.face :=
  g.handle m X.rooted hr eq

lemma held : Q.Held where
  vm x := g.root (.vertex x) .a (Fan.vertex_cut ..)
  vx x := g.root (.vertex x) .c (Fan.vertex_cut ..)
  mx e := g.root (.long e) .a (Q.b.fan_cut ..)
  my e := g.handle (.long e) (((_ : Fan).le_vertex _).mp (e.fan_y _)) .a (Q.b.fan_cut ..)
  xx e := g.root (.long e) .c (Q.b.fan_cut ..)
  xy e := g.handle (.long e) (((_ : Fan).le_vertex _).mp (e.fan_y _)) .c (Q.b.fan_cut ..)
  y e := g.root (.long e) .b' (Q.b.fan_cut ..)

lemma bright : Q.Bright where
  vm x := g.shiny x.2 .a
  vx x := g.shiny x.2 .c
  mx e := g.shiny e.x.2 .a
  my e := g.shiny e.y.2 .a
  xx e := g.shiny e.x.2 .c
  xy e := g.shiny e.y.2 .c
  y e := g.shiny e.x.2 .b'


theorem cool [Fabric.ForestTheorem] : ∀ᶠ D in atTop, (Q.vary D).Cool ok := by
  obtain ⟨l,h⟩ := g.slip
  have p1 : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  let F (D : ℝ≥0) (X : {X // Room Q.b Q.J X}) (r : {r // Level Q.b r}) :=
    (Q.socket X.1.root r.1 (X.1.cut K)).Focus (Q.vary D).cold 1
  have f : ∀ᶠ D in atTop, ∀ X r, F D X r :=
    eventually_all.mpr fun X => eventually_all.mpr fun r =>
      ((g.root X.2 r.2 rfl).freeze g.cardS Q.J Q.b).mono fun _ h => h.1
  filter_upwards [g.tickets.access g.infinity (by linarith) Q.J Q.b,
    freeze g.held g.cardS, f, eventually_gt_atTop 0, eventually_ge_atTop l.toNNReal]
    with D acc both al pos dl
  exact ⟨g.vary D,pos,fun x _ r => al ⟨_,x⟩ ⟨_,r⟩,
    both.1,both.2,h.mono (Real.toNNReal_le_iff_le_coe.mp dl),acc⟩


lemma turn (e : Edge Q.J) {r} (hr : Level Q.b r) (u) :
    (Q.socket e.y r (Q.b.rim K e)).Turn u e.y e.x :=
  fun m => (g.chord e.y.2 hr m).coTimer' u (side_nonneg K (Q.b.win e))
    (side_compact ..) (Set.mem_singleton _)

lemma unturn (e : Edge Q.J) {r} (hr : Level Q.b r) (u) :
    (Q.socket e.y r (Q.b.rim K e)).Turn u e.x e.y :=
  fun m => (g.chord e.y.2 hr m).coTimer u (side_nonneg K (Q.b.win e))
    (side_compact ..) (Set.mem_singleton _)

lemma turn_tri (t : Triangle Q.J) (u) :
    (Q.tc t).Turn u t.i.y t.i.x :=
  fun m => (g.chord t.i.y.2 .c m).coTimer' u (side_nonneg K _)
    (side_compact ..) (Q.near_member t)

end Rig

lemma Cool.tour {Q : Bench A p I} {ok} (g : Q.Cool ok) (c : Q.Crossing ok) :
    Q.Tour ok :=
  ⟨c,g.infinity,g.hp,g.toRig.held,g.toRig.bright,g.frost,g.day,g.access,g.fits⟩

end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
