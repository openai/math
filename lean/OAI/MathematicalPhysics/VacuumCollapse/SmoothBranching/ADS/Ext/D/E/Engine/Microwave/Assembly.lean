module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Boiler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.OreSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw

/-!
# Star power from Kiln

We assemble Power (the calibrated paying program).

* Use KilnLaw billing on a whole trial (Market).
* For a coherent transaction, set up the moon computation
  using the following: Penrose metric estimate (Ink) from
  OreVein; Drizzle (Rain) from the common design;
  monochromaticity/support (Vega) and series equations (Round)
  from KilnLaw inside the design geometry. In particular the
  raw queries are inside the optical aperture and can use
  Ether angles.
* Thus read (Print) a transaction. Finish by boiler.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc
open scoped Matrix
open Place Aurora Kiln

/-! ## Billing -/

section
variable [Request] [Design] [Forecast] [Zoom] [E.Size] {b : Book} {o : Office b}

namespace Trial
variable (t : Trial o)

lemma detects p : LiftsOn (t.plus p) gridZ.set := by
  have eq i {a} (ha : IntK a) :
      LiftsOn (fun x : Chit b.page K => x i = a) gridZ.set :=
    (LiftsOn.id.apply i).eq_cartInt (.const _)
      (fun x hx => cartInt_pi.mp (show CartInt x from hx) i)
      (fun _ _ => cartInt_k.mpr ha)
  exact .and (Latch.all fun i => .imp (.const _) (eq i .zero)) (eq _ .one)

variable [MosaicLaw] [BlinkLaw] [Wire] [IntegrationTheory]

lemma lunar : Dawn.Lunar o t.e t.d t.batch :=
  ⟨t.valid, t.stage, t.le, t.good, t.night, t.bound⟩

lemma market [Socket] (law : Dawn o) : t.Market where
  twice _ _ w := (law.receipt t.lunar).total t.self w _
  lift v i p := by
    apply ((t.detects p).comp LiftsOn.id.snd (fun _ h => h.2)).split
    · refine (((law.receipt t.lunar).lift p).apply i |>.comp
        (LiftsOn.id.fst.snd.pair (LiftsOn.id.snd.pair
          ((LiftsOn.const v).pair LiftsOn.id.fst.fst)))
        (fun _ h => ⟨h.1.2, h.2.1, h.1.1⟩)).congr ?_
      exact fun _ h => (ite_eq_left h.2).symm
    · exact (LiftsOn.const 0).congr fun _ h => (ite_eq_right h.2).symm
  opens {v u i c p x} w hx ne := by
    unfold raw at ne
    split at ne
    · rename_i e
      exact ((law.receipt t.lunar).live hx e.1 w
        (fun z => ne (congrFun z i))).1
    · contradiction

end Trial

/-! ## The moon slot -/

namespace Query
open Kiln.Ore
variable (q : Query o)

abbrev moon : Moon o :=
  ⟨q.e, q.batch, q.d, q.p, q.c, q.x⟩

lemma right [MosaicLaw] [BlinkLaw] [Wire] [IntegrationTheory] : q.moon.Right :=
  ⟨q.valid, q.stage, q.le, q.good, q.night, q.bound, q.plus.1, q.int, q.plus.2,
    q.active, q.white, q.filament⟩

variable [Wire] [Socket]

lemma colour_eq ξ u I : q.colour ξ u I = q.moon.pen I q.v ξ u := by
  rw [colour, ← q.tags]
  rw [show q.sky = ![0,0,q.v] by ext i; fin_cases i <;> rfl]
  rfl

omit [Wire] in
lemma symm (h : q.moon.Oar) ξ u {I : Finset Part} (n : I.Nonempty) :
    Matrix.IsSymm (q.colour ξ u I) := by
  have a : Packet.FSymm (q.output I).y := (h.nugget.met n).symm
  have k d l : Matrix.IsSymm (Packet.seats (q.output I).y d l) := by
    ext i j : 1
    simp only [Matrix.transpose_apply, Packet.seats, seat_entry]
    exact congrArg (fun f => Engine.seat f d l) (funext fun _ => (a ..).apply i j)
  unfold colour
  dsimp only [Form.toGlass]
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (k ..).eq,
    Matrix.transpose_transpose, Matrix.mul_assoc]

variable [MosaicLaw] [BlinkLaw] [IntegrationTheory]

lemma ink (law : Night o) (h : q.moon.Oar) : q.Ink := by
  have g {ξ u} (lit : q.Lit ξ u) := law.gleam _ q.right q.word_price q.v
    (show q.moon.Exposed ξ u from ⟨lit.slot, lit.hit⟩)
  constructor
  · intro ξ u lit I i
    rw [q.colour_eq]
    exact (g lit).price i.1
  · intro ξ u lit I i s r
    rw [(q.symm h ξ u i.1).apply r 0, and_self, q.colour_eq]
    exact (g lit).slice i.1
      (fun k e => (split_half k).not_simple (e ▸ s : splitPair.Simple (side dims k))) r
  · intro ξ lit i
    rw [q.colour_eq]
    exact (g lit).half i

/-! ## Local demodulation -/

omit [Socket] [IntegrationTheory] in
lemma rain [FrameTheory] (v : q.Viewport) (law : q.scene.Drizzle) {θ}
    (e : q.exposed θ q.X) : q.Rain θ := by
  have sub : q.pad ⊆ disc (0.7 * reach b) q.X :=
    disc_anti (show _ ≤ 0.75 * hum b by eprice [b.yr.pos])
  have a := (e dims.mark).1
  have pitch I :
      Anchor.pitch o.toJar q.c (q.slate I) (q.pen q.u') = q.mpd I := by
    rw [Anchor.pitch, ← Matrix.transpose_nonsing_inv]
    rfl
  constructor
  · exact fun h m => law.pose _ _ a.lit h (fun _ t => sub (m t))
  · intro I
    have g := law.twist (q.entry e I) (v.admits e I)
      (v.point (v.house (v.cell a)))
    simp only [pitch, neg_dotProduct] at g
    exact g.mono sub

end Query
end

/-! ## Using a calibrated office -/

open Elastic Elastic.Symbol Geo G.Head
open Kiln.Ore

section
variable [Request] [Design] [Forecast] [Touch.Battery]
  [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot] [E.Size] [Socket]
  [Camera] [G.Bank] [Zoom] {i : G.Issue} {z : Slip} {o : Office (program i)}
  (h : Office.Package i z o)
include h

namespace Query
variable (q : Query o)

lemma viewport : q.Viewport := by
  have s := (q.valid.showing (by eprice [(program i).yr.pos]) o.toJar).sound
  obtain ⟨_, _, cred⟩ := h.guide.sprite
  exact ⟨⟨_, _, _, _, cred⟩, h.authentic.lens.geometry, s, h.authentic.admission s⟩

variable [StaffTheory] [OrthoTheory] [Wire]

lemma round (grain : q.moon.Oar) (vega : Vega o q.e q.sample q.key) : q.Round := by
  have v := q.viewport h
  obtain ⟨hu, hi, -, hs⟩ := v.scan
  have s := h.scan_slant hu hi hs
  have port x (m : x ∈ q.tube.set) := h.scan_on s x (q.sub_wide m)
  exact {
    vega := vega
    glass := grain.nugget.glass
    dc := grain.nugget.dc
    full := grain.full
    label p _ _ cart ne := ((grain.nugget.met p.1).label cart ne).trans (q.tags _)
    venue m := Matrix.ext (h.guide.legacy.venue_exact _ _ (v.halo m))
    stand := v.stand
    tube := v.tube
    port := fun _ m => (port _ m).1
    unit m := (port _ m).2
    clear _ c _ path mem := h.ether_scan c s ((Arc.const _).pair path)
      (fun _ t => ⟨trivial, q.sub_wide (mem t)⟩) }

lemma prints [MosaicLaw] [BlinkLaw] [IntegrationTheory]
    (night : Night o) (grain : q.moon.Oar)
    (vega : Vega o q.e q.sample q.key) : q.Print := by
  have v := q.viewport h
  exact {
    toViewport := v
    toRound := q.round h grain vega
    toInk := q.ink night grain
    rain := q.rain v (h.authentic.drizzle v.sound) }

end Query
end

/-! ## Power -/

theorem power [Request] [Design] [Forecast] [Touch.Battery]
    [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot] [E.Size] [Socket]
    [Camera] [G.Bank] [Pen.Press] [G.Heads] [PostTheory]
    [ElemTheory] [Tree.Theory] [IntegrationTheory] [ArcTheory] [FourierTheory] [HullTheory]
    [GenericTheory] [Ark.RootTheorem] [PaneTheory] [StaffTheory] [OrthoTheory] [Wire]
    [BlinkLaw] [MosaicLaw] [TestLaw] [Charter] [Calder] [KilnLaw] [OreVein] :
    Power where
  flame _ _ _ h :=
    boiler h.package.guide (fun t => t.market (KilnLaw.dawn h))
      (paid_drawn fun q =>
        (q.prints h.package (OreVein.night h)
          ((KilnLaw.grain h).moon _ q.right)
          (KilnLaw.vega h _ q.right)).drawn)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Engine.Microwave.power

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
