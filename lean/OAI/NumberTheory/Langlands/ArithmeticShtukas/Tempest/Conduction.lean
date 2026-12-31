module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Vertical
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Inspection
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Shop.Official
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Conductive
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Sew
import OAI.NumberTheory.Langlands.FlatPort
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
## North to polar: graphs and cuts

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Diagonal LatticeModifications
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {B : ChartBook S} {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear K]

abbrev Boat.trace (x : Boat P) (v : x.a.View) {X Y}
    (f : Mor (x.wire X) (x.wire Y)) :=
  (x.load v).graphSb ((x.a.eye v).eval.map f)

section reflection
omit [QLinear K] [Serre.Available] [Brew] [Reamp] [Wires.ExtensionKit]
-- Graph recognition part (similar ../../WireSys/Amplifier/AmpControl; avoiding imports).
private theorem pregraph {C D : Ac.{0}} [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF K C} {G : AF K D} {p : Porthole F} {q : Porthole G} (s : p.Emb q)
    {X Y} {x : Sb (F (bip X Y))} {g : Mor (G X) (G Y)}
    (h : s.hom.wireSb x = G.graphSb g) : ∃ f, x = F.graphSb f := by
  have inj : Function.Injective (s.hom.wireSb (X := bip X Y)) := s.injective
  rw [show (∃ f, x = F.graphSb f) ↔ (∃ f, F.graphSb f = x) from exists_congr fun _ => eq_comm]
  apply F.of_complement
  all_goals apply inj
  all_goals simp [h, RawPP.Hom.wireSb_prod, AF.graphSb_inf, AF.graphSb_sup]

end reflection

namespace Harbor

variable (d : Harbor M P Q σ)
    {L : Type} (A : UFrame L) {X Y : K}

def ramp : (d.north.port ()).sys.Emb ((d.polar A).port ()).sys :=
  (((d.polar A).read ()).inv ((d.polar A).onto_read ())).comp
    ((d.entry A).comp d.h.fromPort)

theorem ramp_apply (x : (d.north.port ()).sys.pred X) :
    d.ramp A x = d.entry A x :=
  ((d.pier A).up.canoe_read _ _).symm.trans
    (((d.polar A).read ()).app_inv ((d.polar A).onto_read ()) _)

theorem ramp_special (p : P.pred X) :
    ((d.polar A).special ()).sp p = d.ramp A ((d.north.special ()).sp p) :=
  (snow_special ..).trans (d.ramp_apply A _).symm

theorem ramp_trace (h : d.Ready) (f : Mor (d.north.wire X) (d.north.wire Y)) :
    ∃ g, d.ramp A (d.north.trace () f) = (d.polar A).trace () g := by
  rw [ramp_apply]
  exact (h.built A).passive (X := X) (Y := Y) f

abbrev rampTo : (d.north.port ()).Emb ((d.polar A).port ()) := d.ramp A

theorem ramp_graph (p : P.pred (bip X Y))
    (hg : ∃ g, ((d.polar A).special ()).sp p = ((d.polar A).load ()).graphSb g) :
    ∃ f, (d.north.special ()).sp p = (d.north.load ()).graphSb f := by
  obtain ⟨g,hg⟩ := hg
  rw [ramp_special] at hg
  exact pregraph (d.rampTo A) hg

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Conduction in all chambers

The vertical graph test is by the center lifting lemma applied to
the Weather cuts; FromFlat uses FlatPort on the same cuts (free
support by the amplified input formula). North inherits both
properties directly from the second horizontal dress. Polar uses
the constant horizon embedding, which reflects graphs and preserves
those realized by internal arrows.

-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Diagonal LatticeModifications
open scoped Ac

variable {S : Store.{0}} {B : ChartBook S}

namespace Harbor

section
variable {K : Ac.{0}} [Tensor K]
    {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}

private theorem flat_pull {N : Ac.{0}} [Tensor N] (f : TFun K N) {R : WireSys N}
    {X} {p : R.pred (f X)} (h : R.Flat p) : (R.pull f).Flat p := by
  intro Y q
  rw [R.pull_rect]
  exact (R.rk_map_hom _ _).trans (h q)

private theorem sub_quiet [Abel K] (w : Stock K S) {X} (p : Sb X) :
    w.ctrl.Supports ⊥ (w.F.sub p) := by
  intro m n _
  change (w.ctrl.run m).wireSb _ = (w.ctrl.run n).wireSb _
  rw [AF.sub, ← Mor.push_top]
  rw [RawPP.Hom.wireSb_map_push, RawPP.Hom.wireSb_map_push,
    RawPP.Hom.wireSb_top, RawPP.Hom.wireSb_top]

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear K] {d : Harbor M P Q σ} (h : d.Ready) {X Y : K}
include h

omit [QLinear K] in
theorem vert_free (v : SpanWidth) (p : P.pred X) :
    d.s.D.R.SupportsSb ⊥ (d.sky.w.cut v (d.amp p)) := by
  apply h.sky.support ⊥
  have he : d.amp p = d.g.console.w.F.sub (d.g.m.cut p) :=
    (d.g.base p).trans (d.g.console.base_sub _)
  rw [he]
  exact sub_quiet d.g.console.w _

theorem vert_flat (v : SpanWidth) (p : P.pred X) :
    (d.vert.port v).sys.FromFlat ((d.vert.special v).sp p) := by
  let q := (d.vert.special v).sp p
  refine ⟨d.vert.lab v,(d.vert.read v).inv (d.vert.onto_read v),d.vert.read v q,
    (d.vert.read v).inv_app _ q,?_⟩
  change (d.vert.lab v).Flat ((d.vert.signal v).sp p)
  rw [d.vert_signal]
  exact flat_pull d.s.root (d.s.D.R.flat_port v.property _ (vert_free h v p)
    (h.sky.weather.flat _ _))

theorem vert_graph (p : P.pred (bip X Y))
    (f : ∀ v, Mor (d.vert.load v X) (d.vert.load v Y))
    (hf : ∀ v, (d.vert.special v).sp p = (d.vert.load v).graphSb (f v)) :
    ∃ g : Mor (d.vert.wire X) (d.vert.wire Y), ∀ v, (d.vert.a.eye v).eval.map g = f v := by
  let r (v : SpanWidth) := Depths.Aperture.incl.map (f v)
  have e (v : SpanWidth) :
      (d.s.root.toAF.seq (d.s.D.W.eval v)).graphSb (r v) = d.sky.w.cut v (d.amp p) := by
    rw [← d.vert_signal]
    change _ = d.vert.read v ((d.vert.special v).sp p)
    rw [hf]
    exact (steamer_read_graph d.s.D d.s.root v (f v)).symm
  exact Place.graph_center d.s.D d.s.root.toAF r
    (by
      intro s v le
      rw [e,e]
      exact h.sky.weather.down le _)
    (by
      intro v
      rw [e]
      exact vert_free h v _)
end

variable {D : Backdrop} {P Q : WireSys D.N}
    {M : PackOn B D.N.op} {σ : SpoolData D.N.op}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear D.N.op] (d : Harbor M P.op Q.op σ)
    [P.Independent] [Q.Independent]

omit [QLinear D.N.op] in
theorem north_conductive : d.north.tailor.Conductive where
  independent := inferInstance
  flat _ _ p := (d.h.conductive d.seed d.test).flat () (d.k.sp p)
  graph p f hf := (d.h.conductive d.seed d.test).graph (d.k.sp p) f hf

variable {d} (h : d.Ready)
include h

theorem polar_conductive {L : Type} (A : UFrame L) :
    (d.polar A).tailor.Conductive where
  independent := inferInstance
  flat _ _ p := by
    obtain ⟨_,e,q,he,hq⟩ := d.north_conductive.flat () p
    exact ⟨_,(d.ramp A).comp e,q,
      (congrArg (d.ramp A).app he).trans (d.ramp_special A p).symm,hq⟩
  graph {X Y} p f hf := by
    have he : ((d.polar A).special ()).sp p = ((d.polar A).load ()).graphSb (f ()) := hf ()
    obtain ⟨k,hk⟩ := d.ramp_graph A p ⟨_,he⟩
    obtain ⟨i,hi⟩ := d.north_conductive.graph p (fun _ => k) (fun _ => hk)
    have top : d.north.trace () i = (d.north.special ()).sp p :=
      (congrArg (d.north.load ()).graphSb (hi ())).trans hk.symm
    obtain ⟨g,hg⟩ := d.ramp_trace A h i
    rw [top, ← d.ramp_special, he] at hg
    exact ⟨g,fun _ => ((d.polar A).load ()).graphSb_inj.mp hg.symm⟩

theorem conductive {x} (hx : d.Crew x) : x.tailor.Conductive := by
  cases hx with
  | south => exact d.g.conductive d.seed d.test
  | north => exact d.north_conductive
  | polar A => exact polar_conductive h A
  | vert => exact ⟨inferInstance, fun v _ p => vert_flat h v p, vert_graph h⟩

theorem register_of_official {F : Type} [Field F] [NumberField F] {Z : FieldSetup F}
    {g : Foundry D Z} {s : g.Shop} (ho : s.Official) (on : g.costumer.On)
    (hm : P.op.mass = g.rank) (he : σ.mass = g.rank)
    (hl : Lots d.seed d.test) : d.Register s where
  ready := h
  on := on
  lots := hl
  key _ hx := ho.key (conductive h hx) (staffed s on hm he h hl hx)

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
