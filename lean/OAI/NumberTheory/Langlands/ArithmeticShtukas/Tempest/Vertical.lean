module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Leg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Radio
public import OAI.NumberTheory.Langlands.Cloud.CloudCompare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Wake

/-!
# Cloud davit and its reading formulae

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications WireSys Depths
open scoped Ac

variable {K : Ac.{0}} [Tensor K]

section

variable [Wires.ExtensionKit.{0,0}] (A : Cloud) [QLinear A.C] (z : TFun K A.N)

@[instance_reducible]
def steamer : Davit K where
  L := A.N
  core := z
  a := A.armor
  inc := A.armorInner.incl
  bij := A.armorInner.bij
  wire := z.seq A.armorInner.incl
  through := TI.refl _
  cab v := radio A v.property
  c v := Gauge.ofEmb (A.armorCompare v)
  good v :=
    Gauge.good_ofEmb _ (A.armorCompare_surjective v)
      (fun r q => A.armorCompare_supports v q r)

variable (d : {x : ℝ // 0 < x})

abbrev Davit.load (x : Davit K) (v : x.a.View) := x.wire.toAF.seq (x.a.eye v).eval

theorem steamer_read {X} (q : Sb ((steamer A z).load d X)) :
    (steamer A z).read d q = (A.armorCompare d).sb (X := z X) q :=
  congrArg ((A.armorCompare d).sb (X := z X))
    ((A.armor.port d).sys.pre_aid (X := A.armorInner.incl (z X)) q)

theorem steamer_read_graph {X Y} (f : Mor ((steamer A z).load d X) ((steamer A z).load d Y)) :
    (steamer A z).read d (((steamer A z).load d).graphSb f) =
      (z.toAF.seq (A.W.eval d)).graphSb (Depths.Aperture.incl.map f) := by
  rw [steamer_read, ← A.armorCompare_map d (X := z X) (Y := z Y) f]
  exact (A.armorCompare d).hom.wireSb_graph_seq z.toAF f

theorem steamer_read_supports {X} (q : Sb ((steamer A z).load d X)) (r) :
    A.R.SupportsSb r ((steamer A z).read d q) ↔ (A.armor.ctrl d).Supports r q := by
  rw [steamer_read]
  exact A.armorCompare_supports d q r

/-- Reading a range from through data. -/
theorem steamer_read_image {X Y} (f : A.W.Mat (z X) (z Y)) :
    (steamer A z).read d (X := Y) ((A.armor.eye d).map (X := A.armorInner.incl (z X)) (Y := A.armorInner.incl (z Y)) f).range =
    (A.W.coeff f d).range := by
  rw [steamer_read,← Mor.push_top, (A.armorCompare d).push, A.armorCompare_map]
  change (A.W.coeff f d).push _ = _
  rw [← Mor.push_top]
  exact congrArg _ ((A.armorCompare d).hom.wireSb_top)

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Vertical actors and chamber movements

Adds the vertical chamber and all cloud-side legs between chambers
at this stage. Safe legs synchronize the signal; in particular these
are *all stationary* on the passive inputs. Replay changes the angle
representative in expansions but is stationary not only on passive
inputs, but also on fixed horizontal inputs (as recorded in triangle
certificates).

-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter Diagonal
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {B : ChartBook S} {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}

scoped instance [QLinear K] (s : Stage σ S) : QLinear s.D.C := s.D.qLinear

abbrev SpanWidth := {x : ℝ // 0 < x}
abbrev rates {I : Type} (w : I → SpanWidth) : I → ℝ := fun i => (w i).val

namespace Harbor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear K] (d : Harbor M P Q σ)

abbrev rig := steamer d.s.D d.s.root

def spark (v : SpanWidth) : P.Spec (d.rig.lab v) :=
  (d.sky.w.sp v.property).comp d.amp.spec

@[instance_reducible]
def vert : Ship S P where
  toDavit := d.rig
  seed := plot d.s d.seed
  test := plot d.s d.test
  loc := plot d.s
  special v := d.rig.written v (d.spark v)

theorem vert_signal (v : SpanWidth) {X} (p : P.pred X) :
    (d.vert.signal v).sp p = d.sky.w.cut v (d.amp p) := by
  rw [d.sky.w.cut_eq v.property]
  exact d.rig.read_written v _ _

variable {I L : Type} (A : UFrame L) (U : UFrame I)
    (w : I → SpanWidth) (m : I → L) (v : SpanWidth) (ζ : I → d.s.I)

@[instance_reducible]
def high : Leg d.south () d.vert w :=
  ⟨long d.sky.w U (d := rates w) fun i => (w i).property⟩

@[instance_reducible]
def low : Leg d.north () d.vert w :=
  ⟨thin d.sky.w U (d := rates w) fun i => (w i).property⟩

@[instance_reducible]
def sleet : Leg (d.polar A) () d.vert w :=
  ⟨(d.pier A).intern U d.sky m (d := rates w) fun i => (w i).property⟩

@[instance_reducible]
def again : Leg d.vert v d.vert w :=
  ⟨replay d.sky v.property U ζ (w := rates w) fun i => (w i).property⟩

theorem high_line {X} (p : Sb (d.G.F X)) :
    (d.high U w).Line (X := X) p (fun i => d.sky.w.cut (w i) p) :=
  long_line d.sky.w U (d := rates w) (fun i => (w i).property) p

theorem low_line {X} (p : Sb (d.H.F X)) :
    (d.low U w).Line (X := X) p (fun i => (d.sky.w.hor (w i).property).sb p) :=
  thin_line d.sky.w U (d := rates w) (fun i => (w i).property) p

open scoped Topology

variable {d A U w m v ζ} (h : d.Ready)
include h

theorem low_inc {X} (p : Sb (d.H.F X)) :
    (d.low U w).Line (X := X) p (fun i => d.sky.w.cut (w i) (d.t.inc.sb p)) := by
  simp_rw [← h.sky.weather.horizontal (w _).property]
  exact low_line ..

theorem high_safe [RankQuotients.{0}] (hw : Tendsto (rates w) U.f atTop) :
    (d.high U w).SelfSafe U where
  fresh :=
    letI := d.south_sound
    long_fresh h.sky _ hw
  signal p := by
    simp_rw [d.south_signal,d.vert_signal]
    exact high_line ..

theorem low_safe (hw : Tendsto (rates w) U.f (𝓝[>] 0)) :
    (d.low U w).SelfSafe U where
  fresh := thin_fresh h.sky _ h.tie
  signal p := by
    simp_rw [d.north_signal,d.vert_signal]
    exact thin_res _ h.sky.weather hw _

theorem sleet_safe (hw : Tendsto (rates w) U.f (𝓝[>] 0)) (hm : Tendsto m U.f A.f) :
    (d.sleet A U w m).SelfSafe U where
  fresh := Pier.intern_fresh h.sky (h.built A) h.tie hm
  signal p := by
    simp_rw [d.polar_signal,d.vert_signal]
    exact Pier.intern_res h.sky hm hw _

theorem sleet_hor {X} (p : Sb (d.H.F X)) :
    (d.sleet A U w m).Line (d.entry A p) (fun i => (d.sky.w.hor (w i).property).sb p) :=
  Pier.intern_hor h.sky _

theorem sleet_via {X} (p : d.Row L X) :
    ∃ q, (d.sleet A U w m).Line (d.row A p) q ∧
      ∀ i, Surf d.sky (w i).property (X := d.s.root X) (fun a => p ⟨m i,a⟩) (q i) := by
  let := d.north_sound
  choose q hq using fun i => exists_surf (w i).property h.sky
    (X := d.s.root X) (fun a => p ⟨m i,a⟩)
  exact ⟨q,Pier.intern_line _ hq,hq⟩

section

variable (ha : Tendsto ζ U.f d.s.U.f) (he : ∀ᶠ i in U.f, (w i).val = v.val)
include ha he

theorem again_cut {X} (p : Sb (d.G.F X)) :
    (d.again U w v ζ).Line (d.sky.w.cut v p) (fun i => d.sky.w.cut (w i) p) :=
  replay_cut ha he h.sky p

theorem again_safe :
    (d.again U w v ζ).SelfSafe U where
  fresh := replay_fresh ha he h.sky
  signal p := by
    simp_rw [d.vert_signal]
    exact again_cut h ha he _

end

variable {J : Type} {V : UFrame J}
    (b : U.Branch V) (r : J → SpanWidth)

theorem enter_sleet (n : I → J → L) :
    Leg.Triangle b (d.enter A U) (fun i => d.sleet A (b.over i) r (n i)) (d.low V r) :=
  fun _ p => ⟨_,_,enter_line _ _ _ p,.of_forall fun _ => sleet_hor h p,low_line ..⟩

variable {r} {a : I → J → d.s.I}
    (ha : ∀ᶠ i in U.f, Tendsto (a i) (b.over i).f d.s.U.f ∧
      ∀ᶠ j in (b.over i).f, (r j).val = (w i).val)
include ha

theorem high_again :
    Leg.Triangle b (d.high U w) (fun i => d.again (b.over i) r (w i) (a i)) (d.high V r) :=
  fun _ p => ⟨_,_,high_line _ _ _ p,ha.mono fun _ hh => again_cut h hh.1 hh.2 _,high_line ..⟩

theorem low_again :
    Leg.Triangle b (d.low U w) (fun i => d.again (b.over i) r (w i) (a i)) (d.low V r) :=
  fun _ p => ⟨_,_,low_inc h p,ha.mono fun _ hh => again_cut h hh.1 hh.2 _,low_inc h p⟩

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
