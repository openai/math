module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Feedback
import OAI.NumberTheory.Langlands.UFrame.BrewWindow
import OAI.NumberTheory.Langlands.Quiet

/-!
# Raw movement on wire messages

Thanks to strict biproducts, range criteria carry graph cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter Diagonal LatticeModifications
open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} {G H : Stock K S}
  [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  (g : Sky s G H) (d : ℝ)

abbrev rayGraph {s : Stage σ S} {X Y : s.D.N} (d : ℝ) (f : s.D.W.Mat X Y) :=
  (s.D.W.eval d).graphSb (s.D.W.coeff f d)

theorem splash_graph {X Y : s.D.N} (f : s.D.W.Mat X Y)
    (k : ∀ i, s.D.W.Mat (address s i X) (address s i Y))
    (e : g.exp.ex.mat f = s.U.bmat _ _ _ k) :
    g.exp.ex.Echoes (rayGraph d f) (fun i => rayGraph d (k i)) := by
  unfold Cloud.Emb.Echoes rayGraph
  rw [AF.graphSb_eq_range,g.exp.ex.sub_range,g.exp.ex.arr_add,g.exp.ex.arr_seq,
    g.exp.ex.arr_eval,g.exp.ex.arr_eval,g.exp.ex.arr_coeff,e,← s.U.bedge_coeff]
  exact (s.U.bsub_graph (fun _ => s.D) d (g.exp.ex.F X) (g.exp.ex.F Y)
    (fun i => s.D.W.coeff (k i) d)).trans (AF.graphSb_eq_range _ _)

variable {g} {t : Tie G H} (hg : g.Laws t)
include hg

theorem surf_graph {X Y} (f : s.Row H.F X Y) (hd : 0 < d) :
    Surf g hd (fun i => H.F.graphSb (f i))
      (rayGraph d (g.floor.hmat _ _ f)) := by
  refine (valid_sight g hd).congr (splash_graph g d _ _ (hg.respects X Y f)) ?_
  apply Eventually.of_forall
  intro i
  change (s.D.W.eval d).graphSb (s.D.W.coeff (g.floor.fixed (f i)) d) = (g.w.hor hd).sb (H.F.graphSb (f i))
  rw [← hg.fixed hd, Porthole.Emb.graph]
  rfl

end

section
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {P Q : WireSys K}

abbrev Davit.Msg (x : Davit K) (X Y : K) := x.a.B.Arr (x.wire X) (x.wire Y)

def Davit.streak (x : Davit K) (v : x.a.View) {X Y} (f : x.Msg X Y) :=
  x.read v ((x.load v).graphSb ((x.a.eye v).map f))

abbrev Leg.Pulse {J : Type} {x : Ship S P} {y : Ship S Q}
    {v : x.View} {w : J → y.View}
    (l : Leg x v y w) {X Y} (f : x.Msg X Y) (k : J → y.Msg X Y) :=
  l.Line (x.streak v f) (fun j => y.streak (w j) (k j))

end

namespace Harbor

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {B : ChartBook S} {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear K]
    (d : Harbor M P Q σ)
    {I L : Type} (A : UFrame L) (U : UFrame I)
    (w : I → SpanWidth) (v : SpanWidth)
    {X Y : K}

theorem streak_vert (f : d.s.D.W.Mat (d.s.root X) (d.s.root Y)) :
    d.vert.streak v f = rayGraph v f :=
  steamer_read_graph d.s.D d.s.root v _

omit [QLinear K] in
theorem streak_north (f : Mor (d.H.F X) (d.H.F Y)) :
    d.north.streak () f = d.H.F.graphSb f :=
  read_north _ _

theorem streak_polar (f : (d.polar A).Msg X Y) :
    (d.polar A).streak () f = (d.pier A).lakeEval.graphSb f :=
  read_polar _ _ _

theorem low_pulse (hd : d.Ready) (f : Mor (d.H.F X) (d.H.F Y)) :
    (d.low U w).Pulse f (fun _ => d.sky.floor.fixed f) := by
  unfold Leg.Pulse
  simp_rw [streak_north,streak_vert]
  have e (i : I) :
      rayGraph (w i) (d.sky.floor.fixed f) =
        (d.sky.w.hor (w i).property).sb (d.H.F.graphSb f) := by
    rw [rayGraph,← hd.sky.fixed (w i).property, Porthole.Emb.graph]
    rfl
  simp_rw [e]
  exact low_line ..

set_option backward.isDefEq.respectTransparency.types false in
theorem again_pulse {ζ : I → d.s.I} (ha : Tendsto ζ U.f d.s.U.f)
    (hw : ∀ᶠ i in U.f, (w i).val = v.val)
    (f : d.s.D.W.Mat (d.s.root X) (d.s.root Y))
    (k : ∀ _ : d.s.I, d.s.D.W.Mat (d.s.root X) (d.s.root Y))
    (e : d.sky.exp.ex.mat f = d.s.U.bmat _ _ _ k) :
    (d.again U w v ζ).Pulse f (k ∘ ζ) := by
  unfold Leg.Pulse
  simp_rw [streak_vert]
  refine replay_line (X := bip X Y) ha (splash_graph d.sky v f k e) ?_
  filter_upwards [hw] with i hi
  rw [hi,shiftCut_self]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem sleet_pulse (m : I → L) (hd : d.Ready)
    (k : L → d.s.Row d.H.F (d.s.root X) (d.s.root Y))
    (r) (hr : ∀ l a, d.H.stored.Supports r (k l a)) :
    ∃ f : (d.polar A).Msg X Y,
      (d.polar A).a.B.s.Supports ((d.polar A).loc r) f ∧
      (d.sleet A U w m).Pulse f (fun i => d.sky.floor.hmat _ _ (k (m i))) := by
  let p : d.Row L (bip X Y) := fun j => d.H.F.graphSb (k j.1 j.2)
  obtain ⟨f,hf⟩ := (hd.built A).graphs (X := X) (Y := Y) (fun j => k j.1 j.2)
  change d.row A p = _ at hf
  refine ⟨f, ?_, ?_⟩
  · let a := d.polar A
    let z := (d.pier A).up.hold
    apply (z.supports_pull_transport a.wire f _).mp
    apply ((z.pull a.wire).ctrl.supports_graph_iff _ f).mp
    change (d.pier A).up.raft.Holds _ ((d.pier A).lakeEval.graphSb f)
    rw [← hf]
    exact (hd.built A).holds (X := yacht d.s A (bip X Y)) p r
      (fun j => (d.H.ctrl.supports_graph_iff ..).mpr (hr j.1 j.2))
  · unfold Leg.Pulse
    simp_rw [streak_vert,streak_polar,← hf]
    refine Pier.intern_line _ fun i => ?_
    have h := surf_graph (w i) hd.sky (X := d.s.root X) (Y := d.s.root Y) (k (m i)) (w i).property
    exact h

end Harbor

namespace Cruise

variable {B : Backdrop} {P Q : WireSys B.N} {Ω : Store.{0}}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}

private theorem mark (s : g.Shop) {x : Ship Ω P.op} (v : x.View)
    {X Y} (f : x.Msg X Y) :
    x.read v ((x.actor s).range v ((x.actor s).pair (aid _) f)) = x.streak v f := by
  unfold Davit.streak Costume.range Costume.pair
  rw [AF.graphSb_eq_range, Mor.aid_seq, Bench.Eye.map_add, Bench.Eye.map_seq]
  rfl

variable {x : Ship Ω P.op} {y : Ship Ω Q.op}
    {v : I → x.View} {w : J → y.View} {b : U.Branch V}
    {d : Cruise x v y w b} {i : I} {s : g.Shop}
    [Serre.Available.{0}] [TicketKit]

theorem Fine.rel (h : d.Fine s i)
    {X Y} {f : x.Msg X Y} {k : J → y.Msg X Y}
    {m n}
    (p : ((d.shift s).calendar.scope m n).good i)
    (pulse : (d.leg i).Pulse f k) :
    let t := ((d.shift s).calendar.scope m n).foot i p
    t.lens.Rel (t.src.cross X) (t.src.cross Y) f k := by
  refine ((h.printed.ticket (m i) n p).rel_iff ..).mpr ((Leg.tracks ..).mpr ?_)
  simp_rw [mark]
  exact pulse

end Cruise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
