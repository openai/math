module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Employ
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import all OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Breezy

/-!
# Taking light from a coast

Universal criterion for lighting any era actors through all-years coast excursions.
Also a ferry to the chamber serving the coast exists for every member of the crew.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume Filter
open scoped Ac

open Lander
section Coast

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Hearth condition (also `Hearth` in `Hanger.Cheer`), here with fewer imports. -/
def Beach (W : Hanger g) : Prop :=
  ∀ d hd, ∃ p : (W.act d hd).Polished,
    let P := (W.act d hd).plate p W.shop (W.scope d hd)
    P.Cafe (W.bg.fuel g.setup) ∧ P.Warm (W.bg.fuel g.setup)

variable {s : Stage g.d.N}
  {x : Yearly W.foundry.costumer (((W.G S s).script).theme I)} {v : ∀ i, (x i).View}

lemma Beach.dawn [CableKit] (heat : Beach W) (up : GUp (W.G S s) (W.bg.fuel g.setup) s)
    {d : Donor W.T.K} {hd : d.p ∉ g.S₀}
    {p : Spark g} {A : Face} (hp : p.Short) (le : p.face ⊆ A)
    {b : U.Branch V} {y : s.Packet} {a : J → s.Packet → ℤ} {z : J → Cyc.Pt d.p}
    {w : J → ℝ} {k : ((W.G S s).script.theme I).Cable ((W.Q d hd).script.theme J)}
    (ready : ∀ i, (x i).Ready)
    (tour : Entertains x v b (fun j => W.hall.actor (W.visa d (w j)))
      (fun j => (W.visa d (w j)).v) k)
    (pass : ∀ {D : Deck U}, D.Under A → k.Passage b D ((W.G S s).workPatch p A)
      ((W.Q d hd).film.patch (fun j => g.coast (W.scope d hd) y (a j) (z j) p.colors)))
    (deep : Nub.DeepOver b y a z)
    (wide : ∀ᶠ j in V.f, 1 ≤ w j) :
    (x.years v).Dawn U (x.buttons v) g.dimensions ((W.G S s).workPatch p A) A ∧
    ∀ {D : Deck U}, D.Under A →
      Sunlit (W.bg.fuel g.setup) x v D ((W.G S s).workPatch p A)
        (fun _ => Schedule.prefab 0 p.colors) := by
  obtain ⟨pol, cafe, warm⟩ := heat d hd
  have day := (up.noon U).dawn (hp.office le U s)
  have breeze : Nub.Breezy g d.p V A (fun _ => p.colors) := fun a _ =>
    ⟨_, tendsto_const_nhds,
      (hp.short a).range.mono (Lists.half_le_log d.p.prop.one_lt)⟩
  have dst := Nub.Distant.of_branch b deep
  have season := dst.season (W.scope d hd) breeze
  have after := Nub.DeepOver.after (W.scope d hd) deep breeze
  have fuel := up.scale U (p.office A I)
  have brief := Schedule.Briefing.refl (settlementSchedule 0 (p.office A I)) b A
  refine ⟨⟨day.nonempty, day.flux, day.can, ?_⟩, ?_⟩
  · intro D un
    exact (warm.hearth season wide).transfer ready (by rfl) un fuel
      tour (pass un) brief (after _)
  · intro D un
    exact (cafe.day warm season wide).transfer ready (by rfl) un fuel
      tour (pass un) brief (after _)

open Rush
variable [(W.T.levelLock S).CanFold]
  {x : Ship W.store (W.gsys S s).op} {v : I → x.View}
  {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {hs : d.p ∉ S}
  {b : U.Branch V} {y : s.Packet} {L : Lift y hd x v b}

lemma Lift.Guided.ready (h : L.Guided hs) : (x.actor W.shop).Ready := by
  obtain ⟨_, -, _, -, o, -⟩ := h.aligns.exists
  obtain ⟨_, shy, -⟩ := o.shine
  exact shy.toReady

lemma Lift.Guided.lights [CableKit]
    (h : L.Guided hs) (heat : Beach W) (up : GUp (W.G S s) (W.bg.fuel g.setup) s) :
    Lights x U v := by
  have e : Entertains (x.actors W.shop I) v (staged b)
      (fun j => W.hall.actor (L.look j)) (fun j => (L.look j).v) L.jump.cable := by
    filter_upwards [h.aligns] with i hi
    obtain ⟨-, t, -, -, hp, ht⟩ := hi
    exact ⟨t, congrArg (fun c => c.reel) ht.symm, hp⟩
  have deep : Nub.DeepOver (staged b) y (L.k ∘ Sigma.fst) (L.z ∘ Sigma.fst) :=
    h.sound.deep.mono fun _ high => high.reindex ((stageStep V).tendsto_after _)
  have wide := (h.far.post (stageStep V)).lim.eventually (eventually_ge_atTop 1)
  have both {p : Spark g} {A : Face} (hp : p.Short) (ha : p.face ⊆ A) :=
    heat.dawn up hp ha (fun _ => h.ready) e (h.goes hp ha).passage deep wide
  exact ⟨fun hp ha => (both hp ha).1, fun hp ha => (both hp ha).2⟩

end Coast

namespace Harbor

open scoped _root_.Topology

private def topDraw (n : ℕ) : SpanWidth := ⟨(n:ℝ) + 1, by positivity⟩
private def botDraw (n : ℕ) : SpanWidth := ⟨(topDraw n).val⁻¹, inv_pos.mpr (topDraw n).2⟩

private lemma topDraw_lim : Tendsto (rates topDraw) UFrame.omega.f atTop :=
  (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).mono_left
      UFrame.omega_le_atTop

private lemma botDraw_lim : Tendsto (rates botDraw) UFrame.omega.f (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp topDraw_lim

private lemma draw {I J : Type} (U : UFrame I) (V : UFrame J) (i : I) :
    Tendsto Sigma.snd ((UFrame.Branch.left U (fun _ => V)).over i).f V.f := by
  intro _ hs
  exact hs

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {C : ChartBook S} {M : PackOn C K} {P Q : WireSys K} {σ : SpoolData K}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}] [QLinear K]

lemma onward [RankQuotients.{0}]
    {d : Harbor M P Q σ} (h : d.Ready) {x : Ship S P} (hx : d.Crew x)
    {I : Type} (U : UFrame I) (v : I → x.View) :
    ∃ (J : Type) (V : UFrame J) (b : U.Branch V)
      (w : J → SpanWidth) (f : Ferry x v d.vert w b), f.OK := by
  cases hx with
  | south =>
    let b := UFrame.Branch.left U (fun _ => UFrame.omega)
    exact ⟨_,_,b,_, d.ferryRise b (topDraw ∘ Sigma.snd),
      okRise h (.of_forall fun i => topDraw_lim.comp (draw U UFrame.omega i))⟩
  | north =>
    let b := UFrame.Branch.left U (fun _ => UFrame.omega)
    exact ⟨_,_,b,_, d.ferryEddy b (botDraw ∘ Sigma.snd),
      okEddy h (.of_forall fun i => botDraw_lim.comp (draw U UFrame.omega i))⟩
  | polar A =>
    let V := UFrame.omega.prod A
    let b := UFrame.Branch.left U (fun _ => V)
    exact ⟨_,_,b,_, d.ferryDive A b (botDraw ∘ Prod.fst ∘ Sigma.snd) (Prod.snd ∘ Sigma.snd),
      okDive h (.of_forall fun i =>
        ⟨botDraw_lim.comp ((UFrame.omega.prodFst A).tendsto.comp (draw U V i)),
          (UFrame.omega.prodSnd A).tendsto.comp (draw U V i)⟩)⟩
  | vert =>
    let b := UFrame.Branch.left U (fun _ => d.s.U)
    exact ⟨_,_,b,_,d.ferrySpin b v (v ∘ b.base) Sigma.snd,
      okSpin h (.of_forall fun i => ⟨draw U _ i, (b.back i).mono
        fun _ e => congrArg (fun i => (v i).val) e⟩)⟩

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
