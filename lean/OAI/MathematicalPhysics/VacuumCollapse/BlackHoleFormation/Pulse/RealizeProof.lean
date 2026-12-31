module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Realize
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ensemble
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.TicketAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Notice.NoticeBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Patterns
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Exporter

/-!
# Realizing pulse ensembles

Here we assemble the pulse result. It is important that:

* the shell templates and their spinning molds can be prepared before
  choosing old cores;
* all losses in regularity (even through vertex chopping) can be paid for
  ahead of time;
* in choosing tolerances for the molds, we already know the handoff constants
  and geometry regime;
* the flexibility of a mold holds to arbitrary accuracy, including with a
  fixed targeting request (a core row and targets and safe spot,
  and the resulting cap) across those approximations.

The regularity budget here (from lowest requirement up) is:

* `k`: Kerr input;
* `n`: chest estimates used in handoff;
* `j`: manifest in service (also gets improved regularity as needed
  for handoff and geometry);
* `l`: manifest of a ready experiment (allows the full perturbation
  chain through to regularity `j`);
* `q`: old material needed for such ready experiments;
* `J`: core row regularity needed to supply such old material.

We don't need explicit numerical upper bounds on the losses here; we instead
check the order in which these requirements can be imposed. For example,
`q` may depend on all the parameters of the prototype and even on the
tilt chosen later, but not on the accuracy up to which we're going to
require realization of that prototype.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

section
namespace Pulse
open SmoothBranching
open Set Filter Optics Kerr SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star Realize Physical
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-!
## Logistics

There is a single backdrop regime and a scale threshold such that
we can certify physical routes for manifests in service (once we
budget sufficiently high regularity and stay in the safe domain for
the handoff). This also produces the approximation property needed
for the handoff.
-/

open ADM Physical.ScaleMeter

lemma Ferry.From.comes {F : Expansion} {c : Charge}
    {B : AP.Scri.Bridge} {w : Voltmeter} {f : News} {fine : Prop} {b : Ferry} {g}
    (h : b.From g) (hR : b.R = B.R)
    (fit : Handoff.FitsBundle F c g)
    (hc : ∀ q, q ≠ 0 → c q = B.predict f q)
    (hw : Compatible F w) (hf : fine → ∃ m, (B.predict f).Sch m) :
    b.Comes (B.four w f) fine := by
  have fit' : Handoff.FitsBundle F (B.predict f) b.hP.mat := by
    refine fit.congr hc ?_
    obtain ⟨d,hd,he⟩ := h.2
    filter_upwards [Handoff.nook_x.eventually (Ioo_mem_nhdsGT hd), Handoff.nook_product]
      with z hz hz' using (he ⟨hz,hz'⟩).symm
  exact ⟨h.1,fit'.smooth,F,w,B.predict f,hw,fit'.charge,fit'.fits,by rw [hR]; rfl,hf⟩

/-- Edge tolerance on the compact slab. -/
def edgeTol : ℝ := 0.0000001

def Fueled (row : Row) : Prop :=
  ∀ c : Star.Core, c.lam = 0 → row.reply c → Hearth.Fuel c

structure Logistics (D : Set Backdrop) (A : ℝ) (n j : ℕ) : Prop where
  width : 6 < 7*A
  reg : 40 ≤ j
  spare : n+1 ≤ j
  handles {row : Row} {x : Old.Aim} {m : Manifest} {G}
    {k N : ℕ} {M : Mold N} {E : Exporter} {B : AP.Scri.Bridge} {f : Param → SNews} :
    Fueled row → 40 ≤ k → E.Sends k n A M →
    m.Service (Old.warranty row x G) j (7*A) edgeTol M.a B (waveform f) 0 →
    (∀ z ∈ params, Chest.Approx n (7*A) (m.c z)) ∧
      ∀ {fine : Prop} {w}, Compatible E.F w →
        (fine → ∀ z ∈ params, ∃ r, (B.predict (f z).val).Sch r) →
        (∀ z ∈ params, Handoff.Admissible n A M.a E.α (m.c z)) →
        Supports D row x (waveform f) (fun z => B.four w (f z).val) fine (E.run M m)

lemma logistics [Shipment.RouteAPI] [Tank.PerturbAPI] [PredictionAPI] :
    ∃ D ∈ Backdrop.spinning, ∀ᶠ A in atTop, ∀ n, ∃ j, Logistics D A n j := by
  obtain ⟨D, hD, A₀, hA₀, build⟩ := Shipment.RouteAPI.build
  refine ⟨D, Backdrop.spinning_le hD, ?_⟩
  filter_upwards [eventually_ge_atTop A₀] with A hA n
  obtain ⟨i, hi, imp⟩ := Tank.PerturbAPI.improve n
  refine ⟨max i 40, by linarith, le_max_right .., by omega, ?_⟩
  intro row x m G k N M E B f hf hk hE hm
  rcases m with ⟨cargo, t, c⟩
  obtain ⟨T, hT, ht, b, r, he, hb, -, dock, y, hy⟩ := hm.actual
  change b.e.toCargo = cargo at he
  subst cargo
  let s : Shipment := ⟨b.e, t, M.a, A, edgeTol, c, B.R⟩
  have hcoat := imp (Z := 7*A)
    (hb.good.lower (le_max_left ..)) (hm.runs.lower (le_max_left ..)) dock
  refine ⟨fun z hz => (hcoat z hz).2, fun {fine} {w} hw hfine safe => ?_⟩
  have hs : s.Good :=
    { size := hA₀.trans hA
      length := hm.bridge.unit
      embarks := ⟨r, hb.good.lower (le_max_right ..), dock⟩
      runs := hm.runs.lower (le_max_right ..)
      coat := fun p h => (hcoat p h).1
      tolerance := le_rfl
      rides := hm.rides }
  obtain ⟨a, ha⟩ := hb.cert.2
  refine ⟨a, ha.valid (hf _ ha.zero ha.reply), ha.zero, ha.reply, ha.pins, ?_⟩
  intro l disk d' hbox hback hagree
  have htail (p) (hp : p ∈ Ioo l 1 ×ˢ disk) : s.Tail D p (E.g (c p)) (d' p) :=
    let h := hE.courier.single _ (safe p (hbox hp))
    ⟨hbox hp, ⟨k, hk, h.1⟩, h.2.1, hback p hp, hagree p hp⟩
  have H := build s hs hA l disk (fun z => E.g (c z)) d' htail a (waveform f)
    ha.scale ha.v (fun n _ => congrFun ha.edge n) ha.metric (by
      intro p hp G hmns
      have hz : p ∈ params := hbox hp
      rw [←hy.news p hz]
      exact ha.reads hT ht (hy.late p hz) (hb.notice.add (hy.good p hz))
        hmns (hy.aim p hz))
  obtain ⟨F,route,nook⟩ := H
  refine ⟨F,route,fun z hz => ?_⟩
  have hp : z ∈ params := hbox hz
  have heq := PredictionAPI.matches_tank (by linarith : 1 ≤ A) hm.runs hp
    (hy.reading hm.bridge hb hT ht.eq_of_nhds hp (f z).schwartz)
  exact (nook z hz).comes ((route.matchAP z hz).length.trans ha.scale)
    (hE.courier.fits _ (safe z hp)) heq hw (fun h => hfine h z hp)

section

/-!
## Variation

We select serving experiments at each background so as to approach a
given central one; then the regularity of the exported runs applies.
-/

variable {D : Set Backdrop} {A : ℝ} {k n j N : ℕ} {M : Mold N}
    {E : Exporter} {row : Row} {x : Old.Aim} {u : Tilt N}

lemma make_family [Edge.TankAPI] [ScaleMeter.API]
    (log : Logistics D A n j) (hk : 40 ≤ k) (fuel : Fueled row)
    (hE : E.Sends k n A M) (reg : (M.edge.tilt u).Reg) {l} (chain : Chain j l)
    (inv : ∀ G, NP.Alt.Sphere.Frame G →
      ∀ mode (q : ℕ) (r : Manifest.Reader q), ∀ tol > 0,
      ∃ m : Manifest, m.Ready l (7*A) edgeTol M.a
        (allowable (Old.warranty row x G) l) mode r ∧ m.NearMold l (7*A) M u tol) :
    Families D k (E.proto M) u row x := by
  intro δ hd G hG mode q T
  obtain ⟨w,hw⟩ := ScaleMeter.API.voltage E.F
  obtain ⟨tol,ht,hs,ht₁,ht₂⟩ := Exporter.get_tol hE hd
  let Y : Yard N :=
    ⟨Old.warranty row x G,7*A,edgeTol,M,u,tol,log.width,reg⟩
  have hi : Y.Invites l := fun mode q r =>
    let ⟨m,hr,hn⟩ := inv G hG mode q r _ (half_pos ht)
    ⟨m,hr,_,half_lt_self ht,hn⟩
  obtain ⟨B,C,U,ho,h0,hC,pay,serve⟩ := chain Y hi mode T w

  have run {s} (h : s ∈ U ∩ C.work mode) {m} (hm : Y.Station j 0 B (C.f s) m) :
      E.Mobile n A M m tol ∧ (E.run M m).Near k (E.proto M) u δ ∧
        (E.run M m).Solo ∧ Supports D row x (waveform (C.f s))
          (fun z => B.four w (C.f s z).val) (mode.fine s) (E.run M m) := by
    obtain ⟨ha,hgeo⟩ := log.handles (x := x) (G := G) fuel hk hE hm.1
    obtain ⟨hmob,hnear⟩ := hE.near log.width (le_trans (by decide) log.reg) log.spare
      hs ht₁ ht₂ hm.1.toGood hm.2.near ha
    exact ⟨hmob,hnear,hE.solo log.width ht.le hmob,hgeo hw (pay.2 s h) hmob.adm⟩

  have huse : B.restSky.Uses G := by
    obtain ⟨_,st,-⟩ := serve 0 h0
    obtain ⟨_,_,_,_,_,_,hb,-⟩ := (st 0 h0).1.actual
    exact hb.cert.1
  refine ⟨C,U,_,ho,h0,hC,pay.1 G huse,fun s h => ?_⟩
  obtain ⟨m, hm, hc⟩ := serve s h.1
  refine ⟨_, fun t h => (run h (hm t h.1)).2, hE.regular log.width ht.le
    (run h (hm s h.1)).1 ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t h using (run h (hm t h.1)).1
  · intro e he
    filter_upwards [(hc e he).filter_mono (nhdsWithin_mono _ inter_subset_left)]
      with t ht using ht.mono (n.le_succ.trans log.spare) he le_rfl

lemma make_flexible [Edge.TankAPI] [ScaleMeter.API] [Old.TicketAPI]
    (log : Logistics D A n j) (hk : 40 ≤ k) {l} (chain : Chain j l)
    (hr : M.edge.Reg) (hf : M.Flexible l (7*A) edgeTol)
    (hE : E.Sends k n A M) :
    Flexible D k (E.proto M) := by
  intro u hu
  obtain ⟨q,hq,fill⟩ := hf u hu
  refine ⟨q + 5000, ?_⟩
  intro J hJ _ _ row hrow
  obtain ⟨addr,ha,supply⟩ := Old.TicketAPI.supply hJ hrow
  refine ⟨addr,ha,?_⟩
  intro row' hrow' he hm fuel R hR target safe ht hs hmaps
  obtain ⟨cap,hc,supply⟩ := supply row' hrow' he hm R hR ht hs hmaps
  refine ⟨cap,hc,make_family log hk fuel hE (hr.afterTilt hu) chain ?_⟩
  intro G hG mode q' r tol ht
  obtain ⟨m,h,hn⟩ := fill _ (supply G hG _ (by norm_num)) mode q' r tol ht
  exact ⟨m,{h with mem := allowable_lower hq h.mem},hn⟩

end

public theorem realization
    [ShellAPI] [Shipment.RouteAPI] [Tank.PerturbAPI] [Handoff.CourierAPI]
    [PredictionAPI] [ScaleMeter.API] [ChainAPI]
    [Edge.TankAPI] [Old.TicketAPI] : RealizeAPI where
  templates := by
    obtain ⟨D, hD, logs⟩ := logistics
    refine ⟨D, hD, 40, fun k hk => ?_⟩
    obtain ⟨A, hlog, n, hn, exports⟩ := (logs.and (Exporter.supply k)).exists
    obtain ⟨j, log⟩ := hlog n
    have hj : 10 ≤ j := le_trans (by decide) log.reg
    obtain ⟨l, hl, chain⟩ := ChainAPI.plan j hj
    obtain ⟨N, t, ht, molds⟩ := ShellAPI.molds l (hj.trans hl)
      (7*A) edgeTol log.width (by norm_num [edgeTol])
    refine ⟨N, t, ht, fun ε hε => ?_⟩
    obtain ⟨ρ, hρ, spin⟩ := exports ε hε
    obtain ⟨M, hm, hf⟩ := molds ρ hρ
    obtain ⟨E, hE, hproto⟩ := spin (n.le_succ.trans (log.spare.trans hl)) hm
    exact ⟨E.proto M, hproto, make_flexible log hk chain hm.reg hf hE⟩

end Pulse
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.realization
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
