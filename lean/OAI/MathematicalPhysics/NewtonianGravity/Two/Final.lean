module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Persist
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Shore
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Geometry
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Dye
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing.Wings
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Readout
public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.HyperSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.FSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Probe
public import OAI.MathematicalPhysics.NewtonianGravity.Two.DSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Estimate
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Placement
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.AAll
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Compiler
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Bias
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Foundation
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Column
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Predict
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Paint
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Depth.Grid
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Mass
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Spin

/-!
# Assembly of the common-section theorem

Here we put the interfaces together. Besides bookkeeping, this includes
the order of choices and one small argument to get the access property
on the actual limit plaques.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect
open Filter
open scoped Topology

/-- Package the parameter detector. We need access (as in Match)
to both binary-wall seams and to the tests at the saddle. The sensitive
passages may depend on all the choices up to and including the column
extensions. -/
private theorem run (probes : Density.ProbeSpec) (roots : Match.RootSpec) (pass : PassageSpec)
    {T : Setup} (ht : T.Good) (he : T.h = -1 / 2) (hm : T.m.total = 1) (saddle : Density.Saddle T) :
    ∀ᶠ u in 𝓝 1, ∀ {d}, (d = 2 ∨ d = 3) →
      ∀ {P : Plant d} {k N C K ε}, P.Valid k N C → 12 ≤ k → 4 ≤ N →
        P.p = Param.ofMass (T.spin u) T.m →
        Match.Hits P T.main T.r → Match.Rich P K ε →
        P.Sensitive k N := by
  have c : ContinuousAt T.spin 1 := continuousAt_const.mul continuousAt_id
  filter_upwards [c.eventually (probes T ht saddle)] with u hu
  intro d hd P k N C K ε hv hk hn hp hits hr
  obtain ⟨probe, hprobe⟩ := hu d hd
  have lim := hv.scale.limit P.p (interior_subset hv.center)
  have h : BaseOK P k :=
    ⟨hk, hd, pass hd, roots hd hv, hv.center, lim.1, lim.2⟩
  have hk' : 2 ≤ k := (by decide : 2 ≤ 12).trans hk
  exact
    { graphs := graphs h.roots
      rank := rank hk (Mass.mass h hr) (Spin.detects h ht he hm hp hits hprobe) lim.2
      gauge := Depth.gauge hv hk' hn
      detected := Depth.detect hd hv hk' hn }

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Renewal Metric Filter Set
open scoped Topology

section
variable {d : ℕ}

/- Restriction to smaller radius for focusing the access and tests. -/
variable {P : Plant d} {a : ℝ}

private theorem crop_valid {k N C : ℕ}
    (h : P.Valid k N C) (ha : 0 < a) (hr : a ≤ P.R) (he : P.error ≤ a) :
    (P.crop a).Valid k N C := by
  let Q := P.crop a
  have col b : Q.col b = P.col b := by
    funext i
    induction i with
    | zero => rfl
    | succ i ih => rw [Stage.col, Stage.col, ih]; rfl
  have box : Q.box ⊆ P.box := Metric.closedBall_subset_closedBall hr
  have thin i : Q.thin i ⊆ P.thin i := fun _ hx =>
    ⟨hx.1.trans hr, hx.2.trans (mul_le_mul_of_nonneg_left hr (P.τ_pos i).le)⟩
  have two := mul_le_mul_of_nonneg_left hr zero_le_two
  have strip : Q.strip ⊆ P.strip := fun _ hx =>
    ⟨hx.1.trans two, hx.2.trans (div_le_div_of_nonneg_right two P.M_pos.le)⟩
  have path {T b s s' e} (hp : P.Path C T b s e) (hs : ∀ i, s' i ⊆ s i) :
      Q.Path C T b s' e :=
    ⟨hp.safe.comp (f := id) (tendsto_wide.mpr
      ⟨tendsto_top, wide_mem.mono fun _ hx => ⟨hx.1, hs _ hx.2⟩⟩), hp.nontrivial⟩
  have ext {b f} (h : P.Extension k N b f) : Q.Extension k N b f :=
    ⟨h.close, h.rate⟩
  have fam : SyncReq.Family (d := d) ∅ :=
    ⟨finite_empty, fun _ h => h.elim, pairwiseDisjoint_empty, pairwiseDisjoint_empty⟩
  have space : Q.Spaced ∅ :=
    ⟨pairwiseDisjoint_empty, pairwiseDisjoint_empty, fun _ h => h.elim⟩
  have leg b : Q.legs b = ∅ := by cases b <;> rfl
  have nil b t (ht : t ∈ Q.legs b) : False := by rwa [leg] at ht
  have room : 4*Q.R ≤ Q.room :=
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤4)).trans h.spacing.room
  change Q.Valid ..
  exact {
    h with
    req := ⟨ha, fam, fam, fam, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => h.elim, fun _ h => h.elim⟩
    spacing := ⟨room, space, fun b => by rw [leg]; exact space,
      fun _ h => h.elim, fun _ h => h.elim, fun b t ht => (nil b t ht).elim⟩
    scale := { h.scale with }
    charts := { h.charts with }
    legBias b t ht := (nil b t ht).elim
    thru t ht := ht.elim
    leg b t ht := (nil b t ht).elim
    link b := path (h.link b) fun _ => strip
    approx b :=
      ⟨(h.approx b).estimate.subdomain (prod_mono (Subset.rfl) strip),
        fun i p hp z hz => (h.approx b).small i p hp z (strip hz)⟩
    error := le_min (h.error.trans (min_le_left ..)) he
    jet b x hx := h.jet b x ⟨hx.1, box hx.2⟩
    co b := ext (h.co b)
    coLeg b := ext (h.coLeg b)
    col b := by rw [col]; exact path (h.col b) thin
    reach b t ht := (nil b t ht).elim
    agree b i x hx := by rw [col]; exact h.agree b i x ⟨hx.1, thin _ hx.2⟩
    agreeLeg b i t ht := (nil b t ht).elim
    analytic b := by rw [col]; exact (h.analytic b).subdomain (prod_mono (Subset.rfl) box)
    analyticLeg b t ht := (nil b t ht).elim
  }

private theorem focus_of_crop {k N K} (ha : a ≤ P.R)
    (h : (∃ η, Match.Rich (P.crop a) K η) ∧ (P.crop a).Sensitive k N) :
    P.Focus a K k := by
  obtain ⟨J, hr⟩ := h.2.rank
  refine ⟨h.1, J, ?_⟩
  rw [show (P.crop a).p = P.p from rfl] at hr
  filter_upwards [hr] with p hp
  refine ⟨fun j => ?_, { hp.2 with }⟩
  refine ⟨{ hp.1 j with graph := ?_ }, (hp.1 j).graph.self_of_nhds.1.narrow⟩
  filter_upwards [(hp.1 j).graph] with z hz
  exact ⟨{ hz.1 with narrow := hz.1.narrow.trans_le ha, wide := hz.1.wide.trans_le ha }, hz.2⟩

private theorem access_mono {size : D.Size d} {b t f A A'}
    (h : D.Token.Access t size b f A) (sub : A ⊆ A') : t.Access size b f A' := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, fun x hx => ?_⟩
  obtain ⟨g, hg, hc, ht, H, hH, U, hU, hr⟩ := h x hx
  refine ⟨g, hg, hc, ht, H, hH, U, hU, ?_⟩
  filter_upwards [hr] with i hi
  obtain ⟨k, n, hk⟩ := hi
  exact ⟨k, n, fun y hy => ⟨(hk y hy).1, sub (hk y hy).2.1, (hk y hy).2.2⟩⟩

private theorem plaque_access {P : Plant d} {k N C r} (hv : P.Valid k N C)
    (hk : 12 ≤ k) (he : P.error < r / 10) (hr : r ≤ a)
    {t : D.Token} {size : D.Size d} {b}
    (h : ∀ e, D.Aimed r (r/10) e → (∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 e x) →
      t.Access size b ((P.seat b 0).push.red P.p ∘ e) (ball 0 r)) :
    t.Access size b (Match.plaque P b) (ball 0 a) := by
  have hp := interior_subset hv.center
  refine access_mono (h (fun x => P.limit b (P.p,0,x)) ?_ ?_) (ball_subset_ball hr)
  · intro x _
    exact (CBound.comp_clm (A := ContinuousLinearMap.inr ℝ (Rn d) (Rn d)) (z := x)
      (hv.close b _ hp (0,x)) (by apply ContinuousLinearMap.norm_inr_le_one)).mono he.le
  · intro x _
    have h := Match.limit_smooth hv b (x := (P.p, 0, x)) hp
    have le : (2 : WithTop ENat) ≤ k+1 := by exact_mod_cast show 2 ≤ k+1 by omega
    exact Match.vertical (Match.vertical (h.of_le le))

/-- Choose setup. The open-neighborhood condition on u allows later taking
the supply in any smaller neighborhood, to realize the root. -/
private theorem choose_setup (hf : F.Spec) (hmatches : Match.Start)
    (probes : Density.ProbeSpec) (roots : Match.RootSpec) (pass : PassageSpec)
    (hd : d=2 ∨ d=3) (size : D.Size d)
    {m : Mass (Fin 3)} (pos : m.Pos) (mass : m.total = 1) (ord : Monotone m)
    {K} (hc : IsCompact K) (hK : K ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Setup, T.m = m ∧ T.h = -1/2 ∧ T.Good ∧ T.Supply ∧
    ∀ᶠ u in 𝓝 (1 : ℝ),
      (T.param u).Valid ∧ T.spin u < ε ∧
      ∀ {P : Plant d} {k N C}, P.Valid k N C → 12 ≤ k → 10 ≤ N → P.p = T.param u →
        ∀ {t : D.Token}, t.Valid → t.Wet T u P.cut →
          (∀ b, t.Access size b (Match.plaque P b) (ball 0 P.R)) →
          (∃ η, Match.Rich P K η) ∧ P.Sensitive k N := by
  obtain ⟨S, σ, sm, sh, _, hσ, exits, has⟩ := hf m pos mass
    (ord (by decide)) (ord (by decide)) K hc hK
  obtain ⟨R, exit, has⟩ := ((exits.eventually hσ).and has).exists
  obtain ⟨n, ⟨exit, good, supply, steer, saddle⟩, small⟩ :=
    ((exit.and has).and (hσ.tendsto.eventually (gt_mem_nhds hε))).exists
  let T := S.setup (σ n) R
  have tm : T.m = m := sm
  have mass' : T.m.total = 1 := tm.symm ▸ mass
  refine ⟨T, tm, sh, good, supply, ?_⟩
  have spin : Tendsto T.spin (𝓝 1) (𝓝 (σ n)) := by
    change Tendsto (fun x => σ n * x) _ _
    simpa only [mul_one] using
      (tendsto_const_nhds (x := σ n)).mul
        (show Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1) from tendsto_id)
  filter_upwards [spin.eventually (Ioo_mem_nhds (hσ.pos n) small),
    hmatches good sh mass' steer exit hK,
    Detect.run probes roots pass good sh mass' saddle] with u hu hm hdet
  have up : (T.param u).mass.Pos := by
    rw [Setup.param, Param.mass_ofMass _ mass', tm]
    exact pos
  refine ⟨⟨hu.1, up⟩, hu.2, ?_⟩
  intro P k N C valid hk hN hp t ht wet access
  obtain ⟨hits, η, rich⟩ := hm size ht valid hp wet access
  exact ⟨⟨η, rich⟩, hdet hd valid hk (by omega) hp hits rich⟩

end

public theorem spec (epoch : EpochAPI) (hyper : HyperAPI) (f : F.Spec)
    (probe : Density.ProbeSpec) (d : D.Spec)
    (sync : Sync.Spec) (estimate : Sync.Estimate) (placement : Sync.CanPlace)
    (renewal : Renewal.Spec) :
    Main := by
  have pass : PassageSpec := passageSpec epoch
  have roots : Match.RootSpec := Match.rootSpec epoch
  have hmatches : Match.Start := Match.start epoch hyper pass
  have source : SourceSpec := sourceSpec epoch placement d
  obtain ⟨c, hc, renewal⟩ := renewal
  let shift (n) := (4*n)*(3*c)
  have grow : Tendsto shift atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_id
    intro n
    exact (show n ≤ 4*n by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨pass, roots, Detect.reserve, Wing.contract, 300*200, by decide, shift, grow, ?_⟩
  intro d hd k N hk hN r hr room
  have two : 2 ≤ d := by omega
  obtain ⟨size⟩ : Nonempty (D.Size d) := by
    rcases hd with rfl | rfl
    · exact ⟨.plane⟩
    · exact ⟨.space⟩
  -- Extra power for column extension. Compile, then choose radix for renewal.
  obtain ⟨D, dpower, column⟩ := columnSpec k N (by omega)
  obtain ⟨q, qvalid, qrad, comp⟩ :=
    compile sync estimate (biasSpec estimate) two hr room
  filter_upwards [grow.eventually comp, grow.eventually (eventually_gt_atTop 0),
    renewal d two q qvalid (1/10) (by norm_num) 2 D] with n comp npos prepared
  intro m pos mass ord K compact hK ε hε a ha har
  rw [radix_eq] at prepared
  obtain ⟨M, s, k', η, C, kmin, ready⟩ := prepared

  -- Access test disk; final error should pass the aiming test there.
  let w := min 1 a
  have wp : 0 < w := lt_min zero_lt_one ha
  have wa : w ≤ a := min_le_right _ _
  have wq : 2*w ≤ q.radius := qrad.symm ▸ mul_le_mul_of_nonneg_left (wa.trans har) (by norm_num)

  -- Buffer comes before tolerance; then determine required smallness δ.
  obtain ⟨buf, bp, builds⟩ := comp M ready.enlarges
  obtain ⟨cap, cp, extend⟩ :=
    column (radix := shift n) hr bp (lt_min hε (div_pos wp (by norm_num : (0:ℝ)<10)))
  obtain ⟨δ, dp, build⟩ := builds (min cap buf) ⟨lt_min cp bp, min_le_right _ _⟩

  -- Choose root via supply close enough in spin for all the tests.
  obtain ⟨T, tm, th, good, supply, hu⟩ :=
    choose_setup f hmatches probe roots pass hd size pos mass ord compact hK hε
  obtain ⟨V, hV, hu⟩ := eventually_iff_exists_mem.mp hu
  have mass' : T.m.total = 1 := tm.symm ▸ mass
  obtain ⟨u, um, rational, session, sq, _, sr, sn, sp, valid, small, t, tv, wet, test⟩ :=
    source good th mass' supply V hV (fun u h => (hu u h).1) size npos kmin dpower qvalid ready
      wp (min_le_left _ _) wq dp

  -- Run and extend.
  obtain ⟨S, req, radix', big, buffer, tol, loc, cut, seat, nest, vs, fs, sturdy⟩ :=
    build sq sr valid small (predict valid) (parallelSpec valid (predict valid))
  rw [sn] at vs
  obtain ⟨P, rfl, error, vp, W, painted⟩ :=
    extend req radix' buffer vs sturdy (tol.le.trans (min_le_left _ _))
  have point := loc.trans sp
  obtain ⟨_, spin, shoot⟩ := hu u um
  have ar : a ≤ P.R := har.trans (congrArg SyncReq.radius req).ge
  have he := (lt_min_iff.mp error).2
  have access b : t.Access size b (Match.plaque P b) (ball 0 a) := by
    refine plaque_access vp hk he wa ?_
    rw [seat, loc]
    exact test b
  rw [← cut] at wet
  refine ⟨P, req, radix', big, (lt_min_iff.mp error).1, ?_, point.symm ▸ spin,
    point.symm ▸ rational, ?_, nest, vp, fast_plant vp (by omega) painted fs,
    shoot vp hk hN point tv wet (fun b => access_mono (access b) (ball_subset_ball ar))⟩
  · rw [point, Setup.param, Param.mass_ofMass _ mass', tm]
  · -- Same tests, cropped.
    have ea : P.error ≤ a := he.le.trans ((div_le_self wp.le (by norm_num)).trans wa)
    exact focus_of_crop ar (shoot (crop_valid vp ha ar ea) hk hN point tv wet access)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Corollary: longitude of the ray
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Access
open Triple Wing Precision Metric Filter

variable {d k N C D : ℕ} {P : Plant d} {a : Access d} {l : Option (SyncBranch d)}

/-- Seat anchor at depth, including for *prescribed* seat coordinates
(short-transfer case). -/
@[expose] public def port (a : Access d) (P : Plant d) (l : Option (SyncBranch d))
    (i : ℕ) : Anchor d :=
  l.elim (P.seat a.recv i) fun t => localPort P none t.word i

/-- Longitude difference in this gauge; see `ray`. -/
@[expose] public def difference (a : Access d) (P : Plant d) (l : Option (SyncBranch d))
    (i : ℕ) (x : Loc d) : ℝ :=
  l.elim (a.longitude P l i x) fun t =>
    let A := shift P t.word i
    A.yaw (P.gauge i) x + a.longitude P l i (A.eval x)

private lemma at_start {T : Trip d} {b : Bool} {x y}
    (hit : T.Hit b x y) (hd : d = 2 ∨ d = 3)
    (leg : ∀ v ∈ T.word, v.Legit) (len : 0 < T.word.length) :
    (T.start b).cut.At ((T.start b).push.eval x) := by
  cases b
  · exact ((show T.Forward x y from hit).passage hd leg len).self_of_nhds.1
  · have h : T.Forward y x := hit
    rw [← h.eval]
    exact (h.passage hd leg len).self_of_nhds.2.1

private lemma physical (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d)
    (ha : a.Valid P) {i z}
    (hit : (further P a.recv l a.atom i).Hit a.recv (seat P l i z)
      (extended P a.recv l a.atom i (units P i z)))
    (leg : ∀ v ∈ (further P a.recv l a.atom i).word, v.Legit)
    (fin : extended P a.recv l a.atom i (units P i z) ∈ a.chart.source) :
    let A := a.port P l i
    let x := seat P none i z
    A.Reg x ∧ A.cut.At (A.push.eval x) ∧ ∀ θ,
      Match.Scene a.chart.cut.split z.1 ((sys z.1.mass d).ofOrd (A.state (x, θ)))
        a.chart.side (a.finite P l i (units P i z)).1 (θ + a.difference P l i x) := by
  let T := further P a.recv l a.atom i
  have src : T.start a.recv = outer P a.recv l i :=
    (Trip.start_concat ..).trans (Trip.start_oriented ..)
  have dst : T.finish a.recv = Anchor.base d a.chart.cut := by
    unfold T
    rw [further, Trip.finish_concat]
    cases h : a.recv <;> simp [single, Trip.finish, ha.src, ha.dst, h]
  have len : 0 < T.word.length := by
    unfold T
    rw [further, Trip.length_concat]; exact Nat.succ_pos _
  have reg := hit.start
  have mem := at_start hit hd leg len
  rw [src] at reg mem
  have scene θ :
      Match.Scene a.chart.cut.split z.1
        ((sys z.1.mass d).ofOrd ((outer P a.recv l i).state (seat P l i z, θ)))
        a.chart.side (a.finite P l i (units P i z)).1 (θ + a.longitude P l i (seat P l i z)) := by
    obtain ⟨_, t, hop⟩ := hit.hop ep hd leg len dst (a.chart.at_cut fin) θ
    rw [← src, longitude, hit.eval, ← add_assoc]
    exact Match.Scene.of_hop hd hop (.chart fin)
  cases l with
  | none => exact ⟨reg, mem, scene⟩
  | some t =>
    let x := seat P none i z
    let g := shift P t.word i
    change (P.chart none i).Reg _ _ (g.eval x) at reg
    have r := shift_reg P t.word i x reg.source
    refine ⟨reg.mul r, mem, fun θ => ?_⟩
    have yaw := reg.yaw_mul r
    dsimp only [Anchor.state, Anchor.meridian, port, difference, Option.elim, localPort]
    rw [yaw, ← add_assoc θ, ← add_assoc θ]
    exact scene _

private lemma c1 {f : ℕ → Loc d → ℝ} {s : ℕ → Set (Loc d)} {m}
    (h : Precision.Ready P.toStage D (late m s) (fun i _ => f i)) :
    ∃ M > 0, ∀ᶠ i in atTop, ∀ x ∈ s i, CBound 1 (f i) x (M / P.τ i ^ (D + D)) := by
  obtain ⟨δ, hδ, c, hc, h, _⟩ := h
  have hp := hc.trans_le (le_max_left c (c / δ))
  refine ⟨_, hp, ?_⟩
  filter_upwards [eventually_ge_atTop m] with i hi x hx
  have hb := h i none x ⟨hx, hi⟩
  rw [div_eq_mul_inv] at hb
  exact Trip.c1_of_analytic hδ ⟨P.τ_pos _, P.τ_le_one _⟩ hb hp.le le_rfl le_rfl

private lemma bound (h : P.Valid k N C) (hf : P.Fast) (hl : l ∈ choices P a.recv)
    {K : Set Param} (hc : IsCompact K) (hk : K ⊆ interior P.patch)
    {s} (hg : Power P D (thick P D s) (a.longitude P l)) :
    ∃ M > 0, ∀ᶠ i in atTop, ∀ z, z.1 ∈ K → seat P l i z ∈ domain P l i →
      seat P l i z ∈ s i →
      CBound 1 (a.difference P l i) (seat P none i z)
        (M / P.τ i ^ ((4000 + D) + (4000 + D))) := by
  cases l with
  | none =>
    obtain ⟨_, h⟩ := (ready_of_power hg).exists
    obtain ⟨M, hm, h⟩ := c1 (h.mono (Nat.le_add_left D 4000))
    exact ⟨M, hm, h.mono fun _ hi _ _ _ hz => hi _ hz⟩
  | some t =>
    obtain ⟨_, r⟩ := calibrated h hf hc hk (hl t rfl) hg
    obtain ⟨M, hm, est⟩ := c1 r
    refine ⟨M, hm, ?_⟩
    filter_upwards [est] with i hi z hz dom mem
    refine hi _ ⟨⟨hz, ?_⟩, mem⟩
    obtain ⟨p, hp, eq⟩ := dom.2
    have e : p = (seat P none i z).2 := t.word.equiv.injective eq
    exact cthickening_mono (half_le_self (h.positive.le.trans h.buffer)) _ (e ▸ hp.2)

/-- In the hyperbolic tests on wings there is power control of ray longitude.

Use a match end (or any valid access), and any covered wide position u.
Around this seat point take a fixed patch in **unscaled** coordinates.
Then at sufficiently deep levels, for any point z of that patch, start the
trajectory at the seat with **any** level longitude θ (θ' of the paper,
see `Anchor.standard_gauge`). Use prescribed seat coordinates and gauge if
there is a short transfer.

* This really is a hyperbolic end; see `Match.Scene.view`. Orbit reading
  is as predicted on extended columns.
* `difference` takes input in **depth** coordinates and gives the difference
  of ray longitude and θ, with first-order power bound there. In particular
  use on any smaller closed ball, so still a ray longitude difference on a
  neighborhood.

To carry along under equatorial reflection, use `Match.Scene.reflected`.
-/
public theorem ray (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d)
    (h : P.Valid k N C) (hf : P.Fast) (hw : P.Wings k N D)
    (ha : a.Valid P) (hl : l ∈ choices P a.recv) {u} (hu : Wing.wide P l u) :
    ∃ r > 0, ∃ M > 0, ∀ᶠ i in atTop, ∀ z ∈ closedBall (P.p, u, a.X) r,
      let x := seat P none i z
      let A := a.port P l i
      0 < (a.finite P l i (units P i z)).1.1 ∧
      CBound 1 (a.difference P l i) x (M / P.τ i ^ ((4000 + D) + (4000 + D))) ∧
      A.Reg x ∧ A.cut.At (A.push.eval x) ∧ ∀ θ,
        Match.Scene a.chart.cut.split z.1 ((sys z.1.mass d).ofOrd (A.state (x, θ)))
          a.chart.side (a.finite P l i (units P i z)).1 (θ + a.difference P l i x) := by
  have patch := hw.hyper a ha l hl u hu
  obtain ⟨r, hr, hg, _, _, _, sub, endpts⟩ := patch.longitude
  obtain ⟨t, ht, _, _, travel⟩ := (hw.continuation patch.patch).travel
  obtain ⟨s, hs, sk⟩ := nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds patch.patch.params)
  obtain ⟨M, hm, est⟩ := bound h hf hl (isCompact_closedBall ..) sk hg
  refine ⟨_, lt_min hr (lt_min ht hs), M, hm, ?_⟩
  filter_upwards [travel, endpts, est] with i tr e est z hz
  obtain ⟨zr, zt, zs⟩ := by
    simpa only [mem_closedBall, le_min_iff] using hz
  obtain ⟨act, eq⟩ := tr z zt
  have fin := sub (e z zr)
  refine ⟨(a.chart.fit fin).speed, est z ?_ act.1 ⟨z, zr, rfl⟩, ?_⟩
  · rw [Prod.dist_eq] at zs
    exact (max_le_iff.mp zs).1
  have safe := (hw.outward _ l hl _ ha.legit patch.patch.cut).safe
  obtain ⟨_, _, leg, atoms⟩ := safe.stock
  apply physical hd ep ha _ _ fin
  · rw [← eq]
    exact eventually_top.mp (eventually_wide.mp safe.hit) i _ act
  · exact fun v mem => leg v (eventually_top.mp (eventually_wide.mp atoms) i _ act v mem)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Access
