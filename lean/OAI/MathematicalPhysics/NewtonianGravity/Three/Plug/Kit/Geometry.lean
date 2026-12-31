module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Ride
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Facts
import OAI.MathematicalPhysics.NewtonianGravity.Three.Displacement
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear

noncomputable section

-- Limit unfolding in compositions.
attribute [local irreducible] OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.slowActual
    OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale.base
  OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale.rigid

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit

open Filter Dim
open scoped FastCore Topology

variable {D : Dim} {S : Setup D} {k : Knobs} {ι : Type}

/-! ## The physical region -/

@[expose] public section

/-- For uniformity over checkpoints. We can test separately
at each hatch and at varying stations. -/
inductive Select (D : Dim)
  | hatch (side : Side)
  | vary (f : Row D → ℕ × ℕ)

def Select.cp (m : Select D) (i : Row D) : Checkpoint :=
  match m with
  | .hatch s => .hatch s
  | .vary f => .station (f i).1 (f i).2

abbrev raw (i : Row D) (x : D.ActPt) :=
  (D.physical i.1 x.1.1 x.1.2, x.2)

abbrev packed (K : Kit S k) (i : Row D) (x : D.ActPt) :=
  K.pack i x.1.1 x.1.2 x.2

/-- Normalized point, in packet units, before the change
of gauge. -/
abbrev start (K : Kit S k) (i : Row D) (x : D.WArgs) :=
  K.resize i (K.packed i (Dim.baseData x), x.2.2)

variable (K : Kit S k) (l : Filter ι) (ρ : ι → Row D)

/-- The base arguments are under control, both before and after packing. -/
structure Place (a : ι → D.ActPt) : Prop where
  row : Tendsto ρ l (ctx S k).l
  ordinary : Lands (fun i => raw (ρ i) (a i)) l {z | z.1.Good S.idx z.2}
  packed : Lands (fun i => K.packed (ρ i) (a i)) l D.nbDom

/-- A place plus bounded (virtual) offset. A region
slightly bigger than required for the inner specification.
It's stable under probing (`Zone.move`, `Probe.region`),
so in particular our estimates will be available for
predicting derivatives too. -/
structure Zone (x : ι → D.WArgs) : Prop where
  place : K.Place l ρ (Dim.baseData ∘ x)
  offset : Lands (fun i => (x i).2.2) l Set.univ

abbrev Valid (A : D.Env) (B : ℝ) (i : Row D) (x : D.WArgs) :=
  Plug.Valid S k K.j A B i.1 i.2 x

end

variable {K : Kit S k} {l : Filter ι} {ρ : ι → Row D} {A : D.Env} {B : ℝ}
    {a : ι → D.ActPt} {x y : ι → D.WArgs}

public theorem zone [k.Strong] (hA : D.Bounded S.idx A)
    (hn : Tendsto (fun i => (ρ i).1) l atTop)
    (hv : ∀ᶠ i in l, K.Valid A B (ρ i) (x i)) :
    K.Zone l ρ x := by
  have hg := hv.mono (fun _ h => h.good)
  refine ⟨⟨tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hn, tendsto_principal.mpr hg⟩, ?_, ?_⟩, ?_⟩
  · exact (Lands.of_mem hA.compact (hv.mono fun _ h => h.near.mem)).mono
      fun _ => hA.good _
  · apply (Setup.approaches_pack (j := K.j) (by cost) hn hg hA).lands tendsto_id
    filter_upwards [hv] with i hi'
    unfold packed pack nb
    rw [K.socket.nb]
    exact hi'.near.pack_mem le_rfl
  · exact (Lands.of_mem (isCompact_closedBall 0 B)
      (hv.mono fun _ h => mem_closedBall_zero_iff.mpr h.bound)).mono (Set.subset_univ _)

public theorem Place.grows (h : K.Place l ρ a) :
    Tendsto (fun i => scaleL (ρ i).1) l atTop :=
  (Kit.grows S k).comp h.row

private theorem q_limit (S : Setup D) (k : Knobs) [k.Strong] :
    Tendsto (k.qPhys ∘ Prod.fst) (ctx S k).l (𝓝 0) :=
  (Knobs.tendsto_qPhys (by cost)).comp (Setting.tendsto_ctx S k)

section
variable (K) (i : Row D)

public theorem pos_nb : (K.nb i).Pos := by
  rw [nb, K.socket.nb]
  exact Setup.nb_pos ..

public theorem idx : (K.nb i).idx = S.idx := by rw [nb, K.socket.nb]; rfl

private theorem phys (we : D.Weights × ℝ) :
    (K.nb i).phys (k.qPhys i.1, we) = D.physical i.1 we.1 we.2 := by
  rw [nb, K.socket.nb]
  exact Setup.nb_phys ..

end

private abbrev Regular (K : Kit S k) (i : Row D) (b : D.ActPt) :=
  ((K.nb i).phys (k.qPhys i.1, b.1)).Good (K.nb i).idx b.2

private theorem Place.regular (h : K.Place l ρ a) :
    ∀ᶠ i in l, K.Regular (ρ i) (a i) := by
  filter_upwards [h.ordinary.tendsto_nhdsSet
    ((Inputs.isOpen_good _).mem_nhdsSet.mpr le_rfl)] with i hi
  rw [Regular, K.phys, K.idx]
  exact hi

public theorem frame_good (K : Kit S k) (side) :
    CG.FrameGood (ctx S k) k K.M (K.frame side) := by
  cases side
  · exact K.valid.enter
  · exact K.valid.leave

public theorem gate_gauge (K : Kit S k) (m : Select D) :
    ∃ g, K.M.Gauge g ∧
      g.val.Rep (fun i => K.r.gauge i (K.origin i (m.cp i)).pulse) :=
  K.ok.gauge tendsto_id _ (.of_forall fun i => by
    cases m.cp i with
    | hatch side => cases side; exact Nat.zero_le _; exact le_rfl
    | station => exact min_le_right ..)

private theorem origin_ok (K : Kit S k) (m : Select D) :
    (∀ᶠ i in (ctx S k).l, (machine k K.c i).Valid (K.origin i (m.cp i)).word) ∧
      ∃ g, K.M.Gauge g ∧ g.val.Rep (fun i => (K.origin i (m.cp i)).bend) := by
  cases m with
  | hatch s => exact ⟨(hatch_ok K.good s).mono (fun _ => And.left),
      _, (K.frame_good s).gauge, (K.frame s).val.rep_ok⟩
  | vary f =>
    refine K.valid.station (fun i => clamp k i.1 (f i).2) (.of_forall fun i => ?_)
    change (clamp k i.1 (f i).2).size ≤ ⌈k.mem * i.1⌉₊
    unfold clamp
    split
    · assumption
    · simp

private theorem fixed_end (K : Kit S k) (m : Select D) :
    ∃ b, ∀ i, K.bottom i (m.cp i) = spot K.b b i (K.origin i (m.cp i)).word := by
  cases m with
  | hatch s => exact ⟨s, fun _ => rfl⟩
  | vary => exact ⟨true, fun _ => rfl⟩

private theorem isGauge (K : Kit S k) (m : Select D) :
    ∃ g, K.M.Gauge g ∧ g.val.Rep (fun i => K.gauge i (m.cp i)) :=
  let ⟨_, hg, hr⟩ := (K.origin_ok m).2
  let ⟨_, hg', hr'⟩ := K.gate_gauge m
  ⟨_, hg.mul hg', hr.mul hr'⟩

public theorem Zone.start (h : K.Zone l ρ x) :
    Lands (fun i => K.start (ρ i) (x i)) l D.phaseDom := by
  have rv : Tendsto (fun i => k.rv (ρ i).1 * 1) l (𝓝 0) := by
    simp only [mul_one]
    exact squeeze_zero (fun _ => (grain_pos ..).le) (fun _ => grain_le ..)
      ((tendsto_rpow_neg_atTop (div_pos (k.lo_pos _) (by norm_num))).comp h.place.grows)
  intro v hv
  obtain ⟨p, hp, ht⟩ := h.place.packed.prodMk h.offset v hv
  refine ⟨(p.1, 0), ⟨hp.1, trivial⟩, ?_⟩
  refine (K.resize_tendsto (h.place.row.mono_left hv) hp ht (rv.mono_left hv)).congr ?_
  intro i
  rw [CH.rescale, one_smul]
  rfl

public theorem Zone.bottom (h : K.Zone l ρ x) (m : Select D) :
    Lands (fun i => K.toBottom (ρ i) (m.cp (ρ i)) (x i)) l D.phaseDom :=
  let ⟨_, _, hr⟩ := K.isGauge m
  hr.lands h.place.row h.start

private theorem Zone.bottom_par (h : K.Zone l ρ x) (m : Select D) :
    ∀ᶠ i in l, (K.nb (ρ i)).par (K.toBottom (ρ i) (m.cp (ρ i)) (x i)).1 =
      (k.qPhys (ρ i).1, (x i).1) := by
  obtain ⟨_, hg, hr⟩ := K.isGauge m
  filter_upwards [h.place.regular, (h.start.tendsto_local h.place.row).eventually (hg.par hr)]
    with i hb he
  exact he.trans ((K.pos_nb _).par_pack hb)

/-! ## Pulling through the gauge -/

private abbrev chart (K : Kit S k) (i : Row D) := K.ch i.1 i.2

public abbrev emb (K : Kit S k) (i : Row D) (c) (x : D.WArgs) :=
  (K.ch i.1 i.2).stop c x.1.1 x.1.2 x.2

private abbrev port (K : Kit S k) (i : Row D) (c) :=
  K.bottom i c ∘ K.gauge i c

private abbrev loss (k : Knobs) (i : Row D) := scaleL i.1 ^ (-1 + 1000 * k.A)

private theorem port_ok [k.Strong] (K : Kit S k) (m : Select D) :
    Mech.PortOK K.nb K.M.sFun (k.qPhys ∘ Prod.fst) (loss k)
      (fun i => K.port i (m.cp i)) (ctx S k).l := by
  obtain ⟨_, hg, hr⟩ := K.isGauge m
  obtain ⟨b, hb⟩ := K.fixed_end m
  simp_rw [port, hb]
  refine (K.socket.port b _ (K.origin_ok m).1).gauge hg hr (q_limit S k)
    (.of_forall fun _ => (k.qPhys_pos _).ne') (by rates (grows S k)) ?_
  have h : (fun i => scaleL i.1 ^ (-1 + 50 * k.A)) =o[(ctx S k).l] loss k := by rates (grows S k)
  exact Asymptotics.IsLittleO.trans_isBigO (by rates (grows S k)) h.right_isBigO_sub

/-! ## Changing units at a point -/

/- For the unit change we pass to a single point, e.g.,
to see our embedding on a neighborhood as going through
the standard coordinates used in the port condition. -/
private structure Here (K : Kit S k) (i : Row D) (x : D.WArgs) : Prop where
  regular : K.Regular i (Dim.baseData x)
  scale : 0 < K.M.sFun i (K.start i x).1
  ratio : 0 < K.r.ratio i (K.start i x).1
  an : AnalyticAt ℝ (K.M.sFun i) (K.start i x).1
  ar : AnalyticAt ℝ (K.r.ratio i) (K.start i x).1

private theorem Zone.here (h : K.Zone l ρ x) :
    ∀ᶠ i in l, K.Here (ρ i) (x i) := by
  have t := h.place.packed.tendsto_local h.place.row
  filter_upwards [h.place.regular, t.eventually K.M.sFun_pos, t.eventually K.ratio_pos,
    t.eventually K.M.s_rep.analytic, t.eventually K.r.mult.rep_ok.analytic]
    with i h s r an ar
  exact ⟨h, s, r, an, analyticAt_const.mul ar⟩

namespace Here
variable {i : Row D} {x : D.WArgs} (h : K.Here i x)
include h

private theorem par : (K.nb i).par (K.start i x).1 = (k.qPhys i.1, x.1) :=
  (K.pos_nb i).par_pack h.regular

private theorem base : (K.nb i).base (K.start i x).1 = x.2.1 :=
  (K.pos_nb i).base_pack h.regular

private theorem positive : 0 < (K.chart i).S x.1.1 x.1.2 x.2.1 :=
  pow_pos (mul_pos h.scale h.ratio) _

private theorem unit :
    Real.sqrt ((K.chart i).S x.1.1 x.1.2 x.2.1) =
      K.M.sFun i (K.start i x).1 * K.r.ratio i (K.start i x).1 :=
  Real.sqrt_sq (mul_pos h.scale h.ratio).le

private theorem standard :
    D.std ((K.chart i).S x.1.1 x.1.2) x.2 =
      (K.nb i).box (K.M.sFun i) (K.start i x) := by
  rw [std, h.unit, mul_smul, NBScale.box, h.base]
  rfl

private theorem start_eq :
    K.start i x =
      (K.nb i).boxPack (K.M.sFun i) (k.qPhys i.1, x.1)
        (D.std ((K.chart i).S x.1.1 x.1.2) x.2) := by
  rw [std, h.unit, mul_smul]
  exact Prod.ext rfl (inv_smul_smul₀ h.scale.ne' _).symm

private theorem analytic_pack : AnalyticAt ℝ (K.pack i x.1.1 x.1.2) x.2.1 :=
  NBScale.analytic_pack h.regular

private theorem tendsto_start :
    Tendsto (fun y => K.start i (x.1, y)) (𝓝 x.2) (𝓝 (K.start i x)) :=
  have t := h.analytic_pack.continuousAt.tendsto.comp continuousAt_fst.tendsto
  t.prodMk_nhds ((h.ar.continuousAt.tendsto.comp t).smul continuousAt_snd.tendsto)

private theorem eventually : ∀ᶠ y in 𝓝 x.2, K.Here i (x.1, y) := by
  have t := h.tendsto_start.fst_nhds
  filter_upwards [continuousAt_fst.tendsto.eventually (NBScale.fiber_eventually h.regular),
    (h.an.continuousAt.tendsto.comp t).eventually (lt_mem_nhds h.scale),
    (h.ar.continuousAt.tendsto.comp t).eventually (lt_mem_nhds h.ratio),
    t.eventually h.an.eventually_analyticAt, t.eventually h.ar.eventually_analyticAt]
    with y a b c d e
  exact ⟨a, b, c, d, e⟩
end Here

/-! ## Local chart assertions -/

public structure Local (K : Kit S k) (i : Row D) (c : Checkpoint) (x : D.WArgs) : Prop where
  chartAt : ChartAt (scaleL i.1)⁻¹ (x.1.1.mass S.idx) x.1.2 ((K.ch i.1 i.2).S x.1.1 x.1.2)
    ((K.ch i.1 i.2).stop c x.1.1 x.1.2) x.2
  slow : dist (D.slowActual S.idx (x.1.1.mass S.idx) (scaleL i.1)⁻¹ (K.emb i c x))
    (D.slowData x.2.1) ≤ scaleL i.1 ^ (-1 + 1000 * k.A)

private abbrev Port (K : Kit S k) (i : Row D) (c) (x y : D.WArgs) :=
  Mech.Port (K.nb i) (K.M.sFun i) (loss k i) (K.port i c) (K.start i x) (K.start i y)

section
variable {i : Row D} {x : D.WArgs} {c : Checkpoint} (h : K.Here i x)

private theorem lam (K : Kit S k) (i : Row D) (x : D.WArgs) :
    (K.nb i).lam (K.start i x).1 = (scaleL i.1)⁻¹ :=
  congrArg Inputs.lam (K.phys i x.1)

include h

private theorem Here.w : (K.nb i).w (K.start i x).1 = x.1.1 :=
  congrArg (fun r => r.2.1) h.par

private theorem charges (hp : K.Port i c x x) :
    (x.1.1.mass S.idx).com (K.emb i c x) = 0 ∧
    (x.1.1.mass S.idx).H (K.emb i c x) = x.1.2 ∧
    (x.1.1.mass S.idx).J (K.emb i c x) = D.J (scaleL i.1)⁻¹ x.2.1 := by
  have he : (K.nb i).energy (K.start i x).1 = x.1.2 := congrArg (fun r => r.2.2) h.par
  rw [← K.idx i, ← h.w, ← he, ← K.lam i x, ← h.base]
  exact ⟨hp.centered, hp.energy, hp.angular⟩

private theorem chartAt (hp : ∀ᶠ y in 𝓝 x.2, K.Port i c (x.1, y) (x.1, y)) :
    ChartAt (scaleL i.1)⁻¹ (x.1.1.mass S.idx) x.1.2
      ((K.chart i).S x.1.1 x.1.2) ((K.chart i).stop c x.1.1 x.1.2) x.2 := by
  let S' := (K.chart i).S x.1.1 x.1.2
  have as' : AnalyticAt ℝ S' x.2.1 :=
    ((h.an.mul h.ar).comp (f := K.pack i x.1.1 x.1.2) h.analytic_pack).pow _
  have ad : AnalyticAt ℝ (D.std S') x.2 :=
    analyticAt_fst.prod (((AnalyticAt.ngSqrt as' h.positive.ne').comp analyticAt_fst).smul analyticAt_snd)
  let f := K.port i c ∘ (K.nb i).boxPack (K.M.sFun i) (k.qPhys i.1, x.1)
  have same : (K.chart i).stop c x.1.1 x.1.2 =ᶠ[𝓝 x.2] f ∘ D.std S' :=
    h.eventually.mono fun _ hy => congrArg (K.port i c) hy.start_eq
  have hc := (h.eventually.and hp).mono fun _ hy => charges hy.1 hy.2
  have hp₀ : K.Port i c x x := hp.self_of_nhds
  have ha := hp₀.analytic
  have pres := hp₀.preserves
  rw [h.par, ← h.standard] at ha pres
  rw [h.w, K.idx, K.lam] at pres
  refine ⟨h.positive, as', (ha.comp ad).congr same.symm, hp₀.ordinary,
    hc.mono fun _ hy => hy.1, hc.mono fun _ hy => hy.2.1, hc.mono fun _ hy => hy.2.2, ?_⟩
  rw [same.fderiv_eq, fderiv_comp _ ha.differentiableAt ad.differentiableAt]
  exact fun a b => pres _ _

end

private theorem Zone.local [k.Strong] (h : K.Zone l ρ x) (m : Select D) :
    ∀ᶠ i in l, K.Local (ρ i) (m.cp (ρ i)) (x i) := by
  filter_upwards [h.here,
    ((h.start.prodMk h.start).tendsto_local h.place.row).eventually
      (ADom.thick _ (K.port_ok m))] with i ht hp
  refine ⟨chartAt ht ?_, ?_⟩
  · exact ((ht.tendsto_start.prodMk_nhds ht.tendsto_start).eventually hp).mono
      fun _ hy => hy rfl rfl
  · have hm : K.Port (ρ i) (m.cp (ρ i)) (x i) (x i) := hp.self_of_nhds rfl rfl
    have slow := hm.slow
    rw [K.idx, ht.w, K.lam, ht.base] at slow
    exact slow

/-- The inner map taken at a terminal section gives dock coordinates. -/
public theorem Zone.attached (h : K.Zone l ρ x) (side) :
    ∀ᶠ i in l,
      let y := K.inner (ρ i).1 (ρ i).2 side (x i)
      K.emb (ρ i) (.hatch side) (x i) =
        K.d (ρ i).1 (ρ i).2 side ((x i).1, y.1, k.chi (ρ i).1 • y.2) := by
  filter_upwards [h.bottom_par (.hatch side),
    h.place.row.eventually (K.socket.dock side)] with i hb hd
  let p := K.toBottom (ρ i) (.hatch side) (x i)
  change K.bottom _ _ p =
    K.d _ _ _ ((x i).1, _, (_ * k.rv _) • ((k.rv (ρ i).1)⁻¹ • p.2))
  rw [mul_smul, smul_inv_smul₀ (grain_pos ..).ne']
  exact (hd p (congrArg Prod.fst hb)).trans
    (congrArg (K.d _ _ side) (Prod.ext (congrArg Prod.snd hb) rfl))

/-! ## Pairwise assertions -/

public structure Twin (K : Kit S k) (i : Row D) (c : Checkpoint) (x y : D.WArgs) : Prop where
  inj : y.1 = x.1 → K.emb i c x = K.emb i c y → y.2 = x.2 ∨ y.2 = D.deckBox x.2
  symmetry (g : D.Symmetry) (hg : g.Diag) (hy : y = g.coords x) :
    K.emb i c y = g.state (K.emb i c x) ∧
    (K.ch i.1 i.2).act (Dim.baseData y) = g.action * (K.ch i.1 i.2).act (Dim.baseData x) ∧
    K.innerAt i c y = g.vbox (K.innerAt i c x)

private theorem Zone.twin [k.Strong] (hx : K.Zone l ρ x) (hy : K.Zone l ρ y) (m : Select D) :
    ∀ᶠ i in l, K.Twin (ρ i) (m.cp (ρ i)) (x i) (y i) := by
  obtain ⟨_, hg, hr⟩ := K.isGauge m
  have t := (hx.start.prodMk hy.start).tendsto_local hx.place.row
  have b := (hx.place.packed.prodMk hy.place.packed).tendsto_local hx.place.row
  filter_upwards [hx.here, hy.here,
    t.eventually (K.port_ok m), t.eventually (hg.equivariant hr),
    ((hx.bottom m).map (fun _ _ => continuousAt_fst) (fun _ h => h.1)).tendsto_local
      hx.place.row |>.eventually K.M.valid.good,
    b.eventually K.ratio_invariant,
    b.eventually ((OAI.MathematicalPhysics.NewtonianGravity.Three.NB.invariant_iff K.M.s_rep).mp
      K.M.invariant_s)]
    with i xh yh port eqv good rat unit
  let a := K.start (ρ i) (x i)
  let c := K.start (ρ i) (y i)
  have p : K.Port (ρ i) (m.cp (ρ i)) (x i) (y i) := port rfl rfl
  have r {g : D.Symmetry} (hd : g.Diag) (h : c.1 = g.nb a.1) :
      K.r.ratio (ρ i) c.1 = K.r.ratio (ρ i) a.1 := rat g hd h
  have cancel (h : c.2 = a.2) (u : K.r.ratio (ρ i) c.1 = K.r.ratio (ρ i) a.1) :
      (y i).2.2 = (x i).2.2 := by
    apply smul_right_injective _ xh.ratio.ne'
    exact (congrArg (· • (y i).2.2) u.symm).trans h
  constructor
  · intro he hm
    rcases p.inj (by rw [yh.par, xh.par, he]) hm with e | e
    · left
      have eb := congrArg Prod.fst e
      exact Prod.ext (by rw [← yh.base, eb, xh.base])
        (cancel (congrArg Prod.snd e) (congrArg _ eb))
    · right
      have eb : c.1 = D.deck.nb a.1 := by
        refine (congrArg Prod.fst e).trans (Prod.ext rfl ?_)
        change -a.1.spin = D.deck.spinor a.1.spin
        rw [deck_spinor]
        rfl
      have ez := congrArg Prod.snd e
      rw [← deck_vbox]
      refine Prod.ext ?_ (cancel ez (r D.deck_diag eb))
      change (y i).2.1 = D.deck.base (x i).2.1
      rw [← yh.base, ← xh.base, eb]
      exact ((K.pos_nb _).good_pack xh.regular).base_nb D.deck_diag

  · intro g hd e
    have eb : c.1 = g.nb a.1 := by
      unfold c
      rw [e]
      exact NBScale.pack_nb xh.regular hd
    have er := r hd eb
    have ec : c = g.nPhase a := by
      refine Prod.ext eb ?_
      change K.r.ratio (ρ i) c.1 • (y i).2.2 = K.r.ratio (ρ i) a.1 • (x i).2.2
      rw [er, e]
      rfl
    refine ⟨p.equivariant g hd ec, ?_, ?_⟩
    · have es : K.M.sFun (ρ i) c.1 = g.factor * K.M.sFun (ρ i) a.1 := by
        simpa only [zpow_one] using! unit g hd eb
      change (K.M.sFun (ρ i) c.1 * K.r.ratio (ρ i) c.1) ^ 2 =
        g.factor ^ 2 * (K.M.sFun (ρ i) a.1 * K.r.ratio (ρ i) a.1) ^ 2
      rw [er, es, mul_assoc, mul_pow]
    · let f (q : D.NPhase) := ((K.nb (ρ i)).base q.1, (k.rv (ρ i).1)⁻¹ • q.2)
      have act : K.toBottom (ρ i) (m.cp (ρ i)) (y i) =
          g.nPhase (K.toBottom (ρ i) (m.cp (ρ i)) (x i)) := eqv g hd ec
      exact (congrArg f act).trans (Prod.ext (good.base_nb hd) rfl)

/-! ## Uniform physical conclusions -/

variable (K) (A) (B)

public abbrev tests :=
  wide (ctx S k).l (fun i => {x | K.Valid A B i x})

variable {A} [k.Strong]

public theorem test_zone (hA : D.Bounded S.idx A) :
    K.Zone (K.tests A B) Prod.fst Prod.snd :=
  zone hA ((Setting.tendsto_ctx S k).comp wide_fst) wide_mem

omit [k.Strong] in
public theorem of_tests {B : ℝ} {P : Row D × D.WArgs → Prop}
    (h : ∀ᶠ z in K.tests A B, P z) :
    ∀ᶠ n in atTop, ∀ s x, K.Valid A B (n, s) x → P ((n, s), x) :=
  (Setting.eventually_ctx.mp (eventually_wide.mp h)).mono
    fun _ hi s x hx => hi s hx.good x hx

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit

/-!
## Analytic processor bounds

On the physical range we allow probes varying ordinary data
by a negative power and virtual offsets by order one. This
gives (§T) the chart and unit bounds and (§CK.2) the inner
displacement estimates.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit

open Filter Dim Asymptotics
open scoped FastCore Topology

variable {D : Dim} {S : Setup D} {k : Knobs} {K : Kit S k}
    {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {ρ : ι → Row D}
    {a b : ι → D.ActPt} {x y : ι → D.WArgs}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z z' : ι → E} {U : Set E}

omit [NormedSpace ℝ E] in
private theorem shift_lands (h : Lands z l U)
    (he : (fun i => z' i - z i) =o[l] (1 : ι → ℝ)) : Lands z' l U :=
  h.offset ((isLittleO_one_iff _).mp he)

/-- Local bounds usable along landing inputs. -/
private theorem along {f : Row D → E → F} {w : Row D → ℝ}
    (ht : Tendsto ρ l (ctx S k).l) (hz : Lands z l U)
    (hf : ∀ p ∈ U, AEst (ctx S k).l (fun _ => p) 1 f w) :
    AEst l z 1 (fun i => f (ρ i)) (fun i => w (ρ i)) :=
  LocEst.move hf ht hz
end

/-! ### Packing width -/

public abbrev width (k : Knobs) (ρ : ι → Row D) :=
  fun i => scaleL (ρ i).1 ^ (-2 * k.A)

private theorem wpos : ∀ᶠ i in l, 0 < width k ρ i :=
  .of_forall fun _ => Real.rpow_pos_of_pos (scaleL.pos _) _

public theorem Place.lands (h : K.Place l ρ a) : Lands a l Set.univ :=
  h.ordinary.map (f := fun z => (z.1.2, z.2))
    (fun _ _ => continuousAt_fst.snd.prodMk continuousAt_snd) (Set.mapsTo_univ ..)

public theorem Zone.lands (h : K.Zone l ρ x) : Lands x l Set.univ :=
  (h.place.lands.prodMk h.offset).map (f := fun z => (z.1.1, z.1.2, z.2))
    (fun _ _ => continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd))
    (Set.mapsTo_univ ..)

public abbrev args (k : Knobs) (i : Row D) (x : D.ActPt) :=
  ((k.qPhys i.1, x.1), x.2)

section
variable [k.Strong]

public theorem Place.args_lands (h : K.Place l ρ a) :
    Lands (fun i => args k (ρ i) (a i)) l
      {z | (D.phys 0 z.1.2.1 z.1.2.2).Good S.idx z.2} := by
  intro v hv
  obtain ⟨p, hp, ht⟩ := h.ordinary v hv
  have g := tendsto_inv_atTop_zero.comp (h.grows.mono_left hv)
  have t := g.prodMk_nhds ((g.smul_const (1 : V D.d →L[ℝ] V D.d)).prodMk_nhds g)
  have e : D.phys 0 p.1.2.1 p.1.2.2 = p.1 :=
    Prod.ext (tendsto_nhds_unique t ht.fst_nhds.fst_nhds) rfl
  have q := (q_limit S k).comp (h.row.mono_left hv)
  refine ⟨((0, p.1.2), p.2), ?_, (q.prodMk_nhds ht.fst_nhds.snd_nhds).prodMk_nhds ht.snd_nhds⟩
  exact (show (D.phys 0 p.1.2.1 p.1.2.2).Good S.idx p.2 from e.symm ▸ hp)

/- At unit radius packing can enlarge increments by
the inverse normalization widths. Here we take a scale
small enough for unit *bounds* even after that loss. -/
private theorem Place.pack_bound (h : K.Place l ρ a) :
    AEst l a (width k ρ) (fun i => K.packed (ρ i)) 1 := by
  have e := along h.row h.args_lands (fun p hp => K.M.valid.aest_pack p.1 p.2
    (.of_forall fun i => (K.idx i).symm ▸ hp))
  have v := e.mov.variation (wpos (k := k) (ρ := ρ)) (by rates h.grows)
  have va : AMov l a (width k ρ) (fun i => args k (ρ i)) (width k ρ) :=
    ((AMov.const wpos _).prodMk (AMov.id wpos).fst).prodMk (AMov.id wpos).snd
  refine ((v.comp va).mono ?_).toEst h.packed.isBigO_one
  rw [K.socket.nb]
  rates h.grows

omit [k.Strong] in
private theorem Place.reindex {κ : Type} {l' : Filter κ} {p : κ → ι}
    (h : K.Place l ρ a) (hp : Tendsto p l' l) :
    K.Place l' (ρ ∘ p) (a ∘ p) :=
  ⟨h.row.comp hp, h.ordinary.comp hp, h.packed.comp hp⟩

public theorem Place.move (h : K.Place l ρ a)
    (he : (fun i => b i - a i) =o[l] width k ρ) : K.Place l ρ b := by
  have after := h.pack_bound.littleO.comp_tendsto (tendsto_near wpos he)
  refine ⟨h.row, shift_lands h.ordinary ?_, shift_lands h.packed after⟩
  refine (isBigO_of_le _ (fun i => ?_)).trans_isLittleO
    (he.trans_isBigO (by rates h.grows))
  change ‖((_, (b i).1), (b i).2) - ((_, (a i).1), (a i).2)‖ ≤ _
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, Prod.norm_mk, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)]
  exact le_rfl

public theorem Zone.move (h : K.Zone l ρ x)
    (he : (fun i => y i - x i) =o[l] width k ρ) : K.Zone l ρ y := by
  refine ⟨h.place.move ((isBigO_of_le _ (fun i => ?_)).trans_isLittleO he),
    shift_lands h.offset ((isBigO_of_le _ (fun i => ?_)).trans_isLittleO
      (he.trans_isBigO (by rates h.place.grows)))⟩
  · exact max_le_max le_rfl (le_max_left ..)
  · exact (le_max_right ..).trans (le_max_right ..)

/-! ### The unit -/

private theorem Place.mult_error (h : K.Place l ρ a) :
    AEst l a (width k ρ)
      (fun i b => K.r.mult.rep (ρ i) (K.packed (ρ i) b) - 1)
      (fun i => scaleL (ρ i).1 ^ (k.A * -0.0009)) := by
  have hg := K.ok.close.gest
  rw [K.weights] at hg
  exact h.pack_bound.post (along h.row h.packed
    (fun _ => hg.aest (K.r.mult.rep_ok.sub AGerm.one_rep)))

private theorem Place.mult (h : K.Place l ρ a) :
    AEst l a (width k ρ)
      (fun i b => K.r.mult.rep (ρ i) (K.packed (ρ i) b)) 1 := by
  exact (AEst.const wpos (isBigO_refl (1 : ι → ℝ) _)).sub_in
    (h.mult_error.mono (by rates h.grows))

private theorem Place.ratio (h : K.Place l ρ a) :
    AEst l a (width k ρ)
      (fun i b => K.r.ratio (ρ i) (K.packed (ρ i) b)) (fun i => k.rv (ρ i).1) := by
  simpa only [Pi.one_apply, mul_one] using!
    (AEst.const wpos (isBigO_refl (fun i => k.rv (ρ i).1) _)).mul h.mult

public abbrev act (K : Kit S k) (i : Row D) := (K.ch i.1 i.2).act

public theorem Place.unit (h : K.Place l ρ a) :
    AEst l a (width k ρ) (fun i => K.act (ρ i)) (fun i => normal k (ρ i).1) := by
  have scale := (h.pack_bound.post (along h.row h.packed
    (fun _ => K.M.gest_s.aest K.M.s_rep))).mono (K.socket.rad.1.comp_tendsto h.row)
  simpa only [Function.comp_apply, mul_assoc] using! (scale.mul h.ratio).pow 2

private theorem Place.unit_inv (h : K.Place l ρ a) :
    AEst l a (width k ρ)
      (fun i b => (K.act (ρ i) b)⁻¹) (fun i => (normal k (ρ i).1)⁻¹) := by
  have scale := (h.pack_bound.post (along h.row h.packed
    (fun _ => K.M.gest_s_inv.aest K.M.s_inv_rep))).mono (K.socket.rad.inv.1.comp_tendsto h.row)
  have t := K.mult_limit.comp (h.packed.tendsto_local h.row)
  have m := h.mult.inv (isBigO_of_div_tendsto_nhds_of_ne_zero
    (t.div_const 1) (by norm_num))
      (t.eventually (compl_singleton_mem_nhds one_ne_zero))
  have e := (scale.mul ((AEst.const wpos (isBigO_refl
    (fun i => (k.rv (ρ i).1)⁻¹) _)).mul m)).pow 2
  simpa only [Function.comp_apply, Pi.inv_apply, Pi.one_apply,
    inv_one, mul_one, ← mul_inv, mul_assoc, inv_pow] using! e

public theorem Place.interval (h : K.Place l ρ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, K.act (ρ i) (a i) ∈
      Set.Icc (C⁻¹ * normal k (ρ i).1) (C * normal k (ρ i).1) := by
  obtain ⟨c, hc, u⟩ := isBigO_iff'.mp h.unit.isBigO
  obtain ⟨d, hd, v⟩ := isBigO_iff'.mp h.unit_inv.isBigO
  let t := h.packed.tendsto_local h.row
  have p : 0 < max c d := lt_max_of_lt_left hc
  refine ⟨max c d, p, ?_⟩
  filter_upwards [u, v, t.eventually K.M.sFun_pos, t.eventually K.ratio_pos]
    with i u v ps pr
  have ha : 0 < K.act (ρ i) (a i) := pow_pos (mul_pos ps pr) _
  have hn : 0 < normal k (ρ i).1 := by
    unfold normal Knobs.chi Knobs.h Knobs.rv scaleL
    positivity
  rw [Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hn.le] at u
  rw [norm_inv, norm_inv, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hn.le] at v
  constructor
  · rw [inv_mul_le_iff₀ p, ← div_le_iff₀ ha, div_eq_mul_inv, mul_comm]
    exact ((le_mul_inv_iff₀ hn).mp v).trans (le_max_right ..)
  · exact u.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn.le)

/-! ### Probes -/

/-- Analytic variations at a point, narrow in everything
except virtual offsets. -/
public structure Probe (K : Kit S k) (l : Filter ι) (ρ : ι → Row D)
    (p : ι → E) (r : ι → ℝ) (f : ι → E → D.WArgs) : Prop where
  center : K.Zone l ρ (fun i => f i (p i))
  narrow : AMov l p r (fun i z => Dim.baseData (f i z)) (width k ρ)
  free : AMov l p r (fun i z => (f i z).2.2) 1

omit [k.Strong] in
private theorem narrow_le : width k ρ =O[l] (1 : ι → ℝ) :=
  isBigO_of_le _ (fun i => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (scaleL.pos _).le _), Pi.one_apply, norm_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (scaleL.one_le _)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (k.lo_pos _).le))

omit [k.Strong] in
private theorem Zone.probe (h : K.Zone l ρ x) :
    K.Probe l ρ x (width k ρ) (fun _ z => z) := by
  have m := AMov.id (x := x) (wpos (ρ := ρ) (l := l) (k := k))
  exact ⟨h, m.fst.prodMk m.snd.fst, m.snd.snd.mono narrow_le⟩

namespace Probe

variable {p : ι → E} {r : ι → ℝ} {f : ι → E → D.WArgs} (h : K.Probe l ρ p r f)
include h

private theorem region :
    K.Zone (near l p r) (ρ ∘ Prod.fst) (fun z => f z.1 z.2) :=
  ⟨(h.center.place.reindex tendsto_fst_near).move h.narrow.littleO,
    shift_lands (h.center.offset.comp tendsto_fst_near) h.free.littleO⟩

omit [k.Strong] in
private theorem offset :
    AEst l p r (fun i z => (f i z).2.2) 1 :=
  h.free.toEst h.center.offset.isBigO_one

omit [k.Strong] in
private theorem post {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ι → D.ActPt → F} {w}
    (hg : AEst l (Dim.baseData ∘ fun i => f i (p i)) (width k ρ) g w) :
    AEst l p r (fun i z => g i (Dim.baseData (f i z))) w :=
  hg.comp_mov (f := fun i z => Dim.baseData (f i z)) h.narrow

private theorem start :
    AEst l p r (fun i z => K.start (ρ i) (f i z)) 1 :=
  (h.post h.center.place.pack_bound).prodMk
    (((h.post h.center.place.ratio).smul h.offset).mono
      (by rates h.center.place.grows))

private theorem bottom (m : Select D) :
    AEst l p r (fun i z => K.toBottom (ρ i) (m.cp (ρ i)) (f i z)) 1 := by
  obtain ⟨g, _, hr⟩ := K.isGauge m
  exact h.start.post (along h.center.place.row h.center.start
    (fun _ => g.val.est.aest hr))

private theorem smooth (m : Select D) :
    AEst l p r (fun i z => K.emb (ρ i) (m.cp (ρ i)) (f i z))
      (fun i => scaleL (ρ i).1 ^ (2 : ℝ)) := by
  obtain ⟨b, hb⟩ := K.fixed_end m
  refine ((h.bottom m).post (along h.center.place.row (h.center.bottom m)
    (K.socket.smooth b _ (K.origin_ok m).1))).congr ?_
  filter_upwards [h.region.bottom_par m] with z he
  have eq := congrArg Prod.fst he
  change (K.toBottom (ρ z.1) (m.cp (ρ z.1)) (f z.1 z.2)).1.q = k.qPhys (ρ z.1).1 at eq
  rw [← hb, ← eq]
  rfl

/-- Inner displacement estimates (§CK.2). -/
public theorem bounds (side) :
    Bounds k l p r (fun i => (ρ i).1) f
      (fun i z => K.inner (ρ i).1 (ρ i).2 side (f i z)) := by
  obtain ⟨_, hg, hr⟩ := K.isGauge (.hatch side)
  have t := h.center.place.row
  have lands := h.center.start
  constructor
  · have e := h.start.post (along t lands (hg.base hr))
    rw [K.weights] at e
    refine (e.mono (by rates h.center.place.grows)).congr ?_
    filter_upwards [h.region.place.regular] with z hz
    exact congrArg₂ (· - ·) rfl ((K.pos_nb _).base_pack hz).symm
  · -- Offset: gauge movement divided by rv, plus the
    -- effect of the CH multiplier not being exactly 1.
    have e := h.start.post (along t lands
      (fun _ => hg.near.gest.aest (AGerm.Rep.sub hr LMap.one_rep)))
    rw [K.weights] at e
    have d := (AEst.const e.pos (isBigO_refl (fun i => (k.rv (ρ i).1)⁻¹) _)).smul e.snd
    have b := (h.post h.center.place.mult_error).smul h.offset
    refine ((d.mono (by rates h.center.place.grows)).add
      (b.mono (by rates h.center.place.grows))).congr ?_
    refine .of_forall fun z => ?_
    let v := k.rv (ρ z.1).1
    let m := K.r.mult.rep (ρ z.1) (K.packed (ρ z.1) (Dim.baseData (f z.1 z.2)))
    let a := (f z.1 z.2).2.2
    let y := (K.toBottom (ρ z.1) (.hatch side) (f z.1 z.2)).2
    change v⁻¹ • y - a = v⁻¹ • (y - (v * m) • a) + (m - 1) • a
    rw [smul_sub, mul_smul, inv_smul_smul₀ (grain_pos ..).ne', sub_smul, one_smul,
      sub_add_sub_cancel]
  · -- Even finer base estimate on the rigid coordinates
    -- (not yaw): the gauge already gives an estimate
    -- by qPhys when restricted to physical coupling.
    refine (h.start.post (along t lands (hg.rigid hr (q_limit S k)))).congr ?_
    filter_upwards [h.region.place.regular] with z hz
    unfold NBScale.rigid
    exact congrArg₂ (· - ·) rfl (congrArg D.slowData ((K.pos_nb _).base_pack hz).symm)

end Probe

/-! ### Bounds for prediction and chart specification -/

public abbrev jet (K : Kit S k) (i : Row D) (z : D.ActPt) :=
  (K.act i z, fderiv ℝ (K.act i) z)

public theorem Place.jet (h : K.Place l ρ a) :
    AEst l a (width k ρ) (fun i => K.jet (ρ i)) (fun i => scaleL (ρ i).1) :=
  (h.unit.mono (by rates h.grows)).prodMk (h.unit.fderiv.mono (by rates h.grows))

public theorem Zone.inner_est (h : K.Zone l ρ x) (side) :
    AEst l x (width k ρ) (fun i => K.inner (ρ i).1 (ρ i).2 side) (fun i => scaleL (ρ i).1) := by
  have id := ((AMov.id wpos).mono narrow_le).toEst h.lands.isBigO_one
    (r := width k ρ)
  have hd := h.probe.bounds side
  exact (id.snd.mono (by rates h.place.grows)).sub_in
    ((hd.base.mono (by rates h.place.grows)).prodMk
      (hd.offset.mono (by rates h.place.grows)))

end

private theorem bound [k.Strong] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w v : ι → ℝ} {p : ι → E} {f : ι → E → F}
    (g : Tendsto (fun i => scaleL (ρ i).1) l atTop)
    (h : AEst l p (width k ρ) f w)
    (m : ∀ C : ℝ, 0 < C → ∀ᶠ i in l, C * |w i| ≤ v i) :
    ∀ᶠ i in l, ABound (scaleL (ρ i).1 ^ (-8 * k.A)) (f i) (p i) (v i) := by
  obtain ⟨d, hd, C, hC, b⟩ := h.bound
  have s : ∀ᶠ i in l, scaleL (ρ i).1 ^ (-8 * k.A) ≤ d * width k ρ i := by rates g [hd]
  filter_upwards [s, b, m C hC] with i d a b using (a.shrink d).mono b

variable [k.Strong]

private theorem Zone.emb_bound (h : K.Zone l ρ x) (m : Select D) :
    ∀ᶠ i in l, ABound (scaleL (ρ i).1 ^ (-8 * k.A))
      (K.emb (ρ i) (m.cp (ρ i))) (x i) (scaleL (ρ i).1 ^ (3 : ℝ)) :=
  bound h.place.grows (h.probe.smooth m) (fun C hC => by rates h.place.grows [hC])

public theorem Place.act_bound (h : K.Place l ρ a) :
    ∀ᶠ i in l,
      ABound (scaleL (ρ i).1 ^ (-8 * k.A))
        (K.act (ρ i)) (a i) (scaleL (ρ i).1 ^ (5 * k.A)) ∧
      ABound (scaleL (ρ i).1 ^ (-8 * k.A))
        (fun z => (K.act (ρ i) z)⁻¹) (a i) (scaleL (ρ i).1 ^ (5 * k.A)) :=
  (bound h.grows h.unit (fun C hC => by rates h.grows [hC])).and
    (bound h.grows h.unit_inv (fun C hC => by rates h.grows [hC]))

open Classical in
private theorem uniform {u : Filter (Row D)} {P : Row D → Checkpoint → Prop}
    (h : ∀ m : Select D, ∀ᶠ i in u, P i (m.cp i)) :
    ∀ᶠ i in u, ∀ c, P i c := by
  let bad i (p : ℕ × ℕ) := ¬P i (.station p.1 p.2)
  filter_upwards [eventually_all.mpr fun b => h (.hatch b),
    h (.vary fun i => epsilon (bad i))] with i hi hs c
  cases c with
  | hatch b => exact hi b
  | station p w =>
    by_contra e
    have hw : bad i (epsilon (bad i)) := epsilon_spec (show ∃ v, bad i v from ⟨(p, w), e⟩)
    exact hw hs

variable (K)

/-- Simultaneous assertions for all checkpoints. -/
public structure Geometry (i : Row D) (c : Checkpoint) (x y : D.WArgs) : Prop
    extends Local K i c x, Twin K i c x y where
  bound : ABound (scaleL i.1 ^ (-8 * k.A)) (K.emb i c) x (scaleL i.1 ^ (3 : ℝ))

public theorem geometry {A : D.Env} (B : ℝ) (hA : D.Bounded S.idx A) :
    ∀ᶠ n in atTop, ∀ c s x y, K.Valid A B (n, s) x → K.Valid A B (n, s) y →
      K.Geometry (n, s) c x y := by
  let U i := {x | K.Valid A B i x}
  let l := wide (ctx S k).l (fun i => U i ×ˢ U i)
  have hn : Tendsto (fun z => z.1.1) l atTop := (Setting.tendsto_ctx S k).comp wide_fst
  have hm : ∀ᶠ z in l, z.2 ∈ U z.1 ×ˢ U z.1 := wide_mem
  have x : K.Zone l Prod.fst (fun z => z.2.1) := zone hA hn (hm.mono fun _ h => h.1)
  have y : K.Zone l Prod.fst (fun z => z.2.2) := zone hA hn (hm.mono fun _ h => h.2)
  have h : ∀ᶠ i in (ctx S k).l, ∀ c, ∀ z ∈ U i ×ˢ U i, K.Geometry i c z.1 z.2 := by
    refine uniform fun m => ?_
    have a : ∀ᶠ z in l, K.Geometry z.1 (m.cp z.1) z.2.1 z.2.2 := by
      filter_upwards [x.local m, x.twin y m, x.emb_bound m] with z a b d using ⟨a, b, d⟩
    exact eventually_wide.mp a
  exact (Setting.eventually_ctx.mp h).mono
    fun _ hi c s a b ha hb => hi s ha.good c (a, b) ⟨ha, hb⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit
