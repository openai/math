module

public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Assay
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.API
public import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Statement
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Analysis.Reflection
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Flow
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TailUI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Boundary
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cross

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Trial
open Energy OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {α : Type} [MeasurableSpace α] {T : Trial v α}

namespace Assay
variable (h : T.Valid) {u : Ultrafilter ℕ}
    {L : ℕ → ℕ → Type 1} [∀ i k, RankLat (L i k)]
    {d : ∀ i k, Deg (L i k) (Form v)} {e : ℕ → Euler v} {E : Euler v}
    {M : ℕ → Type 1} [∀ i, RankLat (M i)]
    {raw : ∀ i, Deg (M i) ℝ} (sys : T.Assay u d e E raw)

private lemma scale_pos (k : ℕ) : 0 < K k := by unfold K; positivity

include sys h

private lemma fin (i k) : ((d i k).test T.a).EFin :=
  (sys.stage i k).test h.pd.nonneg

private lemma beyond (i k : ℕ) {r} (hr : K k ≤ r) :
    ((d i k).test T.a).slope.tailReal r ≤ (raw i).slope.tailReal r := by
  rw [SLaw.tailReal_def, SLaw.tailReal_def]
  have stage := sys.fin h i k
  have src := sys.raw_fin i
  refine setIntegral_mono_on (stage.slope_square.int_fee r)
    (src.slope_square.int_fee r) measurableSet_Ioi ?_
  intro t ht
  rw [SLaw.fee, SLaw.fee, stage.slope_call, src.slope_call, stage.slope_put, src.slope_put]
  obtain ⟨l, r⟩ := sys.tail i k t (hr.trans_lt ht)
  exact add_le_add l r

private lemma tight (k : ℕ) : Deg.ETight u (fun i => (d i k).test T.a) := by
  refine SLaw.UI2.mk ⟨T.rank,.of_forall fun i =>
    ((sys.fin h i k).slope_mass.trans (sys.rank i k)).le⟩
    (.of_forall fun i => (sys.fin h i k).slope_square) ?_
  intro ε pos
  obtain ⟨r,hr,hb⟩ := ((eventually_ge_atTop (K k)).and
    (sys.raw_tight.ui2.tails_eventually pos)).exists
  exact ⟨r,(scale_pos k).le.trans hr,hb.mono fun i => le_trans (sys.beyond h i k hr)⟩

private lemma vanishing {k : ℕ → ℕ} (hk : Tendsto k u atTop) :
    Tendsto (fun i => ((d i (k i)).test T.a).slope.tailReal (K (k i))) u (𝓝 0) := by
  have radius : Tendsto (fun i => K (k i)) u atTop :=
    tendsto_atTop_mono' _ (.of_forall fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hk)
  refine tendsto_order.2 ⟨fun _ hlo =>
    .of_forall fun _ => hlo.trans_le (SLaw.tailReal_nonneg _ _), ?_⟩
  intro ε pos
  obtain ⟨r,-,hb⟩ := sys.raw_tight.ui2.tails (half_pos pos)
  filter_upwards [radius.eventually (eventually_ge_atTop r), hb] with i hki hbi
  exact lt_of_le_of_lt ((sys.beyond h i (k i) le_rfl).trans
    (((sys.raw_fin i).slope_square.tailReal_antitone hki).trans hbi)) (half_lt_self pos)

private lemma makeNet {k : ℕ → ℕ} {b : ℝ}
    (bound : ∀ᶠ i in u, ((d i (k i)).test T.a).s ≤ b) :
    Deg.EINet u (fun i => d i (k i)) e E :=
  Deg.EINet.of_pd (.of_forall fun i => sys.stage i (k i))
    sys.e_lim tendsto_const_nhds h.pd bound

omit sys h in
private lemma payment
    {F : ℕ → Type*} [∀ i, RankLat (F i)]
    {G : Type*} [RankLat G]
    {c : RankCone u F G}
    {seqD : ∀ i, Deg (F i) (Form v)} {g : Deg G (Form v)}
    (lim : Deg.EILimit c seqD g e E)
    {a : Form v} (tn : Deg.ETight u (fun i => (seqD i).test a))
    (p q : Probe v) (he : p.sq + q.sq = a) :
    (g.test p.sq).s + E p.sq q.sq ≤ (g.test a).s := by
  subst a
  have cmp := lim.ineq_s (g := 0) (A := ((p.sq,0) : Side v Empty)) (Z := (q.sq,0))
    (fun i => nomatch i) (.pure ⟨p.sq_nonneg,le_rfl⟩ ⟨q.sq_nonneg,le_rfl⟩) tn
  rw [Deg.side_empty, Deg.side_empty, Deg.adjust_pure, Deg.cross_empty] at cmp
  exact cmp

omit sys h in
/-- An affine cap on the energy head for all fixed-scale sites. -/
def Cap (T : Trial v α) (E : Euler v) (rate base : ℝ) : Prop :=
  ∀ {G : Type 1} [RankLat G] {g : Deg G (Form v)} {R},
    T.Site E g R → (g.test T.a).slope.head R - rate * (g.test T.a).s ≤ base

private lemma stage_bound {rate base : ℝ} (cap : Cap T E rate base) (k : ℕ) :
    ∀ᶠ i in u, ((d i k).test T.a).slope.head (K k) - rate * ((d i k).test T.a).s
      ≤ base + 1 / K k := by
  have tn := sys.tight h k
  obtain ⟨b,hb⟩ := Deg.eNet_iff.mp (tn.net (.of_forall fun i => sys.fin h i k))
  have net := sys.makeNet h (k := fun _ => k) (hb.mono fun _ => And.right)

  -- Use Lifts with the constant schedule. It is a site.
  obtain ⟨C, ab, len, complete, X, D, cone, _, _, lim, mass, top, fixed, _⟩ :=
    sys.lifts _ net
  let g := D.comap (Subtype.val : Iic X.full → _)
  have site : T.Site E g (K k) :=
    ⟨lim.growth, mass, top, fixed _ rfl, (scale_pos k).le,
     payment lim tn _ _ rfl, payment lim tn _ _ (add_comm ..)⟩

  -- Thus the cap holds asymptotically.
  have fl := lim.test_flow tendsto_const_nhds (.of_forall fun _ => h.pd.nonneg)
  have value := (fl.tendsto_slope.slHead (K k)).sub ((fl.tendsto_s tn).const_mul rate)
  exact value.eventually (ge_mem_nhds ((cap site).trans_lt
    (lt_add_of_pos_right base (one_div_pos.mpr (scale_pos k)))))

/-- Diagonal schedule. Its energy is asymptotically bounded above
by the fixed point, with a vanishing correction absorbed into `z`. -/
theorem schedule [FreeUl u] {rate base : ℝ}
    (lt : rate < 1) (cap : Cap T E rate base) :
    ∃ (k : ℕ → ℕ) (z : ℕ → ℝ), Tendsto k u atTop ∧ Tendsto z u (𝓝 (base / (1 - rate))) ∧
      (∀ᶠ i in u, ((d i (k i)).test T.a).s ≤ z i) ∧
      Deg.EINet u (fun i => d i (k i)) e E := by
  obtain ⟨k,hk,hb⟩ := FreeUl.diagonal (sys.stage_bound h cap)
  let z i := (base + 1 / K (k i) + ((d i (k i)).test T.a).slope.tailReal (K (k i))) / (1-rate)
  have hz : Tendsto z u (𝓝 (base / (1-rate))) := by
    have slack : Tendsto (fun i => 1 / K (k i)) u (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
    simpa only [add_zero] using
      ((slack.const_add base).add (sys.vanishing h hk)).div_const (1-rate)
  have bound : ∀ᶠ i in u, ((d i (k i)).test T.a).s ≤ z i := by
    filter_upwards [hb] with i hi
    refine (le_div_iff₀ (sub_pos.mpr lt)).mpr ?_
    have f := sys.fin h i (k i)
    have split := f.slope_square.head_add_tailReal (scale_pos (k i)).le
    rw [f.slope_ms] at split
    linarith only [hi, split]
  have ub := hz.eventually (ge_mem_nhds (lt_add_one _))
  exact ⟨k,z,hk,hz,bound,sys.makeNet h ((bound.and ub).mono fun _ hi => hi.1.trans hi.2)⟩

end Assay

/-! ## Scoring and cost at a large-schedule limit -/

private lemma certificate {C : Sheet} [C.Length] [C.Complete]
    {X : C.Ob} {J : Label X.End α} {D : Deg C.Cut (Form v)}
    (base : (D.comap (Subtype.val : Iic X.full → _)).EBase)
    (host : ∀ y, D.Reg y → y ≤ X.full)
    (score : ∀ Y : Form v, 0 ≤ Y → J.Scored (D.test Y) (fun x => Y.dot (T.s x)))
    (l2 : MemLp T.s 2 J.law) :
    CostCert J D T.p T.q
      (fun x => T.p.sq.dot (T.s x)) (fun x => T.q.sq.dot (T.s x))
      (fun x => (T.p.xy T.q).dot (T.s x)) := by
  have meas (Y : Form v) : Measurable (fun x => Y.dot (T.s x)) := by
    obtain ⟨U,V,u,v,rfl⟩ := Y.exists_sub
    simp only [map_sub, LinearMap.sub_apply]
    exact (score _ u).measurable.sub (score _ v).measurable
  have lp (Y : Form v) : MemLp (fun x => Y.dot (T.s x)) 2 J.law :=
    l2.continuousLinearMap_comp Y.dot.toContinuousLinearMap
  have eqn (Y : Form v) {A} (hA : MeasurableSet A) :
      (D.test Y).deg (J.cut A) = ∫ x in A, Y.dot (T.s x) ∂J.law := by
    obtain ⟨U,V,u,v,rfl⟩ := Y.exists_sub
    simp only [Deg.deg_test, map_sub, LinearMap.sub_apply]
    rw [integral_sub (score _ u).integrable.restrict (score _ v).integrable.restrict,
      ← (score _ u).eq hA, ← (score _ v).eq hA]
    rfl
  refine ⟨base, host _, meas _, meas _, meas _, lp _, lp _, lp _, eqn _, eqn _, eqn _, ?_⟩
  have hs := score _ (add_nonneg T.p.sq_nonneg T.q.sq_nonneg)
  simp only [map_add, LinearMap.add_apply] at hs
  exact hs

private lemma cross {u : Ultrafilter ℕ}
    {F : ℕ → Type*} [∀ i, RankLat (F i)]
    {G : Type*} [RankLat G] {c : RankCone u F G}
    {d : ∀ i, Deg (F i) (Form v)} {g : Deg G (Form v)} {e E}
    (lim : Deg.EILimit c d g e E)
    (p q : Probe v)
    (tight : Deg.ETight u (fun i => (d i).test (p.sq + q.sq))) :
    CrossBound g p q (E p.sq q.sq) := by
  intro ι _ f reg a b z coeff L R Z
  have ei := lim.ineq reg (.mixed p q coeff) tight
  have left := (lim.growth.side f (show 0 ≤ L from ⟨p.sq_nonneg, coeff.left⟩)).energy_nonneg
  have bill : E p.sq q.sq + g.adjust 0 f L R Z (p.k q) = g.adjust E f L R Z (p.k q) := by
    rw [Deg.adjust, Deg.adjust, Deg.cross_euler g E, ← add_sub_assoc]
  rw [bill]
  exact le_trans (le_add_of_nonneg_left left) ei

namespace Assay
variable (h : T.Valid) {u : Ultrafilter ℕ}
    {L : ℕ → ℕ → Type 1} [∀ i k, RankLat (L i k)]
    {d : ∀ i k, Deg (L i k) (Form v)} {e : ℕ → Euler v} {E : Euler v}
    {M : ℕ → Type 1} [∀ i, RankLat (M i)]
    {raw : ∀ i, Deg (M i) ℝ} (sys : T.Assay u d e E raw)

variable [FreeUl u] [Nonempty α] [Label.Scored.API] [CostBound]
include sys h

/-- Either budget yields a scoring identification and hence zero means and
the required second moment. When its fixed point does not exceed the half
second moment at `a`, it also gives the cost conclusion. -/
private theorem run {rate base : ℝ}
    (lt : rate < 1) (cap : Cap T E rate base) :
    T.μ T.a = 0 ∧ (h.law T.a).Square ∧
      (base / (1-rate) ≤ (h.law T.a).ms / 2 → T.Outcome E) := by
  obtain ⟨k,z,hk,hz,bound,net⟩ := sys.schedule h lt cap
  obtain ⟨C, ab, len, complete, X, D, cone, host, _, lim, _, top, _, large⟩ :=
    sys.lifts _ net
  let g := D.comap (Subtype.val : Iic X.full → _)
  obtain ⟨J,law,score⟩ := large hk

  -- Total degree and slope law.
  have μ0 (Y : Form v) : T.μ Y = 0 := by
    have pos (U : Form v) (hu : 0 ≤ U) : T.μ U = 0 := by
      rw [Trial.μ, ← law, ← (score U hu).deg_full]
      change U.dot (g.deg ⊤) = 0
      rw [top, map_zero]
    obtain ⟨U,V,u,v,rfl⟩ := Y.exists_sub
    simp only [Trial.μ, map_sub, LinearMap.sub_apply]
    rw [integral_sub (h.int U) (h.int V)]
    change T.μ U - T.μ V = 0
    rw [pos U u, pos V v, sub_self]
  have slope : (g.test T.a).slope = h.law T.a := by
    change ((D.test T.a).comap (Subtype.val : Iic X.full → _)).slope = _
    rw [Deg.slope_comap_Iic (fun _ => host _) (fun _ => rfl)]
    apply SLaw.ext
    rw [(score _ h.pd.nonneg).slope, law]
    rfl
  have fl := lim.test_flow tendsto_const_nhds (.of_forall fun _ => h.pd.nonneg)
  have square : (h.law T.a).Square := slope ▸ fl.fin.slope_square
  refine ⟨μ0 _,square,fun upper => ⟨μ0,(h.law_square _).mp square,?_⟩⟩

  -- Sharp regime: no escape of energy at this test.
  have tight : Deg.ETight u (fun i => (d i (k i)).test T.a) := by
    rw [← slope, fl.fin.slope_ms] at upper
    rw [fl.tight_iff_escape]
    apply le_antisymm _ fl.escape_nonneg
    linarith only [upper, le_of_tendsto_of_tendsto fl.tendsto_s_escape hz bound]

  -- Apply the cost inequality.
  intro l2
  rw [← law] at l2 ⊢
  exact CostBound.bound (certificate lim.base host score l2) (cross lim _ _ tight)

private theorem outcome : T.Outcome E := by
  -- First pass.
  have lt : 2*T.η < 1 := by linarith only [h.small]
  obtain ⟨zero, square, _⟩ := sys.run h lt (fun site => site.coarse h)
  -- Second pass.
  have sharp : Cap T E 0 ((h.law T.a).ms/2) := by
    intro _ _ _ _ site
    rw [zero_mul, sub_zero]
    exact site.sharp h zero square
  exact (sys.run h zero_lt_one sharp).2.2 (by rw [sub_zero, div_one])

end Assay

public theorem assayService [Label.Scored.API] [CostBound] : AssayService where
  prove := fun h => fun sys => sys.outcome h

end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Trial
