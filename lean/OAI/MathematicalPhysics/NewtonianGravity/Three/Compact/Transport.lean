module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Survey
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Step

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Triple Two Final Filter
open scoped Topology Asymptotics FastNormed FastBox FastBoxCLM FastCoord
set_option maxSynthPendingDepth 3

variable {D : Dim} {I : D.Idx} {ι : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Lifts and anchors -/

namespace Batch.Est

variable {b : Batch ι} {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem unit {f : ι → E → F} :
    b.Est 0 f ↔ AEst b.l (fun _ => 0) (fun _ => 1) f 1 := by
  rw [Est, b.p_zero']; rfl

/-- Test a map with track bounds on a narrow tube. -/
theorem ride [CompleteSpace G] {m : ℤ} {f : ι → E → F} {g : ι → F → G}
    (hm : b.Est m (fun i z => f i z - f i 0)) (hk : m < -1)
    (hg : ∀ᶠ i in b.l, ABound (b.p (-1) i) (g i) (f i 0) (b.T i)) :
    b.Est 1 (fun i z => g i (f i z)) ∧
    b.Est (m + 2) (fun i z => g i (f i z) - g i (f i 0)) := by
  have h : AEst b.l (fun i => f i 0) (b.p (-1)) g (b.p 1) :=
    AEst.of_bound (.of_forall (b.pos _)) one_pos (Asymptotics.isBigO_refl ..)
      (hg.mono fun _ hi => by rw [one_mul, b.p_one]; exact hi)
  refine ⟨h.comp_mov (hm.raise hk.le), ?_⟩
  refine (change_input (ϕ := fun i _ => f i 0) h ?_ hm hk).raise (by omega)
  simp only [sub_self]
  exact b.e_zero _

end Batch.Est

namespace Shoot

open Batch.Est (unit)

structure Tube (I : D.Idx) (b : Batch ι) (m : ℤ) (a : ι → E → D.Args) : Prop where
  ambient : Dim.Ambient I b.l (fun _ => 0) (fun _ => 1) (fun i z => env (a i z))
  field : b.Est (-16) (fun i z => (a i z).1.1)
  narrow : b.Est m (fun i z => (a i z).loc I - (a i 0).loc I)

variable {s : Family D ι} {b : Batch ι} {a : ι → E → D.Args}

theorem Probe.tube (h : Probe I s a) : Tube I s.b (-16) a :=
  ⟨⟨unit.mp h.env_est, h.confined⟩, h.field, h.mov⟩

/-- Convert a triple-units clock to the scale relevant for exterior
propagation (omitting the bounded units factor). -/
def extClock (a : D.Args) (t : ℝ) : ℝ := a.1.lam * t

/-- Updated base. -/
def advance (I : D.Idx) (a : D.Args) (t y : ℝ) : D.Base :=
  a.1.advance I a.2.1 t y

namespace Tube

variable {m : ℤ} {t y : ι → E → ℝ}
variable (h : Tube I b m a)
include h

theorem ext (ht : b.Est 2 t) :
    b.Est (-14) (fun i z => extClock (a i z) (t i z)) :=
  (h.field.fst.mul ht :)

private theorem near (ht : b.Est 2 t) :
    ∀ᶠ z in b.l ×ˢ 𝓝 0,
      (a z.1 z.2).1.AdvanceOK I (a z.1 z.2).2.1 (t z.1 z.2) := by
  rw [← near_const]
  exact h.ambient.ok (s := t) (h.ext ht) (b.negligible (by decide))

theorem adv (ht : b.Est 2 t) :
    ∀ᶠ i in b.l, (a i 0).1.AdvanceOK I (a i 0).2.1 (t i 0) :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually (h.near ht)

theorem base (ht : b.Est 2 t) (hy : b.Est 0 (fun i z => y i z - y i 0)) :
    Dim.Ambient I b.l (fun _ => 0) (fun _ => 1)
      (fun i z => ((a i z).1, advance I (a i z) (t i z) (y i z))) :=
  h.ambient.advance (s := t) (h.ext ht) (b.negligible (by decide)) (unit.mp hy)

/-- Exterior propagation cost is controlled by the *actual*
contracted clock, also if very tiny or zero. -/
theorem displacement (ht : b.Est 2 t) (y : ι → ℝ) :
    (fun i => (advance I (a i 0) (t i 0) (y i)).1 - (a i 0).2.1.1) =O[b.l]
      (fun i => extClock (a i 0) (t i 0)) := by
  have hr : ∀ᶠ _ in b.l, (0 : ℝ) < 1 := .of_forall fun _ => one_pos
  exact ((Dim.Ambient.const (x := fun _ => (0 : ℝ)) hr h.ambient.lands).displacement
    (s := fun i _ => t i 0) (.const hr (Asymptotics.isBigO_refl ..))
    ((Asymptotics.isLittleO_one_iff ℝ).mpr ((h.ext ht).vanish (by decide)))
    (fun i _ => y i)).fst.isBigO

private theorem small (ht : b.Est 2 t) (y : ι → ℝ) :
    ∀ᶠ i in b.l,
      dist (advance I (a i 0) (t i 0) (y i)).1 (a i 0).2.1.1 ≤
        |(a i 0).1.lam| * b.p 100 i := by
  obtain ⟨c, hc⟩ := (h.displacement ht y).bound
  have ht' : (fun i => c * ‖t i 0‖) =O[b.l] b.p 2 :=
    ht.big.norm_left.const_mul_left c
  filter_upwards [hc, b.absorb ht' (show 2 < (100 : ℤ) by decide)] with i hi ht
  rw [dist_eq_norm]
  refine hi.trans ?_
  rw [extClock, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht.le) (abs_nonneg _)

private theorem alpha : b.Est 0 (fun i z => ((a i z).loc I).1) :=
  ((unit.mpr h.ambient.est).post h.ambient.lands (g := fun z => z.1.α I z.2)
    (fun _ hz => Dim.Inputs.Good.ncAt_α hz |>.analyticAt) :)

end Tube

/-! ### Carry a tube along a comparison arrow -/

private def out (I : D.Idx) (r : Arr D.d) (w : Prim D.d) (a : D.Args) : D.Args :=
  (a.1, fullLift I r w a)

private theorem out_loc {r : Arr D.d} {w : Prim D.d} {x : D.Args}
    (h : x.1.AdvanceOK I x.2.1 (r.clock w (x.loc I))) :
    (out I r w x).loc I = r.eval (x.loc I) :=
  Prod.ext (h.α_advance _) ((pairsPC _).apply_symm_apply _)

private structure Carried (I : D.Idx) (b : Batch ι) (m : ℤ)
    (r : ι → Arr D.d) (u w : ι → Prim D.d) (a : ι → E → D.Args) : Prop where
  tube : Tube I b (m + 2) (fun i z => out I (r i) (w i) (a i z))
  args : b.Est 1 (fun i z => out I (r i) (w i) (a i z))
  clock : b.Est 2 (fun i z => (r i).clock (w i) ((a i z).loc I))
  lift : ∀ᶠ i in b.l, LiftOK I (r i) (u i) (w i) (a i 0)

private theorem Tube.carry {m} (h : Tube I b m a) (hm : m < -1)
    {r : ι → Arr D.d} {u w : ι → Prim D.d}
    (hr : ∀ᶠ i in b.l, (r i).Reg (u i) (w i) ((a i 0).loc I))
    (hb : ∀ᶠ i in b.l,
      ABound (b.p (-1) i) (CE.readout (w i) (r i)) ((a i 0).loc I) (b.T i)) :
    Carried I b m r u w a := by
  let t i z := (r i).clock (w i) ((a i z).loc I)
  let y i z := (r i).yaw (w i) ((a i z).loc I)
  obtain ⟨he, hmv⟩ := Batch.Est.ride
    (g := fun i => CE.readout (w i) (r i)) h.narrow hm hb
  have ht : b.Est 2 t :=
    ((he.snd.fst.add (h.alpha.fst.mul he.snd.snd)).raise (m := 2) (by decide) :)
  have hy : b.Est 0 (fun i z => y i z - y i 0) := (hmv.snd.snd.raise (m := 0) (by omega) :)
  have ha := h.base ht hy
  refine ⟨⟨ha, h.field, ?_⟩, ?_, ht,
    (hr.and (h.adv ht)).mono fun _ hi => ⟨hi.1, hi.2⟩⟩
  · apply ((h.narrow.fst.raise (m := m + 2) (by omega)).pair hmv.fst).congr
    filter_upwards [h.near ht, tendsto_fst.eventually (h.adv ht)] with z hz hz₀
    rw [out_loc hz, out_loc hz₀]
    rfl
  · have hp := he.fst.clm (pairsPC _).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hen := unit.mpr ha.est
    exact (hen.fst.pair_max (hen.snd.pair_max hp) :)

/-! ### At the epoch cut -/

private theorem Tube.estimate {m} (h : Tube I b m a) (hm : m ≤ 0)
    {K} (hK : IsCompact K)
    (hmem : ∀ᶠ i in b.l, (a i 0).loc I ∈ K) :
    b.Est 0 a := by
  have he : b.Est 0 (fun i z => (a i z).loc I) :=
    AMov.toEst (h.narrow.raise hm) (b.big_of_compact hK hmem)
  exact est_args (unit.mpr h.ambient.est) he.snd

private theorem Tube.epoch {m} (h : Tube I b m a) (H : EpochCut.API D.d)
    {r : Track.EndRange D.d}
    (hmem : ∀ᶠ i in b.l, (a i 0).loc I ∈ r.K) :
    Lands (fun i => a i 0) b.l (epochCrossing I r.cut).dom := by
  intro u hu
  obtain ⟨e, hg, he⟩ := h.ambient.lands u hu
  obtain ⟨z, hzK, hz⟩ := Lands.of_mem r.compact hmem u hu
  let x : D.Args := (e.1, e.2, (pairsPC _).symm z.2)
  have hp := ((pairsPC _).symm.continuous.tendsto _).comp hz.snd_nhds
  have hx : Tendsto (fun i => a i 0) ↑u (𝓝 x) :=
    (he.fst_nhds.prodMk_nhds (he.snd_nhds.prodMk_nhds hp)).congr (fun _ => reconstruct I _)
  have hxg : (env x).1.Good I (env x).2 := hg
  have heq : x.loc I = z := tendsto_nhds_unique
    (((analytic_loc (a := x) hxg).continuousAt.tendsto).comp hx) hz
  have hfield : x.1.1 = 0 := tendsto_nhds_unique hx.fst_nhds.fst_nhds
    ((h.field.vanish (by decide)).mono_left hu)
  exact ⟨x, epoch_mem_zero H hxg (heq.symm ▸ r.valid z hzK) hfield, hx⟩

/-- Freeze the triple energy at −1/2 even if δ is on. -/
def frozen (I : D.Idx) (c : EpochCut) (x : D.Args) : D.TS :=
  (epochPt I c x (-1 / 2), x.2.1.1)

theorem frozen_eq (I : D.Idx) (c : EpochCut) {x : D.Args} (h : x.1.delta = 0) :
    epochPoint I c x = frozen I c x := by
  rw [epochPoint, epochH_zero _ _ h]
  rfl

private def off (x : D.Args) : D.Args :=
  (((x.1.lam, x.1.U, 0), x.1.2), x.2)

private theorem off_eq (I : D.Idx) (c : EpochCut) (x : D.Args) :
    epochPoint I c (off x) = frozen I c x :=
  frozen_eq I c (x := off x) rfl

private theorem thaw {l : Filter ι} {x : ι → D.Args} {c : EpochCut}
    (hc : Lands x l (epochCrossing I c).dom)
    (hd : Tendsto (fun i => (x i).1.delta) l (𝓝 0)) :
    Tendsto (fun i => epochPoint I c (x i) - frozen I c (x i)) l (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨z, hm, hz⟩ := hc u hu
  have hz₀ : z.1.delta = 0 := tendsto_nhds_unique
    hz.fst_nhds.fst_nhds.snd_nhds.snd_nhds (hd.mono_left hu)
  have hz' : Tendsto (fun i => off (x i)) ↑u (𝓝 z) :=
    (((hz.fst_nhds.fst_nhds.fst_nhds.prodMk_nhds
      (hz.fst_nhds.fst_nhds.snd_nhds.fst_nhds.prodMk_nhds
        (tendsto_const_nhds.congr (fun _ => hz₀)))).prodMk_nhds
          hz.fst_nhds.snd_nhds).prodMk_nhds hz.snd_nhds :)
  have hf := (epochOK_of_mem hm).nc.analyticAt.continuousAt.tendsto
  have h := (hf.comp hz).sub ((hf.comp hz').congr (fun _ => off_eq ..))
  rw [sub_self] at h
  exact h

/-! ### Entrance estimate -/

/-- As an argument family enters an anchor. -/
structure Entrance (I : D.Idx) (b : Batch ι) (r : Track.EndRange D.d)
    (A : ι → Anchor D.d) (a : ι → E → D.Args) : Prop where
  domain : ∀ᶠ i in b.l, a i 0 ∈ (anchorCrossing I (A i)).dom
  clock : b.Est 2 (fun i z => (A i).push.clock (epochPrim D.d) ((a i z).loc I))
  confined : Lands (fun i => entry I (A i) (a i 0)) b.l (epochCrossing I r.cut).dom
  state : b.Est 0 (fun i z => anchored I (A i) (a i z))
  change : Tendsto (fun i => anchored I (A i) (a i 0) -
    frozen I (A i).cut (entry I (A i) (a i 0))) b.l (𝓝 0)

private theorem Tube.enter {m} (h : Tube I b m a) (H : EpochCut.API D.d)
    (hm : m < -1) {r : Track.EndRange D.d} {A : ι → Anchor D.d}
    (hcut : ∀ᶠ i in b.l, (A i).cut = r.cut)
    (hr : ∀ᶠ i in b.l, Track.EndOK (b.p (-1) i) (b.T i) r (A i) ((a i 0).loc I)) :
    Entrance I b r A a := by
  have c := h.carry hm (r := fun i => (A i).push)
    (u := fun i => (A i).prim) (w := fun _ => epochPrim _)
    (hr.mono fun _ hi => hi.reg) (hr.mono fun _ hi => hi.bound)
  let x i z := entry I (A i) (a i z)
  have ht : Tube I b (m + 2) x := c.tube
  have hm' : ∀ᶠ i in b.l, (x i 0).loc I ∈ r.K := by
    filter_upwards [hr, c.lift] with i hi hl
    exact (hl.loc_fullLift.symm ▸ hi.mem :)
  have he := ht.epoch H hm'
  refine ⟨?_, c.clock, he, ?_, ?_⟩
  · have hm : ∀ᶠ i in b.l, x i 0 ∈ (epochCrossing I r.cut).dom :=
      he.eventually (fun _ hi => isOpen_interior.mem_nhds hi)
    filter_upwards [hm, hcut, c.lift] with i hi e hl
    rw [← e] at hi
    exact ⟨hl, hi⟩
  · have hx := ht.estimate (by omega) r.compact hm'
    refine (hx.post he (fun _ hi => (epochOK_of_mem hi).nc.analyticAt)).congr' ?_
    exact hcut.mono fun i e z => congrArg (fun k => epochPoint I k (x i z)) e
  · have hd := ht.field.snd.snd.vanish (by decide)
    refine (thaw he hd).congr' ?_
    filter_upwards [hcut] with i e
    rw [anchored, e]

/-! ### Source, comparison, destination -/

namespace Probe

variable (h : Probe I s a)
include h

theorem src (H : EpochCut.API D.d) :
    Entrance I s.b s.src (fun i => (s.t i).src) a :=
  h.tube.enter H (by decide) (s.ok.mono fun _ => And.left)
    (h.track.mono fun _ hi => hi.src)

private theorem carry : Carried I s.b (-16) (fun i => (s.t i).iso)
    (fun i => (s.t i).src.prim) (fun i => (s.t i).dst.prim) a :=
  h.tube.carry (by decide)
    (h.track.mono fun _ hi => hi.read.regular _ (Metric.mem_ball_self (s.b.pos _ _)))
    (h.track.mono fun _ hi => hi.read.bound)

theorem cmp_tube : Tube I s.b (-14) (fun i z => cmp I (s.t i) (a i z)) :=
  h.carry.tube

theorem cmp_est : s.b.Est 1 (fun i z => cmp I (s.t i) (a i z)) :=
  h.carry.args

theorem cmp_clock : s.b.Est 2
    (fun i z => (s.t i).iso.clock (s.t i).dst.prim ((a i z).loc I)) :=
  h.carry.clock

theorem lift : ∀ᶠ i in s.b.l, LiftOK I (s.t i).iso (s.t i).src.prim
    (s.t i).dst.prim (a i 0) :=
  h.carry.lift

theorem dst (H : EpochCut.API D.d) :
    Entrance I s.b s.dst (fun i => (s.t i).dst) (fun i z => cmp I (s.t i) (a i z)) := by
  refine h.cmp_tube.enter H (by decide) (s.ok.mono fun _ hi => hi.2.1) ?_
  filter_upwards [h.track, h.lift] with i hi hl
  rw [cmp, hl.loc_fullLift]
  exact hi.dst

theorem stick (H : EpochCut.API D.d) :
    ∀ᶠ i in s.b.l, Slot.Phys (a i 0).1 →
      dist (D.sticking I ((a i 0).1.w.mass I) (a i 0).1.lam
        ((anchorCrossing I (s.t i).src).emb (a i 0)))
        (a i 0).2.1.1 ≤ (a i 0).1.lam * s.b.p 100 i := by
  have hb := h.tube.small (h.src H).clock
    (fun i => (s.t i).src.push.yaw (epochPrim D.d) ((a i 0).loc I))
  filter_upwards [hb, h.good] with i hi hg hp
  rw [abs_of_pos hp.1] at hi
  change dist (I.read .A _ _ (I.write .B _ _ (anchored I (s.t i).src (a i 0)))).2 _ ≤ _
  rw [I.read_write_change .B .A (hg.pos.mass_pos I) hp.1.ne']
  exact hi

theorem scaled (H : EpochCut.API D.d) (hl : ∀ᶠ i in s.b.l, ∀ z, (a i z).1.lam ≠ 0) :
    s.b.Est 0 (fun i z =>
      (a i z).1.lam • (anchorCrossing I (s.t i).src).emb (a i z)) := by
  let write (e : ℝ) (p : D.Inputs × D.Base) : D.TS →L[ℝ] D.State :=
    I.write .B (p.1.w.mass I) e
  have hw (e : ℝ) (p : D.Inputs × D.Base) (hp : p.1.Good I p.2) :
      AnalyticAt ℝ (write e) p := by
    have hm := (hp.pos.ncAt_mass I).analyticAt.comp_of_eq
      (AnalyticAt.ngFst (AnalyticAt.ngSnd (analyticAt_fst (p := p)))) rfl
    by_cases he : e = 0
    · subst e
      exact ((I.ncAt_write_zero .B (hp.pos.mass_pos I) D.d).analyticAt.comp_of_eq hm rfl :)
    · exact ((I.ncAt_write .B (hp.pos.mass_pos I) D.d he).analyticAt.comp_of_eq
        (hm.prod analyticAt_const) rfl :)
  have f (e : ℝ) := (h.env_est.post h.confined (hw e)).apply (h.src H).state
  have hL := h.env_est.fst.fst.fst
  apply ((hL.smul (f 0)).add ((f 1).sub (f 0))).congr'
  refine hl.mono fun i hi z => ?_
  change _ • I.write .B _ _ (anchored I (s.t i).src (a i z)) = _
  rw [I.write_decompose, smul_add, smul_inv_smul₀ (hi z)]
  rfl

/-- Inverse action scale for inverting a shooting block. -/
theorem inverse_scale :
    s.b.Est 2 (fun i z => (fullScale I (s.t i).src.prim (a i z))⁻¹) := by
  have hu := (Batch.Est.ride
    (f := fun i z => ((a i z).loc I).1)
    (g := fun i α => ((s.t i).src.prim.scale α)⁻¹)
    h.mov.fst (by decide) (h.track.mono fun _ hi => hi.invScale)).1
  have hs (p : D.Inputs × D.Base) (hp : p.1.Good I p.2) :
      AnalyticAt ℝ (fun p : D.Inputs × D.Base => (p.1.sc I p.2.1)⁻¹) p :=
    ((hp.ncAt_sc.analyticAt.comp_of_eq
      (analyticAt_fst.prod (AnalyticAt.ngFst analyticAt_snd)) rfl).inv hp.sc_pos.ne' :)
  refine (((h.env_est.post h.confined hs).mul hu).raise (by decide)).congr'
    (.of_forall fun i z => ?_)
  exact mul_inv _ _

end Probe
end Shoot

/-! ## The mesh

Here we run along the mesh, at a fixed argument rather than a tape of
shifting arguments. We establish the chart properties, including the exact
match between the endpoint formulas and the reference formulas at zero δ.
-/

namespace Batch.Est

variable {b : Batch ι} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem analytic_rescaled {k : ℤ} {x : ι → E} {f : ι → E → F} (m : ℤ)
    (h : b.Est k (fun i y => f i (x i + b.p m i • y))) :
    ∀ᶠ i in b.l, AnalyticAt ℝ (f i) (x i) := by
  have he : AEst b.l x (b.p m) f (b.p k) :=
    AEst.of_rescale (.of_forall (b.pos _)) h
  exact (tendsto_center_near he.pos).eventually he.analyticAt

theorem branch {f g : ι → E → F} {k : ℤ} (hf : b.Est k f) (hg : b.Est k g)
    (p : ι → Prop) [DecidablePred p] :
    b.Est k (fun i y => if p i then f i y else g i y) := by
  apply ultra
  intro u hu
  rcases u.eventually_or.1 (.of_forall fun i => em (p i)) with h | h
  · exact (hf.reindex (tendsto_id'.mpr hu)).congr' (h.mono fun _ hi _ => ite_eq_left hi)
  · exact (hg.reindex (tendsto_id'.mpr hu)).congr' (h.mono fun _ hi _ => ite_eq_right hi)

end Batch.Est

namespace Shoot

/-- Valid boundary index. -/
def Boundary (s : Family D ι) (j : ι → ℕ) : Prop :=
  ∀ᶠ i in s.b.l, j i ≤ (s.t i).steps.count

/-- Valid shot index. -/
def Index (s : Family D ι) (j : ι → ℕ) : Prop :=
  ∀ᶠ i in s.b.l, j i < (s.t i).steps.count

variable {s : Family D ι} {a : ι → E → D.Args} {j : ι → ℕ}

lemma Index.le (hj : Index s j) : Boundary s j :=
  Eventually.mono hj fun _ => Nat.le_of_lt

lemma Index.succ (hj : Index s j) : Boundary s (fun i => j i + 1) := hj

/-- Range over all boundaries. -/
def Family.nodes (s : Family D ι) : Family D (ι × ℕ) :=
  s.pull (wide_fst (s := fun i => Set.Iic (s.t i).steps.count))

lemma Family.nodes_boundary (s : Family D ι) : Boundary s.nodes Prod.snd :=
  (wide_mem (l := s.b.l) (s := fun i => Set.Iic (s.t i).steps.count) :)

/-- Range over all shots. -/
def Family.rows (s : Family D ι) : Family D (ι × ℕ) :=
  s.pull (wide_fst (s := fun i => ↑(Finset.range (s.t i).steps.count)))

lemma Family.rows_index (s : Family D ι) : Index s.rows Prod.snd :=
  eventually_wide.mpr (.of_forall fun _ _ hi => Finset.mem_range.mp hi)

lemma Family.nodes_eventually (s : Family D ι) {P : ι × ℕ → Prop}
    (h : ∀ᶠ z in s.nodes.b.l, P z) :
    ∀ᶠ i in s.b.l, ∀ k ≤ (s.t i).steps.count, P (i, k) :=
  eventually_wide.mp h

lemma Family.rows_eventually (s : Family D ι) {P : ι × ℕ → Prop}
    (h : ∀ᶠ z in s.rows.b.l, P z) :
    ∀ᶠ i in s.b.l, ∀ k < (s.t i).steps.count, P (i, k) :=
  (eventually_wide.mp h).mono fun _ hi k hk => hi k (Finset.mem_range.mpr hk)

namespace Probe

variable (h : Probe I s a)
include h

lemma nodes : Probe I s.nodes (fun z => a z.1) :=
  h.reindex wide_fst

lemma rows : Probe I s.rows (fun z => a z.1) :=
  h.reindex wide_fst

lemma count_one : ∀ᶠ i in s.b.l, (s.t i).steps.count ≤ s.b.p 1 i :=
  h.count.mono fun i hi => hi.trans_eq (s.b.p_one i).symm

lemma zoom :
    Probe I s (fun i y => a i 0 + s.b.p (-16) i • y) :=
  ((h.pre (Z := D.Args) 0).jitter_add (v := fun i y => s.b.p (-16) i • y)
    ((s.b.e_id (E := D.Args)).scale (-16)) :)

/-! ### Clock, distance, time estimates -/

lemma time_est :
    s.b.Est 0 (fun i z => (a i z).1.time I (a i z).2.1.1) :=
  (h.env_est.post h.confined (g := fun x => x.1.time I x.2.1)
    (fun _ hx => ((Dim.Inputs.Good.ncAt_time hx).analyticAt.comp_of_eq
      (analyticAt_fst.prod (AnalyticAt.ngFst analyticAt_snd)) rfl :)) :)

lemma internal_est :
    s.b.Est 0 (fun i z => (a i z).1.internalMap I (a i z).2.1) :=
  (h.env_est.post h.confined (g := fun x => x.1.internalMap I x.2)
    (fun _ hx => (Dim.Inputs.Good.nc_internal hx).analyticAt) :)

lemma x_est (hj : Boundary s j) :
    s.b.Est 1 (fun i z => (s.t i).steps.x (j i) ((a i z).loc I)) ∧
    s.b.Est (-14) (fun i z => (s.t i).steps.x (j i) ((a i z).loc I)
      - (s.t i).steps.x (j i) ((a i 0).loc I)) :=
  (Batch.Est.ride (g := fun i => (s.t i).steps.x (j i)) h.mov (by decide)
    ((h.track.and hj).mono fun _ hi => hi.1.bound_x _ hi.2) :)

lemma t_est (hj : Boundary s j) :
    s.b.Est 1 (fun i z => (s.t i).steps.t (j i) ((a i z).loc I)) ∧
    s.b.Est (-14) (fun i z => (s.t i).steps.t (j i) ((a i z).loc I)
      - (s.t i).steps.t (j i) ((a i 0).loc I)) :=
  (Batch.Est.ride (g := fun i => (s.t i).steps.t (j i)) h.mov (by decide)
    ((h.track.and hj).mono fun _ hi => hi.1.bound_t _ hi.2) :)

lemma dur_est (hj : Boundary s j) :
    s.b.Est 1 (fun i z => dur I (s.t i) (j i) (a i z)) :=
  (h.time_est.mul (h.t_est hj).1 :)

variable (H : EpochCut.API D.d)
include H

lemma clock_est (hj : Boundary s j) :
    s.b.Est 2 (fun i z => clock I (s.t i) (j i) (a i z)) := by
  refine (h.src H).clock.add (Batch.Est.range_sum (s := j)
    (f := fun i k z => (s.t i).steps.t k ((a i z).loc I))
    (m := 1) (k := 1) ?_ ((h.count_one.and hj).mono fun _ hi =>
      (Nat.cast_le.mpr hi.2).trans hi.1))
  refine ((h.reindex wide_fst).t_est (j := Prod.snd) ?_).1
  exact eventually_wide.mpr (Eventually.mono hj fun _ hi _ hk =>
    (Finset.mem_range.mp hk).le.trans hi)

lemma outer_est (hj : Boundary s j) :
    s.b.Est 0 (fun i z => (reference I (s.t i) (j i) (a i z)).2) := by
  refine Batch.Est.unit.mpr (h.tube.base (h.clock_est H hj) (y := fun _ _ => 0) ?_).est.snd.fst
  exact s.b.e_fixed _

lemma outer_near (hj : Boundary s j) :
    Tendsto (fun i => (reference I (s.t i) (j i) (a i 0)).2 - (a i 0).2.1.1)
      s.b.l (𝓝 0) :=
  ((h.tube.displacement (h.clock_est H hj) (fun _ => 0)).trans_tendsto
    ((h.tube.ext (h.clock_est H hj)).vanish (by decide)) :)

private lemma reference_est (hj : Boundary s j) :
    s.b.Est 1 (fun i z => reference I (s.t i) (j i) (a i z)) :=
  ((h.internal_est.apply (h.x_est hj).1).pair_max (h.outer_est H hj) :)

/-- Obtain a mesh bound, possibly shrinking coordinates. -/
lemma mesh_by {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {k}
    (hk : 0 ≤ k) {L : ι → E → D.TS →L[ℝ] G}
    (hl : s.b.Est 0 L)
    (hr : s.b.Est k (fun i z => L i z (reference I (s.t i) (j i) (a i z)))) :
    s.b.Est k (fun i z => L i z (mesh I (s.t i) (j i) (a i z))) := by
  have hd := ((hl.apply (h.dst H).state).raise hk).branch hr
    (fun i => j i = (s.t i).steps.count)
  have hs := ((hl.apply (h.src H).state).raise hk).branch hd (fun i => j i = 0)
  refine hs.congr' (.of_forall fun i z => ?_)
  rw [mesh, apply_ite (L i z), apply_ite (L i z)]

lemma mesh_est (hj : Boundary s j) :
    s.b.Est 1 (fun i z => mesh I (s.t i) (j i) (a i z)) :=
  (h.mesh_by H (k := 1) (by decide) (j := j)
    (s.b.e_fixed (1 : D.TS →L[ℝ] D.TS)) (h.reference_est H hj) :)

/-- Regularity needed pointwise at a boundary. -/
private lemma regular (hj : Boundary s j) : ∀ᶠ i in s.b.l,
    (a i 0).1.AdvanceOK I (a i 0).2.1 (clock I (s.t i) (j i) (a i 0)) ∧
    AnalyticAt ℝ (mesh I (s.t i) (j i)) (a i 0) ∧
    AnalyticAt ℝ (dur I (s.t i) (j i)) (a i 0) :=
  (h.tube.adv (h.clock_est H hj)).and
    ((Batch.Est.analytic_rescaled (-16) (h.zoom.mesh_est H hj)).and
      (Batch.Est.analytic_rescaled (-16) (h.zoom.dur_est hj)))

end Probe

/-! ### Matching at endpoints (pointwise) -/

section Endpoints

variable {θ : D.Inputs} {b : D.Base} {r : ℝ}

private lemma internal_advance (h : θ.AdvanceOK I b r) (y) (x) :
    θ.internalMap I (θ.advance I b r y) x =
      θ.internalMap I b (mapPt (azimuth D.d y) x) := by
  have e : (θ.advance I b r y).2.frame = b.2.frame * azimuth D.d y :=
    Spinor.frame_yaw D.hd y b.2
  rw [Dim.Inputs.internalMap, h.units_advance, e]
  rfl

-- Use a different letter from `a` (probe variable).
variable {x : D.Args}

/-- Internal component at an anchor. -/
private lemma anchor_internal {A : Anchor D.d}
    (h : LiftOK I A.push A.prim (epochPrim D.d) x) :
    (frozen I A.cut (entry I A x)).1 =
      x.1.internalMap I x.2.1 (Track.point A (x.loc I)) := by
  change x.1.internalMap I (x.1.advance I x.2.1 _ _)
    (atCut A.cut ((entry I A x).loc I)) = _
  have he : (entry I A x).loc I = A.push.eval (x.loc I) := h.loc_fullLift
  rw [he]
  exact internal_advance h.adv _ _

private lemma same_fst (θ : D.Inputs) (b : D.Base) (r y : ℝ) :
    (θ.advance I b r y).1 = (θ.advance I b r 0).1 := rfl

variable {k k' : Track.EndRange D.d} {R : Track.Ranges D.d} {t : Track D.d}
variable {H : ℝ} (h : Track.At r H k k' R t (x.loc I))
include h

private lemma start (hx : x ∈ (anchorCrossing I t.src).dom) :
    reference I t 0 x = frozen I t.src.cut (entry I t.src x) := by
  apply Prod.ext
  · rw [anchor_internal hx.1, ← h.start]
    rfl
  · rw [reference, clock, Finset.range_zero, Finset.sum_empty, add_zero]
    rfl

private lemma stop (hm : LiftOK I t.iso t.src.prim t.dst.prim x)
    (hx : cmp I t x ∈ (anchorCrossing I t.dst).dom) :
    reference I t t.steps.count x =
      frozen I t.dst.cut (entry I t.dst (cmp I t x)) := by
  have he : (cmp I t x).loc I = t.iso.eval (x.loc I) := hm.loc_fullLift
  apply Prod.ext
  · rw [anchor_internal hx.1, he]
    simp only [reference, h.finish]
    exact ((internal_advance hm.adv _ _).symm :)
  · let r := t.iso.clock t.dst.prim (x.loc I)
    let y := t.iso.yaw t.dst.prim (x.loc I)
    let s := t.dst.push.clock (epochPrim D.d) ((cmp I t x).loc I)
    let z := t.dst.push.yaw (epochPrim D.d) ((cmp I t x).loc I)
    have hd : clock I t t.steps.count x = r + s :=
      (add_comm _ _).trans (h.duration.trans (by unfold s; rw [he]))
    have ha : x.1.AdvanceOK I (x.1.advance I x.2.1 r y) s := hx.1.adv
    change (x.1.advance I x.2.1 (clock I t t.steps.count x) 0).1 =
      (x.1.advance I (x.1.advance I x.2.1 r y) s z).1
    have ha' : x.1.AdvanceOK I x.2.1 r := hm.adv
    rw [hd, ← ha'.advance_add ha]
    exact (same_fst ..).symm

private lemma isolated (hx : x ∈ (anchorCrossing I t.src).dom)
    (hm : LiftOK I t.iso t.src.prim t.dst.prim x)
    (hy : cmp I t x ∈ (anchorCrossing I t.dst).dom)
    (hd : x.1.delta = 0) (j : ℕ) :
    mesh I t j x = reference I t j x := by
  unfold mesh
  split
  · subst j
    rw [start h hx, anchored]
    exact frozen_eq _ _ hd
  split
  · subst j
    rw [stop h hm hy, anchored]
    exact frozen_eq _ _ hd
  exact rfl

/-- The (unshrunk) isolated step in triple units. -/
private lemma split_pass (hr : 0 < r) (j) (hj : j < t.steps.count) :
    Split.B.Pass (x.loc I).1.mass (t.steps.t j (x.loc I))
      (t.steps.x j (x.loc I)) (t.steps.x (j + 1) (x.loc I)) := by
  exact ((h.step j hj).pass (hr.trans_le (h.shrink _ hj.le).1)).2

end Endpoints

namespace Probe

variable (h : Probe I s a) (H : EpochCut.API D.d)
include h H

theorem chart :
    ∀ᶠ i in s.b.l, Chart I (s.t i) (s.b.p 100 i) (a i 0) := by
  have hreg := s.nodes_eventually (h.nodes.regular H s.nodes_boundary)
  filter_upwards [hreg, h.track, h.lift, (h.src H).domain,
      (h.dst H).domain, h.stick H]
    with i rg hi hm hx hy hs
  exact {
    count := hi.count_pos
    src := hx
    cmp_ok := hm
    dst := hy
    adv j hj := (rg j hj).1
    ana_mesh j hj := (rg j hj).2.1
    ana_dur j hj := (rg j hj.le).2.2
    isolated hd j _ := isolated hi hx hm hy hd j
    step j hj := split_pass hi (s.b.pos _ _) j hj
    stick := hs
  }

/-- At a shot index the mesh can differ from reference only at the
starting boundary, by a perturbation tending to zero. -/
theorem approx (hj : Index s j) :
    Tendsto (fun i => mesh I (s.t i) (j i) (a i 0) -
      reference I (s.t i) (j i) (a i 0)) s.b.l (𝓝 0) := by
  intro U hU
  rw [Filter.mem_map]
  filter_upwards [h.track, (h.src H).domain, (h.src H).change hU, hj] with i hi hx hb hj
  rw [Set.mem_preimage, mesh, ite_eq_right hj.ne]
  by_cases he : j i = 0
  · rw [ite_eq_left he, he, start hi hx]
    exact hb
  · rw [ite_eq_right he, sub_self]
    exact mem_of_mem_nhds hU

end Probe
end Shoot
end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
