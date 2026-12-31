module

public import OAI.MathematicalPhysics.NewtonianGravity.One.TerminalSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.WorkSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Backstage
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal.Cut
import OAI.MathematicalPhysics.NewtonianGravity.One.Tools
import OAI.MathematicalPhysics.NewtonianGravity.One.Outer
import OAI.MathematicalPhysics.NewtonianGravity.One.Base
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Units
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Heard
import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith

/-!
# Terminals for installation in the train

Verify the specification used in §§K, J. We work with queries
over the encounter filter of Paper I. The scale called `a` is $L^A$.
At micro calls we have:

* a valid branch of Paper III's terminal, and
* its estimates, giving tame bounds and a comparison of actual and
  shadow cut coordinates to order $L^{-1}$.

We derive:

* clearance for the estimates of §K, by a compactness argument;
* tame bounds after cut evaluation, and the $L^{-1}$ comparison of
  the §K signal against the straight prediction;
* circuit predictions from those of Paper III and of the matching
  and encounter-base constructions.

## Tame bounds at micro calls
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal

open Set Filter
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord

attribute [local irreducible] K.far Enc.y Enc.w Row.start

section Estimates

variable {P : Problem} {T : Table P}
  {α : Type} {l : Filter α} {q : α → P.Query} {p : α → Panel P.D}
  {s : Side} {g : α → Gr P.D.d} {x : α → Call P.D}

local notation "j" i:arg => (job (q i) (p i) s)
local notation "a" => fun i => Query.a (q i)
local notation "ε" => fun i => (Query.L (q i))⁻¹

lemma mod_power (c : ℝ) :
    Moderate l a (fun i => (q i).L ^ (c * (q i).k.A)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt c
  refine (Moderate.self.pow n).of_le (Eventually.of_forall fun i => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (q i).L_pos.le _), Query.a,
    ← Real.rpow_mul_natCast (q i).L_pos.le, mul_comm c]
  exact Real.rpow_le_rpow_of_exponent_le (q i).one_le_L
    (mul_le_mul_of_nonneg_left hn.le ((q i).k.lo_pos _).le)

namespace Near

variable (h : Near l q p s g x) (ht : Prepared T)
include h ht

lemma mod_row {E : Type} [SeminormedAddCommGroup E] (f : Row P → E) :
    Moderate l a (fun i => f (j i).r) :=
  Moderate.self.of_le (((above_row ht.back P.above_a s).comp_tendsto h.query
    (fun r => ‖f r‖)).mono fun _ hi => hi.le)

lemma tip (t : Side) : Moderate l a (fun i => (p i).tip t) :=
  (mod_power 0.005).of_le (((h.query.eventually ht.back.perform).and h.panel).mono
    fun _ hi => (hi.1 _ hi.2).bound t)

lemma moderate : Moderate l a x := by
  have ml : Moderate l a (fun i => (p i).look s) :=
    (h.tip ht s).fst.snd.prod (.const 0)
  have b : Moderate l a (fun i => (x i).2.2) :=
    (h.tiny.snd.snd.moderate.add ml).congr (.of_forall fun _ => sub_add_cancel ..)
  have v := h.visit
  exact v.energy.moderate.prod ((v.angular.moderate.prod v.seat_moderate).prod b)

lemma arg : Tame 3 l a x (fun i => (j i).arg) := by
  have r := Tame.id (k := 3) (h.moderate ht)
  have b := r.snd.fst.trans ((ht.input.rooted ht.layouts).neat_base h.visit).tame
  have θ : Moderate l a (fun i => (p i).angle s) :=
    (h.tip ht s).snd.snd.fst.sub (h.tip ht .past).snd.snd.snd
  have z := r.snd.snd
  have e := ((Tame.const (h.mod_row ht (fun r => r.setup.w))).prod r.fst).prod
    (b.prod (z.fst.prod ((Tame.const θ).add z.snd)))
  exact e

lemma via {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : α → Three.Terminal.Args P.D → E) {b w : α → ℝ}
    (hb : ModLe l a b w)
    (hf : ∀ᶠ i in l, ABound ((q i).L ^ (-8 * (q i).k.A))
      (f i) ((j i).arg (x i)) (b i)) :
    Tame 3 l a x (fun i u => f i ((j i).arg u)) w := by
  refine (h.arg ht).trans (.of_abound (.of_forall fun i =>
    Real.rpow_pos_of_pos (q i).L_pos _) ?_ hb hf)
  refine (mod_power 8).congr (.of_forall fun i => ?_)
  beta_reduce
  rw [neg_mul, Real.rpow_neg (q i).L_pos.le, inv_inv]

noncomputable abbrev term (v : Job P) :=
  v.r.inst.term v.r.a v.n v.h

lemma solution : Tame 3 l a x (fun i => (j i).solution) :=
  h.via ht (fun i => term (j i)) (h.mod_row ht (fun r => (T r).B))
    ((ht.often h).mono fun _ hi => (hi.1.point hi.2).estimate)

lemma drift : Tame 3 l a x (fun i u =>
    ((j i).solution u).2.1 - P.D.yaw ((j i).arg u).2.2.2 ((j i).arg u).2.1) ε := by
  refine h.via ht (fun i z => (term (j i) z).2.1 - P.D.yaw z.2.2.2 z.2.1) ?_
    ((ht.often h).mono fun _ hi => (hi.1.point hi.2).base)
  refine .of_le_mul (mod_power 100) (.of_forall fun i => ?_)
  change ‖(q i).L ^ (-1 + 100 * (q i).k.A)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (q i).L_pos.le _), Real.rpow_add (q i).L_pos,
    Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (q i).L_pos.le), mul_comm]

omit h ht in
lemma field : Tame 3 l a x (fun i u => ((j i).cut u).1.1) ε := by
  have b : Tame 3 l a x (fun i _ => (q i).L⁻¹) ε :=
    Tame.const_weight (ModLe.refl ..)
  exact b.prod ((b.smul (.const (.const (1 : V P.D.d →L[ℝ] V P.D.d)))).prod b)

lemma cut : Tame 3 l a x (fun i => (j i).cut) := by
  have b := h.arg ht
  have c := (h.solution ht).snd
  exact ((field.unit h.visit.lam.moderate).prod b.fst).prod
    (c.fst.prod (b.snd.snd.fst.prod c.snd))

lemma error : Tame 3 l a x (fun i u => (j i).cut u - (j i).shadow u) ε := by
  have eb : Tame 3 l a x (fun i u => ((j i).cut u).1.1 - 0) ε :=
    field.sub .zero
  refine .prod (.prod eb ?_) (.prod (h.drift ht) ?_)
  all_goals exact Tame.zero.congr (.of_forall fun _ => (sub_self _).symm)

lemma iso : ModIso l a (fun i => ((j i).send T).dz (x i)) := by
  constructor
  · have r := h.moderate ht
    have v := (Tame.const (k := 3) r.fst).prod
      ((Tame.const r.snd.fst).prod (Tame.id r.snd.snd))
    exact (v.trans (h.solution ht).fst).fderiv.moderate
  · exact (ht.often h).mono fun _ hi => hi.1.invertible hi.2
  · refine (mod_power 100).of_le ?_
    filter_upwards [ht.often h] with i hi
    rw [Job.dz]
    exact (hi.1.point hi.2).inv

lemma correction : Tame 3 l a x (fun i u => (j i).shadow u - (j i).cut u) ε :=
  (h.error ht).neg.congr (.of_forall fun _ => neg_sub ..)

/-! ## Passing to limits

Work at design-wise ultrafilter fibers. Here the static data of the
dispatch are fixed. The apocenter cut readings have a common limit
for actual and shadow, belonging to the compact in the cut domain.
The energy variable goes to zero. The sticking component (up to the
reflection for installation) goes to a limit obeying layout bounds.

Thus this limit is cleared for K. The evaluation maps can now use
ordinary open-domain arguments.
-/

local notation "design" => fun i => Query.o (q i)
local notation "cuts" => fun i => Job.cut (j i) (x i)
local notation "shadows" => fun i => Job.shadow (j i) (x i)
local notation "rows" => fun i => Job.r (j i)

lemma cut_limits :
    ∀ᶠ u in fibers l design, ∃ r z,
      (∀ᶠ i in u.2, rows i = r) ∧ r.Fit (T r) ∧ z ∈ (T r).J ∧
      Tendsto cuts u.2 (𝓝 z) ∧ Tendsto shadows u.2 (𝓝 z) := by
  obtain ⟨f, hf⟩ := lookup ht.back s
  have he := fibers_finite (l := l) (o := design) (x := rows)
    (fun o => (finite_badge ht.back s o).image (f o))
    (.of_forall fun i => ⟨_, ⟨q i, rfl, rfl⟩, (hf (q i)).symm⟩)
  have hv : ∀ᶠ i in l, (rows i).Fit (T (rows i)) ∧ cuts i ∈ (T (rows i)).J :=
    (ht.often h).mono fun _ hi => ⟨hi.1.fit, hi.1.cut_mem hi.2⟩
  have hd := h.visit.lam.of_modLe (h.correction ht).modLe
  filter_upwards [he, fibers_eventually design hv, hd.fibers h.visit.above] with u he hv hd
  obtain ⟨r, -, hr⟩ := he
  have hm : ∀ᶠ i in u.2, r.Fit (T r) ∧ cuts i ∈ (T r).J :=
    (hr.and hv).mono fun _ h => h.1 ▸ h.2
  obtain ⟨_, hf, -⟩ := hm.exists
  obtain ⟨z, hz, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp hf.compact
    (u.2.map cuts) (le_principal_iff.mpr (hm.mono fun _ h => h.2))
  exact ⟨r, z, hr, hf, hz, hc, tendsto_of_sub_tendsto hd hc⟩

omit h ht in
lemma ready_at {r : Row P} {z : Cut P.D} {y : P.D.Stick}
    {m : Filter α} [m.NeBot]
    (hr : ∀ᶠ i in m, rows i = r)
    (hs : Tendsto shadows m (𝓝 z))
    (he : Tendsto (fun i => (x i).1) m (𝓝 0))
    (hy : Tendsto (fun i => (j i).e.y (x i).2.1.1 (x i).2.1.2) m (𝓝 y))
    (hd : P.DockStop (P.layoutCap r.k) r.site y)
    (hf : r.Fit (T r)) (hz : z ∈ (T r).J) :
    r.Ready (T r).permit z := by
  have hw : Tendsto (fun i => (rows i).setup.w) m (𝓝 r.setup.w) :=
    tendsto_const_nhds.congr' (hr.mono fun _ hi =>
      congrArg (fun r : Row P => r.setup.w) hi.symm)
  have ha : Tendsto (fun i => (rows i).sign) m (𝓝 r.sign) :=
    tendsto_const_nhds.congr' (hr.mono fun _ hi => congrArg Row.sign hi.symm)
  have inp : z.1 = P.simple r.site 0 := tendsto_nhds_unique hs.fst_nhds
    (tendsto_const_nhds.prodMk_nhds (hw.prodMk_nhds he))
  have st : z.2.1.1 = r.sign • y :=
    tendsto_nhds_unique hs.snd_nhds.fst_nhds.fst_nhds (ha.smul hy)
  refine hf.remote.ready z hz (by rw [inp]; rfl) (by rw [inp]; rfl) ?_
  rw [Row.u, inp, st, P.simple_units _ _ r.abs_sign]
  exact hd.box

lemma limits :
    ∀ᶠ u in fibers l design, ∃ r z,
      (∀ᶠ i in u.2, rows i = r) ∧ r.Fit (T r) ∧ r.Ready (T r).permit z ∧
      Tendsto cuts u.2 (𝓝 z) ∧ Tendsto shadows u.2 (𝓝 z) := by
  have d := (ht.input.rooted ht.layouts).tiny_y h.visit
  filter_upwards [h.cut_limits ht, fibers_self l design, ht.layouts.limit_box h.query h.gr,
    h.visit.energy.fibers h.visit.above, d.fibers h.visit.above] with u hu ho hd he hy
  obtain ⟨r, z, hr, hf, hz, hc, hs⟩ := hu
  obtain ⟨b, y, hd, hb, hy'⟩ := hd
  refine ⟨r, z, hr, hf, ready_at hr hs he (tendsto_of_sub_tendsto hy hy') ?_ hf hz, hc, hs⟩
  obtain ⟨_, rfl, ho, rfl⟩ := (hr.and (ho.and hb)).exists
  rw [← ho] at hd
  exact hd

/-! ## Launch clearance and estimates -/

lemma clearance :
    ∀ᶠ i in l,
      (rows i).Ready (T (rows i)).permit (cuts i) ∧
      (rows i).Ready (T (rows i)).permit (shadows i) := by
  refine (transfer design).mp ((h.limits ht).mono ?_)
  rintro _ ⟨r, z, hr, hf, hz, hc, hs⟩
  have hu := hf.remote.near hz
  filter_upwards [hr, hc.eventually hu, hs.eventually hu] with i hr hc hs
  rw [hr]
  exact ⟨hc, hs⟩

lemma good : ∀ᶠ i in l, x i ∈ (j i).good T := by
  have v := (ht.clear h.micro).and (h.micro.clearance ht)
  refine (tendsto_micro_self.eventually (eventually_micro_nhds v)).mono fun i hi => ?_
  exact mem_interior_iff_mem_nhds.mpr (hi.mono fun _ hy => ⟨hy.1, hy.2.1⟩)

lemma image :
    ∀ᶠ i in l, (rows i).message (shadows i) = (q i).image (p i) s (x i) :=
  ((ht.often h).and (h.clearance ht)).mono fun _ hi =>
    hi.1.1.message ht.crossing hi.2.2

lemma launch : Tame 3 l a x (fun i => (j i).launch) := by
  refine (h.cut ht).trans (u := fun i => (rows i).start)
    (.of_lim h.visit.above ((h.limits ht).mono ?_))
  rintro _ ⟨r, z, hr, _, hz, hc, -⟩
  exact ⟨_, _, hc, (Row.analytic_start hz.mem).contDiffAt, hr.mono fun _ => congrArg Row.start⟩

lemma message : Tame 4 l a cuts (fun i => (rows i).message) := by
  refine .of_lim h.visit.above ((h.limits ht).mono ?_)
  rintro _ ⟨r, z, hr, hf, hz, hc, -⟩
  exact ⟨_, _, hc, (hf.remote.analytic_message hz).contDiffAt,
    hr.mono fun _ => congrArg Row.message⟩

lemma bounds : Bounds l q p s (fun i => (j i).send T) x := by
  refine ⟨h.good ht, (Moderate.const _).mul (mod_power 100), (h.solution ht).fst,
    h.launch ht, h.iso ht, ?_⟩
  have v := (h.cut ht).trans_sub (p := fun i => (j i).shadow)
    (h.message ht) (h.correction ht) h.visit.lam
  refine v.neg.congr ((h.micro.image ht).mono fun i hi => ?_)
  rw [neg_sub]
  simp only [Function.comp_apply] at hi
  rw [← hi]
  rfl

end Near
end Estimates

open NC

/-- Compact evaluation with a finite key. Like `Cheap.post_fiber_compact`,
but both the chart and the compact can depend on a finite choice. -/
lemma evaluate {κ α ι E F : Type}
    [Nonempty ι] [Encode ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    {S : Late κ α} {j : α → ι} (hj : Free S j) (hf : S.FiniteChoices j)
    (f : κ → ι → E → F) (K : κ → ι → Set E)
    {x : α → E} {y : α → F}
    (hx : Cheap S x)
    (h : ∀ᶠ a in S.l,
      let o := S.proj a
      let i := j a
      IsCompact (K o i) ∧ (∀ z ∈ K o i, NCAt (f o i) z) ∧
      x a ∈ K o i ∧ f o i (x a) = y a) :
    Cheap S y := by
  refine Cheap.freeze hj hf fun u => ?_
  have e := Late.Ext.on S {a | j a = u (S.proj a)}
  let T := S.on {a | j a = u (S.proj a)}
  have hm : ∀ᶠ a in T.l,
      let o := T.proj a
      let i := u o
      IsCompact (K o i) ∧ (∀ z ∈ K o i, NCAt (f o i) z) ∧
      x a ∈ K o i ∧ f o i (x a) = y a :=
    ((e.tendsto.eventually h).and Late.mem_on).mono fun a ⟨ha, hj⟩ => by
      have hv : j a = u (S.proj a) := hj
      dsimp only at ha
      rwa [hv] at ha
  refine ((hx.lift e).post_fiber_compact (f := fun o => f o (u o)) ?_).congr
    (hm.mono fun _ ha => ha.2.2.2)
  refine (T.eventually_l.mp hm).mono fun o ho => ?_
  intro v hv
  have ha := (ho.and (T.proj_ok o)).filter_mono hv
  obtain ⟨a, hk, rfl⟩ := ha.exists
  refine ((Three.Lands.of_mem hk.1 ?_).mono (fun z => hk.2.1 z)) v le_rfl
  exact ha.mono fun _ hb => hb.2 ▸ hb.1.2.2.1

variable {P : Problem} {T : Table P}
  {α : Type} {S : Late P.Outer α} {q : α → P.Query} {p : α → Panel P.D}
  {s : Side} {g : α → Gr P.D.d} {x : α → Call P.D}

local notation "j" i:arg => (job (q i) (p i) s)

lemma finitely (hb : P.Backstage) (ha : Here S q) (s : Side) :
    S.FiniteChoices (fun i => badge (q i) s) :=
  ha.fiber_o.mono fun o ho =>
    ⟨_, finite_badge hb s o, ho.mono fun i hi => ⟨q i, hi, rfl⟩⟩

lemma arg (ht : Prepared T)
    (ha : Aware S q p) (h : Near S.l q p s g x) (hx : Cheap S x) :
    Cheap S (fun i => (j i).arg (x i)) := by
  have hw : Cheap S (fun i => (q i).setup.w) :=
    Cheap.finite_bind (z := fun _ k => (P.setup k).w) (ht.legible ha.toSeen).site fun _ =>
      (Three.Dim.Weights.ncAt_ofMass _ P.m_pos).cheap ha.mass tendsto_const_nhds
  have hs : Cheap S (fun i => (q i).sign) :=
    Cheap.finite_bind (z := fun _ => Match.parity) (ht.back.flip ha.toHeard) fun
      | false => .one
      | true => .neg .one
  have read := ht.input.cheap ha h.visit hx.fst hx.snd.fst.fst hx.snd.fst.snd
  have yaw := (ha.tip s).snd.snd.fst.sub (ha.tip .past).snd.snd.snd
  have b := hx.snd.snd
  exact (hw.pair hx.fst).pair (((hs.smul read.y).pair read.w).pair
    (b.fst.pair (yaw.add b.snd)))

lemma solve (ht : Prepared T)
    (ha : Aware S q p) (h : Near S.l q p s g x)
    (hb : Free S (fun i => badge (q i) s))
    (hu : Cheap S (fun i => (j i).arg (x i))) :
    Cheap S (fun i => (j i).solution (x i)) := by
  obtain ⟨f, hf⟩ := lookup ht.back s
  suffices Cheap S (fun i =>
    (j i).r.inst.jet (j i).r.setup (j i).r.a (q i).n (j i).h ((j i).arg (x i))) from this.fst.fst
  refine ha.feed (fun o b => (f o b).relation (T (f o b)))
    (i := 21000) (by decide) ha.free_n hb (finitely ht.back ha.toHere s)
    ha.setting (hu.pair (ha.tip s).fst.fst) ?_
  filter_upwards [ht.often h] with i hi
  rw [← hf]
  exact ⟨hi.1.fit.predict, hi.2.point, hi.2.lift, rfl⟩

lemma cut (ha : Aware S q p)
    (hu : Cheap S (fun i => (j i).arg (x i)))
    (hv : Cheap S (fun i => (j i).solution (x i))) :
    Cheap S (fun i => (j i).cut (x i)) := by
  have hl := ha.cheap_L.inv (.mono (.const zero_lt_one)
    (Eventually.of_forall fun i => (q i).one_le_L.trans (le_abs_self _)))
  exact ((hl.pair ((hl.smul Cheap.clm_one).pair hl)).pair hu.fst).pair
    (hv.snd.fst.pair (hu.snd.snd.fst.pair hv.snd.snd))

lemma forecast (ht : Prepared T)
    (ha : Aware S q p) (h : Near S.l q p s g x) (hx : Cheap S x) :
    Free S (fun i => badge (q i) s) ∧
    Cheap S (fun i => (j i).z (x i)) ∧
    Cheap S (fun i => (j i).launch (x i)) := by
  have hb : Free S (fun i => badge (q i) s) :=
    ((ht.legible ha.toSeen).site.pair
      ((ht.back.flip ha.toHeard).pair (ht.back.index s ha.toHeard))).encode
  have hu := arg ht ha h hx
  have hv := solve ht ha h hb hu
  refine ⟨hb, hv.fst, ?_⟩
  obtain ⟨f, hf⟩ := lookup ht.back s
  refine evaluate hb (finitely ht.back ha.toHere s)
    (fun o b => (f o b).start) (fun o b => (T (f o b)).J) (cut ha hu hv) ?_
  filter_upwards [ha.proj, ht.often h] with i ho hi
  dsimp only
  rw [ho, ← hf]
  exact ⟨hi.1.fit.compact, fun _ hz => Row.nc_start (hi.1.fit.sub hz), hi.1.cut_mem hi.2, rfl⟩

/-! ## Assembly -/

lemma works (ht : Prepared T) (s : Side) :
    Works s (fun q p => (job q p s).send T) where
  sound := (ht.valid s).mono fun _ h p hp => (h p hp).sound ht
  table := by
    obtain ⟨f, n, hf⟩ := table ht.back T s
    exact ⟨f, n, .of_forall fun q _ _ => hf q⟩
  bounds _ _ _ _ _ _ h := h.bounds ht
  predict _ _ _ _ _ _ ha h := forecast ht ha h
  replay _ _ ho hs hn hf hi he := by
    funext p
    rw [replay ht.back ho hs hn hf (congrFun hi s) (congrFun he p)]

public theorem stageSpec :
    Three.CrossingAPI → K.Spec → ∀ P : Problem,
      P.Installed → P.Layouts → P.Legible → P.Backstage →
      P.GoodInput → P.Loaded → P.Terminals := by
  intro hc hk P hi hl hg hb hu hv s
  obtain ⟨T, ht⟩ := prepare hc (hasPermits hc hk) hi hl hg hb hu hv
  exact select_spec ⟨_, works ht s⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal
