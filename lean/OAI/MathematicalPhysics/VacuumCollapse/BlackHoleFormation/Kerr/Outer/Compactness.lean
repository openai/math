module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Proof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Within
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Secant compactness from the solver estimates

We have high-jet Lipschitz control on the connection error and on
the parameter displacement. Using a fixed extension operator to
handle the cylinder faces (no uniform estimates in open neighborhoods
are needed on input), we take secant limits through the cylinder.
Then we can restore the full fields with their limits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.CEFE SmoothBranching.Ultra Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## The corner -/

namespace Corner
open SmoothBranching.Extensions

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Control (k : ℕ) (L : Filter E) (f : Hy (E → F)) (b : Hy ℝ) : Prop :=
  ∃ C, 0 < C ∧ ∀ᶠ p in uf ×ˢ L,
    ContDiffAt ℝ k (@f p.1) p.2 ∧ jnorm k (@f p.1) p.2 ≤ C * |@b p.1|

variable {k : ℕ} {b : Hy ℝ}

lemma Control.pre {L : Filter E} {f : Hy (E → F)} (h : Control k L f b)
    {S : Set G} {z} {g : G → E} (hg : ContDiffAt ℝ k g z) (ht : Tendsto g (𝓝[S] z) L) :
    Control k (𝓝[S] z) (f ∘ g) b := by
  obtain ⟨C, c, e⟩ := h
  obtain ⟨B, hb⟩ := hg.continuousAt_jnorm.tendsto.isBoundedUnder_le
  have r := (tendsto_snd (f := uf)).mono_right (nhdsWithin_le_nhds (s := S) (a := z))
  refine ⟨_, mul_pos (jetFactor_pos k B) c, ?_⟩
  filter_upwards [(tendsto_id.prodMap ht).eventually e,
    r.eventually (hg.eventually (by simp)), r.eventually hb] with _ h g hb
  rw [mul_assoc]
  dsimp only [Prod.map, id_eq] at h
  exact ⟨h.1.comp _ g, (jnorm_comp_bound h.1 g hb).trans
    (mul_le_mul_of_nonneg_left h.2 (jetFactor_pos ..).le)⟩

open SmoothBranching.Seeley

lemma Control.extend [Theory] {f : Hy (E × ℝ → F)} {y : E} {t : ℝ} {S : Set E}
    (h : Control k (𝓝[S ×ˢ Ici 0] (y,t)) f b) (ht : 0 ≤ t) :
    Control k (𝓝[S ×ˢ univ] (y,t)) (extend f) b := by
  obtain ⟨C, c, e⟩ := h
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.mp e
  have ev : ∀ᶠ v in 𝓝[S ×ˢ univ] (y,t), ∀ s ∈ touch v.2, q (v.1,s) :=
    eventually_touch (by rw [touch_nonneg ht]; simpa using hq)
  refine ⟨_, mul_pos (zero_lt_one.trans_le (cost_one_le k)) c, ?_⟩
  filter_upwards [tendsto_fst.eventually hp, tendsto_snd.eventually ev]
    with ⟨i,z,u⟩ hp hq
  have cd (s) (hs : s ∈ touch u) :=
    (h hp (hq s hs)).1
  have cw (s) (hs : s ∈ touch u) :
      ContDiffWithinAt ℝ k (@f i) (univ ×ˢ Ici 0) (z,s) :=
    (cd s hs).contDiffWithinAt
  rw [mul_assoc]
  refine ⟨contDiffAt_extend (WithTop.coe_le_coe.mpr le_top) cw,
    jnorm_extend_le cw (mul_nonneg c.le (abs_nonneg _)) (fun s hs => ?_)⟩
  have hud : UniqueDiffOn ℝ ((univ : Set E) ×ˢ Ici (0:ℝ)) :=
    UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Ici 0)
  rw [jnormWithin_eq_jnorm hud (x := (z,s)) ⟨trivial, nonneg_of_mem hs⟩ (cd s hs)]
  exact (h hp (hq s hs)).2

/-- Extend by sampling after replacing a normal coordinate. -/
def unfoldFace (r : E → ℝ) (g : E × ℝ → E) (f : E → F) (z : E) :=
  extend (f ∘ g) (z, r z)

variable {r : E → ℝ} {g : E × ℝ → E} {z : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in section

lemma same (hr : 0 ≤ r z) (hg : g (z, r z) = z) (f : E → F) :
    unfoldFace r g f z = f z := by
  rw [unfoldFace, extend_nonneg hr, Function.comp_apply, hg]

lemma sub (f f' : E → F) :
    unfoldFace r g (f - f') = unfoldFace r g f - unfoldFace r g f' :=
  funext fun _ => extend_sub (f ∘ g) (f' ∘ g) _

end

lemma Control.face [Theory] {f : Hy (E → F)} {L : Filter E} {S : Set E}
    (h : Control k L f b) (hr : 0 ≤ r z) (cr : ContDiffAt ℝ k r z)
    (cg : ContDiffAt ℝ k g (z, r z))
    (ht : Tendsto g (𝓝[S ×ˢ Ici 0] (z, r z)) L) :
    Control k (𝓝[S] z) (unfoldFace r g f) b := by
  refine ((h.pre cg ht).extend hr).pre (contDiffAt_id.prodMk cr) ?_
  exact tendsto_nhdsWithin_iff.mpr
    ⟨(continuousAt_id.prodMk cr.continuousAt).continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ hx => ⟨hx,trivial⟩⟩

def rho (z : V 4) := 0.50001 - x z
def radial (v : V 4 × ℝ) := polar (v.1 0) (0.50001 - v.2) (ang v.1)
def t (z : V 4) := z 0
def temporal (v : V 4 × ℝ) := tx v.2 (sp v.1)

def fill (f : V 4 → F) :=
  unfoldFace t temporal (unfoldFace rho radial f)

variable {w : V 4}

lemma radial_self : radial (w, rho w) = w := by
  simp only [radial, rho, sub_sub_cancel, polar_repr]

lemma fill_eq (hw : w ∈ full) (f : V 4 → F) : fill f w = f w := by
  unfold fill
  exact (same (r := t) (g := temporal) hw.1 (tx_sp w) _).trans
    (same (r := rho) (sub_nonneg.mpr hw.2.2) radial_self _)

lemma fill_sub (f f' : V 4 → F) : fill (f-f') = fill f - fill f' := by
  rw [fill, sub, sub]
  rfl

lemma Control.fill [Theory] {f : Hy (V 4 → F)} (hw : w ∈ full)
    (h : Control k (𝓝[full] w) f b) :
    Control k (𝓝 w) (fill f) b := by
  let S : Set (V 4) := {z | 0 ≤ z 0}
  have hw' : x w < 2 := hw.2.2.trans_lt (by norm_num)
  have ct : ContDiff ℝ k t := by unfold t; fun_prop
  have r : ContDiffAt ℝ k rho w := contDiffAt_const.sub (contDiffAt_x hw')
  have cd : ContDiffAt ℝ k radial (w,rho w) :=
    (ct.comp_contDiffAt _ contDiffAt_fst).tx
      ((contDiffAt_const.sub (contDiffAt_const.sub contDiffAt_snd)).smul
        ((contDiffAt_ang hw').comp (w,rho w) (f := Prod.fst) contDiffAt_fst))
  have hr : Tendsto radial (𝓝[S ×ˢ Ici 0] (w,rho w)) (𝓝[full] w) := by
    have hc := cd.continuousAt.tendsto
    rw [radial_self] at hc
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [hc.eventually (continuous_x.continuousAt.eventually_const_lt hw.2.1),
      (continuous_x.comp continuous_fst).continuousAt.eventually_lt_const hw'] with v hv hx hv'
    refine ⟨hv'.1, hv, ?_⟩
    have hb : 0.50001 - v.2 ≤ 0.50001 := sub_le_self _ hv'.2
    rwa [radial, x_polar _ (hb.trans_lt (by norm_num)) (rad_ang hx)]
  have h := h.face (sub_nonneg.mpr hw.2.2) r cd hr
  rw [← nhdsWithin_univ]
  have cd' : ContDiffAt ℝ k temporal (w,t w) := contDiffAt_snd.tx contDiffAt_fst.sp
  refine h.face hw.1 ct.contDiffAt cd' (tendsto_nhdsWithin_iff.mpr
    ⟨?_, eventually_mem_nhdsWithin.mono fun _ h => h.2⟩)
  have hc := cd'.continuousAt.tendsto
  rw [show temporal (w,t w) = w from tx_sp w] at hc
  exact hc.mono_left nhdsWithin_le_nhds

lemma Control.at_near {L : Filter E} {f : Hy (E → F)} (h : Control k L f b)
    {y : Hy E} (hy : Near L y) :
    Ev (ContDiffAt ℝ k f y) ∧ jnorm k f y ≲ b := by
  obtain ⟨C, c, e⟩ := h
  have h := (tendsto_id.prodMk hy.tendsto).eventually e
  refine ⟨h.mono (fun _ => And.left), C, c, ?_⟩
  filter_upwards [h] with _ h
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  exact h.2

lemma Control.small {f : Hy (E → F)} (h : Control k (𝓝 z) f b) (hb : b ≺ 1) :
    ∀ᶠ x in 𝓝 z, ‖f x‖ ≺ 1 := by
  obtain ⟨C, c, e⟩ := h
  obtain ⟨_, hp, _, hq, h⟩ := eventually_prod_iff.mp e
  filter_upwards [hq] with x hx
  have h : ‖f x‖ ≲ b :=
    ⟨C, c, hp.mono fun _ hi => (abs_norm _).trans_le
      ((norm_le_jnorm k _ _).trans (h hi hx).2)⟩
  exact h.trans_strict hb

lemma compactOn [Theory] [FiniteDimensional ℝ F] (θ : Quad)
    (f : Hy (Four → V 4 → F)) (B : ℝ)
    (base : ∀ z ∈ full, ∀ a, Control (k+1) (𝓝[full] z) (f a) B)
    (diff : ∀ z ∈ full, ∀ a b, ∃ d : Hy ℝ, θ.Pace a b d ∧
      Control (k+1) (𝓝[full] z) (f a - f b) d) :
    θ.CompactOn full k f := by
  let g : Hy (Four → V 4 → F) := fun a => fill (f a)
  refine ⟨Quad.limitFn g, θ.deltaFn g, g, fun w hw => ⟨?_, fun a => ?_⟩⟩
  · have rate (a b) : ∃ d : Hy ℝ, θ.Pace a b d ∧ Control (k+1) (𝓝 w) (g a - g b) d := by
      obtain ⟨d, hd, h⟩ := diff w hw a b
      exact ⟨d, hd, by simpa only [fill_sub] using h.fill hw⟩
    refine Quad.FieldBounds.ascoli ⟨fun a y hy => ?_, fun i y hy => ?_⟩ ?_
    · obtain ⟨hc, hb⟩ := ((base w hw a).fill hw).at_near hy
      exact ⟨hc, hb.trans (.const B)⟩
    · obtain ⟨_, hd, h⟩ := rate (i,true) (i,false)
      exact (h.at_near hy).2.trans (hd.same rfl)
    · obtain ⟨_, hd, h⟩ := rate (true,false) (false,false)
      exact h.small hd.small
  · obtain ⟨_, _, e⟩ := base w hw a
    obtain ⟨_, hp, q, hq, h⟩ := eventually_prod_iff.mp e
    filter_upwards [tendsto_fst.eventually hp, tendsto_snd.eventually
      (eventually_nhdsWithin_iff.mp hq)] with _ hi hq hw
    exact ⟨(fill_eq hw _).symm, (h hi (hq hw)).1.of_le (Nat.cast_le.mpr (Nat.le_succ k))⟩

end Corner

/-! ## Applying the estimates -/

open Corner

variable {θ : Quad}

private def errors (a : V 4 → Frm TAlg) (q : ℝ → V 4) (z : V 4) :=
  (a z, q (z 0))

private structure Bdd (a : V 4 → Frm TAlg) (q : ℝ → V 4) (b : ℝ) : Prop where
  pos : 0 < b
  cd {z} : z ∈ full → ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ q (z 0)
  bound : Estimate full 3 a q b

private lemma control {a : Hy (V 4 → Frm TAlg)} {q : Hy (ℝ → V 4)} {b : Hy ℝ}
    (e : Ev (Bdd a q b)) {w} (hw : w ∈ full) :
    Control 3 (𝓝[full] w) (errors a q) b := by
  obtain ⟨r, rp, hr⟩ := exists_between hw.2.1
  obtain ⟨L, lp, hl⟩ := exists_jnorm_le_bnorm (E := Frm TAlg)
    3 rp (by norm_num : (0.50001:ℝ) < 2)
  refine ⟨max L 1, lt_max_of_lt_left lp, ?_⟩
  filter_upwards [tendsto_fst.eventually e, tendsto_snd.eventually eventually_mem_nhdsWithin,
    tendsto_snd.eventually (mem_nhdsWithin_of_mem_nhds
      (continuous_x.continuousAt (le_mem_nhds hr)))] with ⟨i,z⟩ e hz hx
  obtain ⟨da, dq⟩ := e.cd hz
  have fin : ((3:ℕ) : ℕ∞ω) ≤ ∞ := by decide
  have ca := da.of_le fin
  have cq := (dq.comp (f := fun y : V 4 => y 0) z (by fun_prop)).of_le fin
  refine ⟨ca.prodMk cq, ?_⟩
  simp only [Function.comp_def] at cq
  unfold errors
  rw [jnorm_prodMk ca cq, abs_of_pos e.pos]
  refine max_le ((hl ⟨hx,hz.2.2⟩ ca).trans ?_) ((Recover.time_jet' dq).trans ?_)
  · exact mul_le_mul (le_max_left ..) (e.bound.a_bound hz hz.1) (bnorm_nonneg ..)
      (lp.le.trans (le_max_left ..))
  · exact (max_le (e.bound.displacement _ hz) (e.bound.deriv_bound e.pos.le hz hz.1)).trans
      (le_mul_of_one_le_left e.pos.le (le_max_right ..))

variable [Gauge.Ctrl]

public structure Good (c : Certificate) (p : V 4) (h : Hist) : Prop where
  valid : h.Valid full
  driven : h.MoreValid full
  cert {z} : z ∈ full → Certified c h z
  ref : h.ref = p

/-- Two secants of output histories, agreeing to first order on the base. -/
public structure Family (θ : Quad) where
  c : Certificate
  p : V 4
  h : Hy (Four → Hist)
  good (a) : Ev (Good c p (h a))
  initial : θ.Calm base (fun a => (h a).u)
  errors : θ.CompactOn full 2 (fun a => (h a).errA)
  param : θ.CompactOn full 2 (fun a z => (h a).p (z 0))

/-- Secant propagation. -/
@[expose] public def Propagates : Prop :=
  ∀ θ, ∀ r : Family θ, θ.Calm full (fun a => (r.h a).u)

variable [Model.Solution] [Seeley.Theory]

public lemma Propagates.secant (prop : Propagates)
    {k : ℕ} (hk : 3 ≤ k) {w : Window k} {c : Certificate} (dr : c.d ≤ w.r)
    {p : V 4} (hp : ‖p‖ ≤ c.d) {u : Hy (Four → V 4 → Raw)} {h : Hy (Four → Hist)}
    (e : Ev (∀ a, Small w.N (u a - Model.raw p) c.d ∧ Output c p (u a) (h a)))
    (tame : θ.Tame (fun g g' => Small w.N (g - g')) u)
    (calm : θ.Calm base u) :
    θ.Calm full (fun a => (h a).u) := by
  have reg (h : Hist) (v : h.Valid full) {z} (hz : z ∈ full) :
      ContDiffAt ℝ ∞ h.errA z ∧ ContDiffAt ℝ ∞ (perr h) (z 0) :=
    ⟨v.cd_errA hz, (v.cd_p hz).sub contDiffAt_const⟩
  have cc : θ.CompactOn full 2 (fun a => errors (h a).errA (perr (h a))) := by
    refine compactOn θ _ (w.C*c.d) (fun z hz a => ?_) (fun z hz a b => ?_)
    · refine control ?_ hz
      filter_upwards [e] with _ he
      obtain ⟨s,o⟩ := he a
      exact ⟨mul_pos w.pos c.pos, reg _ o.sound.valid,
        (w.bound dr hp o s c.pos s).lower hk⟩
    · obtain ⟨d, hd, hsm⟩ := tame a b
      refine ⟨_, hd.const_mul w.pos, control (a := (h a).errA - (h b).errA)
        (q := perr (h a) - perr (h b)) ?_ hz⟩
      filter_upwards [e, hsm, hd.pos] with _ he sm pos
      obtain ⟨s,o⟩ := he a
      obtain ⟨s',o'⟩ := he b
      refine ⟨mul_pos w.pos pos, ?_, (w.lip dr hp o o' s s' pos sm).lower hk⟩
      intro z hz
      obtain ⟨r,t⟩ := reg _ o.sound.valid hz
      obtain ⟨r',t'⟩ := reg _ o'.sound.valid hz
      exact ⟨r.sub r', t.sub t'⟩
  refine prop θ ⟨c,p,h, fun a => ?_, fun z hz => ?_,
    cc.post (S := Prod.fst) (fun _ _ => contDiffAt_fst), ?_⟩
  · filter_upwards [e] with _ he
    obtain ⟨-,o⟩ := he a
    exact ⟨o.sound.valid, o.sound.more, o.cert, o.sound.ref⟩
  · exact (calm z hz).congr fun a => e.mono fun he =>
      ((he a).2.solves.eq z hz).self_of_nhds.symm
  · have q := cc.post (S := fun x => x.2 + p) (fun _ _ => contDiffAt_snd.add contDiffAt_const)
    apply q.congr
    intro a
    filter_upwards [e] with _ he z hz
    obtain ⟨-,o⟩ := he a
    refine ⟨?_, (o.sound.valid.cd_param hz).of_le (by decide)⟩
    exact (congrArg (_ + ·) o.sound.ref.symm).trans (sub_add_cancel _ _)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer
