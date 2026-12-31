module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIPattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Tame.APITame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# A parametric WP engine for Overlay

Starting with a running family of guides on a compact cylinder, get a running
family of solutions through a compact tube (decreasing spatial radius for finite
dependence), perturbatively close in low orders. Estimates in the hypotheses
are needed only on the closed cylinder. To use WP we first extend to the halo,
by Seeley from a slightly thickened cylinder (to preserve exact through-boundary
statements), extending the guide error rather than the effective forcing. The
parametric regularity is deduced a posteriori from stability and uniqueness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Overlay.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ultra CEFE Sweep
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions Ultra.Extensions

variable {P : Type} [TopologicalSpace P]

/-! ## The halo extension -/

def box (L R s : ℝ) : Set (V 4) :=
  {x | x 0 ∈ Icc (-s) (L + s) ∧ ‖sp x‖ ≤ R}

variable {l R : ℝ} {L : Hy ℝ}

lemma compact_box (l R s : ℝ) : IsCompact (box l R s) := by
  apply (((isCompact_Icc (a := -s) (b := l+s)).prod (isCompact_closedBall (0 : V 3) R)).image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset
  · exact (isClosed_Icc.preimage (continuous_apply _)).inter
      (isClosed_le continuous_sp.norm continuous_const)
  · exact fun x hx => ⟨(x 0, sp x), ⟨hx.1, mem_closedBall_zero_iff.mpr hx.2⟩, tx_sp x⟩

lemma limit_box {s : Hy ℝ} (hl : Near (𝓝 l) L) (hs : Near (𝓝 0) s) {x : Hy (V 4)}
    (hx : Ev (x ∈ box L R s)) : Drum.space.Halo (box l R 0) x := by
  obtain ⟨p, hp, hn⟩ := (compact_box (l+1) R 1).exists_near (x := x) (by
    filter_upwards [hx, hl.ev_lt (.const (l+1)) (by linarith),
      hs.ev_lt (.const 1) one_pos] with _ hx h1 h2
    exact ⟨⟨(neg_le_neg h2.le).trans hx.1.1, hx.1.2.trans (add_le_add h1.le h2.le)⟩, hx.2⟩)
  exact ⟨.of_forall trivial,
    p, ⟨⟨hs.neg.le (hn.apply _) (hx.mono fun h => h.1.1),
      (hn.apply _).le (hl.add hs) (hx.mono fun h => h.1.2)⟩, hp.2⟩, hn⟩

private def collar : ExtCollar (Icc (0:ℝ) 4) where
  dep x := min x (4-x)
  step q := if q.1 < 2 then q.2 else 4-q.2
  uniq := uniqueDiffOn_Icc (by norm_num)
  mem := by intro x; rw [le_min_iff, sub_nonneg, mem_Icc]
  cont := continuous_id.min (continuous_const.sub continuous_id)
  cd_dep := by
    intro x hx
    rcases min_lt_iff.mp hx with h|h
    · exact contDiffAt_id.congr_of_eventuallyEq ((gt_mem_nhds h).mono fun y hy =>
        min_eq_left (by linarith [show y < 1 from hy]))
    · exact (contDiffAt_const.sub contDiffAt_id).congr_of_eventuallyEq
        ((lt_mem_nhds (show 3 < x by linarith)).mono fun y hy =>
          min_eq_right (by linarith [show 3 < y from hy]))
  cd_step := by
    intro x hx t
    rcases min_lt_iff.mp hx with h|h
    · exact contDiffAt_snd.congr_of_eventuallyEq
        ((continuousAt_fst.eventually (gt_mem_nhds (show x < 2 by linarith))).mono
          fun y hy => ite_eq_left hy)
    · exact (contDiffAt_const.sub contDiffAt_snd).congr_of_eventuallyEq
        ((continuousAt_fst.eventually (lt_mem_nhds (show 2 < x by linarith))).mono
          fun y hy => ite_eq_right (not_lt.mpr hy.le))
  step_id := by
    intro x _
    split
    · exact min_eq_left (by linarith)
    · rw [min_eq_right (by linarith)]; ring
  dep_step := by
    intro x t _ ht
    split
    · exact min_eq_left (by linarith)
    · rw [min_eq_right (by linarith)]; ring

lemma thicken_box {Q : V 4 → Prop} {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ x in 𝓝ˢ (box l R 0), Q x) :
    ∃ s ∈ Ioc 0 b, ∀ x ∈ box l R s, Q x := by
  have : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ box l R s, Q x := by
    refine eventually_iff_near.mpr fun s hs => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨p, hp, hn⟩ := (limit_box (.const _) hs hx).near
    exact hn.ev (h.filter_mono (nhds_le_nhdsSet hp))
  exact (Eventually.and (Ioc_mem_nhdsGT hb) (this.filter_mono nhdsWithin_le_nhds)).exists

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Price (L : Hy ℝ) (R : ℝ) (b : Hy ℝ) (f : Hy (P → V 4 → F)) : Prop where
  runs : Ev (Runs f (box L R 0))
  jet (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ box L R 0) → JetAt .base 1450 b (f p) x

variable {b σ : Hy ℝ} {f : Hy (P → V 4 → F)}

lemma Price.thicken [CompactSpace P] (h : Price L R b f)
    (hb : Ev (0 < b)) (hp : Ev (0 < σ)) (hs : σ ≺ 1) :
    ∃ s : Hy ℝ, Ev (0 < s) ∧ Near (𝓝 0) s ∧
      ∀ (p : Hy P) (x : Hy (V 4)), Ev (x ∈ box L R s) →
      Ev (SmoothNear (f p) x) ∧ JetAt .base 1450 b (f p) x := by
  obtain ⟨c, hc, e⟩ := uniformizeBound (fun z : P × V 4 => z.2 ∈ box L R 0)
    (fun z => jnorm 1450 (f z.1) z.2) (fun _ => b)
    (fun z hz => Budget.bound_base.mp (h.jet z.1 z.2 hz).bound)
  have : Ev (∃ s ∈ Ioc 0 σ, ∀ x ∈ box L R s, ∀ p,
      SmoothNear (f p) x ∧ |jnorm 1450 (f p) x| < (c+1)*|b|) := by
    filter_upwards [e, h.runs, hp, hb] with _ e hr hp hb
    refine thicken_box hp (through_family fun x hx p => ?_)
    have lt := (e (p, x) hx).trans_lt
      (mul_lt_mul_of_pos_right (show c < c+1 by linarith) (abs_pos.mpr hb.ne'))
    filter_upwards [((hr.here hx p).tendsto_jnorm (cast_le_infty 1450)).abs.eventually
      (gt_mem_nhds lt),
      tendsto_snd.eventually ((eventually_nhdsSet_iff_forall.mp hr x hx).eventually_nhds)]
      with z hz h using ⟨h.mono (fun _ h => (h _).contDiffAt), hz⟩
  obtain ⟨s, e⟩ := ev_exists.mp this
  refine ⟨s, e.mono (fun h => h.1.1), tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (near_zero_iff.mpr hs).tendsto (e.mono fun h => h.1.1.le)
    (e.mono fun h => h.1.2), fun p x hx => ?_⟩
  have ex := (e.and hx).mono (fun h => h.1.2 x h.2 p)
  exact ⟨ex.mono (fun h => h.1), ex.mono (fun h => h.1.cd.of_le (cast_le_infty _)),
    Budget.bound_base.mpr ⟨c+1, by positivity, ex.mono fun h => h.2.le⟩⟩

private def point (x : (ℝ × ℝ) × V 4) : ℝ × V 3 :=
  ((x.2 0 + x.1.2) * x.1.1, sp x.2)

private def undo (x : (ℝ × ℝ) × (ℝ × V 3)) : V 4 :=
  tx (x.2.1 * x.1.1 - x.1.2) x.2.2

lemma bud {y : Hy F} {b : F} (h : Near (𝓝 b) y) : ‖y‖ ≲[Budget.base] 1 :=
  (JetAt.of_near (k := 0) contDiffAt_id h).val

lemma curry {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E × F → G} (hg : ContDiff ℝ ∞ g) {x : Hy E} {y : Hy F} {a : E} {b : F}
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) (k : ℕ) :
    JetAt .base k 1 (fun z => g (x, z)) y :=
  ((JetAt.const (bud hx)).prodMk (JetAt.id (bud hy))).comp_left
      (JetAt.of_near ((hg.of_le (cast_le_infty _)).contDiffAt) (hx.prodMk hy))
      (.const _)

/-- Seeley from `[-s, L+s]` by normalizing the time coordinate to `[0, 4]`. -/
lemma Price.extend [CompactSpace P] [Seeley.Theory] (h : Price L R b f)
    (hb : Ev (0 < b)) (hp : Ev (0 < σ)) (hs : σ ≺ 1)
    (hl : Near (𝓝 l) L) (hl' : 0 < l) :
    ∃ g : Hy (P → V 4 → F),
      Ev (∀ᶠ x in 𝓝ˢ (box L R 0), ∀ p, g p x = f p x) ∧
      ∀ (p : Hy P) (x : Hy (V 4)), Drum.space.Halo (box l (R-1) 0) x →
        Ev (SmoothNear (g p) x) ∧ JetAt .base 1450 b (g p) x := by
  obtain ⟨s, pos, hs, H⟩ := h.thicken hb hp hs
  have cg : ContDiff ℝ ∞ point := by
    unfold point; exact ContDiff.prodMk (by fun_prop) (contDiff_sp.comp contDiff_snd)
  have cu : ContDiff ℝ ∞ undo := by unfold undo; apply ContDiff.tx <;> fun_prop
  let r : Hy ℝ := (L+2*s)/4
  have hr : Near (𝓝 (l/4)) r := by
    simpa only [mul_zero, add_zero] using
      (hl.add ((Near.const 2).mul hs)).div (.const 4) (by norm_num)
  let F' : Hy (P → ℝ × V 3 → F) := fun p y => f p (undo ((r, s), y))
  refine ⟨fun p x => collar.prod.extend (F' p) (point ((r⁻¹, s), x)), ?_, ?_⟩
  · filter_upwards [pos, hr.ev_pos (by positivity)] with _ hs hr
    rw [eventually_nhdsSet_iff_forall]
    intro x hx
    have hx₀ := hx.1
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (show Icc (-s) (L+s) ∈ 𝓝 (x 0) from Icc_mem_nhds (by linarith [hx₀.1]) (by linarith [hx₀.2]))]
      with y hy
    intro p
    rw [collar.prod.extend_eq]
    · simp [F', undo, point, mul_assoc, inv_mul_cancel₀ hr.ne']
    · exact ⟨⟨mul_nonneg (by linarith [hy.1]) (inv_nonneg.mpr hr.le),
        (mul_inv_le_iff₀ hr).mpr (by dsimp [r]; linarith [hy.2])⟩, trivial⟩
  · intro p x hx
    obtain ⟨z, hz, hn⟩ := hx.near
    have hpri := (hr.inv (by positivity)).prodMk hs
    have hpn := (hpri.prodMk hn).map_nhds cg.continuous.continuousAt
    have step (y : Hy (ℝ × V 3))
        (hy : Ev (y ∈ collar.prod.touch (point ((r⁻¹, s), x)))) :
        Ev (SmoothNear (F' p) y) ∧ JetAt .base 1450 b (F' p) y := by
      obtain ⟨a, -, ha⟩ := collar.prod.near_touch hpn hy
      obtain ⟨sm, jt⟩ := H p (undo ((r, s), y)) (by
        have := (hn.map_nhds continuous_sp.continuousAt).norm.ev_lt (.const R)
          (lt_of_le_of_lt hz.2 (by linarith))
        filter_upwards [hy, this, hr.ev_pos (by positivity)] with _ hy hx hr
        have hy' := (collar.prod.touch_subset _ hy).1
        simp only [box, undo, mem_ofPred_eq, tx_zero, sp_tx]
        refine ⟨⟨by linarith [mul_nonneg hy'.1 hr.le], ?_⟩, ?_⟩
        · have := mul_le_mul_of_nonneg_right hy'.2 hr.le
          dsimp [r] at *; linarith
        rw [ExtCollar.touch_prod] at hy
        obtain ⟨t, -, he⟩ := hy
        rw [← he]; exact hx.le)
      exact ⟨sm.mono (fun h => h.comp (f := fun z => undo ((r, s), z))
          (.of_contDiff (cu.comp (contDiff_const.prodMk contDiff_id)))),
        (curry cu (hr.prodMk hs) ha.of_within _).comp_left jt (.const _)⟩
    exact ⟨(collar.prod.smooth_hy_extend (fun y hy => (step y hy).1)).mono fun h =>
        h.comp (f := fun z => point ((r⁻¹, s), z)) (.of_contDiff
          (cg.comp (contDiff_const.prodMk contDiff_id))),
      (curry cg hpri hn _).comp_left
        (collar.prod.jetAt_extend hpn fun y hy => (step y hy).2) (.const _)⟩

lemma mvt {z : V 4} {x y : Hy (V 4)} {f : Hy (V 4 → F)}
    (hx : Near (𝓝 z) x) (hy : Near (𝓝 z) y)
    (h : ∀ p : Hy (V 4), Near (𝓝 z) p → JetAt .base 1 1 f p) :
    Near (𝓝 0) (dist (f x) (f y)) := by
  obtain ⟨n, s, hs, e⟩ := uniformize_near (l := 𝓝 z)
    (fun n p => DifferentiableAt ℝ f p ∧ ‖fderiv ℝ f p‖ ≤ n)
    (.of_forall fun _ _ _ h k => ⟨k.1, k.2.trans (Nat.cast_le.mpr h)⟩) (by
      intro p hp
      obtain ⟨c, _, e⟩ := Budget.bound_base.mp ((h p hp).fderiv (k := 0)).val
      refine ⟨⌈c⌉₊, ?_⟩
      filter_upwards [e, (h p hp).cd] with _ he hd
      exact ⟨hd.differentiableAt (by simp), le_trans (by simpa using he) (Nat.le_ceil c)⟩)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hs
  have h₀ := ((Near.const (n : ℝ)).mul (hx.dist hy)).tendsto
  rw [dist_self, mul_zero] at h₀
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h₀
  filter_upwards [e, hx.tendsto (Metric.ball_mem_nhds _ hr), hy.tendsto (Metric.ball_mem_nhds _ hr)]
    with _ e hx hy
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun _ h => (e _ (hs h)).1) (fun _ h => (e _ (hs h)).2) hy hx

omit [NormedSpace ℝ F] in
lemma bud_near [ProperSpace F] {y : Hy F} (h : ‖y‖ ≲[Budget.base] 1) :
    ∃ b, Near (𝓝 b) y := by
  obtain ⟨c, _, hc⟩ := Budget.bound_base.mp h
  apply exists_near_of_norm_le (C := c)
  filter_upwards [hc] with _ h; simpa using h

lemma thread_shadow {m : Hy (Mat 4 4)} {p : Mat 4 4}
    (h : Robust m) (hp : Near (𝓝 p) m) : Thread p 0 := by
  obtain ⟨q, hq, n⟩ := h; exact hp.unique n ▸ hq

/-! ## Directory of residual estimates -/

def one (f : V 4 → F) (x : V 4) := (f x, parts f x)

lemma jet_one {f : Hy (V 4 → F)} {x : Hy (V 4)} {n : ℕ}
    (h : JetAt .base (n+1) b f x) :
    JetAt .base n b (one f) x :=
  (h.of_le (.of_forall (Nat.le_succ n))).prodMk (JetAt.pi fun i => h.pd i)

lemma steady_one {f : Hy (V 4 → F)} {x : Hy (V 4)} {n : ℕ}
    (h : SteadyAt (n+1) b f x) : SteadyAt n b (one f) x :=
  fun j => jet_one (by simpa only [Nat.add_right_comm n 1 j] using h j)

abbrev Slot := (State × Frm State) × (TAlg × Frm TAlg)
def op (s : Slot) := residOp (1, s.2, s.1, 0)

open Tame (residual)

lemma res_eq (a w) :
    residual a w = fun x => op (one w x, one a x) := by
  have h {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V 4 → F) :
      slowParts 1 f = parts f := by
    ext x i
    rw [slowParts, show slow 1 i = 1 from by fin_cases i <;> rfl, one_smul]
  change Problem.resid {a} w = _
  rw [Problem.resid_eq]
  simp only [h]; rfl

lemma op_cd {s : Slot} (h : Thread (s.1.1.cof s.2.1) 0) : ContDiffAt ℝ ∞ op s :=
  ContDiffAt.comp (f := fun s : Slot => ((1:ℝ), s.2, s.1, (0:State))) s
    (cd_residOp h.det) (by fun_prop)

lemma op_shadow {s : Hy Slot} (hb : ‖s‖ ≲[Budget.base] 1)
    (ht : Robust (s.1.1.cof s.2.1)) :
    ∃ x, ContDiffAt ℝ ∞ op x ∧ Near (𝓝 x) s := by
  obtain ⟨x, hx⟩ := bud_near hb
  exact ⟨x, op_cd (thread_shadow ht ((hx.fst.fst.prodMk hx.snd.fst).map_nhds
    (cd_coframe (k := ∞)).continuous.continuousAt)), hx⟩

abbrev Gauge := V 4 → TAlg
abbrev Field := V 4 → State
abbrev Data := V 3 → State

section
variable {a : Hy Gauge} {w : Hy Field} {x : Hy (V 4)} {n : ℕ}

lemma jet_res (ha : JetAt .base (n+1) 1 a x) (hw : JetAt .base (n+1) 1 w x)
    (ht : Robust ((w x).cof (a x))) : JetAt .base n 1 (residual a w) x := by
  simp only [res_eq]
  have h := (jet_one hw).prodMk (jet_one ha)
  obtain ⟨q, cq, hq⟩ := op_shadow h.val ht
  exact h.comp_left (.of_near (cq.of_le (cast_le_infty _)) hq) (.const _)

lemma steady_res (hb : 1 ≲ b) (ha : SteadyAt (n+1) b a x) (hw : SteadyAt (n+1) b w x)
    (ht : Robust ((w x).cof (a x))) : SteadyAt n b (residual a w) x := by
  simp only [res_eq]
  have h := (steady_one hw).prodMk (steady_one ha)
  obtain ⟨q, cq, hq⟩ := op_shadow h.low.val ht
  exact h.post_smooth cq hq hb

end

def system (a : Gauge) (f : Field) : Problem := { a, force := f ∘ Prod.fst }

section
variable {a : Gauge} {f w : Field} {x : V 4}

lemma cd_res (ha : ContDiffAt ℝ ∞ a x) (hw : ContDiffAt ℝ ∞ w x)
    (ht : Thread ((w x).cof (a x)) 0) : ContDiffAt ℝ ∞ (residual a w) x :=
  Problem.cd_resid (P := {a}) (by simpa) (by simpa) contDiffAt_const ht.det

lemma system_resid (a f w) :
    (system a f).resid w = fun y => residual a w y - f y := by
  funext y
  rw [Tame.residual, Problem.resid, Problem.resid]
  rw [show ({a} : Problem).source w y = 0 by rfl, sub_zero]; rfl

lemma valid (ha : ContDiffAt ℝ ∞ a x) (hf : ContDiffAt ℝ ∞ f x) :
    (system a f).Valid .space x :=
  ⟨Drum.allows_one _, ha.of_le (by decide),
    fun τ => (hf.of_le (by decide)).comp (g := f) (f := Prod.fst) (x, τ) contDiffAt_fst,
    fun h => h.elim, fun h => h.elim⟩

lemma nice (ha : ContDiffAt ℝ ∞ a x) (hf : SmoothNear f x) :
    (system a f).Nice .space x :=
  ⟨valid ha hf.cd,
    fun τ => hf.comp (x := (x, τ)) (f := Prod.fst) (.of_contDiff contDiff_fst),
    fun h => h.elim⟩

lemma solves (ha : ContDiffAt ℝ ∞ a x) (hf : ContDiffAt ℝ ∞ f x)
    (hw : ContDiffAt ℝ ∞ w x) (ht : Thread ((w x).cof (a x)) 0)
    (he : residual a w x = f x) : (system a f).Sol .space w x :=
  ⟨valid ha hf, hw.of_le (by decide), ht, by simp only [system_resid, he, sub_self], fun h => h.elim⟩

lemma res_congr {a' : Gauge} {w' : Field}
    (ha : a =ᶠ[𝓝 x] a') (hw : w =ᶠ[𝓝 x] w') :
    residual a w x = residual a' w' x := by
  simp only [res_eq, one, ha.self_of_nhds, hw.self_of_nhds]
  unfold parts pd
  rw [ha.fderiv_eq, hw.fderiv_eq]

end

/-! ## WP on a halo -/

abbrev Halo (l R : ℝ) := Drum.space.Halo (box l R 0)

lemma haloSolve [WP] {a : Hy Gauge} {e w : Hy Field} {d : Hy Data}
    (hp : Ev (0 < σ)) (hs : σ ≺ 1)
    (ha : ∀ x : Hy (V 4), Halo l R x →
      Ev (SmoothNear a x) ∧ JetAt .base 1450 1 a x)
    (he : ∀ x : Hy (V 4), Halo l R x →
      Ev (SmoothNear e x) ∧ JetAt .base 1450 σ e x)
    (hw : ∀ x : Hy (V 4), Halo l R x →
      Ev (SmoothNear w x) ∧ JetAt .base 1450 1 w x)
    (ht : ∀ x : Hy (V 4), Halo l R x → Robust ((w x).cof (a x)))
    (hd : ∀ y : Hy (V 3), Halo l R (tx 0 y) →
      Ev (SmoothNear d y) ∧ JetAt .base 1450 σ (fun z => w (tx 0 z) - d z) y) :
    ∃ u : Hy Field, ∀ x : Hy (V 4), Halo l R x →
      Ev (SmoothNear u x ∧ residual a u x = residual a w x - e x ∧
        (x 0 = 0 → u x = d (sp x))) ∧ JetAt .base 40 σ (u - w) x := by
  let f : Hy Field := residual a w - e
  have h : Trial .space (box l R 0) (price 40) σ (system a f) d w := by
    refine
      { compact := compact_box .., sub := fun _ _ => trivial, pos := hp, small := hs
        α_bound := .refl _, c_bound := .refl _
        nice := ?_
        a_bound := fun x hx => (ha x hx).2.of_le (ev_const.mpr (by decide))
        force_bound := ?_
        shadow_bound := fun _ _ h => (ev_const.mp (h.mono fun h => show False from h)).elim
        bound := fun x hx => (hw x hx).2.of_le (ev_const.mpr (by decide))
        robust := ht
        resid := ?_
        gap := fun _ _ h => (ev_const.mp (h.mono fun h => show False from h)).elim
        bottom := fun y hy => (hd y hy).2.of_le (ev_const.mpr (by decide))
        corner := fun _ _ h => (ev_const.mp (h.mono fun h => show False from h)).elim }
    · intro x hx
      have sm := hx.germ (fun x => ContDiffAt ℝ ∞ f x) (by
        intro y hy
        filter_upwards [(ha y hy).1, (he y hy).1, (hw y hy).1, (ht y hy).thread] with _ a e w t
        exact (cd_res a.cd w.cd t).sub e.cd)
      simp only [Drum.tube_space, nhdsWithin_univ] at sm
      exact ((ha x hx).1.and sm).mono fun h => nice h.1.cd h.2
    · intro x hx t ht'
      have jf := (jet_res (n := 1449) (ha x hx).2 (hw x hx).2 (ht x hx)).sub
        (((he x hx).2.mono (Budget.bound_base.mpr hs.bound)).of_le (ev_const.mpr (by decide)))
      obtain ⟨q, -, hq⟩ := hx.near
      obtain ⟨s, ns⟩ := bud_near (y := t) (Budget.bound_base.mpr ht'.abs)
      exact (JetAt.of_near contDiffAt_fst (hq.prodMk ns)).comp_left (g := f)
        (jf.of_le (ev_const.mpr (by decide))) (.const _)
    · intro x hx
      simp only [system_resid, f, Pi.sub_apply, sub_sub_cancel]
      exact (he x hx).2.of_le (ev_const.mpr (by decide))
  obtain ⟨u, g⟩ := WP.solve h
  refine ⟨u, fun x hx => ⟨?_, g.close x hx⟩⟩
  have gg := g.smooth ⟨fun x hx => (ha x hx).1, fun y hy => (hd y hy).1⟩ x hx
  have bot : Ev (x 0 = 0 → u x = d (sp x)) := by
    refine ev_imp.mpr fun ex => ?_
    have eq := ex.mono fun e => show x = tx 0 (sp x) from by rw [← e, tx_sp]
    exact ((g.bottom (sp x) (hx.congr eq)).and eq).mono fun h =>
      (congrArg u h.2).trans h.1
  filter_upwards [gg, g.sol x hx, bot] with _ sm sol bot
  exact ⟨sm, show residual a u x = f x by simpa only [system_resid, sub_eq_zero] using sol.eqn, bot⟩

/-- Collect solutions internally. Any open threading requirement on coframe
shadows (such as a strict speed limit) persists as an exact requirement on the solution. -/
lemma gather [WP] [CompactSpace P] [Seeley.Theory]
    {good : Set (Mat 4 4)} (hg : IsOpen good) (hg' : ∀ m ∈ good, Thread m 0)
    {a : Hy (P → Gauge)} {e w : Hy (P → Field)} {d : Hy (P → Data)}
    (hp : Ev (0 < σ)) (hs : σ ≺ 1) (hl : Near (𝓝 l) L) (hl' : 0 < l)
    (ha : Price L R 1 a) (he : Price L R σ e) (hw : Price L R 1 w)
    (ht : ∀ (p : Hy P) (x : Hy (V 4)), Ev (x ∈ box L R 0) →
      ∃ m ∈ good, Near (𝓝 m) ((w p x).cof (a p x)))
    (hd : ∀ (p : Hy P) (y : Hy (V 3)), Ev (‖y‖ ≤ R) →
      Ev (SmoothNear (d p) y) ∧ JetAt .base 1450 σ (fun z => w p (tx 0 z) - d p z) y) :
    ∃ u : Hy (P → Field),
      Ev (∀ᶠ x in 𝓝ˢ (box L (R-2) 0), ∀ p, SmoothNear (u p) x ∧
        residual (a p) (u p) x = residual (a p) (w p) x - e p x ∧
        (x 0 = 0 → u p x = d p (sp x)) ∧ (u p x).cof (a p x) ∈ good) ∧
      ∀ (p : Hy P) (x : Hy (V 4)), Ev (x ∈ box L (R-2) 0) →
        JetAt .base 40 σ (u p - w p) x := by
  obtain ⟨A, eA, hA⟩ := ha.extend (ev_const.mpr one_pos) hp hs hl hl'
  obtain ⟨W, eW, hW⟩ := hw.extend (ev_const.mpr one_pos) hp hs hl hl'
  obtain ⟨E, eE, hE⟩ := he.extend hp hp hs hl hl'
  -- Apply WP separately at each hyper-parameter; then select internally,
  -- scoring solutions through just a σ margin, with just finite-order estimates.
  let score : Hy (ℕ → P → Field → Prop) := fun n p u =>
    ∀ x ∈ box L (R-1) σ, (SmoothNear u x ∧
      residual (A p) u x = residual (A p) (W p) x - E p x ∧
      (x 0 = 0 → u x = d p (sp x))) ∧
      (u x).cof (A p x) ∈ good ∧ |jnorm 40 (u-W p) x| ≤ n*|σ|
  obtain ⟨n, h⟩ := uniformize (fun n p => ∃ u, score n p u) (.of_forall (by
    rintro _ p i j hij ⟨u, h⟩
    exact ⟨u, fun x hx => ⟨(h x hx).1, (h x hx).2.1, (h x hx).2.2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (abs_nonneg _))⟩⟩)) (by
    intro p
    have shadows (x : Hy (V 4)) (hx : Halo l (R-1) x) :
        ∃ s : State × TAlg, s.1.cof s.2 ∈ good ∧ Near (𝓝 s) (W p x, A p x) := by
      obtain ⟨z, hz, nx⟩ := hx.near
      let y : Hy (V 4) := tx (min (z 0) L) (sp z)
      have ny : Near (𝓝 z) y := by
        have := (((Near.const (z 0)).min hl).prodMk (.const (sp z))).map_nhds
          (continuousAt_fst.tx continuousAt_snd)
        simpa only [min_eq_left (show z 0 ≤ l by linarith [hz.1.2]), tx_sp] using this
      have hy : Ev (y ∈ box L R 0) := by
        filter_upwards [hl.ev_pos hl'] with _ kl
        simp only [y, box, mem_ofPred_eq, tx_zero, sp_tx, neg_zero, add_zero]
        exact ⟨⟨le_min (by linarith [hz.1.1]) kl.le, min_le_right ..⟩, by linarith [hz.2]⟩
      obtain ⟨m, hm, nm⟩ := ht p y hy
      obtain ⟨s, ns⟩ := bud_near (((hw.jet p y hy).prodMk (ha.jet p y hy)).val)
      refine ⟨s, (nm.unique (ns.map_nhds
        (cd_coframe (k := ∞)).continuous.continuousAt)) ▸ hm, ?_⟩
      have : Near (𝓝 s) (W p y, A p y) := ns.congr (by
        filter_upwards [eW, eA, hy] with _ w a h
        rw [w.self_of_nhdsSet _ h, a.self_of_nhdsSet _ h])
      exact this.trans_dist (mvt (f := fun z => (W p z, A p z)) ny nx fun t nt =>
        let h' : Halo l (R-1) t := ⟨.of_forall trivial, z, hz, nt⟩
        ((hW p t h').2.prodMk (hA p t h').2).of_le (ev_const.mpr (by decide)))
    have ht' (x : Hy (V 4)) (hx : Halo l (R-1) x) :
        Robust ((W p x).cof (A p x)) := by
      obtain ⟨s, g, n⟩ := shadows x hx
      exact ⟨_, hg' _ g, n.map_nhds (cd_coframe (k := ∞)).continuous.continuousAt⟩
    obtain ⟨u, k⟩ := haloSolve hp hs (hA p) (hE p) (hW p) ht' (d := d p) (by
      intro y hy
      obtain ⟨z, hz, n⟩ := hy.near
      have mem : Ev (‖y‖ ≤ R) := by
        have ne := n.map_nhds continuous_sp.continuousAt
        simp only [sp_tx] at ne
        exact (ne.norm.ev_lt (.const R) (by linarith [hz.2])).mono fun h => h.le
      refine ⟨(hd p y mem).1, (hd p y mem).2.congr ?_⟩
      filter_upwards [eW, mem, hl.ev_pos hl'] with _ w m l
      have m' : tx 0 y ∈ box L R 0 := by simp [box, l.le, m]
      exact (((continuousAt_const.tx continuousAt_id).eventually
        (eventually_nhdsSet_iff_forall.mp w _ m')).mono fun z hz =>
        congrArg (· - d p z) (hz p)))
    obtain ⟨c, -, hc⟩ := uniformizeBound (fun x => x ∈ box L (R-1) σ)
      (fun x => jnorm 40 (u-W p) x) (fun _ => σ)
      (fun x hx => Budget.bound_base.mp ((k x (limit_box hl (near_zero_iff.mpr hs) hx)).2.bound))
    refine ⟨⌈c⌉₊, ev_exists.mpr ⟨u, ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_⟩⟩
    have n := limit_box hl (near_zero_iff.mpr hs) hx
    obtain ⟨s, g, sn⟩ := shadows x n
    have ed : Near (𝓝 0) (dist (W p x) (u x)) := by
      simp only [dist_eq_norm', near_zero_iff]
      exact (Budget.bound_base.mp (k x n).2.val).trans_strict hs
    have nn := ((sn.fst.trans_dist ed).prodMk sn.snd).map_nhds
      (cd_coframe (k := ∞)).continuous.continuousAt
    exact (k x n).1.and ((nn.open hg g).and ((hc.and hx).mono fun h =>
      (h.1 x h.2).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (abs_nonneg _)))))
  obtain ⟨u, k⟩ := ev_exists.mp (show Ev (∃ u : P → Field, ∀ p, score n p (u p))
    from h.mono fun h => Classical.skolem.mp h)
  have sub : Ev (box L (R-2) 0 ⊆ box L R 0 ∧
      box L (R-1) σ ∈ 𝓝ˢ (box L (R-2) 0)) := hp.mono fun hp =>
    ⟨fun _ h => ⟨h.1, h.2.trans (by linarith)⟩, by
      rw [mem_nhdsSet_iff_forall]; intro x hx
      exact inter_mem
        ((continuous_apply _).continuousAt (Icc_mem_nhds (by linarith [hx.1.1])
          (by linarith [hx.1.2])))
        (continuous_sp.norm.continuousAt (Iic_mem_nhds (by linarith [hx.2])))⟩
  refine ⟨u, ?_, fun p x hx => ?_⟩
  · filter_upwards [k, eA, eW, eE, sub] with _ k hA hW hE h
    filter_upwards [h.2,
      ((hA.and hW).and hE).eventually_nhdsSet.filter_mono (nhdsSet_mono h.1)]
      with x hx ex
    intro p
    have ea : a p =ᶠ[𝓝 x] A p := ex.mono fun _ h => (h.1.1 p).symm
    have ew : w p =ᶠ[𝓝 x] W p := ex.mono fun _ h => (h.1.2 p).symm
    rw [res_congr ea ew, res_congr ea (EventuallyEq.refl _ _),
      ← ex.self_of_nhds.2 p, ea.self_of_nhds]
    obtain ⟨⟨s, g, d⟩, z, -⟩ := k p x hx
    exact ⟨s, g, d, z⟩
  · have hx' := limit_box hl (.const _) hx
    have hx'' : Halo l (R-1) x :=
      hx'.mono fun _ h => ⟨h.1, h.2.trans (by linarith)⟩
    have jet : JetAt .base 40 σ (u p - W p) x := by
      have ex := ((k.and sub).and hx).mono fun h =>
        h.1.1 p x (subset_of_mem_nhdsSet h.1.2.2 h.2)
      constructor
      · exact (ex.and (hW p x hx'').1).mono fun h =>
          (h.1.1.1.cd.sub h.2.cd).of_le (cast_le_infty _)
      · exact Budget.bound_base.mpr ⟨n+1, by positivity, ex.mono fun h =>
          h.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩
    refine jet.congr ?_
    filter_upwards [eW, hx, sub] with _ h x s
    exact (eventually_nhdsSet_iff_forall.mp h _ (s.1 x)).mono
      fun _ k => congrArg (_ - ·) (k p).symm

/-! ## Tubes and drainage -/

/-- Good coframes through speed c (interior for convenience). -/
def pace (c : ℝ) := interior { m : Mat 4 4 | Thread m 0 ∧
  ∀ v, (Cone.ofSlice (pull (eta 4) m)).causal v → 0 ≤ v 0 ∧ ‖v‖ ≤ c * v 0 }

lemma pace_mono : Monotone pace :=
  fun _ _ h => interior_mono fun _ k => ⟨k.1, fun v hv =>
    ⟨(k.2 v hv).1, (k.2 v hv).2.trans
      (mul_le_mul_of_nonneg_right h (k.2 v hv).1)⟩⟩

lemma pace_thread (c m) (hm : m ∈ pace c) : Thread m 0 := (interior_subset hm).1

lemma pace_exists {m} (hm : Thread m 0) : ∃ c, m ∈ pace c := by
  obtain ⟨c, -, h⟩ := (Upright.of_thread hm).sliced.eventually_speed
  refine ⟨c, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [isOpen_thread.mem_nhds hm,
    (cd_compactMetric (k := ∞)).continuous.continuousAt.eventually h] with p hp h
  refine ⟨hp, fun v hv => ?_⟩
  obtain ⟨hb, hv⟩ := (Upright.of_thread hp).sliced.causal_iff.mp hv
  exact ⟨hv, h v hv hb⟩

lemma uniform_pace {α : Type} {q : Hy (α → Prop)} {m : Hy (α → Mat 4 4)}
    (h : ∀ x : Hy α, Ev (q x) → Robust (m x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Hy α, Ev (q x) → ∃ v ∈ pace c, Near (𝓝 v) (m x) := by
  obtain ⟨n, k⟩ := uniformize
    (fun n x => q x → Metric.ball (m x) (1/((n:ℝ)+1)) ⊆ pace (n+1)) (.of_forall (by
      intro _ x i j hij g hx
      have e : (i:ℝ)+1 ≤ j+1 := by gcongr
      exact (Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) e)).trans
        ((g hx).trans (pace_mono e)))) (by
        intro x
        by_cases hx : Ev (q x)
        · obtain ⟨v, hv, r⟩ := h x hx
          obtain ⟨c, pc⟩ := pace_exists hv
          obtain ⟨b, b0, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds pc)
          obtain ⟨n, cn, bn⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)).and
            ((tendsto_one_div_add_atTop_nhds_zero_nat).eventually
              (gt_mem_nhds (half_pos b0)))).exists
          refine ⟨n, ?_⟩
          filter_upwards [r.tendsto (Metric.ball_mem_nhds _ (half_pos b0))] with _ e _ z hz
          apply pace_mono (show c ≤ n+1 by linarith)
          exact hb (Metric.mem_ball.mpr (by
            change dist (m x) v < b/2 at e
            rw [Metric.mem_ball] at hz
            linarith [dist_triangle z (m x) v]))
        · exact ⟨0, ev_imp.mpr (by intro; contradiction)⟩)
  refine ⟨n+1, by positivity, fun x hx => ?_⟩
  obtain ⟨v, -, r⟩ := h x hx
  refine ⟨v, ev_const.mp ?_, r⟩
  filter_upwards [k, hx, r.tendsto (Metric.ball_mem_nhds v
    (show 0 < 1/((n:ℝ)+1) by positivity))] with _ k hx e
  exact k x hx (Metric.mem_ball'.mpr e)

lemma cdist {g : Lor (flat 4)} {x y : V 4} {U} {t : V 4 →L[ℝ] ℝ} {c : ℝ}
    (hxy : g.Causal U x y)
    (h : ∀ z ∈ U, ∀ v, g.causal z v → 0 ≤ t v ∧ ‖v‖ ≤ c * t v) :
    t x ≤ t y ∧ ‖x-y‖ ≤ c * (t y - t x) := by
  have step (l : V 4 →L[ℝ] ℝ) (hl : ∀ z ∈ U, ∀ v, g.causal z v → 0 ≤ l v) :
      l x ≤ l y :=
    hxy.test_le fun z hz => wTimeAt_of_fderiv l.contDiff.contDiffAt (by
      rw [l.fderiv]
      exact hl z hz)
  refine ⟨step t (fun _ z _ v => (h _ z _ v).1), ?_⟩
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
  have comp (z) (hz : z ∈ U) (v) (hv : g.causal z v) :=
    abs_le.mp (show |v i| ≤ _ from (norm_le_pi_norm v i).trans (h z hz v hv).2)
  have left := step (c • t + ContinuousLinearMap.proj i) fun z hz v hv => by
    change 0 ≤ c * t v + v i; linarith [(comp z hz v hv).1]
  have right := step (c • t - ContinuousLinearMap.proj i) fun z hz v hv => by
    change 0 ≤ c * t v - v i; linarith [(comp z hz v hv).2]
  change c*t x + x i ≤ c*t y + y i at left
  change c*t x - x i ≤ c*t y - y i at right
  exact abs_le.mpr (show _ ≤ x i - y i ∧ x i - y i ≤ _ from ⟨by linarith, by linarith⟩)

def tube (l c s : ℝ) : Set (V 4) :=
  {x | x 0 ∈ Icc (-s) (l+s) ∧ ‖x‖ ≤ 1+s+c*(1-|x 0|)}

variable {c s : ℝ}

lemma tube_sub (h : 0 ≤ c) (k : s ≤ 1) : tube l c s ⊆ box l (c+2) s :=
  fun x hx => ⟨hx.1, (norm_sp_le _).trans (hx.2.trans (by
    linarith [mul_nonneg h (abs_nonneg (x 0))]))⟩

lemma compact_tube (l) (h : 0 ≤ c) (k : s ≤ 1) : IsCompact (tube l c s) :=
  (compact_box ..).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply _)).inter (isClosed_le continuous_norm
      (by fun_prop))) (tube_sub h k)

lemma drained {B : Problem} {w : Field} (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hs : s ∈ Icc (0:ℝ) 1)
    (h : ∀ᶠ x in 𝓝ˢ (tube l c s), B.cof w x ∈ pace c) :
    Drained .space (B.lor w) (tube l c s) := by
  rw [eventually_nhdsSet_iff_forall] at h
  refine ⟨compact_tube _ hc hs.2, fun _ _ => trivial, fun x hx t => ?_, fun x hx t => ?_⟩
  · refine ⟨_, nhdsWithin_le_nhds ((h x hx).and
      ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds t))), fun y hy => ?_⟩
    obtain ⟨e, d⟩ := cdist (t := ContinuousLinearMap.proj 0) (c := c) hy
      (fun _ hz => (interior_subset hz.1).2)
    change ‖y-x‖ ≤ c * (x 0 - y 0) at d
    have p : 0 < y 0 := hy.left_mem.2
    refine ⟨⟨by linarith [hs.1], e.trans hx.1.2⟩, ?_⟩
    have b := hx.2
    rw [abs_of_pos t] at b; rw [abs_of_pos p]; linarith [norm_sub_norm_le y x]
  · refine ⟨_, nhdsWithin_le_nhds ((h x hx).and
      ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds t))), fun y hy => ?_⟩
    obtain ⟨e, d⟩ := cdist (t := -ContinuousLinearMap.proj 0) (c := c) hy (by
      intro z hz v hv
      have a := (interior_subset hz.1).2 (-v) ((Cone.reverse_causal ..).mp hv)
      rw [norm_neg] at a; exact a)
    change ‖y-x‖ ≤ c * (-x 0 - -y 0) at d
    have p : y 0 < 0 := hy.left_mem.2
    refine ⟨⟨hx.1.1.trans (neg_le_neg_iff.mp e), by linarith [hs.1]⟩, ?_⟩
    have b := hx.2
    rw [abs_of_neg t] at b; rw [abs_of_neg p]; linarith [norm_sub_norm_le y x]

lemma tube_buffer (hs : 0 < s) : tube l c 0 ⊆ interior (tube l c s) := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have r : Continuous (fun x : V 4 => 1+s+c*(1-|x 0|)) := by fun_prop
  exact inter_mem ((continuous_apply _).continuousAt (Icc_mem_nhds
      (by linarith [hx.1.1]) (by linarith [hx.1.2])))
    ((continuous_norm.continuousAt.eventually_lt r.continuousAt (by linarith [hx.2])).mono
      fun _ h => h.le)

/-! ## Stability upgrade -/

section
open Ultra.NearJet.Extensions
variable (a : P → Gauge) (f : P → Field) (d : P → Data) (u : P → Field)

structure Stable (x : V 4) (p : P) (c : ℝ) : Prop where
  sol : (system (a p) (f p)).Sol .space (u p) x
  pace : ((u p x).cof (a p x)) ∈ pace c
  cd : ContDiffAt ℝ ∞ (u p) x
  gauge : TendsCAt ∞ (𝓝 p) a (a p) x
  force : TendsCAt ∞ (𝓝 p) f (f p) x
  data : TendsCAt ∞ (𝓝 p) d (d p) (sp x)
  bottom : x 0 = 0 → u p x = d p (sp x)

variable {a f d u}

lemma pert {p : P} {q : Hy P} (hq : Near (𝓝 p) q)
    {x} (h : ∀ᶠ y in 𝓝 x, ∀ p, Stable a f d u y p c) (n : ℕ) :
    PerturbAt .space n (system (a p) (f p)) (u p)
      (system (a q) (f q)) (d q) x := by
  have g := h.self_of_nhds p
  refine
    { cd := g.cd.of_le (cast_le_infty _)
      thread := g.sol.thread, eqn := g.sol.eqn, bc := g.sol.bc
      c := .const 1, α := .const 1
      a := fun _ z => ((g.gauge.reindex hq.tendsto).of_le (cast_le_infty _)).nearJet z.of_within
      corner := fun _ _ _ z => z.mem_of_within.mono fun e => e.elim
      shadow := fun _ z => (ev_const.mp (z.mem_of_within.mono fun e => show False from e)).elim
      nice := fun _ z => (z.of_within.ev h.eventually_nhds).mono fun h =>
        nice (h.self_of_nhds _).gauge.contDiffAt (h.mono fun _ h => (h _).force.contDiffAt)
      force := ?_
      bottom := ?_ }
  · intro y hy t τ ht
    exact (contDiffAt_fst.nearJet (hy.of_within.prodMk ht)).andThen
      (((g.force.reindex hq.tendsto).of_le (cast_le_infty _)).nearJet hy.of_within)
  · rintro y rfl z hz
    have t := g.data
    rw [sp_tx] at t
    refine (((t.reindex hq.tendsto).of_le (cast_le_infty _)).nearJet hz.of_within).congr
      (.of_forall (EventuallyEq.refl ..)) ?_
    filter_upwards [(continuousAt_const.tx continuousAt_id).eventually h] with y hy
    simpa using ((hy p).bottom rfl).symm

/-- Running is automatic once we have the speed, smoothness and equation
uniformly through a box. Apply stability on a slightly thickened tube;
uniqueness identifies the wavefields, in particular on its interior. -/
lemma runs [Stability] [Propagation] [FirstCountableTopology P]
    (hc : 0 ≤ c) (hl : 0 ≤ l)
    (h : ∀ᶠ y in 𝓝ˢ (box l (c+2) 0), ∀ p, Stable a f d u y p c) :
    Runs u (tube l c 0) := by
  obtain ⟨s, hs, h⟩ := thicken_box one_pos h.eventually_nhdsSet
  let K := tube l c s
  have k : ∀ᶠ y in 𝓝ˢ K, ∀ p, Stable a f d u y p c :=
    eventually_nhdsSet_iff_forall.mpr fun _ hx => h _ (tube_sub hc hs.2 hx)
  have i : interior K ∈ 𝓝ˢ (tube l c 0) := isOpen_interior.mem_nhdsSet.mpr (tube_buffer hs.1)
  filter_upwards [i] with x hx
  intro p
  refine TendsCAt.of_near (k.self_of_nhdsSet x (interior_subset hx) p).cd fun q hq => ?_
  obtain ⟨O, v, b⟩ := Stability.infty (d := .space) (compact_tube l hc hs.2)
    (fun _ _ => trivial) (by
      have e := k.eventually_nhdsSet.mono fun _ h => pert hq h
      exact e.filter_mono inf_le_left)
  have eq : Ev (EqOn (u q) v K) := by
    filter_upwards [b.sol, b.bottom] with _ sol bot
    have hd : Drained .space ((system (a q) (f q)).lor (u q)) K :=
      drained hc hl ⟨hs.1.le, hs.2⟩ (k.mono fun _ h => (h _).pace)
    have ev := Propagation.unique (u := v) rfl hd.toEmpty (by
      intro z hz; rw [Drum.tube_space, nhdsWithin_univ]
      filter_upwards [eventually_nhdsSet_iff_forall.mp k z hz,
        b.isOpen.mem_nhds (b.sub hz)] with y hy ho
      exact ⟨(hy q).sol, sol _ ⟨ho, trivial⟩⟩) (by
        intro z hz; rw [Drum.base_space, nhdsWithin_univ]
        have ct : ContinuousAt (tx 0) z := continuousAt_const.tx continuousAt_id
        filter_upwards [ct.eventually (eventually_nhdsSet_iff_forall.mp k _ hz),
          ct (b.isOpen.mem_nhds (b.sub hz))] with y hy ho
        rw [bot y ⟨ho, trivial⟩, (hy q).bottom rfl, sp_tx]) (fun _ h => h.elim)
    intro z hz
    have e := ev z hz
    rw [Drum.tube_space, nhdsWithin_univ] at e
    exact e.self_of_nhds
  refine (b.tends _ ⟨b.sub (interior_subset hx), trivial⟩).congr ?_ (EventuallyEq.refl ..)
  exact eventually_prod_iff.mpr
    ⟨_, eq, _, mem_interior_iff_mem_nhds.mp hx, fun {_} h {_} k => (h k).symm⟩

end

/-! ## Family propagation -/

structure Station (a : P → Gauge) (f w : P → Field) (K E : Set (V 4)) : Prop where
  gauge : Runs a K
  runs : Runs w K
  sol : ∀ᶠ x in 𝓝ˢ K, ∀ p, (system (a p) (f p)).Sol .space (w p) x
  drained (p : P) : DrainedTo .space ((system (a p) (f p)).lor (w p)) K E

section
variable {a : P → Gauge} {f w : P → Field} {K E : Set (V 4)}

lemma Station.plumb (h : Station a f w K E) (p : P) :
    Plumb .space ((system (a p) (f p)).lor (w p)) K :=
  Problem.plumb fun x hx =>
    ((eventually_nhdsSet_iff_forall.mp h.sol x hx).filter_mono nhdsWithin_le_nhds).mono
      fun _ e => e p

lemma Station.tracks (h : Station a f w K E) {p} {q : Hy P} (hq : Near (𝓝 p) q) :
    Tracks .space ((system (a p) (f p)).lor (w p)) K
      ((system (a q) (f q)).metric (w q)) := by
  have m : Runs (fun p => (system (a p) (f p)).metric (w p)) K :=
    (h.runs.prodMk h.gauge).post (cd_compactMetric.comp cd_coframe)
  constructor
  · intro x hx
    obtain ⟨y, hy, hn⟩ := hx.near
    have j := (((m.here hy p).reindex hq.tendsto).of_le (cast_le_infty 1)).nearJet hn
    refine ⟨j.cd, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..)] using bud j.jnorm
  · intro x hx
    obtain ⟨y, hy, hn⟩ := hx.near
    exact (hn.ev (eventually_nhdsSet_iff_forall.mp h.sol y hy)).mono fun s =>
      (s q).upright.sliced.isSymm
  · intro x hx
    exact ⟨_, ((m.here hx p).reindex hq.tendsto).near (.const x),
      (h.sol.self_of_nhdsSet _ hx p).upright, fun _ => id⟩

omit [TopologicalSpace P] in
lemma read_halo {Q : V 4 → P → Prop} (h : ∀ᶠ x in 𝓝ˢ K, ∀ p, Q x p)
    (q : Hy P) (x : Hy (V 4)) (hx : Drum.space.Halo K x) : Ev (Q x q) := by
  obtain ⟨y, hy, hn⟩ := hx.near
  exact (hn.ev (eventually_nhdsSet_iff_forall.mp h y hy)).mono fun h => h q

omit [TopologicalSpace P] in
lemma read_bottom {Q : V 3 → P → Prop} (h : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' K), ∀ p, Q y p)
    (q : Hy P) (y : Hy (V 3)) (hy : Drum.space.Halo K (tx 0 y)) : Ev (Q y q) := by
  obtain ⟨x, hx, hn⟩ := hy.slice
  exact (hn.of_within.ev (eventually_nhdsSet_iff_forall.mp h x hx)).mono fun h => h q

variable [CompactSpace P]

lemma write_halo {Q : V 4 → P → Prop}
    (h : ∀ (p : P) (q : Hy P), Near (𝓝 p) q → ∀ x : Hy (V 4),
      Drum.space.Halo K x → Ev (Q x q)) :
    ∀ᶠ x in 𝓝ˢ K, ∀ p, Q x p := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => eventually_iff_near.mpr fun y hy =>
    ev_forall.mpr fun q => ?_
  obtain ⟨p, n⟩ := exists_near_of_compactSpace q
  exact h p q n y ⟨.of_forall trivial, x, hx, hy⟩

lemma Station.unique [Propagation] (h : Station a f w K ∅)
    (u : P → Field)
    (hu : ∀ᶠ x in 𝓝ˢ K, ∀ p, (system (a p) (f p)).Sol .space (u p) x)
    (hb : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' K), ∀ p, w p (tx 0 y) = u p (tx 0 y)) :
    ∀ᶠ x in 𝓝ˢ K, ∀ p, w p x = u p x :=
  write_halo fun p q n =>
    Propagation.unique_hy (.of_forall rfl) (h.drained p) (h.plumb p) (h.tracks n)
      (fun x hx => (read_halo h.sol q x hx).and (read_halo hu q x hx))
      (read_bottom hb q)
      (fun _ hx => (hx.near.choose_spec.1).elim)

lemma Station.full [Propagation] (h : Station a f w K E)
    {κ : ℝ} {d : P → Data}
    (hf : ∀ᶠ x in 𝓝ˢ K, ∀ p, f p x = 0)
    (hb : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' K), ∀ p,
      ContDiffAt ℝ 1 (d p) y ∧ w p (tx 0 y) = d p y ∧ (system (a p) (f p)).Initial (d p) κ y)
    (he : ∀ᶠ x in 𝓝ˢ E, ∀ p, (system (a p) (f p)).Full (w p) κ x) :
    ∀ᶠ x in 𝓝ˢ K, ∀ p, (system (a p) (f p)).Full (w p) κ x :=
  write_halo fun p q n =>
    Propagation.full_hy (.of_forall rfl) (.of_forall one_ne_zero)
      (h.drained p) (h.plumb p) (h.tracks n)
      (fun x hx => (read_halo h.sol q x hx).and (read_halo hf q x hx))
      (read_bottom hb q) (read_halo he q)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Overlay.Engine
