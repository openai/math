module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Shell.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Shell

open scoped Names

open_stabilization_methods

/-!
# Regularity of the playback

Along the ray we use a removable singularity argument in the product
including parameters. Away from it we can differentiate without limit,
at a cost.

Also treats a preliminary stage where we exploit only spatial regularity
and through one time derivative.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Filter Set SmoothBranching.Weyl Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

open Asymptotics

variable {D : Set E} {f : E → F} {d : E → G} {A : E → ℝ}
    (hD : IsOpen D) (hd : DifferentiableOn ℝ d D) (ha : ContinuousOn A D)

include hD hd ha

variable {k : ℕ}
  (hs : ∀ x ∈ D, d x ≠ 0 → ContDiffAt ℝ k f x ∧ jnorm k f x ≤ A x * ‖d x‖^2)
  (h0 : ∀ x ∈ D, d x = 0 → f x = 0)
include hs h0

private lemma slope {x : E} (hx : x ∈ D) (hz : d x = 0) : HasFDerivAt f (0 : E →L[ℝ] F) x := by
  have ox := hD.mem_nhds hx
  have cd := hd.differentiableAt ox
  have ht := (ha.continuousAt ox).tendsto.mul cd.continuousAt.norm.tendsto
  rw [hz, norm_zero, mul_zero] at ht
  have h := ((isLittleO_one_iff ℝ).mpr ht).mul_isBigO cd.isBigO_sub.norm_norm
  simp only [hz, sub_zero, one_mul, mul_assoc, ←sq] at h
  rw [hasFDerivAt_iff_isLittleO, h0 x hx hz]
  simp only [zero_apply, sub_zero]
  refine (isBigO_iff.mpr ⟨1, ?_⟩).trans_isLittleO h.of_norm_right
  filter_upwards [ox] with y hy
  rw [one_mul]
  by_cases he : d y = 0
  · rw [h0 y hy he, norm_zero]
    exact norm_nonneg _
  exact (norm_le_jnorm k f y).trans ((hs y hy he).2.trans (le_abs_self _))

lemma fill :
    ContDiffOn ℝ k f D ∧ ∀ x ∈ D, d x = 0 → jnorm k f x = 0 := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    refine ⟨fun x hx => ContinuousAt.continuousWithinAt ?_,
      fun x hx hz => by rw [jnorm_zero, h0 x hx hz, norm_zero]⟩
    by_cases he : d x = 0
    · exact (slope hD hd ha hs h0 hx he).continuousAt
    · exact (hs x hx he).1.continuousAt
  | succ k ih =>
    have hdiff : DifferentiableOn ℝ f D := by
      intro x hx
      by_cases he : d x = 0
      · exact (slope hD hd ha hs h0 hx he).differentiableAt.differentiableWithinAt
      · exact ((hs x hx he).1.differentiableAt (by simp)).differentiableWithinAt
    obtain ⟨hc, hz⟩ := ih (f := fderiv ℝ f) (fun x hx he => by
        obtain ⟨hc, hb⟩ := hs x hx he
        rw [jnorm_succ'] at hb
        exact ⟨hc.fderiv_right (by simp), (le_max_right ..).trans hb⟩)
      (fun x hx he => (slope hD hd ha hs h0 hx he).fderiv)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hD]
    refine ⟨⟨hdiff, by simp, hc⟩, fun x hx he => ?_⟩
    rw [jnorm_succ', hz x hx he, h0 x hx he, norm_zero, max_self]

omit hD hd ha hs h0

lemma fill_jet {B : Budget} {k : Hy ℕ}
    {D : Hy (Set E)} {f : Hy (E → F)} {d : Hy (E → G)} {A : Hy (E → ℝ)}
    (hD : Ev (IsOpen D)) (hd : Ev (DifferentiableOn ℝ d D))
    (ha : Ev (ContinuousOn A D))
    (hs : ∀ x : Hy E, Ev (x ∈ D) → Ev (d x ≠ 0) → JetAt B k (A x * ‖d x‖^2) f x)
    (h0 : Ev (∀ x ∈ D, d x = 0 → f x = 0))
    {x : Hy E} (hx : Ev (x ∈ D)) : JetAt B k (A x * ‖d x‖^2) f x := by
  by_cases hz : Ev (d x = 0)
  swap; · exact hs x hx (ev_not.mpr hz)
  have cd : Ev (∀ x ∈ D, d x ≠ 0 → ContDiffAt ℝ k f x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hz => (hs x hx hz).cd
  obtain ⟨C, -, -, hc⟩ := B.uniform (fun x => x ∈ D ∧ d x ≠ 0)
    (jnorm k f) (fun x => A x * ‖d x‖^2)
    (fun x h => (hs x (h.mono fun e => e.1) (h.mono fun e => e.2)).bound)
  have flat : Ev (ContDiffAt ℝ k f x ∧ jnorm k f x = 0) := by
    filter_upwards [hD, hd, ha, h0, cd, hc, hx, hz] with _ hD hd ha h0 cd hc hx hz
    obtain ⟨e, v⟩ := fill hD hd ((continuousOn_const (c := C)).mul ha.abs)
      (k := k) (fun y hy he => ⟨cd y hy he, by
        simpa [abs_mul, mul_assoc] using (le_abs_self _).trans (hc y ⟨hy, he⟩)⟩) h0
    exact ⟨e.contDiffAt (hD.mem_nhds hx), v x hx hz⟩
  exact ⟨flat.mono (fun h => h.1), .trans (.of_ev_eq (flat.mono (fun h => h.2))) .zero⟩

end

open Capsule

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {θ : Turf} {B : Budget}

section
variable {c : Capsule} {g : Packet θ}

lemma SetUp.chart_inv (h : SetUp c g) (y) : g.chart (g.inv y) = y :=
  chart_unchart (h.well _).ok

end

lemma near_pair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x y : Hy E} {p q : E}
    (hx : Near (𝓝 p) x) (hy : Near (𝓝 q) y)
    (hp : ContDiffAt ℝ 1 f p) (hq : ContDiffAt ℝ 1 f q) :
    dist (f x) (f y) ≲ dist x y := by
  rcases eq_or_ne p q with rfl|hne
  · obtain ⟨K, _, hu, hl⟩ := hp.exists_lipschitzOnWith
    exact .trans (.of_le (.of_forall dist_nonneg) (((hx.mem hu).and (hy.mem hu)).mono
      (fun e => hl.dist_le_mul _ e.1 _ e.2))) (.const_mul _ .rfl)
  exact (limited_real ((hx.map_nhds hp.continuousAt).dist (hy.map_nhds hq.continuousAt))).trans
    (unit_of_near (hx.dist hy) (dist_ne_zero.mpr hne))

variable {U : Hy (Set X)} {c : Hy Capsule} {g v : Hy (X → Packet θ)}
  {p : Hy X} {x y : Hy (V 4)} {A : Hy (ℝ → ℝ)} {l : Hy ℝ}

namespace Cast

omit [NormedSpace ℝ X]
variable (h : Cast U c g) (hp : Ev (p ∈ U))

include h hp

lemma tip_dist (hx : ‖sp x‖ ≲ 1) :
    dist (sp ((g p).chart x)) (sp ((g p).i.tip (x 0))) ≲ ‖sp x‖ := by
  obtain ⟨w, -, hw⟩ := h.fine p hp (x 0)
  obtain ⟨z, hz⟩ := limit hx
  have qa : ∀ y, ContDiffAt ℝ 1 (fun q : View θ × V 3 => q.1.frame.X q.2) y :=
    fun _ => Slot.cd_X contDiffAt_fst.snd.fst.fst contDiffAt_snd
  have d := near_pair (hw.prodMk hz) (hw.prodMk (Near.const 0)) (qa _) (qa _)
  simp [Prod.dist_eq] at d
  simp [Packet.chart, chart, Input.tip]
  exact d

variable (hy : Ev (‖sp y‖ < 0.6))

lemma eq_chart : Ev ((g p).chart ((g p).inv y) = y) :=
  (h.at_param hp).mono (fun e => e.chart_inv _)

include hy

lemma inv_central : Ev (‖sp ((g p).chart ((g p).inv y))‖ < 0.6) := by
  filter_upwards [h.eq_chart hp (y := y), hy] with _ he hy
  rwa [he]

lemma inv_limited : ‖sp ((g p).inv y)‖ ≲ 1 :=
  (h.spot hp (h.inv_central hp hy)).spatial

lemma tip_norm : ‖y - (g p).i.tip (y 0)‖ ≲ ‖sp ((g p).inv y)‖ := by
  refine .trans (.of_ev_eq ?_) (h.tip_dist hp (h.inv_limited hp hy))
  filter_upwards [h.eq_chart hp (y := y)] with _ he
  rw [he, ←dist_eq_norm_sub]
  have e := dist_tx (y 0) ((g p).i.tip (y 0) 0) (sp y) (sp ((g p).i.tip (y 0)))
  rw [tx_sp, tx_sp, show (g p).i.tip (y 0) 0 = y 0 from rfl,
    dist_self, max_eq_right dist_nonneg] at e
  exact e

end Cast

abbrev disp (g : X → Packet θ) (z : X × V 4) := sp ((g z.1).inv z.2)

lemma Air.disp (h : Air B U c g) : Ev (DifferentiableOn ℝ (Shell.disp g)
    {z | z.1 ∈ U}) := by
  apply ev_forall.mpr
  rintro z
  apply ev_imp.mpr
  intro hp
  filter_upwards [(h.trace z.1 hp (z.2 0) 1).cd, h.at_param (p := z.1) hp] with _ hc he
  have ha : ContDiffAt ℝ 1 (fun q : X × V 4 => eye (g q.1) (q.2 0)) z :=
    hc.comp (f := fun q : X × V 4 => (q.1, q.2 0)) _ (contDiffAt_fst.prodMk
      ((contDiffAt_apply _ _ 0 _).comp _ contDiffAt_snd))
  unfold Shell.disp Packet.inv unchart
  simp only [sp_tx]
  exact ((Slot.cd_inv ha.snd.fst.fst ((spCLM 3).contDiff.comp_contDiffAt _ contDiffAt_snd)
    (he.well _).ok).differentiableAt (by decide)).differentiableWithinAt

namespace Broadcast

variable {b : Hy ℝ} {u : Hy (X → V 4 → Ten ℝ)}
    (hu : Broadcast B U c g A b u) (h : Cast U c g)
    (hp : Ev (p ∈ U)) (hy : Ev (‖sp y‖ < 0.6))

include hu h hp hy

lemma at_point (hx : Ev (sp ((g p).inv y) ≠ 0)) (k : ℕ) :
    JetAt B k (A (y 0) * span c.S ((g p).inv y) ^ (b - k))
      (fun z => u z.1 z.2) (p, y) :=
  (hu.jet p hp _ (h.inv_central hp hy) hx k).congr_point
    ((h.eq_chart hp).mono fun e => Prod.ext rfl e)

omit hu hy [NormedSpace ℝ X] in
lemma rates : Ev (c.S.r.Valid θ.a) :=
  (h.at_param hp).mono fun e => by rw [←e.rates]; exact (e.well 0).bright.valid

lemma away (hb : b ≲ 1) (hb' : Ev (0≤b))
    (hx : 1 ≲[B] ‖sp ((g p).inv y)‖) :
    AllJetAt B (A (y 0)) (fun z => u z.1 z.2) (p, y) := by
  have hz := (hx.nz (.of_forall one_ne_zero)).mono (fun e => norm_ne_zero_iff.mp e)
  have hl := h.inv_limited hp hy
  have sc := scale_span h.sector hz hl
  have hsp : 1 ≲[B] span c.S ((g p).inv y) := by
    simpa using (hx.pow (θ.a + 1)).trans (B.of_bound (span_control (rates h hp) hz hl))
  intro k
  have de : 1 ≲[B] span c.S ((g p).inv y) ^ k := by simpa using hsp.pow k
  apply (hu.at_point h hp hy hz k).mono
  refine .mul_right .rfl (.trans (.of_ev_eq ?_) ((B.of_bound
    (power_one sc.limited (sc.pos.mono fun h => h.le) hb hb')).div_unit de))
  filter_upwards [sc.pos] with _ e
  rw [Real.rpow_sub e, Real.rpow_natCast]

lemma through_off (hb : b ≲ 1) {k : ℕ} (hk : Ev (2 ≤ b - k))
    (hx : Ev (sp ((g p).inv y) ≠ 0)) :
    JetAt B k (A (y 0) * ‖sp ((g p).inv y)‖^2) (fun z => u z.1 z.2) (p, y) := by
  have hl := h.inv_limited hp hy
  have sc := scale_span h.sector hx hl
  have hsp : span c.S ((g p).inv y) ≲ ‖sp ((g p).inv y)‖ := by
    by_cases he : Ev (2*‖sp ((g p).inv y)‖ ≤ 1)
    · refine .trans (.of_le (.of_forall (span_nonneg ..)) ?_) (.const_mul 2 .rfl)
      filter_upwards [rates h hp, hx, he] with _ hr hx he
      exact span_small hr.weights hx he
    · exact sc.limited.trans (.trans (.of_le (.of_forall zero_le_one)
        ((ev_not.mpr he).mono (fun e => (lt_of_not_ge e).le))) (.const_mul _ .rfl))
  apply (hu.at_point h hp hy hx k).mono
  refine .mul .rfl (B.of_bound ((power_mono sc.limited sc.pos (hb.sub (.const _)) (.const _)
    hk).trans ?_))
  simpa using hsp.pow 2

omit h in
lemma central (h : Air B U c g) (ha : Ev (Continuous A))
    (hb : b ≲ 1) {k : ℕ} (hk : Ev (2 ≤ b - k)) :
    JetAt B k (A (y 0)) (fun z => u z.1 z.2) (p, y) := by
  let D : Hy (Set (X×V 4)) := {z | z.1∈U ∧ ‖sp z.2‖ < 0.6}
  have hD : Ev (IsOpen D) := h.openU.mono fun e =>
    (e.preimage continuous_fst).inter (isOpen_lt
      ((spCLM 3).continuous.comp continuous_snd).norm continuous_const)
  apply (fill_jet (A := fun z => A (z.2 0)) (d := disp g) hD
    (h.disp.mono (fun h => h.mono fun _ e => e.1))
    (ha.mono (fun e => (e.comp ((continuous_apply 0).comp continuous_snd)).continuousOn))
    ?_ ?_ (hx := show Ev ((p, y) ∈ D) from hp.and hy)).mono
  · exact .mul_right .rfl (B.of_bound (by simpa using (h.inv_limited hp hy).pow 2))
  · intro z hz hx
    exact hu.through_off h.toCast (hz.mono fun e => e.1) (hz.mono fun e => e.2) hb hk hx
  · filter_upwards [h.setup, hu.clears] with _ e hw z hz hx
    have hi := (e z.1 hz.1).chart_inv z.2
    simpa [hi] using hw z.1 hz.1 _ (by rw [hi]; exact hz.2) (.inl hx)

open Branching.Micro SmoothBranching.Micro
omit h hy in
lemma global (h : Air B U c g) (ha : Ev (Continuous A))
    (hb : b ≲ 1) {k : ℕ} (hk : Ev (2 ≤ b - k))
    (hr : Ev (∀ p ∈ U, ∀ y, ∀ n : Λ 3, u p (y + tx 0 (grid n)) = u p y))
    (y : Hy (V 4)) :
    JetAt B k (A (y 0)) (fun z => u z.1 z.2) (p, y) := by
  let n : Hy (Λ 3) := fun i => - round (sp y i)
  let d : Hy (V 4) := tx 0 (grid n)
  have hy : Ev (‖sp (y + d)‖ < 0.6) := by
    refine .of_forall ?_
    intro
    apply (pi_norm_lt_iff (by norm_num : (0 : ℝ)<0.6)).mpr
    intro i
    change ‖sp y i + ((-(round (sp y i)) : ℤ) : ℝ)‖ < _
    rw [Int.cast_neg, ←sub_eq_add_neg]
    exact (abs_sub_round _).trans_lt (by norm_num)
  have j := hu.central hp hy h ha hb hk
  have r := (Step.id.fst.prod (Step.id.snd.add (Step.const d))).run_jet
    (z := (p, y)) (g := fun z => u z.1 z.2) j
  have he : Ev (A ((y + d) 0) = A (y 0)) := .of_forall (by simp [d])
  apply (r.mono (.of_ev_eq he)).congr
  filter_upwards [hr, h.openU, hp] with _ hr ho hp
  exact (continuousAt_fst.eventually (ho.mem_nhds hp)).mono fun _ e => (hr _ e _ n).symm

end Broadcast

section
variable {c : Capsule} {g : Packet θ}

lemma SetUp.input (h : SetUp c g) : g.i.Well c.cut univ :=
  ⟨⟨(h.well 0).bright, fun t _ => (h.well t).ok, fun t _ => (h.well t).good⟩,
    (h.well 0).pos, fun t _ => (h.well t).small⟩

open Branching.Micro SmoothBranching.Micro

private lemma periodic {f : Ground (Ten ℝ)} (h : f.Per univ) (y : V 4) (n : Λ 3) :
    f.uncurry (y + tx 0 (grid n)) = f.uncurry y := by
  simp only [Ground.uncurry_apply, Pi.add_apply, tx_zero, add_zero, sp_add, sp_tx]
  exact h _ (mem_univ _) _ _

lemma SetUp.periodic [Engine] [EmitAPI] (h : SetUp c g) (v : Packet θ)
    (y : V 4) (n : Λ 3) :
    c.cusp g (y + tx 0 (grid n)) = c.cusp g y ∧
    c.dcusp g v (y + tx 0 (grid n)) = c.dcusp g v y :=
  let a := EmitAPI.foot h.valid h.period h.input v.i g.tape v.tape
  ⟨Shell.periodic a.1.per y n, Shell.periodic a.2.per y n⟩

end

namespace Cast

omit [NormedSpace ℝ X]
variable (h : Cast U c g) (hp : Ev (p ∈ U))
include h hp

lemma bright : Ev (Bright θ c.S.r) :=
  (h.at_param hp).mono (fun e => by rw [←e.rates]; exact (e.well 0).bright)

lemma lead : Ev (θ.S - 1 < c.lead ∧ c.lead < θ.S) :=
  (h.bright hp).mono (fun e => e.m_bounds)

lemma lead_pos : Ev (0≤c.lead) := by
  filter_upwards [h.lead hp] with _ hm
  upar at h.valid.tower [hm]

lemma limited : c.lead ≲ 1 :=
  .trans (.of_le (h.lead_pos hp) ((h.lead hp).mono (fun e => e.2.le))) (.const _)

lemma κ : Ev (θ.B * c.S.r.κ ≤ 0.001) := by
  filter_upwards [h.bright hp] with _ e
  rw [←le_div_iff₀ e.valid.κ_pos, div_eq_mul_inv]
  upar at h.valid.tower [e.κ_bounds_inv]

end Cast

namespace Air

variable [Engine] [EmitAPI] [FlashAPI] [TransportAPI]
  (h : Air B U c g) (hp : Ev (p ∈ U))
include h hp

lemma global (y : Hy (V 4)) :
    JetAt B (θ.S - 40) 1 (fun z => c.cusp (g z.1) z.2) (p, y) := by
  apply h.broadcast.global hp h (.of_forall continuous_const) (h.limited hp)
  · filter_upwards [h.lead hp] with _ e
    upar at h.valid.tower [e]
  · exact h.setup.mono (fun he p hp y n => ((he p hp).periodic (g p) y n).1)

lemma away (hy : Ev (‖sp y‖ < 0.6)) (hx : 1 ≲[B] ‖sp ((g p).inv y)‖) :
    AllJetAt B 1 (fun z => c.cusp (g z.1) z.2) (p, y) :=
  h.broadcast.away h.toCast hp hy (h.limited hp) (h.lead_pos hp) hx

variable (hv : Wind B U c g v A l)
include hv

lemma global_d (ha : Steady A) (k : ℕ) (hk : Ev (l + k ≤ θ.S - 4)) (y : Hy (V 4)) :
    JetAt B k (A (y 0)) (fun z => c.dcusp (g z.1) (v z.1) z.2) (p, y) := by
  apply (h.broadcast_d hv).global hp h ha.cont (((h.limited hp).sub hv.tape.loss).sub (.const _))
  · filter_upwards [h.lead hp, hk] with _ e k
    linarith
  · exact h.setup.mono (fun he p hp y n => ((he p hp).periodic (v p) y n).2)

lemma away_d (hl : Ev (l ≤ θ.S - 2)) (hy : Ev (‖sp y‖ < 0.6))
    (hx : 1 ≲[B] ‖sp ((g p).inv y)‖) :
    AllJetAt B (A (y 0)) (fun z => c.dcusp (g z.1) (v z.1) z.2) (p, y) :=
  (h.broadcast_d hv).away h.toCast hp hy (((h.limited hp).sub hv.tape.loss).sub (.const _))
    (by filter_upwards [h.lead hp, hl] with _ e l; linarith) hx

end Air

/-! ### The spatial stage -/

lemma Step.pair {f : Hy (X → ℝ)} {g : Hy (X → V 3)}
    (hf : Step B f p) (hg : Step B g p) : Step B (fun z => tx (f z) (g z)) p :=
  ((hf.prod hg).smooth (contDiff_fst.tx contDiff_snd)).congr
    (.of_forall (.of_forall fun _ => (tx_sub ..).symm))

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def line (f : ℝ → E) (t s : ℝ) :=
  f t + (s - t) • fderiv ℝ f t 1

@[simp] private lemma line_self (f : ℝ → E) (t : ℝ) : line f t t = f t := by simp [line]

private lemma line_jet {f : Hy (ℝ → E)} {t a : Hy ℝ} (hf : JetAt B 1 a f t) :
    AllJetAt B a (line f t) t := by
  have h := hf.fderiv (k := 0)
  have h1 : ‖fderiv ℝ f t 1‖ ≲[B] a := by
    simpa using (h.clm_apply_const (c := 1) (.const _)).val
  exact .add (.const hf.val)
    (((show AllJetAt B 1 (fun s => s - t) t from Step.id).smul (.const h1)).mono
      (.mul_left .rfl .rfl))

private def synch (t : ℝ) (f g : ℝ → E) :=
    f t = g t ∧ ∃ v, HasDerivAt f v t ∧ HasDerivAt g v t

private lemma mimic {f : ℝ → E} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    synch t f (line f t) := by
  refine ⟨(line_self f t).symm, _, hf.hasFDerivAt.hasDerivAt, ?_⟩
  simpa only [one_smul] using! ((((hasDerivAt_id' t).sub_const t).smul_const (fderiv ℝ f t 1)).const_add (f t))

private lemma synch.prod {f g : ℝ → E} {u v : ℝ → F} {t : ℝ}
    (h : synch t f g) (e : synch t u v) :
    synch t (fun s => (f s, u s)) (fun s => (g s, v s)) :=
  let ⟨h1, _, h2, h3⟩ := h
  let ⟨e1, _, e2, e3⟩ := e
  ⟨Prod.ext h1 e1, _, h2.prodMk e2, h3.prodMk e3⟩

private lemma synch.map {f g : ℝ → E} {t : ℝ} {r : E → F}
    (h : synch t f g) (hr : DifferentiableAt ℝ r (f t)) :
    synch t (fun s => r (f s)) (fun s => r (g s)) :=
  let ⟨h1, _, h2, h3⟩ := h
  ⟨congrArg r h1, _, hr.hasFDerivAt.comp_hasDerivAt _ h2,
    ((h1 ▸ hr.hasFDerivAt : HasFDerivAt r (fderiv ℝ r (f t)) (g t)).comp_hasDerivAt _ h3)⟩

private lemma synch.clock (t : ℝ) (x : V 3) :
    synch t (fun s => tx s x) (fun s => tx s x) :=
  let h := (hasDerivAt_id' t).tx (hasDerivAt_const t x)
  ⟨rfl, _, h, h⟩

structure SJet (B : Budget) (k : ℕ) (a : Hy ℝ) (f : Hy (Ground E))
    (t : Hy ℝ) (x : Hy (V 3)) : Prop where
  jet : JetAt B k a (f t) x
  dt : JetAt B k a (f.dt t) x

private lemma slice_estimate {f : Hy (Ground E)} {g : Hy (V 4 → E)}
    {t : Hy ℝ} {x : Hy (V 3)}
    (h : Ev (∀ᶠ y in 𝓝 x, synch t (fun s => f s y) (fun s => g (tx s y))))
    {k : ℕ} {a : Hy ℝ} (j : JetAt B (k + 1) a g (tx t x)) :
    SJet B k a f t x where
  jet := ((Step.pair (Step.const t) Step.id).run_jet
    (j.of_le (.of_forall (Nat.le_succ k)))).congr
    (h.mono (fun h => h.mono (fun _ e => e.1)))
  dt := by
    have b := j.fderiv.clm_apply_const (c := tx 1 0) (.const _)
    apply ((Step.pair (Step.const t) Step.id).run_jet
      (b.mono (.mul_left .rfl .rfl))).congr
    filter_upwards [h, j.cd] with _ h cd
    filter_upwards [h, (continuousAt_const.tx continuousAt_id).eventually
      (cd.eventually (by simp))] with y e cy
    obtain ⟨-, v, hf, hg⟩ := e
    exact hf.deriv.trans (hg.unique ((cy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' t).tx (hasDerivAt_const t y))))

lemma SJet.mono {f : Hy (Ground E)} {t : Hy ℝ} {x : Hy (V 3)} {k : ℕ} {a b : Hy ℝ}
    (j : SJet B k a f t x) (h : a ≲[B] b) :
    SJet B k b f t x :=
  ⟨j.jet.mono h, j.dt.mono h⟩

lemma SJet.zero {f : Hy (Ground E)} {t : Hy ℝ} {x : Hy (V 3)} {k : ℕ} {a : Hy ℝ}
    (h : Ev (f.uncurry =ᶠ[𝓝 (tx t x)] 0)) :
    SJet B k a f t x := by
  apply slice_estimate (g := 0) _ .zero
  filter_upwards [h] with _ h
  filter_upwards [(continuousAt_const.tx continuousAt_id).eventually
    (eventually_eventually_nhds.mpr h)] with y hy
  have e : (fun s => f s y) =ᶠ[𝓝 t] (fun _ => (0 : E)) := by
    filter_upwards [(continuousAt_id.tx continuousAt_const).eventually hy] with s hs
    simpa [Ground.uncurry_apply] using hs
  exact ⟨e.eq_of_nhds, _, (hasDerivAt_const _ _).congr_of_eventuallyEq e, hasDerivAt_const _ _⟩

end

local notation "GroundF" => Ground (Ten ℝ)

variable [Engine]

abbrev played (c : Capsule) (g : Packet θ) := g.i.play c.cut c.P g.tape
abbrev dplayed (c : Capsule) (g v : Packet θ) := g.i.dplay v.i c.cut c.P g.tape v.tape

variable [EmitAPI]

section
variable (c : Capsule) (g v : Packet θ) (t : ℝ)

private abbrev eLine (y : V 4) :=
  emit θ c.cut c.P g.tape (y, line (eye g) t (y 0))

private abbrev varies (z : (V 4 × View θ) × View θ) :=
  fderiv ℝ (emit θ c.cut c.P g.tape) z.1 (0, z.2) + emit θ c.cut c.P v.tape z.1

private abbrev dLine (y : V 4) :=
  varies c g v ((y, line (eye g) t (y 0)), line (deye g v) t (y 0))

variable {c g v t} (h : SetUp c g)
include h

private lemma cd (r : Tape) {y : V 4} {t : ℝ} :
    ContDiffAt ℝ 3 (emit θ c.cut c.P r) (y, eye g t) :=
  EmitAPI.cd h.valid h.period (plays_three h.valid _ _) (h.well _) y

private lemma varies_cd (y : V 4) :
    ContDiffAt ℝ 1 (varies c g v) ((y, eye g t), deye g v t) := by
  apply ContDiffAt.add
  · apply ContDiffAt.clm_apply
    · exact ContDiffAt.comp _ ((cd h _).fderiv_right (by decide)) contDiffAt_fst
    · exact contDiffAt_const.prodMk contDiffAt_snd
  · exact ContDiffAt.comp _ ((cd h _).of_le (by decide)) contDiffAt_fst

private lemma synch_play (x : V 3) :
    synch t (fun s => played c g s x) (fun s => eLine c g t (tx s x)) := by
  simp_rw [played, EmitAPI.play]
  exact ((synch.clock t x).prod (mimic (h.diff _))).map
    ((cd h _).differentiableAt (by decide))

private lemma varies_eq (x : V 3) :
    dplayed c g v t x = varies c g v ((tx t x, eye g t), deye g v t) :=
  EmitAPI.dplay h.valid h.period g.tape v.tape (h.well _) x

private lemma synch_dplay (hd : DifferentiableAt ℝ (deye g v) t) (x : V 3) :
    synch t (fun s => dplayed c g v s x) (fun s => dLine c g v t (tx s x)) := by
  simp_rw [varies_eq h]
  exact (((synch.clock t x).prod (mimic (h.diff _))).prod (mimic hd)).map
    ((varies_cd h _).differentiableAt (by decide))

private lemma played_class (hc : ∀ t, ContDiffAt ℝ 1 (eye g) t) :
    (played c g).Class 1 univ := by
  intro t ht x
  let y := tx t x
  change ContDiffAt ℝ 1 (c.cusp g) y
  rw [show c.cusp g = _ from funext (SetUp.cusp (g := g) (c := c))]
  exact ContDiffAt.comp _ ((cd h _).of_le (by decide)) (contDiffAt_id.prodMk
    (ContDiffAt.comp (g := eye g) _ (hc _) (contDiffAt_apply _ _ _ _)))

private lemma dplayed_class (hc : ∀ t, ContDiffAt ℝ 1 (eye g) t)
    (hd : ∀ t, ContDiffAt ℝ 1 (deye g v) t) :
    (dplayed c g v).Class 1 univ := by
  intro t ht x
  let y := tx t x
  change ContDiffAt ℝ 1 (c.dcusp g v) y
  rw [show c.dcusp g v = _ from funext (h.dcusp v)]
  exact ContDiffAt.comp (f := fun z : V 4 => ((z, eye g (z 0)), deye g v (z 0))) _
    (varies_cd h _) ((contDiffAt_id.prodMk (ContDiffAt.comp (g := eye g) _ (hc _) (contDiffAt_apply _ _ _ _))).prodMk
      (ContDiffAt.comp (g := deye g v) _ (hd _) (contDiffAt_apply _ _ _ _)))

end

def Behind (c : Capsule) (g : Packet θ) (y : V 4) :=
    ‖sp y‖ < 0.6 ∧ sp (g.inv y) 0 < c.S.ρ (sp (g.inv y)) * (c.S.lo + 5)

structure Plume (B : Budget) (c : Hy Capsule) (g : Hy (Packet θ))
    (A : Hy (ℝ → ℝ)) (b : Hy ℝ) (u : Hy GroundF) : Prop where
  first : Ev (u.Class 1 univ)
  slice (t : Hy ℝ) (x : Hy (V 3)) : Ev (‖x‖ < 0.6) → Ev (sp (g.inv (tx t x)) ≠ 0) →
    ∀ k, SJet B k (A t * span c.S (g.inv (tx t x)) ^ (b - k)) u t x
  clears : Ev (∀ y, Behind c g y → u.uncurry y = 0)

variable [FlashAPI] [TransportAPI]

namespace Cast

variable (h : Cast U c g) (hp : Ev (p ∈ U))
  (hc : ∀ t : Hy ℝ, JetAt B 1 1 (eye (g p)) t)
  (hf : Fund θ B U c 1 0 (fun p => (g p).tape))

variable (hd : ∀ t : Hy ℝ, JetAt B 1 (A t) (deye (g p) (v p)) t)
  (hv : Fund θ B U c A l (fun p => (v p).tape)) (hl : Ev (0 ≤ l))

section
include hc
omit [Engine] [EmitAPI] [FlashAPI] [TransportAPI] in
private lemma line_step :
    Step B (fun z : X × V 4 => line (eye (g p)) (y 0) (z.2 0)) (p, y) :=
  .of_jet ((Step.id.snd.apply 0).run (line_jet (hc (y 0))))

variable (hx : Ev (sp x ≠ 0)) (hy : Ev (‖sp ((g p).chart x)‖ < 0.6))
include h hp hx hy hf

private lemma eLine_jet (k : ℕ) :
    JetAt B (k + 1) (span c.S x ^ (c.lead - 1 - k))
      (eLine c (g p) (x 0)) ((g p).chart x) := by
  have spot := h.spot hp hy
  have j := hf.eval_jet h.toHall (scale_span h.sector hx spot.spatial) spot hp
    (u := fun _ z => line (eye (g p)) (x 0) (z 0))
    (line_step (p := p) (y := (g p).chart x) hc)
    (.of_forall (line_self ..)) (k + 1)
  simp only [Pi.one_apply, one_mul, Nat.cast_add, Nat.cast_one, sub_zero,
    sub_add_eq_sub_sub_swap] at j
  exact ((Step.const p).prod Step.id).run_jet j

include hd hv hl in
private lemma dLine_jet (k : ℕ) :
    JetAt B (k + 1) (A (x 0) * span c.S x ^ (c.lead - l - 2 - k))
      (dLine c (g p) (v p) (x 0)) ((g p).chart x) := by
  have spot := h.spot hp hy
  have j := hf.variation_jet h.toHall (scale_span h.sector hx spot.spatial) spot hp
    (u := fun _ z => line (eye (g p)) (x 0) (z 0))
    (v := fun _ z => line (deye (g p) (v p)) (x 0) (z 0))
    (line_step (p := p) (y := (g p).chart x) hc)
    (.of_forall (line_self ..)) hv hl
    ((Step.id.snd.apply 0).run (g := line _ _) (line_jet (hd (x 0)))) (k + 1)
  refine (((Step.const p).prod Step.id).run_jet j).mono (.of_ev_eq (.of_forall ?_))
  intro; push_cast; ring_nf

end

omit [Engine] [EmitAPI] [FlashAPI] [TransportAPI] in
private lemma behind {c : Capsule} {g : Packet θ} {r : Tape}
    (h : SetUp c g) {y : V 4} (hy : Behind c g y)
    (hc : ∀ j, Clears c.S.r c.S.lo (r j)) :
    ¬ hit c r (g.inv y) :=
  fun e => hy.2.not_ge (ahead h.sector hc e)

include h hp hc hf

lemma plume : Plume B c (g p) 1 (c.lead - 1) (played c (g p)) where
  first := by
    have cd : Ev (∀ t, ContDiffAt ℝ 1 (eye (g p)) t) :=
      ev_forall.mpr fun t => (hc t).cd
    exact ((h.at_param hp).and cd).mono (fun e => played_class e.1 e.2)
  slice t x hy hx k := by
    have hc' := h.inv_central hp (y := tx t x) (by simpa)
    simp only [Pi.one_apply, one_mul]
    apply slice_estimate (g := eLine c (g p) t)
      ((h.at_param hp).mono (fun he => .of_forall (synch_play he)))
      ((h.eLine_jet hp hc hf hx hc' k).congr_point (h.eq_chart hp))
  clears := by
    obtain ⟨_, -, hl⟩ := hf.load
    filter_upwards [h.at_param hp, hp, hf.clears, hl] with _ he hp hc hl y hy
    change c.cusp (g p) y = _
    rw [←he.chart_inv y]
    exact he.vanish (hl p hp).fed (by rw [he.chart_inv]; exact hy.1)
      (behind he hy (hc p hp))

include hd hv hl

lemma plume_d : Plume B c (g p) A (c.lead - l - 2) (dplayed c (g p) (v p)) where
  first := by
    have cd : Ev (∀ t, ContDiffAt ℝ 1 (eye (g p)) t) :=
      ev_forall.mpr fun t => (hc t).cd
    have cd' : Ev (∀ t, ContDiffAt ℝ 1 (deye (g p) (v p)) t) :=
      ev_forall.mpr fun t => (hd t).cd
    filter_upwards [h.at_param hp, cd, cd'] with _ he cd cd'
    exact dplayed_class he cd cd'
  slice t x hy hx k := by
    have hc' := h.inv_central hp (y := tx t x) (by simpa)
    apply slice_estimate (g := dLine c (g p) (v p) t) _
      ((h.dLine_jet hp hc hf hd hv hl hx hc' k).congr_point (h.eq_chart hp))
    filter_upwards [h.at_param hp, (hd t).cd] with _ he cd
    exact .of_forall (synch_dplay he (cd.differentiableAt (by decide)))
  clears := by
    obtain ⟨_, -, hf'⟩ := hf.load
    obtain ⟨_, -, hv'⟩ := hv.load
    filter_upwards [h.at_param hp, hp, hf.clears, hf', hv.clears, hv'] with _ he hp hc hf hv hv' y hy
    change c.dcusp (g p) (v p) y = _
    rw [←he.chart_inv y]
    exact (he.dvanish (hf p hp).fed (hv' p hp).fed (by rw [he.chart_inv]; exact hy.1)
      (behind he hy (hc p hp)) (behind he hy (hv p hp))).1

end Cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Shell
