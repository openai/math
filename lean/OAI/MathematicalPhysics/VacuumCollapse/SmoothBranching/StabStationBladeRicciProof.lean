module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.StabStationBladeRicci
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Kick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

/-!
# Vacuum error for detuned tickets

Hp2.4. We first prove a quantitative estimate near an armored
periodic I station; use only the scalar rates needed for the
vacuum-error estimate. Damping has arbitrarily small effect (to
the order we need); this makes the residual small, hence the
constraint is small by auxiliary stability, hence the physical
equation error is small by Ward. We interpolate, including at
the boundary. Finally work along the station channel and use
the prescribed scale separation.

Proof guide:

* `estimate` is an eventual estimate along an ordinary transmission;
  `bladeRicci` obtains the ticket estimate by applying it in the
  current channel (at level YY). This way we do regularity and small
  residual arguments only for ordinary orders and settings.
* To prove the eventual estimate, work at a hyperpoint. The key
  conditions `Air` are available (`air`): k (detuning cutoff) ≥ 1;
  training field u uniformly bounded through 16j+10; near the
  armored reference through 500000.
* Damping ⇒ reduced residual is O(r¹⁶), r=k^(-j). Interpolate on
  the cylinder to get O(r⁸) through 201 jets (`residual_jet`).
  The high norms needed here reduce to local jet calculations in u
  and its environment (the latter bounded by `KickAPI.env`).
* Auxiliary stability (`KickAPI.stationary`) ⇒ constraint is
  O(r⁸), so its gradient is O(r⁴) by interpolation again. Thus the
  whole correction stress (including the delayed stress) is O(r⁴).
  So is the Einstein density by Ward (`ein_small`); interpolate in
  the interior to get O(r²) through j, hence the same for physical
  Ricci by smooth pointwise inversion.
* For positive h along the transmission we have k=h^(-bStar) and
  k⁻¹ infinitesimal, so get the literal upper bound h^(bStar*j).
  The ticket claim asks for an even smaller exponent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section
namespace Stab.BladeEstimate
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Set Filter
open Ultra.Budget (base)
open Ha EAlg Ground

open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

/-! ## The chamber estimate -/

structure Air (θ : Turf) (s : Setup) (P : ℝ) (d : He.Damp)
    (v : Ground G) (k : Hy ℝ) (u : Hy (Ground G)) (j : ℕ) : Prop where
  valid : θ.Valid
  hall : HallI s v 4000000 P
  shape : Shape ⊤ s.shrink
  smooth : s.Smooth ⊤
  armor : ArmorI θ s v P
  one : 1 ≤ P
  damp : d.Good P
  big : 500000 ≤ j
  freq : Ev (1 ≤ k)
  sol : Ev (∀ t x, x ∈ ki → s.shrink.F u t x + d.op k u t x = 0)
  good : Ev (∀ z, sp z ∈ ki → Reduced.Good (u.uncurry z))
  per : Ev (u.Per univ)
  jets : ∀ z : Hy (V 4), JetAt base (16*j+10) 1 u.uncurry z
  near (δ : ℝ) : 0 < δ →
    Ev (∀ z, jnorm 500000 (u.uncurry - v.uncurry) z ≤ δ)

/-! ### Tools -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {z : Hy (V 4)} {f : Hy (V 4 → E)}
  {n j : ℕ}

lemma half {p : Hy (V 4) → Prop} {a : Hy ℝ} (hc : InterpCone base p z 1)
    (ha : ∀ x : Hy (V 4), p x → ‖f x‖ ≲[base] a ^ 2)
    (hb : ∀ x : Hy (V 4), p x → JetAt base n 1 f x) (hn : j+j ≤ n) :
    JetAt base j a f z := by
  refine (hc.jet_interp (θ := 1/2) (.const n) ha hb
    (.of_forall (by norm_num)) (.of_forall (by norm_num)) (.of_forall ?_)).mono ?_
  · have : (j:ℝ)+j ≤ n := by exact_mod_cast hn
    intro
    linarith
  · simp only [abs_pow, show 1-(1:ℝ)/2=1/2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (abs_nonneg _), abs_one, Real.sqrt_one, mul_one]
    ugrow []

abbrev In (x : Hy (V 4)) : Prop := Ev (sp x ∈ ki)

lemma cone (hz : In z) : InterpCone base In z 1 := by
  have c : Convex ℝ ki := by
    intro x hx y hy a b ha hb he
    refine (rad_add_le ..).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans (by rw [← add_mul, he, one_mul])
  suffices h : InterpCone base (fun x => Ev (x ∈ slabOn univ ki)) z 0.01 from
    (h.mono (fun _ h => h.right) : InterpCone base In z 0.01).scale (by ugrow [])
  refine .of_convex (x := tx (z 0) 0) (.of_forall (fun [_] => convex_slabOn convex_univ c))
    (.of_forall (by norm_num)) ((Ev.of_forall (mem_univ _)).and hz)
    (.of_forall ?_) ?_
  · intro _ y hy
    refine ⟨mem_univ _, (rad_le _).trans ?_⟩
    have h := (dist_sp_le y (tx (z 0) 0)).trans_lt hy
    rw [sp_tx, dist_zero_right] at h
    apply le_trans (mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg _))
    rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 0.01), Real.sqrt_le_iff]
    norm_num
  · have : Ev (‖z - tx (z 0) 0‖ ≤ 0.133) := hz.mono fun h => by
      nth_rw 1 [← tx_sp z]
      rw [← tx_sub, sub_self, sub_zero, norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
      exact (norm_le_rad _).trans h
    ugrow [this]

variable {A : Hy ℝ}

lemma dp (i : Fin 4) (h : JetAt base (n+1) A f z) :
    JetAt base n A (pd i f) z :=
  h.pds [i]

lemma jet1 (h : JetAt base (n+1) A f z) :
    JetAt base n A (WJ.j1 f) z := by
  unfold WJ.j1
  exact (h.of_le (.of_forall (Nat.le_succ n))).prodMk (.pi (fun i => dp i h))

lemma jet2 (h : JetAt base (n+2) A f z) :
    JetAt base n A (WJ.j2 f) z := by
  unfold WJ.j2
  exact (jet1 (h.of_le (.of_forall (Nat.le_succ _)))).prodMk
    (.pi (fun i => .pi (fun k => dp i (dp k h))))

lemma post {x : E} {g : E → F} (h : JetAt base n 1 f z)
    (hx : Near (𝓝 x) (f z)) (hg : ContDiffAt ℝ n g x) :
    JetAt base n 1 (fun y => g (f y)) z :=
  h.comp_left (.of_near hg hx) (.const n)

lemma slice {x : Hy (V 3)} (t : Hy ℝ) (h : JetAt base n A f (tx t x)) :
    JetAt base n A (fun y => f (tx t y)) x := by
  refine h.comp_centered (f := fun y => tx t y) ?_ (.const n)
  have q : JetAt base n 1 (fun y => y) (-x+x) :=
    .id (by simp only [neg_add_cancel, norm_zero]; ugrow [])
  have q' := q.comp_add_left (-x)
  simp only [← tx_sub, sub_self]
  simp only [sub_eq_neg_add]
  exact (JetAt.zero.prodMk q').map (txCLE 3).toContinuousLinearMap

omit [NormedSpace ℝ E] in
lemma limit [ProperSpace E] {x : Hy E} (h : ‖x‖ ≲[base] 1) : ∃ y, Near (𝓝 y) x := by
  obtain ⟨C, _, h⟩ := Budget.bound_base.mp h
  exact exists_near_of_norm_le (C := C) (by simpa using h)

lemma slice_ground {g : Hy (Ground E)} {t : Hy ℝ} {x : Hy (V 3)}
    (h : JetAt base n A g.uncurry (tx t x)) :
    JetAt base n A (g t) x := by
  simpa only [uncurry_tx] using slice t h

lemma slice_bound {g : Hy (V 3 → E)}
    (h : ∀ x : Hy (V 3), JetAt base n 1 g x) :
    ∃ r : Hy ℝ, r ≲[base] 1 ∧ Ev (0 ≤ r) ∧
      Ev (ContDiff ℝ n g ∧ ∀ x, jnorm n g x ≤ r) := by
  obtain ⟨r, b, p, e⟩ := jetAt_uniform base (fun _ => True) (fun _ => n)
    (fun _ => 1) (fun _ => g) (fun x => x) (fun x _ => h x)
  simp only [abs_one, mul_one, true_implies] at e
  exact ⟨r, b, p.mono le_of_lt, e.mono fun e =>
    ⟨contDiff_iff_contDiffAt.mpr (fun x => (e x).1), fun x => (e x).2⟩⟩

end

namespace Air
open SmoothBranching.Extensions

variable {θ : Turf} {s : Setup} {P : ℝ} {d : He.Damp} {v : Ground G} {k : Hy ℝ}
    {u : Hy (Ground G)} {j : ℕ} (h : Air θ s P d v k u j) {n : ℕ} {z : Hy (V 4)}
include h

lemma pos : 0 < P := lt_of_lt_of_le zero_lt_one h.one

lemma jet (z : Hy (V 4)) (l : n ≤ 16*j+10) :
    JetAt base n 1 u.uncurry z :=
  (h.jets z).of_le (.of_forall l)

lemma cd (l : n ≤ 16*j+10) : Ev (ContDiff ℝ n u.uncurry) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr (fun z => (h.jet z l).cd)

lemma profile : Ev (Profile 500000 u) := by
  have b := h.big
  filter_upwards [h.cd (n := 500000) (by omega), h.per] with i c p
  exact ⟨by exact_mod_cast c, fun t => p t (mem_univ _)⟩

lemma dt (z : Hy (V 4)) (l : n+1 ≤ 16*j+10) :
    JetAt base n 1 u.dt.uncurry z := by
  have D := (h.jet z l).fderiv.clm_apply_const (c := tx 1 0) (.const _)
  simp only [one_mul] at D
  refine D.congr ((h.cd l).mono (fun c => Eventually.of_forall (fun y => ?_)))
  exact dt_eq_fderiv (c.contDiffAt.differentiableAt (by simp))

omit h in
lemma rephase {E : Type} {f : ℝ → E} (hf : Function.Periodic f P) (hp : 0 < P) (t : ℝ) :
    ∃ a ∈ Icc 0 P, f a = f t := by
  obtain ⟨m, hm, _⟩ := existsUnique_add_zsmul_mem_Ico hp t 0
  exact ⟨_, ⟨hm.1, by simpa using hm.2.le⟩, hf.zsmul m t⟩

lemma limit_good (hz : In z) :
    ∃ a, Reduced.Good a ∧ Near (𝓝 a) (u.uncurry z) := by
  obtain ⟨t, ht⟩ := ev_exists.mp (.of_forall (rephase h.hall.periodic h.pos (z 0)))
  obtain ⟨p, hp, np⟩ := (isCompact_Icc.prod (isCompact_rad_le (n := 3) _)).exists_near
    (x := (t, sp z)) (ht.left.and hz)
  have np' := np.map ((h.hall.profile.cd.continuous.comp
    (txCLE 3).continuous).tendsto p)
  change Near (𝓝 (v.uncurry (tx p.1 p.2))) (v.uncurry (tx t (sp z))) at np'
  simp only [uncurry_tx] at np'
  have np'' : Near (𝓝 (v p.1 p.2)) (v.uncurry z) :=
    np'.congr (ht.right.mono (fun e => congrFun e (sp z)))
  refine ⟨_, h.hall.good _ _ hp.2, np''.trans_dist ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hp
  filter_upwards [h.near (δ/2) (half_pos hp)] with _ e
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  exact ((norm_le_jnorm ..).trans (e z)).trans_lt (half_lt_self hp)

lemma pulse : ∃ M : ℝ, ∀ t, ‖d.pulse t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := P)).exists_bound_of_continuousOn
    h.damp.cp.continuous.continuousOn
  refine ⟨M, fun t => ?_⟩
  obtain ⟨a, ha, e⟩ := rephase h.damp.pp h.pos t
  rw [← e]
  exact hM a ha

/-! ### The detuning residual -/

abbrev rate (k : ℝ) (j : ℕ) : ℝ := k ^ (-(j:ℝ))

lemma residual [He.DampAPI] (hz : In z) :
    ‖(s.shrink.F u).uncurry z‖ ≲[base] rate k j ^ 16 := by
  let t : Hy ℝ := z 0
  let n := 16*j+6
  obtain ⟨a, ba, pa, ea⟩ := slice_bound (g := u t) (n := n)
    (fun _ => slice_ground (h.jet _ (by unfold n; omega)))
  obtain ⟨b, bb, pb, eb⟩ := slice_bound (g := u.dt t) (n := n)
    (fun _ => slice_ground (h.dt _ (by unfold n; omega)))
  obtain ⟨C, _, hC⟩ := (h.damp.est h.pos (d.real (I := SymIx))).local_decay n
    (by have := h.big; unfold n; omega)
  obtain ⟨M, hM⟩ := h.pulse
  suffices q : Ev (‖(s.shrink.F u).uncurry z‖ ≤ M * (C * rate k j ^ 16 * (a+b))) by
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) q).trans
      (by ugrow [Budget.Bound.const (b := base) M, Budget.Bound.const (b := base) C, ba, bb])
  filter_upwards [ea, eb, pa, pb, h.sol, h.freq, h.per, hz] with i ea eb pa pb he hk per hz
  have eq := eq_neg_of_add_eq_zero_left (he t _ hz)
  change (s.shrink.F u).uncurry z = -(d.pulse t • d.step k (u t, u.dt t) (sp z)) at eq
  have pt (t) := per t (mem_univ _)
  have pdt : Micro.TPer (u.dt t) := fun x m =>
    congrArg (fun f => deriv f t) (funext fun y => pt y x m)
  have er : rate k j ^ 16 = k ^ (6-(n:ℝ)) := by
    rw [rate, ← Real.rpow_mul_natCast (by positivity : 0 ≤ k)]
    congr 1
    unfold n
    push_cast
    ring
  rw [eq, norm_neg, norm_smul, er]
  refine mul_le_mul (hM t) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hM t))
  refine hC k hk (pt t) pdt (ea.1.of_le ?_) eb.1.continuous (add_nonneg pa pb)
    (fun x _ => ⟨ea.1.contDiffAt, (ea.2 x).trans (le_add_of_nonneg_right pb)⟩)
    (fun x _ => ⟨eb.1.contDiffAt, (eb.2 x).trans (le_add_of_nonneg_left pa)⟩) _
  exact_mod_cast show 1 ≤ n by unfold n; omega

section

variable [KickAPI]

lemma env (n : ℕ) (z : Hy (V 4)) :
    JetAt base n 1 (s.shrink.env u).uncurry z := by
  obtain ⟨δ, hδ, M, _, e⟩ := KickAPI.env h.hall le_rfl h.smooth h.one n
  refine .of_bound (.const M) ?_
  filter_upwards [h.profile, h.near δ hδ] with _ p q
  have c : Profile n (s.shrink.env u) :=
    (h.shape.of_le le_top).env _ _
  exact ⟨by exact_mod_cast c.cd.contDiffAt (x := z), e _ p q z⟩

lemma bounded_F (hz : In z) :
    JetAt base (2*j) 1 (s.shrink.F u).uncurry z := by
  have q : JetAt base (2*j) 1 u.j2.uncurry z := by
    simp only [uncurry_j2]
    exact jet2 (h.jet _ (by omega))
  have g := (h.env _ _).prodMk q
  obtain ⟨a, ha⟩ := limit g.val
  obtain ⟨v, hv, nv⟩ := h.limit_good hz
  have e : a.2.1.1 = v := ha.snd.fst.fst.unique nv
  exact post (g := Reduced.form.resid) g ha
    (Reduced.form_resid_cd contDiffAt_id (e.symm ▸ hv))

lemma bounded_C (hz : In z) :
    JetAt base (2*j) 1 (s.shrink.C u).uncurry z := by
  have q : JetAt base (2*j) 1 u.j1.uncurry z := by
    simp only [uncurry_j1]
    exact jet1 (h.jet _ (by omega))
  have g := (h.env _ _).prodMk q
  obtain ⟨a, ha⟩ := limit g.val
  obtain ⟨v, hv, nv⟩ := h.limit_good hz
  have e : a.2.1 = v := ha.snd.fst.unique nv
  exact post (g := Reduced.C) g ha
    (Reduced.C_cd contDiffAt_id (e.symm ▸ hv))

variable [He.DampAPI]

lemma residual_jet (hz : In z) :
    JetAt base 201 (rate k j ^ 8) (s.shrink.F u).uncurry z := by
  refine half (cone hz) ?_ (fun _ => h.bounded_F) (by have := h.big; omega)
  simp only [← pow_mul]
  exact fun _ => h.residual

/-! ### Kick and correction -/

lemma constraint :
    ∃ r : Hy ℝ, r ≲[base] rate k j ^ 8 ∧ Ev (0 ≤ r) ∧
      Ev (∀ t x, x ∈ ki → ‖s.shrink.C u t x‖ ≤ r) := by
  obtain ⟨c, b, p, hc⟩ := jetAt_uniform base (fun z => sp z ∈ ki) (fun _ => 201)
    (fun _ => rate k j ^ 8) (fun _ => (s.shrink.F u).uncurry) (fun z => z)
    (fun _ => h.residual_jet)
  obtain ⟨δ, hδ, M, hM, kick⟩ := KickAPI.stationary h.valid h.hall h.armor le_rfl h.smooth h.one
  refine ⟨M * (c * |rate k j ^ 8|), by ugrow [Budget.Bound.const (b := base) M, b],
    p.mono (fun _ => by positivity), ?_⟩
  filter_upwards [h.profile, h.near δ hδ, p, hc] with _ hu hδ hp hc
  exact kick u hu hδ _ (by positivity) (fun z hz => (hc z hz).2)

lemma constraint_jet (hz : In z) :
    JetAt base 1 (rate k j ^ 4) (s.shrink.C u).uncurry z := by
  refine half (cone hz) ?_ (fun _ => h.bounded_C) (by have := h.big; omega)
  simp only [← pow_mul]
  obtain ⟨r, b, _, hc⟩ := h.constraint
  intro x hx
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) b
  filter_upwards [hx, hc] with i hx hc
  exact hc _ _ hx

lemma correction_local (hz : In z) :
    ‖(s.shrink.localB u (s.shrink.C u)).uncurry z‖ ≲[base] rate k j ^ 4 := by
  have q : JetAt base 0 (rate k j ^ 4) (s.shrink.C u).j1.uncurry z := by
    simp only [uncurry_j1]
    exact jet1 (h.constraint_jet hz)
  obtain ⟨v, hv, nv⟩ := h.limit_good hz
  have e := h.env 0 z
  obtain ⟨a, ha⟩ := limit e.val
  have b := post (g := Reduced.B) (e.prodMk (h.jet _ (Nat.zero_le _)))
    (ha.prodMk nv) (Reduced.B_cd contDiffAt_id hv)
  have g := (b.clm_apply q (.const 0)).val
  simp only [one_mul] at g
  exact g

end

lemma wire {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Ground E}
    (hw : Profile ⊤ w) (hp : Function.Periodic w P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, x ∈ ki → ‖w t x‖ ≤ C := by
  have compact : IsCompact (Icc 0 P ×ˢ ki) := isCompact_Icc.prod (isCompact_rad_le _)
  obtain ⟨C, b⟩ := compact.exists_bound_of_continuousOn
    ((hw.cd.continuous.comp (txCLE 3).continuous).continuousOn)
  refine ⟨max C 0, le_max_right .., fun t x hx => ?_⟩
  obtain ⟨a, ha, e⟩ := rephase hp h.pos t
  have q : ‖w.uncurry (tx a x)‖ ≤ C := b (a, x) ⟨ha, hx⟩
  rw [uncurry_tx, e] at q
  exact q.trans (le_max_left ..)

lemma slot :
    ∃ M : ℝ, ∀ r : ℝ, 0 ≤ r → ∀ w, (∀ t x, x ∈ ki → ‖w t x‖ ≤ r) →
      ∀ t x, x ∈ ki → ‖push s.span s.nc s.sendC (s.readC w) t x‖ ≤ M * r := by
  have p := h.hall.setup.periodic
  have spn := p.span_pos
  choose A pa ba using fun i => h.wire (h.smooth.recvC i) (p.recvC i)
  choose B pb bb using fun i => h.wire (h.smooth.sendC i) (p.sendC i)
  refine ⟨∑ i ∈ Finset.range s.nc, 4 * A i * (s.span/2) * B i, fun r pr w hw t x hx => ?_⟩
  rw [push, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have pa := pa i
  rw [norm_smul, show _ * r = 4 * A i * r * (s.span/2) * B i from
    show 4 * A i * (s.span/2) * B i * r = _ by ring]
  refine mul_le_mul ?_ (bb i t x hx) (norm_nonneg _) (by positivity)
  refine sample_bound spn (fun l _ y hy => ?_)
  by_cases e : s.recvC i l y = 0
  · rw [e, zero_dotProduct, norm_zero]
    positivity
  have fp : tx l y ∈ footprint (s.recvC i) := by
    refine ⟨subset_tsupport _ ?_, by simpa using hy⟩
    simpa using e
  have q : rad (sp (tx l y)) < 0.120 :=
    h.hall.setup.supp (.inl (s.recvC_subset i fp))
  rw [sp_tx] at q
  have ky : y ∈ ki := q.le.trans (by norm_num)
  refine (norm_dotProduct_le ..).trans ?_
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ba i l y ky) (by norm_num))
    (hw l y ky) (norm_nonneg _) (by positivity)

lemma rate_pos : Ev (0 < rate k j) :=
  h.freq.mono (fun _ => Real.rpow_pos_of_pos (by positivity) _)

lemma rate_le_one : Ev (rate k j ≤ 1) :=
  h.freq.mono (fun hk => Real.rpow_le_one_of_one_le_of_nonpos hk
    (neg_nonpos.mpr (by positivity)))

lemma rate_weaken : rate k j ^ 8 ≲[base] rate k j ^ 4 := by
  refine .of_le (h.rate_pos.mono (fun _ => by positivity)) ?_
  filter_upwards [h.rate_pos, h.rate_le_one] with i hp hl
  exact pow_le_pow_of_le_one hp.le hl (by decide)

section

variable [KickAPI] [He.DampAPI]

lemma correction (hz : In z) :
    ‖(s.shrink.B u (s.shrink.C u)).uncurry z‖ ≲[base] rate k j ^ 4 := by
  obtain ⟨r, b, p, hc⟩ := h.constraint
  obtain ⟨M, e⟩ := h.slot
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((h.correction_local hz).add (y := M * r)
      (Budget.Bound.trans (by ugrow [Budget.Bound.const (b := base) M, b]) h.rate_weaken))
  filter_upwards [hz, hc, p] with _ hz hc p
  exact (norm_add_le ..).trans (add_le_add le_rfl (e _ p _ hc _ _ hz))

def mv : Matrix SymIx SymIx ℝ →L[ℝ] G →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))

abbrev metric (u : Ground G) (x : V 4) :=
  Reduced.phys (seam .i x) (u.uncurry x)

abbrev stress (u : Ground G) := fun x => ein 0 (WJ.j2 (metric u) x)

variable [WardAPI]

lemma ein_small (hz : In z) : ‖stress u z‖ ≲[base] rate k j ^ 4 := by
  obtain ⟨v, hv, nv⟩ := h.limit_good hz
  have q : JetAt base 201 1 (fun x => Reduced.normE (u.uncurry x)) z :=
    post (h.jet _ (by have := h.big; omega)) nv (Reduced.normE_cd contDiffAt_id hv)
  have f := (q.bilinear mv (h.residual_jet hz) (.const _)).val
  simp only [one_mul] at f
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((f.trans h.rate_weaken).add (h.correction hz))
  filter_upwards [h.cd (n := 3) (by omega), h.good, hz] with _ cd g hz
  have d : s.shrink.Desk .i u z :=
    ⟨h.shape.of_le le_top, rfl, by exact_mod_cast cd.contDiffAt (x := z), g z hz⟩
  have e := d.tint.ward_zero h.hall.setup.no_alloc
  change _ = stress u z + _ at e
  rw [← sub_eq_iff_eq_add.mpr e]
  exact norm_sub_le ..

end

/-! ### Geometric error -/

omit h in
lemma det {u : G} (hu : Reduced.Good u) (r : ℝ) :
    (mat (Reduced.phys r u)).det ≠ 0 := by
  rw [Reduced.phys, map_smul, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') hu.det_ne

variable {p : V 4}

lemma metric_jet (hz : In z) (nz : Near (𝓝 p) z) :
    JetAt base (2*j+2) 1 (metric u) z ∧
      ∃ a, (mat a).det ≠ 0 ∧ Near (𝓝 a) (metric u z) := by
  obtain ⟨v, hv, nv⟩ := h.limit_good hz
  have ne := nz.map ((seam_cd .i (n := 0)).continuousAt.tendsto)
  have jet := (JetAt.of_near (seam_cd .i) nz).prodMk (h.jet z (n := 2*j+2) (by omega))
  have cd := Reduced.phys_cd (x := (seam .i p, v)) (n := ↑(2*j+2 : ℕ))
    contDiffAt_id.fst contDiffAt_id.snd
  exact ⟨post jet (ne.prodMk nv) cd, _, det hv _, (ne.prodMk nv).map cd.continuousAt.tendsto⟩

lemma ein_jet (hz : In z) (nz : Near (𝓝 p) z) :
    JetAt base (2*j) 1 (stress u) z := by
  obtain ⟨jet, v, hv, nv⟩ := h.metric_jet hz nz
  obtain ⟨a, ha⟩ := limit (jet2 jet).val
  have e : a.1.1 = v := ha.fst.fst.unique nv
  exact post (jet2 jet) ha (ein_cd contDiffAt_const contDiffAt_id (e.symm ▸ hv))

variable [KickAPI] [He.DampAPI] [WardAPI]

lemma ein_mid (hp : rad (sp p) < 0.133) (nz : Near (𝓝 p) z) :
    JetAt base j (rate k j ^ 2) (stress u) z := by
  have ni {x : Hy (V 4)} (nx : Near (𝓝 p) x) : In x :=
    (nx.map ((continuous_rad.comp continuous_sp).tendsto p)).ev (ge_mem_nhds hp)
  have cone : InterpCone base (fun x => Near (𝓝 p) x) z 1 := by
    refine InterpCone.halo.mono (fun x hx => nz.trans_dist ?_)
    exact (near_zero_iff.mpr (Budget.strict_base.mp hx)).congr
      (.of_forall (by intro; rw [dist_comm, dist_eq_norm]))
  refine half cone (fun x nx => ?_) (fun _ nx => h.ein_jet (ni nx) nx) (by omega)
  simp only [← pow_mul]
  exact h.ein_small (ni nx)

variable [GeometryAPI] [CurvatureAPI]

lemma ricci (hp : rad (sp p) < 0.133) (nz : Near (𝓝 p) z) :
    JetAt base j (rate k j ^ 2) (Coord.ricci (fun y => mat (metric u y))) z := by
  have hz : Ev (rad (sp z) < 0.133) :=
    (nz.map ((continuous_rad.comp continuous_sp).tendsto p)).ev (gt_mem_nhds hp)
  obtain ⟨jet, v, hv, nv⟩ := h.metric_jet (hz.mono le_of_lt) nz
  have iv := post jet nv ((dewitt_cd contDiffAt_id hv).matrix_inv (dewitt_det hv))
  have w := (h.ein_mid hp nz).const_smul (.const (2:ℝ)⁻¹)
  have q := ((iv.of_le (j := j) (.of_forall (by intro; omega))).bilinear mv w (.const _)).map mat
  simp only [one_mul] at q
  refine q.congr ?_
  filter_upwards [h.good, hz, h.cd (n := 2) (by omega)] with _ g hz c
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (ge_mem_nhds hz)] with y hy
  have cd : ContDiffAt ℝ 2 (metric u) y :=
    Reduced.phys_cd (seam_cd _) (by exact_mod_cast c.contDiffAt (x := y))
  have d := det (g y hy) (seam .i y)
  change _ = mat (((dewitt (metric u y))⁻¹).mulVec ((2:ℝ)⁻¹ • ein 0 (WJ.j2 (metric u) y)))
  rw [ein_ricci cd d, zero_smul, sub_zero, inv_smul_smul₀ (by norm_num),
    inv_mv (dewitt_det d), mat_ten_of_isSymm (mat_isMetricAt cd d).isSymm_ricci]

end Air

/-! ## Working along a channel -/

open Cal

section

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stage] [Gear.Climate]
  {e : Env} {s : Console e.θ} {a : Req} {L : Filter (Console e.θ × Req)}
  {x : Hy (Console e.θ × Req)} {j : ℕ}

lemma air (h : Transmission e s a L) (hj : 500000 ≤ j)
    (hj' : 16*j+111 ≤ e.θ.S) (hx : Near L x) (hk : Ev (1 ≤ x.1.k)) :
    Air e.θ s.setup s.P s.damp s.u x.1.k x.1.u j := by
  have L := h.base.golden
  obtain ⟨c, cs⟩ := L.iso
  have setup := L.studio.setup
  have ht := hx.ev h.live
  obtain ⟨r, er, br⟩ := (h.close hx).near.image
  have es : Ev (Iso (e.θ.S-100) univ (x.1.u - s.u) r) := er.mono fun e => e.1
  have sb : Near (𝓝 (0:ℝ)) r := by
    have : r ≺[base] 1 := by ugrow [br]
    exact near_zero_iff.mpr (Budget.strict_base.mp this)
  refine
    { valid := L.valid
      hall := ⟨setup.of_le le_top, ⟨?_, fun t => L.per t (mem_univ _)⟩, L.period,
        L.studio.good, L.studio.out⟩
      shape := setup.shape
      smooth := setup.smooth
      armor := h.base.duet.shielded.west
      one := L.one
      damp := L.studio.damp
      big := hj
      freq := hk
      sol := ?_
      good := ht.mono fun t _ hz => t.golden.studio.good _ _ hz
      per := ht.mono fun t => t.golden.per
      jets := ?_
      near := ?_ }
  · refine contDiff_iff_contDiffAt.mpr (fun z => ?_)
    exact_mod_cast (Iso_class (k := 4000000) (Iso_of_le cs (by omega))
      isOpen_univ).at (z := z) (mem_univ _)
  · filter_upwards [ht, hx.ev h.fixed] with _ t f y z hz
    rw [← L.shrink, ← f.scene, ← f.damp]
    exact t.golden.eqn y hz
  · intro z
    refine .of_bound (.const (1+c)) ?_
    filter_upwards [es, sb.ev (ge_mem_nhds zero_lt_one)] with _ es b
    have plus := Iso_valid.add es cs
    rw [sub_add_cancel] at plus
    have high := Iso_of_le (k' := 16*j+10+1) plus (by omega)
    exact ⟨(Iso_class high isOpen_univ).at (mem_univ _), (Iso_jnorm high isOpen_univ
      (mem_univ _)).trans (add_le_add_left b _)⟩
  · intro δ p
    filter_upwards [es, sb.ev (ge_mem_nhds p)] with _ es b z
    exact (Iso_jnorm (k := 500000) (Iso_of_le es (by omega)) isOpen_univ
      (mem_univ _)).trans b

variable [KickAPI] [He.DampAPI] [WardAPI] [GeometryAPI] [CurvatureAPI]

lemma estimate (h : Transmission e s a L) (hj : 500000 ≤ j)
    (hj' : 16*j+111 ≤ e.θ.S) (P : ℝ) :
    ∀ᶠ x in L, 0 < x.2.h → ∀ z : V 4, rad (sp z) < 0.130 ∧ z 0 ∈ Ioo 0 P →
      jnorm (j-2) (Coord.ricci (Hb.physical x.1.site.shell.i)) z ≤
        x.2.h ^ (Param.bStar * j) := by
  have := h.cg
  refine eventually_iff_near.mpr (fun x hx => ev_imp.mpr (fun hp =>
    ev_forall.mpr (fun z => ev_imp.mpr (fun hz => ?_))))
  have ht := hx.ev h.live
  have hk : Ev (1 ≤ x.1.k) := by
    filter_upwards [ht, hp] with _ t p
    refine t.golden.studio.freq.resolve_left ?_
    rw [t.k]
    exact (Real.rpow_pos_of_pos p _).ne'
  have g := air h hj hj' hx hk
  have compact : IsCompact (Icc 0 P ×ˢ {y : V 3 | rad y ≤ 0.130}) :=
    isCompact_Icc.prod (isCompact_rad_le _)
  obtain ⟨⟨l, b⟩, ⟨_, hb⟩, np⟩ := compact.exists_near (x := (z 0, sp z))
    (hz.mono fun hz => ⟨⟨hz.2.1.le, hz.2.2.le⟩, hz.1.le⟩)
  have np' : Near (𝓝 (tx l b)) z :=
    (np.map ((txCLE 3).continuous.tendsto _)).congr (.of_forall (tx_sp z))
  have hb : rad (sp (tx l b)) < 0.133 := by rw [sp_tx]; exact lt_of_le_of_lt hb (by norm_num)
  have jet : JetAt base (j-2) (Air.rate x.1.k j ^ 2)
      (Coord.ricci (Hb.physical x.1.site.shell.i)) z := by
    refine ((g.ricci hb np').of_le (.of_forall (Nat.sub_le ..))).congr ?_
    filter_upwards [ht, hz] with _ t hz
    have eq : Hb.physical x.1.site.shell.i =ᶠ[𝓝 z] (fun y => mat (Air.metric x.1.u y)) := by
      filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
        (ge_mem_nhds (hz.1.trans (by norm_num : (0.130:ℝ) < 0.133)))] with y hy
      rw [Hb.physical, Shell.i, t.duet.story.mantle.i _ hy, Air.metric, Reduced.phys,
        Reduced.decode, map_smul, smul_smul, ← Real.exp_add, Reduced.theta]
      simp [seam, Cyl.scaleLog, Cyl.Ch.sgn]
    exact eq.eventuallyEq_nhds.mono (fun _ => Coord.ricci_congr)
  have fq := (h.close hx).near.freq
  simp only [h.tuned.off, inv_zero, sub_zero] at fq
  have rf : Ev (Air.rate x.1.k j ≤ x.1.k⁻¹) := by
    filter_upwards [hk] with _ hk
    rw [Air.rate, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hk (neg_le_neg (by exact_mod_cast (show 1 ≤ j by omega)))
  have little : jnorm (j-2) (Coord.ricci (Hb.physical x.1.site.shell.i)) z ≺₀[base]
      Air.rate x.1.k j := by
    ugrow [Budget.little_base.mpr fq, jet.bound, g.rate_pos, rf]
  filter_upwards [Budget.little_base.mp little zero_lt_one, g.rate_pos, ht, hp] with _ le p t hp
  rw [one_mul, abs_of_pos p, Air.rate, t.k, ← Real.rpow_mul hp.le, neg_mul_neg] at le
  exact (le_abs_self _).trans le

end

end Stab.BladeEstimate
end

section
namespace CPU
open scoped Ultra.UPar

open Stab Code Param Ultra Cal
open scoped Matrix.Norms.Elementwise

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stage] [Gear.Climate]
  [Bench] [Scope] [Venue] [Display] [CoreSeed] [Stock] [Channel]
  [Device] [Program] [Built] [DeviceOK]
  [Ha.KickAPI] [He.DampAPI] [Ha.WardAPI] [EAlg.GeometryAPI] [CurvatureAPI]
  [ChannelOK] [TransmissionChannel]

public theorem bladeRicci : BladeRicci where
  estimate {_} {t} ht z hz := by
    let p (j : ℕ) (P : ℝ) (x : Station × Req) :=
      0 < x.2.h → ∀ z : V 4, rad (sp z) < 0.130 ∧ z 0 ∈ Set.Ioo 0 P →
        jnorm (j-2) (Coord.ricci (Hb.physical (Venue.site x.1).shell.i)) z ≤
          x.2.h ^ (bStar * j)
    have sj : Std YY J := by upar
    have e := (ChannelOK.current_near ht.tiny).ev (sj.map₂ std_cal_P p)
      (by
        have hi : Ev (500000 ≤ J) := by upar
        have hi' : Ev (16*J+111 ≤ S) := by upar
        filter_upwards [TransmissionChannel.now, hi, hi'] with _ h i i'
        exact BladeEstimate.estimate h i i' cal.P)
    refine .trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
      (((ht.h_rpow (a := bStar * J) (by upar)).1.mono level_le_sub).trans
        (ht.ok.rpow_le (by upar)))
    filter_upwards [e, ht.h_pos, hz] with _ h hp hz using h hp _ hz

end CPU
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.bladeRicci

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
