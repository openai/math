module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.OpticTests
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.OpticShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Boost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Weak.Adapter

open scoped Names

open_stabilization_methods

/-!
Pass the physical weak-placement tests into the shrinking chamber.
Here only chamber-contained ray segments are needed. In this region
the horizontal slices agree, so the momentum-kick statement passes
directly. We account also for rays far in pulse units, and for clearance
through echoes.
-/

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Weak

open SmoothBranching.Bichar SmoothBranching.Ultra Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Extensions

open SmoothBranching.Cyl

section Analysis
variable {J : ℕ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma halo {f : Hy (E → F)} {g : E → F} {z : E}
    (h : ∀ x : Hy E, Near (𝓝 z) x → TendsJet J uf @f @x g z) :
    TendsCAt J uf @f g z :=
  .of_near_jet (h z (.const z)).cd fun _ hx =>
    ⟨(h _ hx).eventually_cd, fun _ hk => (h _ hx).iter _ (Nat.cast_le.mp hk)⟩

lemma halo' {f : Hy (E → F)} {g : E → F} {z : E}
    (h : ∀ x : Hy E, Near (𝓝 z) x →
      TendsJet J uf (fun _ y => f (x + y)) (fun _ => 0) (fun y => g (z + y)) 0) :
    TendsCAt J uf @f g z := by
  refine halo fun x hx => ?_
  have hi := (TendsJet.id (n := J) hx).sub (TendsJet.const hx)
  simpa only [add_sub_cancel] using hi.andThen ((h _ hx).congr_point
    (.of_forall fun _ => (sub_self _).symm) (sub_self _).symm)

lemma jnorm_zero {f : Hy (E → F)} {x : Hy E} {z : E} {ε b : Hy ℝ}
    (hp : Ev (0 < ε)) (hb : Near (𝓝 0) b)
    (hc : Ev (ContDiffAt ℝ J f x)) (hj : Ev (jnorm J f x ≤ ε * b)) :
    TendsJet J uf (fun _ y => ε⁻¹ • f y) @x (fun _ => 0) z := by
  refine ⟨contDiffAt_const, hc.mono (fun h => h.const_smul _), fun k hk => ?_⟩
  erw [iteratedFDeriv_zero]
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hp, hc, hj] with i hp hc hj
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (Nat.cast_le.mpr hk)), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp]
  exact jnorm_le_iff.mp hj k hk

lemma plus_scaled {f g : Hy (E → F)} {g₀ : E → F} {x : Hy E} {z : E} {ε b : Hy ℝ}
    (hp : Ev (0 < ε)) (hb : Near (𝓝 0) b)
    (ht : TendsJet J uf @g @x g₀ z) (hc : Ev (ContDiffAt ℝ J f x))
    (hj : Ev (jnorm J (fun y => f y - ε • g y) x ≤ ε * b)) :
    TendsJet J uf (fun _ y => ε⁻¹ • f y) @x g₀ z := by
  refine ((jnorm_zero hp hb ?_ hj).add ht).congr ?_ (Eventually.of_forall fun _ => zero_add _)
  · filter_upwards [hc, ht.eventually_cd] with i hc hg using hc.sub (hg.const_smul _)
  · filter_upwards [hp] with i hp
    filter_upwards with y
    rw [smul_sub, inv_smul_smul₀ hp.ne', sub_add_cancel]

lemma le_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top

lemma zoom [CompleteSpace F] {f : E → F} {x₀ : E} {x : Hy E} {ε : Hy ℝ}
    (hf : ContDiffAt ℝ ∞ f x₀) (hx : Near (𝓝 x₀) x)
    (hs : Near (𝓝 0) ε) (hp : Ev (0 < ε)) (z : E) :
    TendsCAt J uf (fun _ => inc ε f x) (fderiv ℝ f x₀) z := by
  have h : TendsCAt J uf (fun _ y => x + ε • y) (fun _ => x₀) z := by
    simpa only [zero_smul, add_zero] using
      (tendsCAt_const hx).add ((tendsCAt_const hs).smul (tendsCAt_id (n := (J : ℕ∞ω)) (x := z)))
  refine (tendsCAt_const hx).smul_sub_post h (d := fun y => y) ?_ hf.tendsCAt ?_ (by simp)
  · refine tendsCAt_id.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually hp] with y hp
    rw [add_sub_cancel_left, inv_smul_smul₀ hp.ne']
  · rw [← Nat.cast_add_one]
    exact le_inf _

end Analysis

section Profile

def slice (v : Vertex) : V 3 →L[ℝ] V 4 :=
  ({ toFun := fun y => v.into (tx 0 y)
     map_add' := fun y z => by rw [← Vertex.into_add, ← tx_add, add_zero]
     map_smul' := fun r y => by
       simp only [RingHom.id_apply]; rw [← Vertex.into_smul, ← tx_smul, mul_zero] } :
    V 3 →ₗ[ℝ] V 4).toContinuousLinearMap

variable {v₀ : Vertex} {v : Hy Vertex} {g : Met} {n₀ : V 3} {n : Hy (V 3)} {J : ℕ}

lemma slice_near {y₀ : V 3} {y : Hy (V 3)}
    (hs : Seat g v₀) (hv : Near (𝓝 v₀) v) (hy : Near (𝓝 y₀) y) :
    Near (𝓝 (slice v₀ y₀)) (slice v y) :=
  Vertex.tendsto_into hv ((txCLE 3).continuous.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds hy)) hs.det_ne hs.pos.ne'

def transverse (n : V 3) (z : V 4) := sp z - z 0 • n

lemma transverse_slice {y : V 3} (hs : Seat g v₀) (hn : rad n₀ = 1) (hy : y ≠ 0) :
    transverse n₀ (slice v₀ y) ≠ 0 := by
  intro h
  have hb := hs.sliced.sliceIncl_posDef.bil_pos hy
  rw [bil_pull, sliceIncl_mulVec] at hb
  have z : bil (eta 4) (slice v₀ y) (slice v₀ y) = 0 := by
    rw [bil_eta, sub_eq_zero.mp h, smul_dotProduct, dotProduct_smul,
      ← rad_sq, hn, one_pow, smul_eq_mul, smul_eq_mul, mul_one, neg_add_cancel]
  apply z.not_gt
  change 0 < bil (eta 4) (v₀.into _) (v₀.into _)
  rw [Vertex.into, bil_smul_smul, ← hs.pull, bil_pull, mulVec_inv_mulVec₀ hs.det_ne]
  exact mul_pos (pow_pos (inv_pos.mpr hs.pos) _) hb

lemma linear_jet {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₀ : V d →L[ℝ] E} {L : Hy (V d →L[ℝ] E)} (h : ∀ y, Near (𝓝 (L₀ y)) (L y)) :
    TendsJet J uf (fun _ => L) (fun _ => 0) L₀ 0 := by
  have g : TendsJet J uf (fun _ (y : V d) => ∑ i, y i • L (Pi.single i 1))
      (fun _ => 0) (fun y => ∑ i, y i • L₀ (Pi.single i 1)) 0 :=
    TendsJet.sum fun i _ =>
      ((TendsJet.id tendsto_const_nhds).apply i).smul (TendsJet.const (h _))
  simpa only [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one, ← map_sum,
    Finset.univ_sum_single] using g

lemma transverse_escape {x : Hy (V 3)}
    (hs : Seat g v₀) (hv : Near (𝓝 v₀) v) (hu : rad n₀ = 1)
    (hn : Near (𝓝 n₀) n) (hx : Near atTop ‖x‖) :
    Near atTop ‖transverse n (slice v x)‖ := by
  let y : Hy (V 3) := ‖x‖⁻¹ • x
  have hp := hx.ev (eventually_gt_atTop 0)
  have hy : Ev (‖y‖ = 1) := by
    filter_upwards [hp] with i hi
    simp [y, norm_smul, hi.ne']
  obtain ⟨p, hp'⟩ := exists_near_of_norm_le (hy.mono fun h => h.le)
  have np := hp'.norm.eq_of_const hy
  have vpos := norm_pos_iff.mpr (transverse_slice hs hu
    (norm_pos_iff.mp (np.symm ▸ zero_lt_one)))
  have b := slice_near hs hv hp'
  have h : Near (𝓝 (transverse n₀ (slice v₀ p))) (transverse n (slice v y)) :=
    (b.map_nhds (spCLM 3).continuous.continuousAt).sub ((b.apply 0).smul hn)
  refine Near.congr (hx.tendsto.atTop_mul_pos vpos h.norm) ?_
  filter_upwards [hp] with i hi
  rw [← abs_of_pos hi, ← Real.norm_eq_abs, ← norm_smul]
  simp only [y, transverse, map_smul, sp_smul, Pi.smul_apply, smul_eq_mul,
    mul_smul, ← smul_sub, smul_inv_smul₀ hi.ne']

def df (v : Vertex) (φ : V 4 → ℝ) (a : Option (V 3)) (z : V 4) : V 4 →L[ℝ] ℝ :=
  match a with
  | some x => fderiv ℝ φ (slice v x + z)
  | none => 0

variable [Profile.PotentialTheory] {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
  {p : X → Profile} {K : Set X} {x₀ : X} {x : Hy X} {b : Hy (V 3)} {a : Option (V 3)}

lemma df_jet (hp : Profile.Family p K) (hk : IsCompact K)
    (h₀ : x₀ ∈ K) (hx : Near (𝓝[K] x₀) x)
    (hs : Seat g v₀) (hv : Near (𝓝 v₀) v)
    (hu : rad n₀ = 1) (hn : Near (𝓝 n₀) n) (he : Ev (rad n = 1))
    (ha : Offset b a) :
    TendsJet J uf (fun _ => df v ((p x).phi n) (some b)) (fun _ => 0)
      (df v₀ ((p x₀).phi n₀) a) 0 := by
  cases a with
  | some c =>
    have t := (hp.tends_phi h₀ hu (slice v₀ c)).reindex
      (hx.prod_filter (hn.within (s := {m | rad m = 1}) he))
    exact ((t.fderiv_right (m := J) (by rw [← Nat.cast_add_one]; exact le_inf _)).tendsJet
      (slice_near hs hv ha)).centered
  | none =>
    suffices TendsJet J uf (fun _ => fderiv ℝ ((p x).phi n)) (fun _ => slice v b) 0 0
      from this.centered
    refine ⟨contDiffAt_const, ?_, fun k _ => ?_⟩
    · filter_upwards [hx.mem_of_within, he] with i hi ngi
      exact ((hp.good _ hi).cd_phi ngi).contDiffAt.fderiv_right
        (by rw [← Nat.cast_add_one]; exact le_inf _)
    rw [iteratedFDeriv_zero, Pi.zero_apply]
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    obtain ⟨R, hR⟩ := hp.decay_phi hk k (half_pos hε)
    filter_upwards [hx.mem_of_within, he,
      near_atTop.mp (transverse_escape hs hv hu hn ha) R] with i hi ngi hri
    rw [dist_zero_right]
    exact (jnorm_le_iff.mp (hR _ hi _ ngi _ hri) k le_rfl).trans_lt (half_lt_self hε)

lemma impulse_apply (v : Vertex) {p : Profile} (hp : p.Good) {n : V 3} (hn : rad n = 1)
    (σ : Half) (μ : ℝ) (a : Option (V 3)) (y : V 3) (i : Fin 3) :
    impulse v p.phi σ μ n a y i = (-σ.sign * μ * v.L) •
      df v (p.phi n) a (slice v y) (slice v (Pi.single i 1)) := by
  cases a with
  | none => simp [impulse, df]
  | some c =>
    change (_ : ℝ) • fderiv ℝ ((p.phi n) ∘ slice v) (c + y) (Pi.single i 1) = _
    rw [fderiv_comp _ ((hp.cd_phi hn).differentiable (by simp) _)
      (slice v).differentiableAt, ContinuousLinearMap.fderiv, map_add]
    rfl

/-- Profile impulse jet at a recentered offset, escape included. -/
lemma impulse_jet (hp : Profile.Family p K) (hk : IsCompact K)
    (h₀ : x₀ ∈ K) (hx : Near (𝓝[K] x₀) x)
    (hs : Seat g v₀) (hv : Near (𝓝 v₀) v)
    (hu : rad n₀ = 1) (hn : Near (𝓝 n₀) n) (he : Ev (rad n = 1))
    (ha : Offset b a) {μ : Hy ℝ} {μ₀ : ℝ} (hm : Near (𝓝 μ₀) μ) (σ : Half) :
    TendsJet J uf (fun _ => impulse v (p x).phi σ μ n (some b)) (fun _ => 0)
      (impulse v₀ (p x₀).phi σ μ₀ n₀ a) 0 := by
  have sl := linear_jet (J := J) (fun y => slice_near hs hv (.const y))
  have d := sl.andThen ((df_jet hp hk h₀ hx hs hv hu hn he ha).congr_point
    (.of_forall fun _ => (map_zero _).symm) (map_zero _).symm)
  have f := ((Near.const (-σ.sign)).mul hm).mul (Vertex.tendsto_L hv)
  refine TendsJet.pi (fun i => ?_)
  have h := (TendsJet.const f).smul
    (d.clm_apply (TendsJet.const (slice_near hs hv (.const (Pi.single i 1)))))
  refine h.congr ?_ (Eventually.of_forall fun _ =>
    (impulse_apply _ (hp.good _ h₀) hu ..).symm)
  filter_upwards [hx.mem_of_within, he] with j hj nj
  exact Eventually.of_forall fun _ => (impulse_apply _ (hp.good _ hj) nj ..).symm

end Profile

section Coords

lemma in_inside {x : V 4} (hx : x ∈ tube) : x ∈ inside :=
  inside_117 ((show rad (sp x) < 0.112 from hx).le.trans (by norm_num))

lemma tube_open : IsOpen tube :=
  isOpen_Iio.preimage (continuous_rad.comp (spCLM 3).continuous)

lemma phys_pitch (v : Vertex) (hx : v.x ∈ tube) (hL : v.L ≠ 0)
    {μ : ℝ} {n : V 3} {e : Phase} (he : e.2 = μ • sp (v.k n)) :
    (resize (v.x 0) e).2 = (μ * v.L) • v.phys.pitch n := by
  rw [resize, he, Vertex.pitch, Vertex.sp_phys_k v (inside_frame (in_inside hx)),
    Vertex.phys]
  simp only [smul_smul, mul_inv_rev, Real.exp_neg, inv_inv,
    ← mul_assoc, mul_inv_cancel_right₀ hL]
  rw [mul_comm]

lemma grad_scale {f : V 3 → ℝ} (r : ℝ) (x : V 3)
    (h : DifferentiableAt ℝ f (r • x)) :
    grad (fun y => f (r • y)) x = r • grad f (r • x) := by
  have d := h.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at d
  funext i
  change fderiv ℝ (f ∘ fun y => r • y) x (Pi.single i 1) = _
  rw [d.fderiv]
  rfl

lemma phys_kick {P : Optic.Potentials} {d : Kit} {i : Lift} {v : Vertex}
    {n : V 3} (hp : Differentiable ℝ (P i.1 n))
    (hx : v.x ∈ tube) (hv : d.vertex i = v.phys) (ha : d.amp i.1 = 1)
    (μ ε : ℝ) (σ : Half) (e w : Phase) :
    Optic.kick P d i σ (μ * v.L) n (ε⁻¹ • ((resize (v.x 0) e).1 - sp (d.vertex i).x) + w.1) =
      Real.exp (v.x 0) • impulse v (P i.1) σ μ n (some (ε⁻¹ • (e.1 - sp v.x)))
        (resize (-(v.x 0)) w).1 := by
  have hc : Differentiable ℝ (onSeam v (P i.1) n) :=
    hp.comp (slice v).differentiable
  have eq : P i.1 n ∘ v.phys.plane = fun y =>
      onSeam v (P i.1) n (Real.exp (v.x 0) • y) := by
    funext y
    change P i.1 n (v.phys.into (tx 0 y)) = P i.1 n (slice v _)
    rw [map_smul, Vertex.phys_into_vertical v (inside_frame (in_inside hx))]
    rfl
  simp only [Optic.kick, ha, one_pow, mul_one, hv, eq]
  rw [grad_scale _ _ (hc _), impulse]
  simp only [resize, Vertex.phys, sp_ofI, neg_neg]
  rw [smul_comm, ← mul_assoc, smul_add, smul_comm _ ε⁻¹, ← smul_sub,
    smul_smul _ (Real.exp (-(v.x 0))), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

lemma resize_zero (s : ℝ) : resize s 0 = 0 := Prod.ext (smul_zero _) (smul_zero _)

lemma resize_smul (s r : ℝ) (e : Phase) : resize s (r • e) = r • resize s e :=
  Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)

lemma resize_add (s : ℝ) (e p : Phase) : resize s (e + p) = resize s e + resize s p :=
  Prod.ext (smul_add ..) (smul_add ..)

lemma resize_sub (s : ℝ) (e p : Phase) : resize s (e - p) = resize s e - resize s p :=
  Prod.ext (smul_sub ..) (smul_sub ..)

lemma resize_neg (s : ℝ) (e : Phase) : resize (-s) (resize s e) = e := by
  simp only [resize, neg_neg, smul_smul, ← Real.exp_add, add_neg_cancel, neg_add_cancel,
    Real.exp_zero, one_smul]

variable {J : ℕ} {f : Hy (Phase → Phase)} {f₀ : Phase → Phase}
  {s t : Hy ℝ} {s₀ t₀ : ℝ}

lemma resize_jet (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (h : TendsJet J uf @f (fun _ => 0) f₀ 0) :
    TendsJet J uf (fun _ y => resize t (f (resize s y))) (fun _ => 0)
      (fun y => resize t₀ (f₀ (resize s₀ y))) 0 := by
  have i : TendsJet J uf (fun _ => resize s) (fun _ => 0) (resize s₀) 0 :=
    ((TendsJet.const hs.tendsto.neg.rexp).smul (TendsJet.id tendsto_const_nhds).fst).prodMk
      ((TendsJet.const hs.tendsto.rexp).smul (TendsJet.id tendsto_const_nhds).snd)
  have j := i.andThen (h.congr_point (.of_forall fun _ => (resize_zero _).symm)
    (resize_zero _).symm)
  exact ((TendsJet.const ht.tendsto.neg.rexp).smul j.fst).prodMk
    ((TendsJet.const ht.tendsto.rexp).smul j.snd)

lemma resize_error {ε b : Hy ℝ} (hp : Ev (0 < ε)) (hb : Near (𝓝 0) b)
    (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (h : TendsJet J uf @f (fun _ => 0) f₀ 0)
    {a A : Hy (Phase → Phase)} (hc : Ev (ContDiffAt ℝ J A 0))
    (hj : Ev (jnorm J (fun y => A y - ε • resize t (f (resize (-s) y))) 0 ≤ ε * b))
    (he : Ev (∀ᶠ y in 𝓝 0, A (resize s y) = resize t (a y))) :
    TendsJet J uf (fun _ y => ε⁻¹ • a y) (fun _ => 0) f₀ 0 := by
  have hh := resize_jet hs ht.neg
    (plus_scaled hp hb (resize_jet hs.neg ht h) hc hj)
  simp only [resize_neg] at hh
  refine hh.congr ?_ .rfl
  filter_upwards [he] with i hi
  filter_upwards [hi] with y hy
  rw [hy, resize_smul, resize_neg]

end Coords

/-- Identification of placement slots (at amplitude one). -/
structure Matches {X : Type} (c : Cast X) (P : ℝ) (x : X) (d : Kit) : Prop where
  period : Cyl.shift d.period = P
  slots : d.slots = c.slots
  tiny : d.tiny = c.tiny
  vertex : ∀ i ∈ c.slots, d.v i = (c.v x i).phys
  profile : ∀ i ∈ c.slots, d.profile i = c.profile x i
  amp : ∀ i ∈ c.slots, d.amp i = 1

variable {X : Type}

lemma Matches.big {c : Cast X} {P x d} (h : Matches c P x d) {i : Lift} :
    d.big i ↔ i.1 ∈ c.big := by
  simp only [Kit.big, Kit.has, Cast.big, h.slots, h.tiny, Finset.mem_sdiff]

lemma big_slot {c : Cast X} {i : ℕ} (hi : i ∈ c.big) : i ∈ c.slots :=
  (Finset.mem_sdiff.mp hi).1

lemma Matches.site {c : Cast X} {P x d} (h : Matches c P x d) {i : Lift} (hi : d.big i) :
    (d.vertex i).x = ofI ((c.v x i.1).x + tx (-i.2 * P) 0) := by
  rw [Kit.vertex, h.vertex i.1 (big_slot (h.big.mp hi)), Vertex.scale]
  simpa only [place, Ch.sgn, ← h.period, neg_mul, one_mul, neg_neg, ← shift_mul,
    exp_shift, Vertex.phys] using (place_shift .i (c.v x i.1).x (-i.2 * P)).symm

variable [TopologicalSpace X]

/-- Input to the adapter.
`B` is the (expanding) comparison window. -/
structure Data (c : Cast X) (P : ℝ) (J : ℕ) (K : Set X) (g : X → Met)
    (ε b B : Hy ℝ) (d : Hy Kit) (G F : Hy Fabric) (x₀ : X) (x : Hy X) : Prop where
  compact : IsCompact K
  cast_ok : c.Good P g K
  period : 0 < P
  ord : 1 ≤ J
  base : x₀ ∈ K
  near : Near (𝓝[K] x₀) x
  pos : Ev (0 < ε)
  small : Near (𝓝 0) ε
  error : Near (𝓝 0) b
  window : Near atTop B
  same : Ev (gi d.g = g x)
  setup : Ev (Matches c P x d)
  cap : Ev (0 ≤ d.cap)
  ops : Ev (Optic.LensOps J B b ε d G F (fun i => Profile.phi (d.profile i)))
  bg : TendsCOn (J + 2 : ℕ) uf (fun _ => gi d.g) (g x₀) tube
  bg_lite : Lite uf (fun _ => gi d.g) (g x₀) tube
  lite : Lite uf (fun _ => gi G) (g x₀) tube
  bg_live : Ev (Live d.g)
  live : Ev (Live G)
  bg_cd : Ev (ContDiffOn ℝ (J + 1) (met d.g) Cyl.X)
  cd : Ev (ContDiffOn ℝ (J + 1) (met G) Cyl.X)
  tinyEstimate : Ev (∀ i ∈ d.tiny, ∀ z, ‖z‖ ≤ B →
    jnorm J (Optic.inFrame ε (d.v i) (G - d.g) -
      d.weakAmp ε i • Profile.wave (d.profile i)) z ≤ b * ε ^ (1.463 : ℝ))

namespace Data
open SmoothBranching.Ultra.Extensions

lemma int_const {x : Hy ℤ} {a : ℝ} (h : Near (𝓝 a) (Int.cast x)) :
    ∃ k, Ev (x = k) := by
  have e := Int.isClosedEmbedding_coe_real
  obtain ⟨k, rfl⟩ := h.closed e.isClosed_range (.of_forall (mem_range_self _))
  exact ⟨k, (e.tendsto_nhds_iff.mpr h) (show {k} ∈ 𝓝 k from (isOpen_discrete _).mem_nhds rfl)⟩

variable {c : Cast X} {P : ℝ} {J : ℕ} {K : Set X} {g : X → Met}
  {ε b B : Hy ℝ} {d : Hy Kit} {G F : Hy Fabric} {x₀ : X} {x : Hy X}
  (D : Data c P J K g ε b B d G F x₀ x)

include D

lemma vertex {i : ℕ} (hi : i ∈ c.slots) : Near (𝓝 (c.v x₀ i)) (c.v x i) :=
  D.near.map (D.cast_ok.cont i hi x₀ D.base)

lemma wb : Near (𝓝 0) B⁻¹ := D.window.map tendsto_inv_atTop_zero

lemma bounds {r : Hy ℝ} {r₀ : ℝ} (h : Near (𝓝 r₀) r) (hr : 0 < r₀) :
    Ev (r ∈ Icc B⁻¹ B) := by
  filter_upwards [D.wb.ev_lt h hr,
    h.ev (eventually_lt_nhds (lt_add_one _)),
    D.window.ev (eventually_ge_atTop (r₀ + 1))] with i hi hq hB
  exact ⟨hi.le, hq.le.trans hB⟩

variable {z₀ : V 4} {y : Hy (V 4)}

lemma within (hz : z₀ ∈ tube) (hy : Near (𝓝 (ofI z₀)) y) :
    Ev (y ∈ Optic.window d B) := by
  have hp := rad_pos_iff.mpr (ofI_ne z₀)
  have h := hy.map_nhds continuous_rad.continuousAt
  have hn : ofI z₀ 0 / rad (ofI z₀) < -0 := by
    rw [neg_zero]
    apply div_neg_of_neg_of_pos _ hp
    rw [inside_place (in_inside hz), tx_zero]
    exact neg_neg_of_pos (Real.exp_pos _)
  filter_upwards [D.bounds h hp, h.ev_pos hp,
    ((hy.apply 0).div h hp.ne').ev_lt D.wb.neg hn, D.cap] with j hj np hn hc
  exact ⟨⟨rad_pos_iff.mp np, hn.le.trans (by simpa using sub_le_sub_left hc B⁻¹)⟩, hj⟩

lemma heats (hy : Near (𝓝 (ofI z₀)) y) {i : Hy Lift}
    (hi : Ev (d.big i)) (h : Ev (‖y - (d.vertex i).x‖ < B⁻¹)) :
    ∃ j ∈ c.big, ∃ k : ℤ, z₀ = (c.v x₀ j).x + tx (k * P) 0 ∧ Ev (i = (j, -k)) := by
  have ht : Near (𝓝 (ofI z₀)) (d.vertex i).x :=
    hy.trans_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (h.mono fun h => (dist_eq_norm_sub ..).trans_le h.le) D.wb)
  have u := ht.map_nhds (contDiffAt_toI (ofI_mem z₀)).continuousAt
  rw [toI_ofI] at u
  obtain ⟨j, hj, nj⟩ := c.big.finite_toSet.isCompact.exists_near (x := i.1)
    ((D.setup.and hi).mono fun h => h.1.big.mp h.2)
  have ej : Ev (i.1 = j) :=
    nj.mem (show {j} ∈ 𝓝 j from (isOpen_discrete _).mem_nhds rfl)
  have v : Near (𝓝 z₀) ((c.v x j).x + tx (Int.cast (-i.2) * P) 0) := by
    refine u.congr ?_
    filter_upwards [D.setup, hi, ej] with _ hm hi ej
    rw [hm.site hi, toI_ofI, ej, Int.cast_neg]
  have s := (D.vertex (big_slot hj)).map_nhds Vertex.continuous_x.continuousAt
  have k' := ((v.sub s).apply 0).div (.const P) D.period.ne'
  simp only [add_sub_cancel_left, tx_zero, mul_div_cancel_right₀ _ D.period.ne'] at k'
  obtain ⟨k, ek⟩ := int_const k'
  refine ⟨j, hj, k, v.eq_of_eq (s.add (.const _)) ?_, ?_⟩
  · filter_upwards [ek] with _ ek
    rw [ek]
  · filter_upwards [ej, ek] with _ ej ek using Prod.ext ej (by rw [← ek, neg_neg])

lemma clear (hy : Near (𝓝 (ofI z₀)) y) (hc : z₀ ∉ c.hot P x₀) :
    Ev (Optic.clear d B⁻¹ y) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
  by_contra hn
  obtain ⟨j, hj, k, he, -⟩ := D.heats hy hi ((ev_not.mpr hn).mono fun h => not_le.mp h)
  exact hc ⟨j, hj, k, he⟩

lemma clear' (hy : Near (𝓝 (ofI z₀)) y) {m : ℕ} (hm : m ∈ c.big)
    (hc : z₀ ∉ (c.hot P x₀ \ {(c.v x₀ m).x})) :
    Ev (∀ i, d.big i → (m, 0) ≠ i → B⁻¹ ≤ ‖y - (d.vertex i).x‖) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_imp.mpr fun hne => ?_
  by_contra hn
  obtain ⟨j, hj, k, he, eq⟩ := D.heats hy hi ((ev_not.mpr hn).mono fun h => not_le.mp h)
  have hz : z₀ = (c.v x₀ m).x :=
    by_contra fun h => hc ⟨⟨j, hj, k, he⟩, h⟩
  rw [hz] at he
  obtain rfl := D.cast_ok.apart x₀ D.base m (big_slot hm) j (big_slot hj) k he
  have h := congrFun he 0
  simp [D.period.ne'] at h
  subst k
  obtain ⟨_, n, e⟩ := (hne.and eq).exists_point
  exact n (by simpa using e.symm)

variable {s₀ t₀ : ℝ} {e₀ : Phase} {s t : Hy ℝ} {e : Hy Phase}

omit D in
lemma through_more {g₀ : Met} {g : Hy Met} {U : Hy (Set (V 4))}
    (l : Lite uf @g g₀ tube)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) (ht : Near (𝓝 t₀) t)
    (hm : Through g₀ tube s₀ e₀ t₀)
    (hc : ∀ u ∈ uIcc s₀ t₀, ∀ z : Hy (V 4),
      Near (𝓝 (event g₀ s₀ e₀ u)) z → Ev (z ∈ U)) :
    Ev (Through g U s e t) :=
  eventually_through hs ht (lives_ev l hs he ht hm)
    (fun _ hu => (tendsto_prod_near (fun a => ray g s e a) _).mpr
      (fun _ ha => ray_near l hs he ha (hm.sub hu)))
    (fun u hu => (eventually_prod_near (fun z => z ∈ U)).mpr (hc u hu))

omit D in
lemma through_ev {g₀ : Met} {g : Hy Met} (l : Lite uf @g g₀ tube)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) (ht : Near (𝓝 t₀) t)
    (hm : Through g₀ tube s₀ e₀ t₀) :
    Ev (Through g tube s e t) :=
  through_more l hs he ht hm (fun u hu _ h => h.open tube_open (hm.mem u hu))

lemma phys_through [ChangeAPI] {T : Hy (Set (V 4))}
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) (ht : Near (𝓝 t₀) t)
    (hm : Through (g x₀) tube s₀ e₀ t₀)
    (hc : ∀ u ∈ uIcc s₀ t₀, ∀ z : Hy (V 4),
      Near (𝓝 (ofI (event (g x₀) s₀ e₀ u))) z → Ev (z ∈ T)) :
    Ev (Through (met d.g) (Optic.window d B ∩ T) (qTime s) (resize s e) (qTime t)) := by
  have h : Ev (Through (gi d.g) (tube ∩ ofI ⁻¹' (Optic.window d B ∩ T)) s e t) := by
    refine through_more D.bg_lite hs he ht hm (fun u hu z hz => ?_)
    have hy := hz.map_nhds contDiff_ofI.continuous.continuousAt
    have hu' : event (g x₀) s₀ e₀ u ∈ tube := hm.mem u hu
    filter_upwards [hz.open tube_open hu', D.within hu' hy, hc u hu _ hy] with i h a b
    exact ⟨h, a, b⟩
  filter_upwards [h, D.bg_live] with i hi live
  exact ((through_resize live (by exact fun _ hx => in_inside hx.1)).mpr hi).mono (by
    rintro _ ⟨_, hx, rfl⟩; exact hx.2)

variable [ChangeAPI]

omit D in
lemma resize_germ {g : Fabric} (h : Live g) (l : Through (gi g) tube s₀ e₀ t₀) :
    ∀ᶠ y in 𝓝 e₀,
      ray (met g) (qTime s₀) (resize s₀ y) (qTime t₀) =
        resize t₀ (ray (gi g) s₀ y t₀) := by
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually (l.eventually tube_open)]
    with y hy using ray_resize h (@in_inside) hy

omit [ChangeAPI] in
lemma cd_phys {g : Fabric} (h : ContDiffOn ℝ (J + 1) (met g) Cyl.X)
    (l : Through (met g) Cyl.X s₀ e₀ t₀) :
    ContDiffAt ℝ J (fun y => ray (met g) s₀ y t₀) e₀ :=
  cd_phase (l.lives.cd (by simpa using Nat.cast_le (α := ℕ∞ω) |>.mpr D.ord)
    (by simp) (fun u hu => h.contDiffAt (isOpen_X.mem_nhds (l.mem u hu))))

omit [ChangeAPI] in
lemma shift_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e₀ z₀ : E} {e z : Hy E} (he : Near (𝓝 e₀) e) (hz : Near (𝓝 z₀) z) :
    Near (𝓝 e₀) (e + ε • z) := by simpa using he.add (D.small.smul hz)

omit D [ChangeAPI] in
lemma shift_tendsto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) (r : ℝ) :
    Tendsto (fun z => e + r • z) (𝓝 0) (𝓝 e) := by
  simpa using (tendsto_const_nhds (x := e)).add
    ((tendsto_const_nhds (x := r)).smul (tendsto_id (x := 𝓝 (0 : E))))

lemma away_ray_center (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) (ht : Near (𝓝 t₀) t)
    (hm : Through (g x₀) (tube \ c.hot P x₀) s₀ e₀ t₀) :
    TendsJet J uf (fun _ y => ε⁻¹ • (ray (gi G) s (e + ε • y) t -
      ray (gi d.g) s (e + ε • y) t)) (fun _ => 0) (fun _ => 0) 0 := by
  let A : Hy (Phase → Phase) := fun y =>
    ray (met G) (qTime s) (resize s e + ε • y) (qTime t) -
      ray (met d.g) (qTime s) (resize s e + ε • y) (qTime t)
  have m := hm.mono sdiff_subset
  have pass := D.phys_through (T := {z | Optic.clear d B⁻¹ z}) hs he ht m
    (fun u hu _ hz => D.clear hz (hm.mem u hu).2)
  have bd : Ev (rad (resize s e).2 ∈ Icc B⁻¹ B) := by
    have np := hs.tendsto.rexp.smul he.snd.tendsto
    exact D.bounds (continuous_rad.continuousAt.tendsto.comp np)
      (rad_pos_iff.mpr (smul_ne_zero (Real.exp_pos _).ne' hm.lives.start.2))
  refine resize_error D.pos D.error hs ht TendsJet.fixed (A := A) ?_ ?_ ?_
  · filter_upwards [pass, bd, D.ops, D.cd, D.bg_cd] with i pass bd ops cd bc
    have p := pass.mono inter_subset_left
    have ch := (D.cd_phys cd (ops.motion _ _ _ bd p).1).sub
      (D.cd_phys bc (p.mono (fun _ h => h.1.1)))
    exact ContDiffAt.comp (f := fun y => resize s e + ε • y) 0 (by simpa using ch)
      (contDiffAt_const.add (contDiffAt_id.const_smul _))
  · filter_upwards [pass, bd, D.ops] with i pass bd ops
    simp only [resize_zero, smul_zero, sub_zero]
    exact ops.away_ray _ _ _ bd (pass.mono inter_subset_left)
      (fun u hu => (pass.mem u hu).2)
  · filter_upwards [through_ev D.lite hs he ht m, through_ev D.bg_lite hs he ht m,
      D.live, D.bg_live] with i p q l b
    filter_upwards [(shift_tendsto e ε).eventually (resize_germ l p),
      (shift_tendsto e ε).eventually (resize_germ b q)] with y r r'
    rw [resize_sub, ← r, ← r', resize_add, resize_smul]

omit [ChangeAPI] in
lemma metric_center (hz : z₀ ∈ tube \ c.hot P x₀) (hy : Near (𝓝 (ofI z₀)) y) (w : V 4) :
    TendsCAt J uf (fun _ z => ε⁻¹ • (met G (y + ε • z) - met d.g (y + ε • z)))
      (fun _ => 0) w := by
  refine halo' fun v hv => ?_
  have hyn := D.shift_near hy hv
  have h := D.within hz.1 hyn
  simp only [smul_add, ← add_assoc]
  refine jnorm_zero D.pos D.error ?_ ?_
  · filter_upwards [h, D.cd, D.bg_cd] with i hi cd bc
    have ch := ((cd.sub bc).contDiffAt (isOpen_X.mem_nhds hi.1.1)).of_le
      (show (J : ℕ∞ω) ≤ J + 1 by simp)
    exact ContDiffAt.comp (f := fun z => y + ε • v + ε • z) 0 (by simpa using ch)
      (contDiffAt_const.add (contDiffAt_id.const_smul _))
  · filter_upwards [h, D.clear hyn hz.2, D.ops] with i hi hc ops using ops.away_metric _ hi hc

omit [ChangeAPI] in
lemma metric_transfer (hy : Near (𝓝 z₀) y) {r : Hy ℝ} {M : Met}
    (h : ∀ w, TendsCAt J uf (fun _ z => r •
      (met G (ofI y + ε • z) - met d.g (ofI y + ε • z))) M w)
    (w : V 4) :
    TendsCAt J uf (fun _ z => r • (gi G (y + ε • z) - gi d.g (y + ε • z)))
      (fun z => pull (M (fderiv ℝ ofI z₀ z)) (frame .i z₀)) w := by
  have ht := (zoom contDiff_ofI.contDiffAt hy D.small D.pos w).andThen (h _)
  have hy' : TendsCAt J uf (fun _ z => y + ε • z) (fun _ => z₀) w := by
    simpa only [zero_smul, add_zero] using (tendsCAt_const hy).add
      ((tendsCAt_const D.small).smul (tendsCAt_id (x := w) (n := (J : ℕ∞ω))))
  have hf := hy'.post ((contDiff_frame .i).of_le (le_inf J)).contDiffAt
  have hp := (ht.prodMk hf).post (contDiffAt_fst.pull contDiffAt_snd)
  refine hp.congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually D.pos] with ⟨i,z⟩ h
  simp only [inc, smul_pull, sub_pull, smul_inv_smul₀ h.ne', add_sub_cancel]
  rfl

lemma waves : Waves J tube (c.hot P x₀) ε (g x₀) (gi d.g) (gi G) where
  pos := D.pos
  small := D.small
  bg := D.bg
  bg_lite := D.bg_lite
  lite := D.lite
  away_metric hy hm w := by
    simpa only [zero_pull] using D.metric_transfer hy
      (D.metric_center hm (hy.map_nhds contDiff_ofI.continuous.continuousAt)) w
  away_ray hs he ht hm z := by
    refine halo' fun y hy => ?_
    simpa only [smul_add, ← add_assoc] using D.away_ray_center hs (D.shift_near he hy) ht hm

variable {a₀ : ℝ} {a : Hy ℝ}

omit D in
lemma cross_germ {g G : Fabric} (bg : Live g) (lg : Live G)
    (p : Through (gi g) tube a₀ e₀ s₀)
    (q : Through (gi G) tube s₀ (ray (gi g) a₀ e₀ s₀) t₀)
    (r : Through (gi g) tube t₀ (ray (gi G) s₀ (ray (gi g) a₀ e₀ s₀) t₀) a₀) :
    ∀ᶠ y in 𝓝 e₀,
      Optic.cross (met g) (met G) (qTime a₀) (qTime s₀) (qTime t₀) (resize a₀ y) =
        resize a₀ (passage (gi g) (gi G) a₀ s₀ t₀ y) := by
  have hp := continuous_ray p.lives
  filter_upwards [resize_germ bg p, hp.eventually (resize_germ lg q),
    hp.eventually ((continuous_ray q.lives).eventually (resize_germ bg r))]
    with y hp hq hr
  rw [Optic.cross, hp, hq, hr, passage]

lemma cross_ev (ls : Through (g x₀) tube a₀ e₀ s₀) (lt : Through (g x₀) tube a₀ e₀ t₀)
    (ha : Near (𝓝 a₀) a) (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t) (he : Near (𝓝 e₀) e) :
    Ev (∀ᶠ y in 𝓝 e, Optic.cross (met d.g) (met G) (qTime a) (qTime s) (qTime t)
      (resize a y) = resize a (passage (gi d.g) (gi G) a s t y)) := by
  have h := ray_near D.bg_lite ha he hs ls
  have k := ray_near_along D.lite ls lt hs h ht
  filter_upwards [D.bg_live, D.live, through_ev D.bg_lite ha he hs ls,
    through_ev D.lite hs h ht (ls.changeStart lt),
    through_ev D.bg_lite ht k ha lt.rev] with i bg lg p q r using cross_germ bg lg p q r

omit [ChangeAPI] in
lemma qsep {σ : Half} (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (h : σ.sign * s₀ < σ.sign * t₀) :
    Ev (B⁻¹ ≤ σ.sign * (qTime t - qTime s)) := by
  have c : Continuous qTime := continuous_id.neg.rexp.neg
  refine (D.wb.ev_lt ((Near.const _).mul ((ht.map_nhds c.continuousAt).sub
    (hs.map_nhds c.continuousAt))) ?_).mono fun h => h.le
  cases σ <;> simpa [Half.sign, qTime_strictMono.lt_iff_lt] using h

variable (m : ℕ) (hm : m ∈ c.big) {σ : Half} {μ₀ : ℝ} {n₀ : V 3}

local notation "v₀" => c.v x₀ m
local notation "v" => c.v x m
local notation "τ" => (Vertex.x v 0)

include hm

lemma test (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t) (he : Near (𝓝 e₀) e)
    (spn : Span (g x₀) tube (c.hot P x₀) (v₀).x σ s₀ t₀ e₀)
    (hμ : 0 < μ₀) (hn : rad n₀ = 1) (hp : e₀.2 = μ₀ • sp ((v₀).k n₀)) :
    ∃ μ : Hy ℝ, ∃ n : Hy (V 3), Near (𝓝 μ₀) μ ∧ Near (𝓝 n₀) n ∧
      Ev (Optic.KickTest B d (m, 0) σ (μ * (v).L) n (qTime τ) (qTime s) (qTime t)
        (resize τ e)) := by
  have mi := big_slot hm
  have hv := D.vertex mi
  have hvx := hv.map_nhds Vertex.continuous_x.continuousAt
  have ha := hvx.apply 0
  have seat := D.cast_ok.seat _ D.base _ mi
  have site := D.cast_ok.site _ D.base _ mi
  obtain ⟨hvf, hvn⟩ := (seat.freq_view_iff hn hμ).mpr hp
  have ne := spn.before.lives.start.2
  have gm := (D.bg _ site).near hvx
  let μ : Hy ℝ := (v).freq (gi d.g (v).x) e.2
  let n : Hy (V 3) := (v).view (gi d.g (v).x) e.2
  have f : Near (𝓝 μ₀) μ := by
    rw [← hvf]
    exact Vertex.tendsto_freq hv gm he.snd seat.sliced ne
  refine ⟨μ, n, f, ?_, ?_⟩
  · rw [← hvn]
    exact Vertex.tendsto_view hv gm he.snd seat.freeze ne
  let T : Hy (Set (V 4)) := {z | ∀ i, d.big i → (m, 0) ≠ i → B⁻¹ ≤ ‖z - (d.vertex i).x‖}
  filter_upwards [D.setup, D.same, D.near.mem_of_within,
    D.phys_through (T := T) ha he hs (spn.before.mono sdiff_subset)
      (fun u hu _ hz => D.clear' hz hm (spn.before.mem u hu).2),
    D.phys_through (T := T) ha he ht (spn.after.mono sdiff_subset)
      (fun u hu _ hz => D.clear' hz hm (spn.after.mem u hu).2),
    D.qsep hs ha spn.start, D.qsep ha ht spn.finish, he.snd.ev_ne (.const 0) ne,
    D.bounds (f.mul (Vertex.tendsto_L hv)) (mul_pos hμ seat.pos),
    D.within site (hvx.map_nhds contDiff_ofI.continuous.continuousAt)]
    with i s' same hx u v' l r n' bd w
  have sit := D.cast_ok.site _ hx _ mi
  have sea := D.cast_ok.seat _ hx _ mi
  rw [← same] at sea
  refine ⟨s'.big.mpr hm, ?_, ?_, bd, sea.rad_view n', ?_, l, r,
    u.mono inter_subset_left, v'.mono inter_subset_left, ?_⟩
  · rw [d.vertex_zero, s'.vertex m mi, Vertex.phys, inside_place (in_inside sit)]
    simp only [tx_zero]
  · rw [d.vertex_zero, s'.vertex m mi]
    exact w
  · rw [d.vertex_zero, s'.vertex m mi]
    exact phys_pitch v sit sea.pos.ne'
      ((sea.freq_view_iff (sea.rad_view n') (sea.freq_pos n')).mp ⟨rfl, rfl⟩)
  · intro z hz
    rcases uIcc_subset_uIcc_union_uIcc (b := qTime τ) hz with hz | hz
    · rw [uIcc_comm] at hz
      exact (u.mem z hz).2
    · exact (v'.mem z hz).2

variable [FirstCountableTopology X] [Profile.PotentialTheory]

lemma kick_center (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t) (he : Near (𝓝 e₀) e)
    (spn : Span (g x₀) tube (c.hot P x₀) (v₀).x σ s₀ t₀ e₀)
    (hμ : 0 < μ₀) (hn : rad n₀ = 1) (hp : e₀.2 = μ₀ • sp ((v₀).k n₀))
    {o : Option (V 3)} (ho : Offset (ε⁻¹ • (e.1 - sp (v).x)) o) :
    TendsJet J uf (fun _ y => ε⁻¹ •
      (passage (gi d.g) (gi G) τ s t (e + ε • y) - (e + ε • y)))
      (fun _ => 0) (fun y => (0, impulse v₀ (c.profile x₀ m).phi σ μ₀ n₀ o y.1)) 0 := by
  obtain ⟨μ, n, f, nh, test⟩ := D.test m hm hs ht he spn hμ hn hp
  have mi := big_slot hm
  have hv := D.vertex mi
  have ha := (hv.map_nhds Vertex.continuous_x.continuousAt).apply 0
  let I : Hy (V 3 → V 3) := impulse v (c.profile x m).phi σ μ n
    (some (ε⁻¹ • (e.1 - sp (v).x)))
  let A : Hy (Phase → Phase) := fun y =>
    Optic.cross (met d.g) (met G) (qTime τ) (qTime s) (qTime t) (resize τ e + ε • y) -
      (resize τ e + ε • y)
  refine resize_error D.pos D.error ha ha (f := fun y => (0, I y.1)) (A := A) ?_ ?_ ?_ ?_
  · exact TendsJet.fixed.prodMk ((TendsJet.id tendsto_const_nhds).fst.andThen
      (impulse_jet (D.cast_ok.family _ mi) D.compact D.base D.near
        (D.cast_ok.seat _ D.base _ mi) hv hn nh (test.mono fun h => h.unit) ho f σ))
  · filter_upwards [D.ops, test, D.bg_cd, D.cd] with i ops test bg cd
    have pass := (ops.kick_ray _ _ _ _ _ _ _ _ test).1
    have ch₁ := (D.cd_phys cd pass.middle).comp (f := fun y =>
      ray (met d.g) (qTime τ) y (qTime s)) _ (D.cd_phys bg pass.first)
    have ch := ((D.cd_phys bg pass.last).comp (f := fun y =>
      ray (met G) (qTime s) (ray (met d.g) (qTime τ) y (qTime s)) (qTime t)) _
        ch₁).sub contDiffAt_id
    exact ContDiffAt.comp (f := fun y => resize τ e + ε • y) 0
      (by rw [smul_zero, add_zero]; exact ch)
      (contDiffAt_const.add (contDiffAt_id.const_smul _))
  · filter_upwards [D.ops, test, D.setup, D.near.mem_of_within] with i ops test setup hx
    refine le_trans (le_of_eq ?_) (ops.kick_ray _ _ _ _ _ _ _ _ test).2
    apply jnorm_congr
    filter_upwards with y
    have good : Profile.Good (d.profile m) :=
      setup.profile _ mi ▸ (D.cast_ok.family _ mi).good _ hx
    rw [phys_kick ((good.cd_phi test.unit).differentiable (by simp))
        (D.cast_ok.site _ hx _ mi) ((d.vertex_zero _).trans (setup.vertex _ mi))
        (setup.amp _ mi)]
    simp only [I, A, resize, smul_zero, Prod.smul_mk, setup.profile _ mi]
  · filter_upwards [D.cross_ev (spn.before.mono sdiff_subset)
      (spn.after.mono sdiff_subset) ha hs ht he] with i hi
    filter_upwards [(shift_tendsto e ε).eventually hi] with y hy
    rw [resize_sub, ← hy, resize_add, resize_smul]

omit hm D [ChangeAPI] [Profile.PotentialTheory] in
lemma offset_shift {x y z : Hy (V 3)} {z₀ : V 3} {a : Option (V 3)}
    (hx : Offset x a) (hz : Near (𝓝 z₀) z) (e : Ev (y = x + z)) :
    Offset y (a.map (· + z₀)) := by
  cases a with
  | some b => exact (Near.add hx hz).congr (e.mono fun h => h.symm)
  | none =>
    refine tendsto_atTop_mono' uf ?_ (Tendsto.atTop_add hx hz.norm.neg)
    filter_upwards [e] with i h
    rw [← sub_eq_add_neg, sub_le_iff_le_add, ← show y - z = x by rw [h, add_sub_cancel_right]]
    exact norm_sub_le ..

lemma kick : Kick J tube (c.hot P x₀) ε (g x₀) (gi d.g) (gi G) v₀ v (c.profile x₀ m).phi where
  toWaves := D.waves
  site := D.vertex (big_slot hm)
  seat := D.cast_ok.seat _ D.base _ (big_slot hm)
  mem := ⟨m, hm, 0, by simp⟩
  rule := by
    intro s₀ t₀ e₀ s t e σ hs ht he spn μ n hμ hn hp o ho z
    refine halo' fun y hy => ?_
    have h : Offset (ε⁻¹ • ((e + ε • y).1 - sp (v).x)) (o.map (· + z.1)) := by
      refine offset_shift ho hy.fst ?_
      filter_upwards [D.pos] with i hi
      rw [Prod.fst_add, Prod.smul_fst, add_sub_right_comm, smul_add, inv_smul_smul₀ hi.ne']
    cases o <;> simpa only [Option.map, smul_add, Prod.fst_add, impulse, ← add_assoc] using
      D.kick_center m hm hs ht (D.shift_near he hy) spn hμ hn hp h

end Data

namespace Data

variable {c : Cast X} {P : ℝ} {J : ℕ} {K : Set X} {g : X → Met}
  {ε b B : Hy ℝ} {d : Hy Kit} {G F : Hy Fabric} {x₀ : X} {x : Hy X}
  (D : Data c P J K g ε b B d G F x₀ x)

lemma cd_frame {G F : Fabric} {r : ℝ} {v : Vertex} {y : V 4}
    (hG : ContDiffOn ℝ (J + 1) (met G) Cyl.X) (hF : ContDiffOn ℝ (J + 1) (met F) Cyl.X)
    (hm : v.x + (v.L * r) • (v.E *ᵥ y) ∈ Cyl.X) :
    ContDiffAt ℝ J (Optic.inFrame r v (G - F)) y := by
  have ten (G : Fabric) (h : ContDiffOn ℝ (J+1) (met G) Cyl.X) :
      ContDiffAt ℝ J G (v.x + (v.L * r) • (v.E *ᵥ y)) := by
    rw [show G = EAlg.ten ∘ met G from funext fun _ => (EAlg.ten_mat _).symm]
    exact EAlg.ten.contDiff.contDiffAt.comp _ ((h.contDiffAt (isOpen_X.mem_nhds hm)).of_le
      (by simp))
  have aff : ContDiffAt ℝ J (fun z => v.x + (v.L * r) • (v.E *ᵥ z)) y :=
    contDiffAt_const.add ((contDiffAt_const.matrix_mulVec contDiffAt_id).const_smul _)
  exact contDiffAt_const.matrix_mulVec (((ten G hG).sub (ten F hF)).comp y aff)

lemma undo_frame {v : Vertex} (det : v.E.det ≠ 0) (pos : v.L ≠ 0)
    (ε δ : ℝ) (G F : Fabric) (y : V 4) :
    pull (EAlg.mat (δ • Optic.inFrame ε v (G-F) (v.into y))) v.E⁻¹ =
      δ • (met G (v.x + ε • y) - met F (v.x + ε • y)) := by
  rw [Optic.inFrame, map_smul, smul_pull, Pulse.mat_action, pull_pull_inv _ det,
      Vertex.into, Matrix.mulVec_smul, mulVec_inv_mulVec₀ det, smul_smul, mul_comm v.L,
      mul_inv_cancel_right₀ pos, Pi.sub_apply, map_sub]
  rfl

lemma physical_model (H : Met) (v : Vertex) (y : V 4) :
    pull (pull (H (v.phys.into (fderiv ℝ ofI v.x y))) v.phys.E⁻¹) (frame .i v.x)
      = pull (H (v.into y)) v.E⁻¹ := by
  have eq := v.phys_into y
  simp only [frame, place, scaleLog, Ch.sgn, neg_one_mul, neg_neg, Matrix.smul_mulVec,
    jacmat_mulVec, Vertex.into_smul, smul_right_inj (Real.exp_pos _).ne'] at eq
  rw [eq, ← pull_mul, Vertex.phys, Matrix.mul_inv_rev, mul_assoc,
      mat_inv_mul (frame_det _ _), mul_one]

lemma phys_det_ne {v : Vertex} (det : v.E.det ≠ 0) : v.phys.E.det ≠ 0 := by
  simp only [Vertex.phys, Matrix.det_mul]
  exact mul_ne_zero (frame_det _ _) det

variable [FirstCountableTopology X] [Profile.WaveTheory] {m : ℕ}

local notation "δ" => ε ^ (1.463 : ℝ)
local notation "v₀" => Vertex.phys (c.v x₀ m)
local notation "v" => Vertex.phys (c.v x m)
local notation "W" => Profile.wave (c.profile x₀ m)

include D

lemma tiny_frame (hm : m ∈ c.tiny) (z : V 4) :
    TendsCAt J uf (fun _ y => (δ)⁻¹ • Optic.inFrame ε v (G - d.g) y) W z := by
  have ms := D.cast_ok.sub hm
  have vv := (D.vertex ms).map_nhds Vertex.continuous_phys.continuousAt
  refine halo fun y hy => plus_scaled (D.pos.mono fun h => Real.rpow_pos_of_pos h _) D.error
    ((((D.cast_ok.family _ ms).tends_wave D.base z |>.of_le (le_inf J)).reindex D.near).tendsJet hy) ?_ ?_
  · have n : Near (𝓝 (v₀).x) ((v).x + ((v).L * ε) • ((v).E *ᵥ y)) := by
      simpa only [Near, mul_zero, zero_smul, add_zero] using
        (Vertex.tendsto_x vv).add (((Vertex.tendsto_L vv).mul D.small).smul
          ((Vertex.tendsto_E vv).matrix_mulVec hy))
    filter_upwards [n.open isOpen_X (Vertex.phys_mem _), D.cd, D.bg_cd]
      with i hi cd bg using cd_frame cd bg hi
  · filter_upwards [D.setup, D.tinyEstimate, hy.norm.ev (eventually_lt_nhds (lt_add_one _)),
      D.window.ev (eventually_ge_atTop (‖z‖ + 1))] with i setup est hy bd
    have tiny := setup.tiny.symm ▸ hm
    have h := est m tiny _ (hy.le.trans bd)
    rw [setup.vertex _ ms, setup.profile _ ms, Kit.weakAmp, ite_eq_left tiny, setup.amp _ ms,
      mul_one, mul_comm b] at h
    exact h

lemma tiny_metric (hm : m ∈ c.tiny) (z : V 4) :
    TendsCAt J uf (fun _ y => (δ)⁻¹ •
      (met G ((v).x + ε • y) - met d.g ((v).x + ε • y)))
      (fun y => pull (met W ((v₀).into y)) (v₀).E⁻¹) z := by
  have ms := D.cast_ok.sub hm
  have vv := (D.vertex ms).map_nhds Vertex.continuous_phys.continuousAt
  have seat := D.cast_ok.seat _ D.base _ ms
  have e := vv.map_nhds (Vertex.continuous_E.continuousAt.matrix_inv (phys_det_ne seat.det_ne))
  have a : TendsCAt J uf (fun _ => (v).into) (v₀).into z :=
    (tendsCAt_const ((Vertex.tendsto_L vv).inv₀
      ((Vertex.phys_pos_iff _).mpr seat.pos).ne')).smul
    (((tendsCAt_const e).prodMk tendsCAt_id).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd))
  have h := (a.andThen (D.tiny_frame hm _)).post EAlg.mat.contDiff.contDiffAt
  refine ((h.prodMk (tendsCAt_const e)).post
    (contDiffAt_fst.pull contDiffAt_snd)).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually D.near.mem_of_within] with ⟨i,y⟩ hx
  have seat := D.cast_ok.seat _ hx _ ms
  exact undo_frame (phys_det_ne seat.det_ne) ((Vertex.phys_pos_iff _).mpr seat.pos).ne' ..

lemma tiny (hm : m ∈ c.tiny) :
    Tiny J ε (gi d.g) (gi G) (c.v x₀ m) (c.v x m) (met W) := by
  have hv := D.vertex (D.cast_ok.sub hm)
  exact ⟨hv, fun z => (D.metric_transfer (Vertex.tendsto_x hv) (D.tiny_metric hm) z).congr
    (.of_forall fun _ => rfl) (.of_forall fun _ => physical_model ..)⟩

/-- The placement satisfies the chamber comparison used for weak design. -/
theorem reply [ChangeAPI] [Profile.PotentialTheory] :
    c.Reply P J ε (g x₀) (gi d.g) (gi G) x₀ @x :=
  ⟨D.waves, fun _ hm => D.kick _ hm, fun _ hm => D.tiny hm⟩

end Data

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Weak.Adapter
