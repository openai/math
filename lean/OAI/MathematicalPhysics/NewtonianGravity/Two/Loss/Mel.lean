module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Early
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Gravity
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Late
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Normal

noncomputable section

open Filter
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple

def Result (s : Split) (m : M) : Prop :=
  ∃ (r : ℝ) (P : ℝ → Coords → Pt 2), 0 < r ∧
    (∀ c x, Good r c x → IsSectionAt s m (P c) x) ∧ Covers s m P ∧
    ∃ B A C, Expands s m r P B A C

/-! ### Unit change -/

structure Units (u : Scale) : Prop where
  pos : u.Pos
  vel : u.vel = 1

namespace Units

variable {u : Scale} (h : Units u) {m : M} {s : Split}
include h

lemma energy : u.energy = 1 := by rw [← h.pos.vel_sq, h.vel, one_pow]

lemma action : u.action = u.pos := by rw [← h.pos.pos_mul_vel, h.vel, mul_one]

lemma k (s : Split) (m : M) : s.k (u.mass • m) = u.pos * s.k m := by
  rw [s.k_units m h.pos, h.energy, mul_one]

lemma H (s : Split) (m : M) (p : Pt 2) : s.H (u.mass • m) (u.pt p) = s.H m p := by
  rw [s.H_pt m h.pos, h.energy, one_mul]

lemma snd (p : Pt 2) : (u.pt p).2 = p.2 := by simp [Scale.pt_apply, h.vel]

lemma at_section {x : Coords} {P : Coords → Pt 2} (hp : IsSectionAt s m P x) :
    IsSectionAt s (u.mass • m) (fun z => u.pt (P z)) x := by
  constructor
  · cd [hp.smooth]
  · exact (s.pt_mem_dom m h.pos).mpr hp.mem
  · rw [h.H, hp.energy]
  · rw [Scale.J_pt h.pos, h.action, h.k]
    simp [hp.spin, mul_assoc]
  · intro v w
    have d : ContDiffAt ℝ 15 (fun y => P (x.1, y)) x.2 := by cd [hp.smooth]
    fd [d]
    rw [Scale.form_pt h.pos, hp.symplectic, h.k, h.action]
    vector
  · rw [hp.reflection, Scale.pt_mapPt]

lemma line_eq (s : Split) (m : M) (c v a b : ℝ) :
    u.pt (line (v * s.k m / (6 * c ^ 3)) ((a / u.pos) / c ^ 2) v b) =
    line (v * s.k (u.mass • m) / (6 * c ^ 3)) (a / c ^ 2) v b := by
  rw [Scale.pt_apply, h.vel, one_smul, h.k]
  unfold line
  vector [h.pos.pos]

lemma covers {P : ℝ → Coords → Pt 2} (hp : Covers s m P) :
    Covers s (u.mass • m) (fun c x => u.pt (P c x)) := by
  intro r hr
  let g (a : ℝ × ℝ × ℝ × ℝ) :=
    (a.1, a.2.1, a.2.2.1 / u.pos, a.2.2.2)
  have t : Tendsto g (𝓝 (0, 1, s.k (u.mass • m) / 2, 2)) (𝓝 (0, 1, s.k m / 2, 2)) := by
    apply cdtendsto (k := ω)
    · unfold g
      cd
    · rw [h.k]
      unfold g
      vector [h.pos.pos]
  filter_upwards [t.eventually (hp r hr)] with a ha
  dsimp only [g] at ha ⊢
  rw [← h.line_eq, h.H]
  intro h1 h2
  obtain ⟨τ, f, hg, e⟩ := ha h1 h2
  exact ⟨τ, f, hg, congrArg u.pt e⟩

lemma slow (hm : m.Pos) {p : Pt 2} (hp : Slow s m p) :
    Slow s (u.mass • m) (u.pt p) := by
  obtain ⟨t, q, ht, pass, e⟩ := hp
  exact ⟨_, _, mul_nonneg h.pos.time.le ht, (s.pass_pt_iff hm h.pos).mpr pass, by rwa [h.snd]⟩

lemma detect (hm : m.Pos) {p : Pt 2} {v : ℝ} (hp : Detect s m p v) :
    Detect s (u.mass • m) (u.pt p) v := by
  obtain ⟨t, q, pass, ht, e⟩ := hp
  exact ⟨fun n => u.time * t n, fun n => u.pt (q n),
    fun n => (s.pass_pt_iff hm h.pos).mpr (pass n),
    ht.const_mul_atTop h.pos.time,
    by simpa only [h.snd]⟩

lemma result (hm : m.Pos) (hp : Result s m) : Result s (u.mass • m) := by
  obtain ⟨r, P, hr, a, cov, B, A, C, e⟩ := hp
  refine ⟨r, _, hr, fun c x hx => h.at_section (a c x hx), h.covers cov,
    B, A, C, e.multiplier, e.smoothA, e.smoothC, ?_, ?_⟩
  · filter_upwards [e.pos] with b hb
    obtain ⟨G, d, j, w⟩ := hb
    refine ⟨G, d, j, ?_⟩
    filter_upwards [w] with p hp
    exact fun he => ⟨(hp he).1, fun c x ht hg hx => h.detect hm ((hp he).2 c x ht hg hx)⟩
  · filter_upwards [e.neg] with b hb
    filter_upwards [hb] with p hp
    exact fun he c x ht hg hx => h.slow hm (hp he c x ht hg hx)

lemma inverse : Units u.inverse := by
  refine ⟨h.pos.inverse, ?_⟩
  rw [Scale.vel_inverse, h.vel, inv_one]

end Units

lemma units (v : ℝ) (hv : 0 < v) : ∃ u : Scale, Units u ∧ u.pos = v := by
  let a := v ^ ((5 : ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos hv _
  refine ⟨(a ^ 2, a⁻¹), ⟨⟨pow_pos ha _, inv_pos.mpr ha⟩, ?_⟩, ?_⟩
  · change √(a ^ 2) * _ = 1
    rw [Real.sqrt_sq ha.le]
    exact mul_inv_cancel₀ ha.ne'
  · change √(a ^ 2) * (a ^ 2 / a⁻¹ ^ 2) = v
    rw [Real.sqrt_sq ha.le, inv_pow, div_inv_eq_mul]
    calc _ = a ^ 5 := by ring
         _ = _ := by simpa [a] using Real.rpow_inv_natCast_pow (n := 5) hv.le (by decide)

lemma reduce_units (h : ∀ m : Model, Result m.s m.m) : Spec := by
  intro s m hm
  obtain ⟨u, hu, e⟩ := units (s.k m) (s.k_pos hm)
  have hm' := hu.inverse.pos.mass_smul hm
  have hk : s.k (u.inverse.mass • m) = 1 := by
    rw [hu.inverse.k, Scale.pos_inverse, ← e, inv_mul_cancel₀ hu.pos.pos.ne']
  have r : Result s (u.inverse.mass • m) := h ⟨s, _, hm', hk⟩
  have r' := hu.result hm' r
  rw [smul_smul, Scale.mass_inverse, mul_inv_cancel₀ hu.pos.mass.ne', one_smul] at r'
  exact r'

/-! ### Passage transfers -/

namespace Model.Reaches

variable {m : Model} {p q : Pt 2}

lemma detect (h : m.Reaches p q) {v : ℝ} (hq : Detect m.s m.m q v) :
    Detect m.s m.m p v := by
  obtain ⟨t, φ, _, pass⟩ := h
  have r := (isRot_azimuth (Or.inl rfl) φ).isOrth
  obtain ⟨a, z, w, l, k⟩ := hq
  refine ⟨_, fun n => mapPt (azimuth 2 φ) (z n), ?_, tendsto_atTop_add_const_left _ t l, ?_⟩
  · exact fun n => pass.trans ((m.s.pass_map_iff m.pos r).mpr (w n)) m.pos
  · change Tendsto (fun n => ‖azimuth 2 φ (z n).2.1‖ ^ 2) _ _
    simpa only [show ∀ v, ‖azimuth 2 φ v‖ = ‖v‖ from r]

lemma slow {e u : ℝ} {x : Coords} (h : m.Reaches p (launch e 0 u 1 x)) (hu : u ^ 2 < 1) :
    Slow m.s m.m p := by
  obtain ⟨_, φ, t, pass⟩ := h
  refine ⟨_, _, t, pass, ?_⟩
  change ‖azimuth 2 φ (u • dir 0)‖ < _
  rw [(isRot_azimuth (Or.inl rfl) φ).isOrth _, norm_smul]
  simp [dir]
  exact (sq_lt_one_iff_abs_lt_one _).mp hu

end Model.Reaches

/-! ### Scaling of test derivatives -/

lemma diff_packet {F : FP.Param → ℝ} {h : Coords → ℝ}
    (d : ContDiffAt ℝ 2 h (packet 0))
    (e : F =ᶠ[𝓝 0] h ∘ packet)
    (i : FP.Test) : i.diff F = readJet h (packet 0) i := by
  let L : FP.Param →L[ℝ] Coords :=
    { toFun := fun p => (p.2.2, p.1, p.2.1, 0)
      map_add' := by intros; simp
      map_smul' := by intros; simp
      cont := continuous_snd.snd.prodMk (continuous_fst.prodMk
        (continuous_snd.fst.prodMk continuous_const)) }
  have D : ∀ y, HasFDerivAt packet L y := by
    intro y
    unfold packet
    cd
    intro v
    rfl
  have hess (v w) : fderiv ℝ (fderiv ℝ F) 0 v w =
      fderiv ℝ (fderiv ℝ h) (packet 0) (L v) (L w) := by
    rw [(e.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact hessian_pre D (by unfold packet; cd) d v w
  have der (v) : fderiv ℝ F 0 v = fderiv ℝ h (packet 0) (L v) := by
    rw [e.fderiv_eq]
    fd [d, D]
  cases i <;> simp only [FP.Test.diff, readJet]
  all_goals first | exact hess _ _ | exact der _

lemma packet_center {b : ℝ} (hb : 0 < b) :
    δ (√b)⁻¹ (packet 0) = col 0 b := by
  change δ _ (col 0 1) = _
  simp [δ_col, Real.sq_sqrt hb.le]

lemma test_scale {F : FP.Param → ℝ} {H : Coords → ℝ}
    {b B : ℝ} (hb : 0 < b)
    (d : ContDiffAt ℝ 2 H (col 0 b))
    (e : ∀ᶠ p in 𝓝 0, H (δ (√b)⁻¹ (packet p)) = (√b) ^ 5 * F p)
    {i : FP.Test} (hf : i.diff F = B * i.cutoff (√b)) :
    readJet H (col 0 b) i = B * leading i b := by
  have d₁ : ContDiffAt ℝ 2 H (δ (√b)⁻¹ (packet 0)) := by rwa [packet_center hb]
  have d₂ : ContDiffAt ℝ 2 (fun y => H (δ (√b)⁻¹ y)) (packet 0) := by cd [d₁]
  have eq : F =ᶠ[𝓝 0] (fun y => ((√b) ^ 5)⁻¹ * H (δ (√b)⁻¹ y)) ∘ packet := by
    filter_upwards [e] with p hp
    rw [Function.comp_apply, hp, inv_mul_cancel_left₀ (by positivity : (√b) ^ 5 ≠ 0)]
  rw [diff_packet (contDiffAt_const.mul d₂) eq, readJet_const_mul _ d₂, readJet_scale d₁,
    packet_center hb, inv_pow, ← mul_assoc, ← mul_inv, ← pow_add,
    Nat.add_sub_of_le (show 5 ≤ i.deg by cases i <;> decide),
    inv_mul_eq_iff_eq_mul₀ (by positivity)] at hf
  rw [hf, leading]
  ring

/-! ### The overlap calculation -/

def base (b : ℝ) : Res := (0, 0, col 0 b)

def tail (e u : ℝ) (x : Coords) : TailData :=
  let t := √(x.f)
  let y := δ t x
  (t * e, u, t, y.z.1, y.τ, y.j)

lemma send_tail (scale : LaunchScale) (e u : ℝ) {x : Coords} (hx : 0 < x.f) :
    send (tail e u x) = launch e 0 u 1 x := by
  let y := δ (√(x.f)) x
  have yf : y.f = 1 := by
    change ((√(x.f)) ^ 2)⁻¹ * x.f = _
    rw [Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']
  have eq : packet (y.z.1, y.τ, y.j) = y :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl yf.symm))
  rw [← scale (Real.sqrt_pos_of_pos hx) e 0 u 1, mul_one]
  exact congrArg (launch _ _ _ _) eq

lemma tail_packet {b : ℝ} (hb : 0 < b) (p : FP.Param) :
    (δ (√b)⁻¹ (packet p)).f = b ∧
    tail 0 1 (δ (√b)⁻¹ (packet p)) = (0, 1, √b, p) := by
  have h : (δ (√b)⁻¹ (packet p)).f = b := by
    change ((√b)⁻¹ ^ 2)⁻¹ * 1 = b
    simp [Real.sq_sqrt hb.le]
  refine ⟨h, ?_⟩
  simp only [tail, h, mul_zero, δ_inv_cancel' (Real.sqrt_pos_of_pos hb).ne']
  rfl

lemma overlap {m : Model} {X : Res → Coords} {u : Res → ℝ} {b B : ℝ}
    (scale : LaunchScale) (hb : 0 < b)
    (dx : ContDiffAt ℝ 15 X (base b)) (du : ContDiffAt ℝ 15 u (base b))
    (face : ∀ᶠ z in 𝓝 (col 0 b), X (0, 0, z) = z ∧ u (0, 0, z) = 1)
    {F : TailData → ℝ}
    (df : ContDiffAt ℝ 15 F (0, 1, √b, 0))
    (jet : ∀ i : FP.Test, i.diff (fun p => F (0, 1, √b, p)) = B * i.cutoff (√b))
    (det : ∀ᶠ a in 𝓝 ((0, 1, √b, 0) : TailData), 0 < a.1 → m.Feasible (send a) →
      Detect m.s m.m (send a) (a.1 ^ 2 * (1 + a.1 ^ 3 * F a))) :
    ∃ H, ContDiffAt ℝ 15 H (base b) ∧
      (∀ i, readJet (fun z => H (0, 0, z)) (col 0 b) i = B * leading i b) ∧
      ∀ᶠ p in 𝓝 (base b), 0 < p.μ → m.Feasible (launch p.μ 0 (u p) 1 (X p)) →
        Detect m.s m.m (launch p.μ 0 (u p) 1 (X p)) (p.μ ^ 2 * ((X p).f + p.μ ^ 3 * H p)) := by
  let t (p : Res) := √((X p).f)
  let a (p : Res) := tail p.μ (u p) (X p)
  let H (p : Res) := t p ^ 5 * F (a p)
  obtain ⟨x0, u0⟩ : X (base b) = _ ∧ u (base b) = _ := face.self_of_nhds
  have h0 : 0 < (X (base b)).f := by rw [x0]; exact hb
  have dg : ContDiffAt ℝ 15 (fun p => (X p).f) (base b) := dx.snd.snd.snd
  have dt : ContDiffAt ℝ 15 t (base b) := dg.sqrt h0.ne'
  have dy := contDiffAt_δ dt dx (Real.sqrt_pos_of_pos h0).ne'
  have da : ContDiffAt ℝ 15 a (base b) :=
    (dt.mul contDiffAt_fst).prodMk (du.prodMk (dt.prodMk
      (dy.snd.fst.prodMk (dy.snd.snd.fst.prodMk dy.fst))))
  have a0 : a (base b) = (0, 1, √b, 0) := by
    unfold a
    rw [x0, u0, ← packet_center hb]
    exact (tail_packet hb 0).2
  have dH : ContDiffAt ℝ 15 H (base b) := (dt.pow 5).mul (cdcomp df da a0)
  refine ⟨H, dH, ?_, ?_⟩
  · intro i
    refine test_scale hb ?_ ?_ (jet i)
    · cd [dH]
      rfl
    · have tend : Tendsto (fun p => δ (√b)⁻¹ (packet p)) (𝓝 0) (𝓝 (col 0 b)) := by
        refine cdtendsto (k := ω) ?_ (packet_center hb)
        unfold packet
        cd
      filter_upwards [tend.eventually face] with p hp
      simp only [H, t, a, Res.μ, hp.1, hp.2, (tail_packet hb p).1, (tail_packet hb p).2]
  · filter_upwards [(cdtendsto da a0).eventually det,
      dg.continuousAt.eventually (lt_mem_nhds h0)] with p hp hx
    intro hm
    have s : send (a p) = _ := send_tail scale p.μ (u p) hx
    have h := hp (mul_pos (Real.sqrt_pos_of_pos hx) hm)
    rw [s, show (a p).1 = t p * p.μ from rfl] at h
    have sq : t p ^ 2 = (X p).f := Real.sq_sqrt (le_of_lt hx)
    rw [← sq, show p.μ ^ 2 * (t p ^ 2 + p.μ ^ 3 * H p) =
      (t p * p.μ) ^ 2 * (1 + (t p * p.μ) ^ 3 * F (a p)) by unfold H; ring]
    exact h

namespace Splice

variable {X : Res → Coords} {u d : Res → ℝ} (sp : Splice X u d)
include sp

lemma smooth : ContDiffAt ℝ 15 X 0 := by
  have c : ContDiffAt ℝ 15 (fun p : Res => p.2.2) 0 := by cd
  simpa using (sp.small.smooth.add c)

lemma face : ∀ᶠ z in 𝓝 0, X (0, 0, z) = z ∧ u (0, 0, z) = 1 := by
  obtain ⟨_, _, _, _, e⟩ := sp.small
  have t : Tendsto (fun z => ((0, 0, z) : Res)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [t.eventually e, t.eventually sp.eqn] with z h k
  simp [Res.μ] at h
  simp only [Res.μ, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at k
  exact ⟨sub_eq_zero.mp h, (sq_eq_sq₀ k.1.le zero_le_one).mp (by rw [k.2, one_pow])⟩

lemma coeffs :
    ∃ A C : Res → ℝ, ContDiffAt ℝ 15 A 0 ∧ ContDiffAt ℝ 15 C 0 ∧
      ∀ᶠ a in 𝓝 (0 : ℝ × Coords), ∀ H, expansion A C H a.1 a.2 =
        a.1 ^ 2 * ((X (cut a)).f + a.1 ^ 3 * H (cut a)) := by
  obtain ⟨C, A, dc, da, e⟩ := sp.small
  refine ⟨fun p => (A p).f, fun p => (C p).f, da.snd.snd.snd, dc.snd.snd.snd, ?_⟩
  filter_upwards [tendsto_cut.eventually e] with a h
  intro H
  rw [sub_eq_iff_eq_add.mp h]
  simp only [expansion, cut, Coords.f, Coords.z, Res.μ, Res.v]
  vector

end Splice

lemma tendsto_col : Tendsto (col 0) (𝓝 0) (𝓝 0) :=
  continuousAt_const.prodMk (continuousAt_const.prodMk
    (continuousAt_const.prodMk continuousAt_id))

lemma tendsto_base : Tendsto base (𝓝 0) (𝓝 0) :=
  tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_col)

lemma tendsto_entry : Tendsto (fun b => ((0 : ℝ), col 0 b)) (𝓝 0) (𝓝 0) :=
  tendsto_const_nhds.prodMk_nhds tendsto_col

lemma cut_base (b : ℝ) : Tendsto cut (𝓝 (0, col 0 b)) (𝓝 (base b)) := by
  simpa only [cut_at, base] using continuous_cut.tendsto (0, col 0 b)

lemma binding_stays {X : Res → Coords} {H : Res → ℝ} {b : ℝ} {n : ℕ}
    (dx : ContDiffAt ℝ 15 X (base b)) (dH : ContDiffAt ℝ 15 H (base b))
    (face : X (base b) = col 0 b) (hn : n ≠ 0) :
    Tendsto (fun p => (X p).f + p.μ ^ n * H p) (𝓝 (base b)) (𝓝 b) := by
  refine cdtendsto (k := 15) ?_ ?_
  · unfold Coords.f Coords.z Res.μ
    cd [dx, dH]
  · rw [face, show (base b).μ = 0 from rfl, zero_pow hn, zero_mul, add_zero]; rfl

lemma result_model (scale : LaunchScale) (m : Model) (early : Early m) (late : Tail m) :
    Result m.s m.m := by
  obtain ⟨r, P, hr, hp, cov, X, u, d, sp, reach⟩ := early
  obtain ⟨B, B0, tail⟩ := late
  obtain ⟨A, C, dA, dC, e⟩ := sp.coeffs
  have ready := (tendsto_col.eventually sp.face.eventually_nhds).and
    ((tendsto_base.eventually ((sp.smooth.eventually (by decide)).and
      ((sp.speed.eventually (by decide)).and (sp.correction.eventually (by decide))))).and
    (tendsto_entry.eventually ((reach.and (e.and (tendsto_cut.eventually sp.eqn))).eventually_nhds)))
  refine ⟨r, P, hr, hp, cov, B, A, C, B0, dA, dC, ?_, ?_⟩
  · filter_upwards [ready.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with b ⟨face, ⟨dx, du, _⟩, w⟩ (hb : 0 < b) (hb' : b < 1)
    obtain ⟨_, df, jet, det⟩ := tail (√b) (by positivity) (by simpa using Real.sqrt_lt_sqrt hb.le hb')
    obtain ⟨H, dH, j, k⟩ := overlap scale hb dx du face df jet det
    refine ⟨H, dH, j, ?_⟩
    have t := binding_stays (n := 3) dx dH face.self_of_nhds.1 (by decide)
    filter_upwards [w, (cut_base b).eventually k,
      (t.comp (cut_base b)).eventually (lt_mem_nhds hb)]
      with a ⟨r', e', _⟩ det' sign
    intro ha
    rw [e' H]
    refine ⟨mul_pos (pow_pos ha _) sign, ?_⟩
    intro c x hc hg hx
    exact ((r' ha).2 c x hc hg hx).detect (det' ha (r' ha).1)
  · have tend : Tendsto (fun b => -b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_neg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [tend.eventually ready, self_mem_nhdsWithin]
      with b ⟨face, ⟨dx, _, dd⟩, w⟩ (hb : 0 < b)
    have t := binding_stays (n := 1) dx dd face.self_of_nhds.1 (by decide)
    filter_upwards [w, (t.comp (cut_base (-b))).eventually (gt_mem_nhds (neg_lt_zero.mpr hb))]
      with a ⟨r', _, eqn⟩ sign
    intro ha c x hc hg hx
    refine ((r' ha).2 c x hc hg hx).slow ?_
    rw [eqn.2, add_lt_iff_neg_left]
    refine mul_neg_of_pos_of_neg (pow_pos ha _) ?_
    simpa only [Function.comp_apply, pow_one] using sign

theorem assemble (scale : LaunchScale)
    (early : ∀ m, Early m) (late : ∀ m, Tail m) : Spec :=
  reduce_units fun m => result_model scale m (early m) (late m)

public theorem spec : Spec := assemble launch_scale (early normal) late

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel
