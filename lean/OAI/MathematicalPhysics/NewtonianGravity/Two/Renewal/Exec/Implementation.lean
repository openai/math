module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Hardware
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Certificate
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Job
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Program
import OAI.MathematicalPhysics.NewtonianGravity.Taylor
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

open Filter Set Metric

variable {d : ℕ} {c : Config d}

/-! ## The centered embeddings -/

/-- All draws close to the packet model at one role are close after centering
to the same linear map. -/
def RoundDraw (l : Layout d) (i : Fin l.n) (L : PC d →L[ℝ] PC d)
    (k : ℕ) (r N δ : ℝ) : Prop :=
  ∀ draw : Aut d, (∀ x ∈ closedBall 0 r, l.Close k N δ (.refl _) i draw x) →
  ∀ x ∈ closedBall 0 r, CBound k (fun z => draw z - draw 0 - L z) x N⁻¹

theorem round (l : Layout d) (i : Fin l.n) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ L : PC d →L[ℝ] PC d, Symp.Preserves (std d) (std d) L ∧
      ∀ᶠ N : ℝ in atTop, ∀ δ ≤ (N ^ 4)⁻¹, RoundDraw l i L k r N δ := by
  let w := l.h i
  let L := fderiv ℝ w.act 0
  refine ⟨L, ?_, ?_⟩
  · have h := w.isChart.preserves 0
    rwa [one_smul] at h
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left ..
  obtain ⟨B, hB⟩ := (w.finite_toSet.image (fun a => |a.2|)).bddAbove
  obtain ⟨M, hM⟩ := Word.exists_cBound d (k + 2) w.length B R
  specialize hM w le_rfl (fun _ ha => hB (mem_image_of_mem _ ha))
  let K := 2 ^ k * lipCoeff k R * M
  filter_upwards [eventually_ge_atTop (2 + K * R ^ 2), eventually_ge_atTop 1]
    with N large hN δ hδ draw hd x hx
  let p := N ^ 4
  have hp : 1 ≤ p := one_le_pow₀ hN
  have hxR := (mem_closedBall_zero_iff.mp hx).trans (show r ≤ R from le_max_right ..)
  -- Zoom the fixed map at zero. Its quadratic remainder costs K p (R/p)^2.
  have pn : 0 < p := zero_lt_one.trans_le hp
  have nn : 0 ≤ R := zero_le_one.trans hR
  have D : CBound k (fun z => p⁻¹ • z) x (p⁻¹ * R) := by
    simpa only [abs_of_pos (inv_pos.mpr pn)] using
      ((CBound.id (k := k)).mono (max_le hR hxR)).const_smul p⁻¹
  have dp : p⁻¹ * R ≤ R := mul_le_of_le_one_left nn (inv_le_one_of_one_le₀ hp)
  have seg := (convex_closedBall (0 : PC d) R).segment_subset
    (mem_closedBall_zero_iff.mpr (D.norm_le.trans dp)) (mem_closedBall_self nn)
  have h := (CBound.comp_sub_quad (b := fun _ => 0) (δ := p⁻¹ * R)
    (fun z hz => hM _ (mem_closedBall_zero_iff.mp (seg hz)))
    (D.mono dp).sub_center (CBound.zero.mono nn).sub_center
    (by simpa only [sub_zero] using D)).const_smul p
  simp only [sub_zero, map_smul, smul_sub, smul_inv_smul₀ pn.ne', abs_of_pos pn] at h
  -- Replacing by the actual drawing (and centering) costs another 2δ.
  have h₁ := (hd x hx).of_le (Nat.le_succ _)
  have h₀ := (CBound.const (k := k) (x := x) _).mono
    ((hd 0 (mem_closedBall_self hr.le)).norm_le)
  change CBound _ (fun z => draw z - p • w.act (p⁻¹ • z)) _ _ at h₁
  change CBound _ (fun _ => draw 0 - p • w.act (p⁻¹ • 0)) _ _ at h₀
  rw [smul_zero] at h₀
  refine (((h₁.sub h₀).add h).congr (Eventually.of_forall fun z => ?_)).mono ?_
  · dsimp only [L]
    rw [sub_sub_sub_comm, sub_add_sub_cancel]
  · change δ + δ + p * (K * (p⁻¹ * R) ^ 2) ≤ _
    rw [show p * (K * (p⁻¹ * R) ^ 2) = (K * R ^ 2) * p⁻¹ by est [pn]]
    dsimp only [p]
    est [large, hδ, hN]

theorem centered {s : Setup c} {e : Env c} (f : Fleet s)
    {L : PC d →L[ℝ] PC d}
    (hr : RoundDraw (s.L true) ⟨0, f.pos _⟩ L s.k c.radius c.N s.δ)
    (offset : ∀ a z, e.home a z = e.home a 0 + c.M⁻¹ • z)
    (j) :
    let b := f.normal e false true j f.w.first
    ∀ x ∈ c.disk, CBound s.k (fun z => c.M • (b z - b 0) - L z) x c.N⁻¹ := by
  intro b x hx
  let h := f.basic.chart true 0
  refine (hr h (f.drawing (Frame.refl subset_rfl) ⟨0, f.pos true⟩).2 x hx).congr
    (Eventually.of_forall fun z => ?_)
  obtain ⟨a, ha⟩ : ∃ a, b = h.trans (e.home a) := by
    rw [show b = _ from f.normal_eq e _ _ _ _, Wheel.first]
    simp only [Nat.zero_mod]
    exact ⟨_, rfl⟩
  beta_reduce
  rw [ha, Equiv.trans_apply, Equiv.trans_apply, offset _ (h z), offset _ (h 0),
    add_sub_add_left_eq_sub, ← smul_sub, smul_inv_smul₀ c.M_pos.ne']

/-! ## Scale bounds -/

def WordBound (d k B : ℕ) (r R : ℝ) : Prop :=
  ∀ w : Word d, w.length ≤ B → (∀ a ∈ w, |a.2| ≤ B) →
    ∀ x, ‖x‖ ≤ r → CBound (k + 1) w.act x R

lemma bound (d k B : ℕ) (r : ℝ) :
    ∃ R, 1 ≤ R ∧ r ≤ R ∧ WordBound d k B r R := by
  obtain ⟨u, h⟩ := Word.exists_cBound d (k + 1) B B r
  refine ⟨max (max 1 r) u, le_max_of_le_left (le_max_left ..),
    le_max_of_le_left (le_max_right ..), ?_⟩
  exact fun w hw hw' x hx => (h w hw hw' x hx).mono (le_max_right ..)

lemma covers (hq : c.req.Valid) (hv : c.Valid) {B k R T} (ht : c.Modeled B T)
    (hb : WordBound d k B c.radius R) (t) : Covers k R c.radius (c.overlay t) := by
  have disk v (h : v ∈ c.overlay t) : v.K ⊆ c.disk ∧ v.image ⊆ c.disk := by
    have actual (mem : v ∈ c.slot t) : v.K ⊆ c.disk ∧ v.image ⊆ c.disk :=
      ⟨(hv.input t v mem).trans ball_subset_closedBall,
        (hv.output t v mem).trans ball_subset_closedBall⟩
    rw [Config.overlay] at h
    split at h
    · rcases h with h | ⟨a, ha, rfl⟩
      · exact actual h
      have box (b) : a.box b ⊆ c.disk :=
        fun x hx => closedBall_subset_closedBall hv.radius.le (hq.room ⟨a, ha, b, hx⟩)
      exact ⟨box false, (a.ghost_image.symm ▸ box true)⟩
    · exact actual h
  exact ⟨fun v h => (disk v h).1, fun v h => (disk v h).2,
    fun v h x hx => hb _ ((ht t).length v h) (fun a ha => ((ht t).coeffs v h a ha).1) x
      (mem_closedBall_zero_iff.mp ((disk v h).1 hx))⟩

lemma quad (c : Config d) (room : Interpolation.cost 3 ≤ c.N)
    (f : VF d) (hf : IsPoly 2 f) (hv : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ (c.N ^ 4)⁻¹) :
    CBound 2 f 0 (c.N ^ 3)⁻¹ := by
  refine ⟨(hf.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, fun j hj => ?_⟩
  have nn := inv_nonneg.mpr (pow_nonneg c.N_pos.le 4)
  have h := Interpolation.deriv_le (x := 0) (f := f) (n := 3) zero_lt_one
    (fun _ _ => (hf.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    (fun x hx => hv x (mem_closedBall_zero_iff.mp hx))
    (fun y _ => by rw [show 3 = 2 + 1 from rfl, hf.vanishes, norm_zero, zero_mul]; exact nn)
    (hj.trans (by decide))
  rw [one_pow, mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_right room nn).trans ?_)
  rw [show 4 = 1 + 3 from rfl, pow_add, pow_one, mul_inv,
    mul_inv_cancel_left₀ c.N_pos.ne']

/-! ## Assembly at a single resolution -/

lemma registers (s : Setup c) (w : Wheel) (hq : w.Q ≤ resolution c.n ^ 500) :
    Nonempty (w.Role ⊕ w.Role ↪ c.Reg) := by
  have hn : 2 ≤ resolution c.n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_ofNat]
    exact s.roomy.two_le_N
  let := s.config.finite_reg
  let := Fintype.ofFinite c.Reg
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← mul_two]
  refine (Nat.mul_le_mul hq hn).trans (le_trans ?_ s.config.regs)
  rw [← pow_succ]
  exact pow_le_pow_right₀ (one_le_two.trans hn) (by decide)

lemma fleet (s : Setup c) {W B T basic}
    (hk : 1 ≤ s.k) (hu : 2 ≤ s.size false) (uv : s.size true = s.size false + 1)
    (modeled : c.Modeled B T)
    (le : ∀ p, s.size p ≤ W) (width : W * W ≤ c.lanes.w)
    (ready : Job.Ready s.job c.lanes W c.n B c.radius T basic)
    (scale : (s.size true + 8 * s.k) * s.k ≤ c.n) :
    ∃ f : Fleet s, f.cost = Fleet.totalCost (Nat.card c.Tok) W := by
  let := s.config.finite_low
  let := s.config.finite_tok
  let := Fintype.ofFinite c.Tok
  obtain ⟨Q, J, A, A', D, lt, bound, fw, bw, reg, ⟨pf⟩, ⟨pb⟩, ⟨pr⟩⟩ :=
    Counts.choose_counts hu uv hk scale s.config.lows
  let w : Wheel := ⟨Q, J, lt⟩
  obtain ⟨regs⟩ := registers s w bound
  let f : Fleet s := {
    w
    bound
    trucks := fun p => if p then A' else A
    groups := D
    transfer_eq := by
      intro p
      cases p
      · exact fw
      · exact bw
    weave_eq := reg
    transfer_colors := by
      intro p
      cases p
      · exact pf
      · exact pb
    weave_colors := pr
    registers := regs
    T, B, W, modeled, basic, ready, le, width
    pos := by intro p; cases p <;> omega
    tokens := Finset.univ.toList
    all := fun t => Finset.mem_toList.mpr (Finset.mem_univ t)
    nodup := Finset.nodup_toList _
  }
  have len : f.tokens.length = Nat.card c.Tok :=
    (Finset.length_toList _).trans (Finset.card_univ.trans Nat.card_eq_fintype_card.symm)
  exact ⟨f, congrArg (fun n => Fleet.totalCost n W) len⟩

/-! ## Choices before the limit -/

/-- Supply implementation using cancellation estimates, digit hardware and job placements. -/
public theorem implementation (toolkit : Toolkit) (hw : Hardware) (jobs : Job.Jobs) :
    Implementation := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, 100000000 ≤ C := ⟨_, le_rfl⟩
  refine ⟨C, by omega, ?_⟩
  intro d hd q hq k H hk
  let i : Fin d := ⟨0, Nat.zero_lt_of_lt hd⟩
  let D := H + 1
  obtain ⟨L, hu, uv, kits⟩ := toolkit hd k D C (by omega) i
  obtain ⟨Tok, T, B, r, fin, valid, hr, hard⟩ := hw hd hC q hq
  have pos (p) : 0 < (L p).n := by cases p <;> omega
  obtain ⟨vmax, upper⟩ := (finite_range (fun t => Nat.card (T t).Index)).bddAbove
  obtain ⟨W, le, prepare⟩ := jobs hd L pos vmax
  obtain ⟨lanes, vl, w, hard⟩ := hard (W * W)
  have room : W ≤ lanes.w := by
    rw [w]
    exact Nat.le_mul_of_pos_left W ((pos true).trans_le (le true))
  obtain ⟨tag, tags⟩ := (finite_range (fun b => ‖lanes.tag b‖)).bddAbove
  obtain ⟨R, hR, rR, bound⟩ := bound d k B r
  have rp := hq.pos.trans hr
  obtain ⟨A, pa, zoom⟩ := round (L true) ⟨0, pos true⟩ k rp
  refine ⟨A, R, pa, hR, ?_⟩
  -- Thus even the operation bound is constant. Take the resolution large.
  have tall : Tendsto (fun n => (resolution n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by decide : (1 : ℕ) < 16))
  have big := tendsto_atTop.1 tall
  have prep := prepare k C (D + 30) B R r hR rp rR T valid
    (fun t => upper (mem_range_self t)) lanes vl room
  filter_upwards [
    hard, kits R hR, prep, eventually_ge_atTop (Fleet.totalCost (Nat.card Tok) W),
    eventually_ge_atTop (((L true).n + 8 * k) * k), big 2,
    big ((k + 1).factorial * R ^ (k + 1)), big tag, big (Interpolation.cost 3), tall.eventually zoom
  ] with n hn kit plans ops scale two comp tag_le factor zoom
  -- Hardware, toolkit, jobs ready.
  obtain ⟨ports, slot, air, v, m, prog⟩ := hn
  obtain ⟨compile, enc⟩ := kit
  obtain ⟨basic, ready⟩ := plans
  let c : Config d := {
    toPorts := ports, C, n, req := q, radius := r, lanes, Tok, slot, air
  }
  have roomy : Roomy c k R :=
    ⟨hq, rR, hR, show 12000 ≤ 3 * C by omega, two, comp,
      fun b => le_trans (tags (mem_range_self b)) tag_le, quad c factor⟩
  let s : Setup c := {
    k, R, δ := (c.M ^ (D + 30))⁻¹, ε := (c.M ^ D)⁻¹, axis := i, L, compile
    ε_nn := inv_nonneg.mpr (pow_nonneg c.M_pos.le _)
    encodes := enc
    roomy
    config := v
    covers := covers hq v m bound
  }
  -- Choose counts and give the hardware its program. Assemble the scheme.
  obtain ⟨f, cost⟩ := fleet s hk hu uv m le w.symm.le ready scale
  obtain ⟨e, shifts, cut⟩ := f.execute (cost.trans_le ops) prog
  obtain ⟨sch, base, cert⟩ := shifts.certified
  have tol : c.M * s.ε = (c.M ^ H)⁻¹ := by
    change c.M * (c.M ^ (H + 1))⁻¹ = _
    rw [pow_succ', mul_inv, mul_inv_cancel_left₀ c.M_pos.ne']
  rw [tol] at cert
  refine ⟨_, sch, ?_, cert⟩
  have little : s.δ ≤ (c.N ^ 4)⁻¹ :=
    inv_anti₀ (pow_pos c.N_pos _) ((s.pow_le_M (by decide)).trans
      (le_self_pow₀ c.one_le_M (by omega)))
  rw [Scheme.Centered, base, cut]
  exact fun j => centered f (zoom _ little) shifts.valid.offset j

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
