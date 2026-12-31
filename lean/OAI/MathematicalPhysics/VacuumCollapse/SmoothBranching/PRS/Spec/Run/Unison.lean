module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.RunSolver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn.Gear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem

/-!
# Joint energy regularity

Final energy and joint regularity for packet equations, including the
through-horizon mode.

* For regular segments, energy regularity of initial data propagates,
  even if driving data are continuous only in time. Joint regularity
  follows locally.
* For a singular crossing, after a regular integrating factor, use
  the joint scalar Euler lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter Function
open scoped Topology ContDiff FastInstances FastInstances.Normed Tempo Presto Allegro

namespace Unison
open SmoothBranching.Extensions

open Volterra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [CompleteSpace E] {n : ℕ}

/-! ## Finite segment -/

section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : X} {Y : ℝ → X → E} {a b : ℝ} {path : ℝ → H}

private def table {F : Type*} [NormedAddCommGroup F]
    (path : ℝ → H) (a b : ℝ) (f : H × X → F) (x : X) : C(uIcc a b, F) :=
  ContinuousMap.mkD (fun t => f (path t, x)) 0

local instance segmentCompact (a b : ℝ) : CompactSpace (uIcc a b) :=
  isCompact_iff_compactSpace.mp isCompact_uIcc

private theorem tab_ok {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : H × X → F}
    (cp : ContinuousOn path (uIcc a b))
    (cf : ∀ t ∈ uIcc a b, ContDiffAt ℝ n f (path t, x)) :
    ContDiffAt ℝ n (table path a b f) x ∧
    ∀ᶠ e in 𝓝 x, ∀ t ∈ uIcc a b, atTime (table path a b f e) t = f (path t, e) := by
  constructor
  · exact contDiffAt_mkD (γ := ⟨_, cp.domRestrict⟩) (r₀ := fun p => f (p.2, p.1))
      (fun t => (cf _ t.property).comp (x, path t) (contDiffAt_snd.prodMk contDiffAt_fst)) (by simp)
  have h : ∀ᶠ e in 𝓝 x, ∀ y ∈ path '' uIcc a b, ContDiffAt ℝ n f (y, e) := by
    refine Cross.tube (isCompact_uIcc.image_of_continuousOn cp)
      (P := fun p => ContDiffAt ℝ n f (p.2, p.1)) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (continuousAt_snd.prodMk continuousAt_fst).eventually
      ((cf _ ht).eventually (by simp))
  filter_upwards [h] with e he
  have c : ContinuousOn (fun t => f (path t, e)) (uIcc a b) :=
    fun _ ht => (he _ ⟨_, ht, rfl⟩).continuousAt.comp_continuousWithinAt (f := fun s => (path s, e))
      ((cp _ ht).prodMk continuousWithinAt_const)
  intro t ht
  rw [atTime_mem (table path a b f e) ht, table, ContinuousMap.mkD_of_continuous
    (show Continuous (fun t : uIcc a b => f (path t, e)) from c.domRestrict)]
  rfl

/-- Energy (or parameter) regularity with weak time regularity:
all coefficients need only be smooth functions of a continuous path
and the parameter. -/
public theorem carry {A : H × X → E →L[ℂ] E} {g : H × X → E}
    (cp : ContinuousOn path (uIcc a b))
    (ca : ∀ t ∈ uIcc a b, ContDiffAt ℝ n A (path t, x))
    (cg : ∀ t ∈ uIcc a b, ContDiffAt ℝ n g (path t, x))
    (ini : ContDiffAt ℝ n (Y a) x)
    (h : ∀ᶠ e in 𝓝 x, ∀ t ∈ uIcc a b,
      HasDerivWithinAt (fun t => Y t e) (A (path t, e) (Y t e) + g (path t, e)) (uIcc a b) t) :
    ContDiffAt ℝ n (Y b) x := by
  obtain ⟨da, ae⟩ := tab_ok cp ca
  obtain ⟨dg, ge⟩ := tab_ok cp cg
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hb : b ∈ uIcc a b := right_mem_uIcc
  have cd := contDiffOn_univ.mp (Holo.smooth isOpen_univ
    (differentiable_ivp (E := E) ha).differentiableOn)
  have k := ((cd.restrict_scalars ℝ).of_le
    (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp_contDiffAt x
    (da.prodMk (ini.prodMk dg))
  refine ((ContinuousMap.evalCLM ℝ
    (⟨b, hb⟩ : uIcc a b)).contDiff.comp_contDiffAt x k).congr_of_eventuallyEq ?_
  filter_upwards [h, ae, ge] with e he ak gk
  let s := ivp ha (table path a b A e) (Y a e) (table path a b g e)
  obtain ⟨r, d⟩ := ivp_spec ha (table path a b A e) (Y a e) (table path a b g e)
  exact (Volterra.unique ordConnected_uIcc ha (continuous_atTime _).continuousOn
    (y := fun t => Y t e) (fun t ht => by rw [ak t ht, gk t ht]; exact he t ht) d r.symm hb).trans
    (atTime_mem s hb)

end

variable {Y : ℝ → ℝ → E} {c e : ℝ}

public theorem join {A : ℝ × ℝ → E →L[ℂ] E} {g : ℝ × ℝ → E}
    (ca : ContDiffAt ℝ n A (c, e)) (cg : ContDiffAt ℝ n g (c, e))
    (ini : ContDiffAt ℝ n (Y c) e)
    (h : ∀ᶠ p in 𝓝 (c, e),
      HasDerivAt (fun t => Y t p.2) (A p (Y p.1 p.2) + g p) p.1) :
    ContDiffAt ℝ n (uncurry Y) (c, e) := by
  let F (p : ℝ × ℝ × ℝ) := (c+p.1*(p.2.1-c), p.2.2)
  have cf : ContDiff ℝ n F :=
    (contDiff_const.add (contDiff_fst.mul (contDiff_snd.fst.sub contDiff_const))).prodMk contDiff_snd.snd
  have z t : F (t, c, e) = (c, e) := by simp [F]
  let y t p := uncurry Y (F (t, p))
  have b : uncurry Y = y 1 := by ext; simp [y, F, uncurry]
  rw [b]
  refine carry (a := 0) (A := fun p => (p.2.1-c) • A (F p))
    (g := fun p => (p.2.1-c) • g (F p)) continuousOn_id ?_ ?_ ?_ ?_
  · intro t _
    exact (contDiffAt_snd.fst.sub contDiffAt_const).smul
      ((show ContDiffAt ℝ n A (F (t, c, e)) by rw [z]; exact ca).comp (t, c, e) cf.contDiffAt)
  · intro t _
    exact (contDiffAt_snd.fst.sub contDiffAt_const).smul
      ((show ContDiffAt ℝ n g (F (t, c, e)) by rw [z]; exact cg).comp (t, c, e) cf.contDiffAt)
  · simpa [y, F] using! ini.comp (c, e) contDiffAt_snd
  · let good q := HasDerivAt (fun t => Y t q.2) (A q (Y q.1 q.2) + g q) q.1
    have near : ∀ᶠ p in 𝓝 (c, e), ∀ t ∈ uIcc 0 1, good (F (t, p)) := by
      refine Cross.tube (P := fun p => good (F (p.2, p.1))) isCompact_uIcc (fun t _ => ?_)
      have k := (cf.continuous.comp continuous_swap).tendsto ((c, e), t)
      change Tendsto _ _ (𝓝 (F (t, c, e))) at k
      rw [z] at k
      exact k.eventually h
    filter_upwards [near] with p hp
    intro t ht
    have d : HasDerivAt (fun t => c+t*(p.1-c)) (p.1-c) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (p.1-c)).const_add c
    have yp := hp t ht
    dsimp only [good] at yp
    rw [smul_apply, ← smul_add]
    exact (yp.scomp t (h := fun t => c+t*(p.1-c)) d).hasDerivWithinAt

/-! ## Regular rotation plus singular scalar -/

private theorem divide {a : ℝ × ℝ → ℂ} (ca : ContDiffAt ℝ (n+1) a (c, e)) :
    ∃ b : ℝ × ℝ → ℂ, ContDiffAt ℝ n b (c, e) ∧
      ∀ᶠ p in 𝓝 (c, e), a p = a (c, p.2) + (p.1-c) • b p := by
  let d p := segDeriv a (c, p.2) p
  have cd : ContDiffAt ℝ n d (c, e) := by
    let L (r : (ℝ × ℝ) × ℝ) := AffineMap.lineMap (c, r.1.2) r.1 r.2
    have l : ContDiff ℝ n L := by
      simp [L, AffineMap.lineMap_apply]
      fun_prop
    refine ContDiffAt.integral (n := n) (r₀ := fun p => fderiv ℝ a (L p)) contDiffAt_const contDiffAt_const
      (fun t _ => ContDiffAt.comp _ ?_ l.contDiffAt) (by simp)
    simpa [L] using ca.fderiv_right_succ
  refine ⟨fun p => d p (1, 0), cd.clm_apply contDiffAt_const, ?_⟩
  obtain ⟨r, rpos, h⟩ := Metric.mem_nhds_iff.mp
    ((ca.of_le (show 1 ≤ (n : ℕ∞ω)+1 from le_add_of_nonneg_left (by simp))).eventually (by simp))
  have mem := Metric.ball_mem_nhds (c, e) rpos
  filter_upwards [mem, (continuousAt_const.prodMk continuousAt_snd).eventually mem] with p hp hp'
  have k : d p (p-(c, p.2)) = _ :=
    segDeriv_apply_sub (fun t ht => h ((convex_ball _ _).segment_subset hp' hp ht))
  rw [← map_smul, show (p.1-c) • (1, 0) = p-(c, p.2) by ext <;> simp, k, add_sub_cancel]

private theorem prim {a : ℝ × ℝ → ℂ} (ca : ContDiffAt ℝ n a (c, e)) :
    ∃ b : ℝ × ℝ → ℂ, ContDiffAt ℝ n b (c, e) ∧
      ∀ᶠ p in 𝓝 (c, e), HasDerivAt (fun t => b (t, p.2)) (a p) p.1 := by
  refine ⟨fun p => ∫ t in c..p.1, a (t, p.2), ?_, ?_⟩
  · refine ContDiffAt.integral (n := n) (r₀ := fun p => a (p.2, p.1.2)) contDiffAt_const contDiffAt_fst
      (fun t ht => ?_) (by simp)
    have et : t = c := by simpa using ht
    subst t
    exact ca.comp ((c, e), c) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  obtain ⟨S, hS, U, hU, h⟩ := mem_nhds_prod_iff.mp (ca.eventually (by simp))
  obtain ⟨l, r, hc, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hc.1 hc.2) hU] with p hp
  have k : ContinuousOn (fun t => a (t, p.2)) (Ioo l r) :=
    fun t ht => ((show ContDiffAt ℝ n a (t, p.2) from h ⟨sub ht, hp.2⟩).continuousAt.comp
      (f := fun x => (x, p.2)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (k.mono (ordConnected_Ioo.uIcc_subset hc hp.1)).intervalIntegrable
    (k.stronglyMeasurableAtFilter isOpen_Ioo _ hp.1) (k.continuousAt (isOpen_Ioo.mem_nhds hp.1))

omit [CompleteSpace E] in
private theorem scale_cancel (t : ℝ) (a b α da db : ℂ) (d y z f : E)
    (eq : t • d = a • y + b • z + f)
    (ha : a = α + t • da) (hb : b = 0 + t • db) :
    t • (d - da • y - db • z) = α • y + f := by
  rw [smul_sub, smul_sub, eq, ha, hb, zero_add, add_smul,
    smul_assoc, smul_assoc]
  abel

/-- Joint Euler regularity in the presence of a regular rotation. -/
public theorem spiral (Ω : E →L[ℂ] E) {α : ℂ} (pos : n < α.re)
    {a b : ℝ × ℝ → ℂ} {g : ℝ × ℝ → E}
    (ca : ContDiffAt ℝ (n+1) a (c, e)) (cb : ContDiffAt ℝ (n+1) b (c, e))
    (cen : ∀ᶠ t in 𝓝 e, a (c, t) = α ∧ b (c, t) = 0)
    (cg : ContDiffAt ℝ n g (c, e))
    (eq : ∀ᶠ p in 𝓝 (c, e), ∃ d,
      (p.1 ≠ c → HasDerivAt (fun t => Y t p.2) d p.1) ∧
      (p.1-c) • d = a p • Y p.1 p.2 + b p • Ω (Y p.1 p.2) + g p)
    (off : ∀ᶠ p in 𝓝 (c, e), p.1 ≠ c → ContDiffAt ℝ n (uncurry Y) p) :
    ContDiffAt ℝ n (uncurry Y) (c, e) := by
  obtain ⟨a', ca', ha⟩ := divide ca
  obtain ⟨b', cb', hb⟩ := divide cb
  obtain ⟨A, cA, dA⟩ := prim ca'
  obtain ⟨B, cB, dB⟩ := prim cb'
  let M p := Turn.gear Ω (-A p) (-B p)
  have cm : ContDiffAt ℝ n M (c, e) :=
    feed_cd (Turn.gear_contDiff Ω) (cA.neg.prodMk cB.neg)
  have k : ContDiffAt ℝ n (fun p => M p (uncurry Y p)) (c, e) := by
    refine Cross.joint pos (Boot.act cm cg) ?_ ?_
    · filter_upwards [eq, ha, hb, dA, dB, continuousAt_snd.eventually cen]
        with p hp qa qb ua ub cc
      obtain ⟨d, dy, e⟩ := hp
      rw [cc.1] at qa
      rw [cc.2] at qb
      refine ⟨M p (d - a' p • Y p.1 p.2 - b' p • Ω (Y p.1 p.2)), fun ne => ?_, ?_⟩
      · exact hasDerivWithinAt_univ.mp
          (Turn.gear_deriv_neg Ω ua.hasDerivWithinAt ub.hasDerivWithinAt (dy ne).hasDerivWithinAt)
      · have k (x : E) : M p ((p.1-c) • x) = (p.1-c) • M p x :=
          map_smul ((M p).restrictScalars ℝ) _ x
        rw [← k, scale_cancel _ _ _ _ _ _ _ _ _ _ e qa qb, map_add, map_smul]
        rfl
    · filter_upwards [cm.eventually (by simp), off] with p hm ho ne using Boot.act hm (ho ne)
  exact (Boot.act (feed_cd (Turn.gear_contDiff Ω) (cA.prodMk cB)) k).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (Turn.gear_cancel ..).symm)

end Unison

private theorem d_proj {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    (L : E →L[ℂ] G) {w : ℝ → E} {v : E} {I : Set ℝ} {y : ℝ}
    (d : HasDerivWithinAt w v I y) :
    HasDerivWithinAt (fun t => L (w t)) (L v) I y :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt y d

variable {m : ℕ}

private theorem d_packet {w : ℝ → BandData m} {v : BandData m} {I : Set ℝ} {y : ℝ}
    (d : HasDerivWithinAt w v I y) (e : ℝ) :
    HasDerivWithinAt (fun t => w t e) (v e) I y := by
  simpa only [Packet.eval_apply] using d_proj (Packet.eval e) d

/-! ## Regular packet channel -/

@[expose] public section

namespace Trek

abbrev Line (m : ℕ) := (Gas m →L[ℂ] Gas m) × Gas m

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Coefficients factor through a path in `H`. -/
structure Form (n : ℕ) (path : ℝ → H) (coeff : H × ℝ → Line m)
    (u : ℝ → BandData m) (I : Set ℝ) : Prop where
  cont : ContinuousOn path I
  cd {y e : ℝ} : y ∈ I → e ∈ K → ContDiffAt ℝ n coeff (path y, e)
  der {y e : ℝ} : y ∈ I → 1.5 < e →
    HasDerivWithinAt (fun t => u t e)
      ((coeff (path y, e)).1 (u y e) + (coeff (path y, e)).2) I y

variable {n : ℕ} {path : ℝ → H} {coeff : H × ℝ → Line m}
    {u : ℝ → BandData m} {I : Set ℝ} {a b : ℝ}

theorem Form.carry (h : Form n path coeff u I) (sub : uIcc a b ⊆ I)
    (ini : ContDiff ℝ n (u a)) : ContDiff ℝ n (u b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro e
  by_cases he : e ∈ K
  · exact Unison.carry (Y := fun t e => u t e) (h.cont.mono sub)
      (fun _ ht => (h.cd (sub ht) he).fst)
      (fun _ ht => (h.cd (sub ht) he).snd)
      ini.contDiffAt ((lt_mem_nhds (wide he)).mono fun _ we _ ht => (h.der (sub ht) we).mono sub)
  exact (contDiffAt_const (c := (0 : Gas m))).congr_of_eventuallyEq
    (Eventually.mono (show ∀ᶠ e' in 𝓝 e, e' ∉ K from isClosed_Icc.isOpen_compl.mem_nhds he) fun _ ho =>
      Packet.vanish _ (fun l => ho (Ioo_subset_Icc_self l)))

theorem Form.joint (h : Form n path coeff u I) (ha : I ∈ 𝓝 a)
    (cp : ContDiffAt ℝ n path a) (ini : ContDiff ℝ n (u a)) :
    Joint n u a := by
  intro e he
  have c := (h.cd (mem_of_mem_nhds ha) he).comp (a, e)
    ((cp.comp (a, e) contDiffAt_fst).prodMk contDiffAt_snd)
  apply Unison.join (Y := fun t e => u t e) c.fst c.snd ini.contDiffAt
  filter_upwards [continuousAt_fst.eventually (eventually_eventually_nhds.mpr ha),
    continuousAt_snd.eventually (lt_mem_nhds (wide he))] with p ht we
  exact (h.der (mem_of_mem_nhds ht) we).hasDerivAt ht

end Trek

/-- Single-energy self coefficient of the transverse equation (and raw tail). -/
def Chord.key (c : Chord) (lam : ℂ) : Gas m →L[ℂ] Gas m :=
  c.rate • ((1+lam) • oneL - c.ray.1 • spin)

theorem cd_key {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : H} {n : ℕ∞ω} {c : H → Chord}
    (hc : ContDiffAt ℝ n c x) (lam : ℂ) :
    ContDiffAt ℝ n (fun t => (c t).key (m := m) lam) x :=
  hc.fst.snd.fst.smul (contDiffAt_const.sub (hc.snd.fst.fst.smul contDiffAt_const))

theorem key_eq {f : ℝ → Chord} (h : ContinuousOn f K) (lam : ℂ) (b : BandData m) (e : ℝ) :
    (music f).wheel lam b e = (f e).key lam (b e) :=
  wheel_eq h lam b e

end

namespace Ride

open Wing Trek

variable {I : Set ℝ} {F : Force m} {w : ℝ → Ship m} {y e : ℝ} {r : Ride}

@[expose] public def trPath (w : ℝ → Ship m) (y : ℝ) : BandData m :=
  transverse (w y)

@[expose] public def etaPath (w : ℝ → Ship m) (s : Side) (y : ℝ) : BandData m :=
  eta s (w y).2

/-! ## Transverse equation -/

private def top (r : Ride) (F : Force m) (p : (ℝ × Ship m) × ℝ) : Line m :=
  let c := treble r.g p.1.1 p.2
  (c.key r.lam,
    c.emit (state p.1.2) + c.rate • pack tr r.g F p.1.1 p.2)

private theorem topForm (h : r.Path F w I) :
    Form r.n (fun y => (y, w y)) (r.top F) (trPath w) I where
  cont := continuousOn_id.prodMk h.cont
  cd {y e} hy he := by
    have f := h.at_site hy
    have c := (r.cd_t f (wide he)).of_le r.one_less
    let p := ((y, w y), e)
    have k := contDiffAt_fst (p := p) (𝕜 := ℝ) (n := r.n)
    have pull := k.fst.prodMk contDiffAt_snd
    have ck := c.comp p pull
    have pk := joint_pack (h.reg_near hy)
      (radial_mono (r.rad f) (by omega : r.n ≤ r.n+2)).q f.wide_tr e he
    have kp := pk.comp p pull
    exact (cd_key ck r.lam).prodMk
      ((Boot.act (feed_cd Chord.cd_emit ck)
        ((state.restrictScalars ℝ).contDiff.comp_contDiffAt p k.snd)).add
          (ck.fst.snd.fst.smul kp))
  der {y e} hy we := by
    have c := r.pitch_t (h.at_site hy)
    have d := h.reg_der hy
    rw [beat_reg, trInst] at d
    refine (d_packet (d_proj sndL (d_proj sndL d)) e).congr_deriv ?_
    change (_ + (music _).noise _) e = _
    rw [Packet.add_apply, Packet.add_apply, key_eq c.cont, c.spray _ we, noise_eq c.cont, add_assoc]
    rfl

public theorem Path.tr_carry (h : r.Path F w I) {a b} (sub : uIcc a b ⊆ I)
    (ini : ContDiff ℝ r.n (trPath w a)) :
    ContDiff ℝ r.n (trPath w b) :=
  (topForm h).carry sub ini

public theorem Path.tr_joint (h : r.Path F w I) (hy : I ∈ 𝓝 y)
    (ini : ContDiff ℝ r.n (trPath w y)) :
    Joint r.n (trPath w) y :=
  (topForm h).joint hy (contDiffAt_id.prodMk (h.cd hy)) ini

/-! ## Tail equation -/

variable (r) (s : Side)

private abbrev ch := uncurry (splitBass r.g r.n s)

private def rot (p : ℝ × ℝ) : ℂ × ℂ :=
  let c := r.ch s p
  (r.τ p.1 * (c.rate * (1+r.lam) - r.shift p.1),
    r.τ p.1 * (-(c.rate*c.ray.1)))

private def tap (F : Force m) (p : ℝ × ℝ) : Gas m :=
  r.gain s p.1 • pack ta r.g F p.1 p.2

private def pushNote (F : Force m) (p : (ℝ × Ship m) × ℝ) : Gas m :=
  let c := r.ch s (p.1.1, p.2)
  r.τ p.1.1 • r.x p.1.1 ^ 7 • c.emit (r.muted p.1.1 p.1.2) +
    c.rate • r.tap s F (p.1.1, p.2)

local notation "N" => ((r.n+1 : ℕ) : ℕ∞ω)

private theorem cd_rot (h : r.site y) (he : e ∈ K) :
    ContDiffAt ℝ N (r.rot s) (y, e) := by
  have c := r.cd_b h s he
  have t := (r.cd_τ h).comp (y, e) contDiffAt_fst
  exact (t.mul ((c.fst.snd.fst.mul contDiffAt_const).sub
    ((r.cd_shift h).comp (y, e) contDiffAt_fst))).prodMk
      (t.mul (c.fst.snd.fst.mul c.snd.fst.fst).neg)

private theorem rot_c (he : 1.5 < e) :
    r.rot s (r.c, e) = (r.major, 0) := by
  have a : (r.ch s (r.c, e)).rate = -1 := by
    change (ta.pace (r.g.q r.c) e : ℂ) = _
    rw [pace_ta r.center.base he, r.hp.q_c, zero_mul, add_zero]
    norm_num
  have b : (r.ch s (r.c, e)).ray.1 = 0 := by
    change r.x r.c * _ = 0
    rw [r.x_c, zero_mul]
  dsimp only [rot]
  rw [a, b, mul_zero, neg_zero, mul_zero, shift, major, amp, ← neg_eq_iff_eq_neg.mpr r.τ_val]
  congr 1
  linear_combination -(r.L : ℂ) * r.τ_k

private theorem tap_zero (h : r.site y) (d : Dry F y) :
    r.tap s F (y, e) = 0 := by
  dsimp only [tap]
  by_cases a : s.Active (r.g.q y)
  · rw [r.dry_pack d ⟨h.base, fun _ => a.ne⟩, Packet.zero_apply, smul_zero]
  · rw [gain, ite_eq_right a, zero_smul]

variable {r}

private theorem cd_tap (h : r.Calm F I) (hy : y ∈ I) (he : e ∈ K) :
    ContDiffAt ℝ r.n (r.tap s F) (y, e) := by
  by_cases eq : y = r.c
  · subst y
    exact (contDiffAt_const (c := (0 : Gas m))).congr_of_eventuallyEq
      ((continuousAt_fst.eventually (r.center.eventually.and (h.dry hy))).mono
        fun _ ht => r.tap_zero s ht.1 ht.2)
  have d := (h.at_site hy).deck eq
  have pk := joint_pack (h.reg_near hy) (d.rad r.n).q (d.both ta) e he
  exact (((r.cd_gain d s).of_le r.one_less).comp (y, e) contDiffAt_fst).smul pk

private theorem cd_push (h : r.Calm F I) (hy : y ∈ I) (z : Ship m) (he : e ∈ K) :
    ContDiffAt ℝ r.n (r.pushNote s F) ((y, z), e) := by
  let p := ((y, z), e)
  have t := h.at_site hy
  have k := contDiffAt_fst (p := p) (𝕜 := ℝ) (n := r.n)
  have pull := k.fst.prodMk contDiffAt_snd
  have c := ((r.cd_b t s he).of_le r.one_less).comp p pull
  have m := Boot.act (((r.cd_muted t).of_le r.one_less).comp p k.fst) k.snd
  have g := Boot.act (feed_cd Chord.cd_emit c) m
  exact ((((r.cd_τ t).of_le r.one_less).comp p k.fst).smul
    (((((r.cd_x t).of_le r.one_less).comp p k.fst).pow _).smul g)).add
      (c.fst.snd.fst.smul ((cd_tap s h hy he).comp p pull))

private theorem song_algebra (τ a l z shift X g : ℂ) (y w p f : Gas m) :
    τ • (a • (l • y - z • w) - shift • y + X • p) + g • a • f =
      (τ * (a*l - shift)) • y + (τ * (-(a*z))) • w +
        (τ • X • p + a • g • f) := by
  module

private theorem song (h : r.Path F w I) (hy : y ∈ I) (we : 1.5 < e) :
    ∃ d, (y ≠ r.c → HasDerivWithinAt (fun t => etaPath w s t e) d I y) ∧
      (y-r.c) • d =
        (r.rot s (y, e)).1 • etaPath w s y e +
        (r.rot s (y, e)).2 • spin (etaPath w s y e) +
        r.pushNote s F ((y, w y), e) := by
  obtain ⟨D, der, eq⟩ := h.sing_der hy
  have p := r.pitch_b (h.at_site hy) s
  refine ⟨eta s D e, fun ne => d_packet (d_proj (eta s) (der ne)) e, ?_⟩
  rw [← Complex.coe_smul, ← Packet.smul_apply, ← map_smul, Complex.coe_smul, eq,
    beat_eta, pedal_eq, hiss, smul_apply, taInst]
  simp only [Packet.add_apply, Packet.smul_apply, Packet.sub_apply]
  rw [wheel_eq p.cont, p.spray _ we, noise_eq p.cont]
  exact song_algebra ..

private def low (r : Ride) (s : Side) (F : Force m) (p : (ℝ × Ship m) × ℝ) : Line m :=
  let a := r.rot s (p.1.1, p.2)
  (p.1.1-r.c)⁻¹ • (a.1 • oneL + a.2 • spin, r.pushNote s F p)

private theorem lowForm (h : r.Path F w I) (ne : r.c ∉ I) :
    Form r.n (fun y => (y, w y)) (r.low s F) (etaPath w s) I where
  cont := continuousOn_id.prodMk h.cont
  cd {y e} hy he := by
    let p := ((y, w y), e)
    have k := (contDiffAt_fst (p := p) (𝕜 := ℝ) (n := r.n)).fst
    have a := ((r.cd_rot s (h.at_site hy) he).of_le r.one_less).comp p (k.prodMk contDiffAt_snd)
    have nz : y ≠ r.c := by rintro rfl; exact ne hy
    exact ((k.sub contDiffAt_const).inv (sub_ne_zero.mpr nz)).smul
      (((a.fst.smul contDiffAt_const).add (a.snd.smul contDiffAt_const)).prodMk
        (cd_push s h.toCalm hy _ he))
  der {y e} hy we := by
    obtain ⟨d, der, eq⟩ := song s h hy we
    have nz : y ≠ r.c := by rintro rfl; exact ne hy
    apply (der nz).congr_deriv
    calc
      _ = _ := (inv_smul_smul₀ (sub_ne_zero.mpr nz) d).symm
      _ = _ := by rw [eq, smul_add]; rfl

variable {s}

public theorem Path.eta_carry (h : r.Path F w I) {a b}
    (sub : uIcc a b ⊆ I) (ne : r.c ∉ uIcc a b)
    (ini : ContDiff ℝ r.n (etaPath w s a)) :
    ContDiff ℝ r.n (etaPath w s b) :=
  (lowForm s (h.mono sub) ne).carry (Subset.refl _) ini

public theorem Path.eta_joint (h : r.Path F w I) (hy : I ∈ 𝓝 y)
    (ne : y ≠ r.c) (ini : ContDiff ℝ r.n (etaPath w s y)) :
    Joint r.n (etaPath w s) y := by
  have hn : I \ {r.c} ∈ 𝓝 y := inter_mem hy (eventually_ne_nhds ne)
  exact (lowForm (I := I \ {r.c}) s (h.mono sdiff_subset) (fun l => l.2 rfl)).joint hn
    (contDiffAt_id.prodMk (h.cd hy)) ini

public theorem Path.eta_cross (h : r.Path F w I) (hc : I ∈ 𝓝 r.c)
    (ini : ∀ᶠ y in 𝓝 r.c, y ≠ r.c → ContDiff ℝ r.n (etaPath w s y)) :
    Joint r.n (etaPath w s) r.c := by
  have near := eventually_eventually_nhds.mpr hc
  intro e he
  have c := (r.cd_rot s r.center he).of_le
    (show (r.n : ℕ∞ω) + 1 ≤ N by norm_cast)
  have cw := (h.cd hc).comp (r.c, e) contDiffAt_fst
  have g := (cd_push s h.toCalm (mem_of_mem_nhds hc) (w r.c) he).comp
    (r.c, e) ((contDiffAt_fst.prodMk cw).prodMk contDiffAt_snd)
  refine Unison.spiral (Y := fun y e => etaPath w s y e) spin r.major_large c.fst c.snd ?_ g ?_ ?_
  · filter_upwards [lt_mem_nhds (wide he)] with t ht
    exact ⟨congrArg Prod.fst (r.rot_c s ht), congrArg Prod.snd (r.rot_c s ht)⟩
  · filter_upwards [continuousAt_fst.eventually near, continuousAt_snd.eventually
      (lt_mem_nhds (wide he))] with p hp we
    obtain ⟨d, der, eq⟩ := song s h (mem_of_mem_nhds hp) we
    exact ⟨d, fun ne => (der ne).hasDerivAt hp, eq⟩
  · filter_upwards [continuousAt_fst.eventually near, continuousAt_fst.eventually ini]
      with p hp hi ne
    exact (h.eta_joint hp ne (hi ne)).any p.2

/-! ## Profile reconstruction -/

open Side

@[expose] public section

variable {P : Profile m}

/-- Packet energy regularity of a lifted state. -/
structure Clear (r : Ride) (v : Ship m) : Prop where
  tr : ContDiff ℝ r.n (transverse v)
  eta : ∀ s, ContDiff ℝ r.n (eta s v.2)

theorem cd_packet_zero (n : ℕ) :
    ContDiff ℝ n (0 : BandData m) := by
  change ContDiff ℝ n (fun e => (0 : BandData m) e)
  simp only [Packet.zero_apply]
  exact contDiff_const

theorem clear_embark (h : r.deck y) (hp : ∀ᶠ t in 𝓝 y, P.RegAt r.g r.n t) :
    r.Clear (r.embark P y) := by
  refine ⟨(joint_pack hp (h.rad _).q (h.both tr)).cd, fun s => ?_⟩
  rw [eta_embark, board]
  split
  · have c := (joint_pack hp (h.rad _).q (h.both ta)).cd
    change ContDiff ℝ r.n (fun e => (_ • pack ta r.g P y) e)
    simp only [Packet.smul_apply]
    exact contDiff_const.smul c
  · exact cd_packet_zero _

def side (r : Ride) (y : ℝ) := if Side.lo.Active (r.g.q y) then Side.lo else Side.hi

theorem side_eq (a : s.Active (r.g.q y)) : r.side y = s := by
  cases s
  · exact ite_eq_left a
  · exact ite_eq_right a.other

def tape (r : Ride) (w : ℝ → Ship m) : Wing → ℝ → BandData m
  | tr => trPath w
  | ta => fun y => r.weight y • etaPath w (r.side y) y

/-- Profile pictured by a path. -/
def picture (r : Ride) (w : ℝ → Ship m) : Profile m :=
  (fun y => state (w y), fun y => unpack (r.g.q y) (r.tape w · y))

theorem picture_dump (w : ℝ → Ship m) (h : r.deck y) (a : s.Active (r.g.q y)) :
    packets r.g (r.picture w) y = r.dump s y (w y) := by
  have k (v) : pack v r.g (r.picture w) y = r.tape w v y :=
    pack_unpack (f := (r.tape w · y)) (fun _ _ => rfl) (h.both v)
  rw [packets, k, k, tape, tape]
  dsimp only
  rw [side_eq a]
  rfl

theorem picture_zero (hz : w y = 0) (r : Ride) : (r.picture w).IsAt y 0 := by
  have e (v) : r.tape w v y = 0 := by
    cases v <;> simp [tape, trPath, etaPath, hz]
  constructor
  · change state (w y) = 0
    rw [hz, map_zero]
  · intro z _
    change r.tape w _ y _ = 0
    rw [e, Packet.zero_apply]

theorem picture_embark (h : r.deck y) (hp : P.RegAt r.g r.n y) (eq : w y = r.embark P y) :
    (r.picture w).IsAt y P := by
  constructor
  · change state (w y) = _
    rw [eq]
    rfl
  intro z hz
  have e : (r.tape w · y) = (fun v => pack v r.g P y) := by
    funext v
    cases v
    · dsimp only [tape, trPath]
      rw [eq]
      rfl
    · obtain ⟨s, a⟩ := exists_active h.ne
      dsimp only [tape, etaPath]
      rw [side_eq a, eq, eta_embark, board, ite_eq_left a, smul_inv_smul₀ (r.weight_ne h)]
  change unpack _ (r.tape w · y) z = _
  rw [e, unpack_pack hp h.base hz]

theorem Path.tape_joint (h : r.Path F w I) (hy : I ∈ 𝓝 y)
    (ht : ContDiff ℝ r.n (trPath w y)) (hc : y ≠ r.c → r.Clear (w y))
    (v : Wing) (hv : Wide v (r.g.q y)) :
    Joint r.n (r.tape w v) y := by
  cases v
  · exact h.tr_joint hy ht
  have d : r.deck y := ⟨h.at_site (mem_of_mem_nhds hy), hv.exists_ rfl⟩
  obtain ⟨s, a⟩ := exists_active d.ne
  have j := h.eta_joint hy d.ne_c ((hc d.ne_c).eta s)
  intro e he
  have weight := ((r.cd_weight d.toSite).of_le r.one_less).comp (y, e) contDiffAt_fst
  refine (weight.smul (j e he)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (a.eventually d.dq.continuousAt)] with p ap
  dsimp only [tape]
  rw [side_eq ap, Packet.smul_apply]
  rfl

theorem Path.picture_reg (h : r.Path F w I) (hy : I ∈ 𝓝 y)
    (ht : ContDiff ℝ r.n (trPath w y)) (hc : y ≠ r.c → r.Clear (w y)) :
    (r.picture w).RegAt r.g r.n y := by
  have d := h.at_site (mem_of_mem_nhds hy)
  have q := (radial_mono (r.rad d) (by omega : r.n ≤ r.n+2)).q
  exact ⟨(state.restrictScalars ℝ).contDiff.comp_contDiffAt y (h.cd hy),
    fun _ hz => cd_unpack q d.base (h.tape_joint hy ht hc) hz, unpack_banded (r.g.q y) (r.tape w · y)⟩

theorem Path.picture_reduced (h : r.Path F w I) (hy : I ∈ 𝓝 y) (ne : y ≠ r.c)
    (hc : ∀ᶠ t in 𝓝 y, r.Clear (w t)) :
    ReducedAt r.g r.lam r.n F (r.picture w) y := by
  have m := mem_of_mem_nhds hy
  have d := (h.at_site m).deck ne
  obtain ⟨s, a⟩ := exists_active d.ne
  refine r.descend d (h.reg m) ?_ (h.line hy ne) a ?_
  · filter_upwards [hc, eventually_eventually_nhds.mpr hy] with t ct ht
    exact h.picture_reg ht ct.tr (fun _ => ct)
  · filter_upwards [d.eventually, a.eventually d.dq.continuousAt] with t dt at'
    exact picture_dump w dt at'

/-! ## Sealing across the horizon -/

private theorem inactive (a : ¬s.Active (r.g.q y)) (eq : w y = r.embark P y) :
    etaPath w s y = 0 := by
  rw [etaPath, eq, eta_embark, board, ite_eq_right a]

private theorem pair_active (a : s.Active (r.g.q y)) (eq : w y = r.embark P y) :
    etaPath w lo y + etaPath w hi y = etaPath w s y := by
  cases s
  · rw [inactive (s := hi) a.other eq, add_zero]
  · rw [inactive (s := lo) a.other eq, zero_add]

private theorem bottle_eq (h : r.deck y) (hp : P.RegAt r.g r.n y)
    (eq : w y = r.embark P y) (we : 1.5 < e) :
    (r.g.q y ^ r.L)⁻¹ • P.gas y (Pair.zTail (r.g.q y) e) =
      etaPath w lo y e + etaPath w hi y e := by
  obtain ⟨s, a⟩ := exists_active h.ne
  have c : ta.Chart (r.g.q y) e := ⟨h.base, we, fun _ => h.ne⟩
  change _ • P.gas y (ta.z _ e) = _
  rw [← Packet.add_apply, pair_active a eq, etaPath, eq, eta_embark, board, ite_eq_left a,
    Packet.smul_apply, ← pack_chart hp c, ← Complex.coe_smul, Complex.ofReal_inv,
    Complex.ofReal_pow, weight, x, xc, (depth_even r.n).neg_pow]

theorem Path.seal (h : r.Path F w I) (hc : I ∈ 𝓝 r.c)
    (ht : ContDiff ℝ r.n (trPath w r.c))
    (off : ∀ᶠ y in 𝓝 r.c, y ≠ r.c →
      (∀ᶠ t in 𝓝 y, P.RegAt r.g r.n t) ∧ w y = r.embark P y)
    (eq : P.IsAt r.c (r.picture w)) :
    ReducedAt r.g r.lam r.n F P r.c ∧ Sealed r.g r.c r.n P := by
  have near := off.and r.center.eventually
  constructor
  · refine ⟨(h.picture_reg hc ht (by simp)).congr ?_, fun ne => (ne (r.hp.q_c _)).elim⟩
    filter_upwards [near] with y hy
    by_cases e : y = r.c
    · exact e ▸ eq
    · exact (picture_embark (hy.2.deck e) (hy.1 e).1.self_of_nhds (hy.1 e).2).symm
  have joint s : Joint r.n (etaPath w s) r.c := by
    apply h.eta_cross hc
    filter_upwards [near] with y hy ne
    have clear : r.Clear (w y) := by
      rw [(hy.1 ne).2]
      exact clear_embark (hy.2.deck ne) (hy.1 ne).1
    exact clear.eta s
  intro e he
  refine ((joint lo e he).add (joint hi e he)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually near,
    continuousAt_snd.eventually (lt_mem_nhds (wide he))] with ⟨y, t⟩ hy wt
  by_cases ne : y = r.c
  · subst y
    simp [r.hp.q_c, etaPath, h.c_eta (mem_of_mem_nhds hc)]
  · exact bottle_eq (hy.2.deck ne) (hy.1 ne).1.self_of_nhds (hy.1 ne).2 wt

/-! ## Trace -/

variable {l : Filter ℝ}

private theorem packet_eq (eq : P.IsAt y (r.picture w))
    (d : r.deck y) (a : s.Active (r.g.q y)) :
    packets r.g P y = r.dump s y (w y) := by
  rw [← picture_dump w d a]
  exact Prod.ext eq.state (Prod.ext (pack_congr (d.both tr) eq) (pack_congr (d.both ta) eq))

private theorem picture_press (eq : P.IsAt y (r.picture w)) (d : r.deck y)
    (hp : P.RegAt r.g r.n y) :
    r.press y (w y) = stress r.g y (P.state y).1 (P.gas y) := by
  obtain ⟨s, a⟩ := exists_active d.ne
  rw [← r.press_dump d a, ← packet_eq eq d a, r.ta_active a]
  exact d.load_eq_stress hp (r.power_ne d)

private theorem picture_tr (eq : P.IsAt y (r.picture w)) (d : r.deck y)
    (hp : P.RegAt r.g r.n y) (he : e ∈ K) :
    trPath w y e = P.gas y (Pair.zTr (r.g.q y) e) := by
  obtain ⟨s, a⟩ := exists_active d.ne
  have k : pack tr r.g P y = trPath w y :=
    congrArg Prod.fst (congrArg Prod.snd (packet_eq eq d a))
  rw [← k]
  exact pack_chart hp ((d.both tr).chart he)

theorem apply_limit {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {u : ℝ → E →L[ℂ] G} {v : ℝ → E} {a : E →L[ℂ] G} {b : E}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun y => u y (v y)) l (𝓝 (a b)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto _).comp (hu.prodMk_nhds hv)

theorem Path.trace (h : r.Path F w I) (hc : r.c ∈ I) (hl : l ≤ 𝓝 r.c)
    (off : ∀ᶠ y in l, y ∈ I ∧ y ≠ r.c ∧ ReducedAt r.g r.lam r.n F P y ∧
      P.IsAt y (r.picture w)) :
    Trace r.g r.c l P (state (w r.c)) (trPath w r.c) := by
  have tw : Tendsto w l (𝓝 (w r.c)) :=
    (h.cont _ hc).mono_left (le_inf hl (le_principal_iff.mpr (off.mono fun _ hy => hy.1)))
  have mst : Tendsto P.state l (𝓝 (state (w r.c))) :=
    ((state.continuous.tendsto _).comp tw).congr' (off.mono fun _ hy => hy.2.2.2.state.symm)
  have pt : Tendsto (fun y => stress r.g y (P.state y).1 (P.gas y)) l
      (𝓝 (r.press r.c (w r.c))) :=
    (apply_limit ((r.cd_press r.center).continuousAt.mono_left hl) tw).congr'
      (off.mono fun _ hy =>
        picture_press hy.2.2.2 ((h.at_site hy.1).deck hy.2.1) hy.2.2.1.reg)
  refine ⟨mst, fun e he => ?_, ?_, ?_⟩
  · have ev (b : BandData m) := Packet.eval_apply e b
    rw [← ev]
    refine (((Packet.eval e).continuous.tendsto _).comp
      ((transverse.continuous.tendsto _).comp tw)).congr' ?_
    filter_upwards [off] with y hy
    exact (ev _).trans (picture_tr hy.2.2.2 ((h.at_site hy.1).deck hy.2.1) hy.2.2.1.reg he)
  · rw [r.press_stress] at pt; exact pt
  · have f := (h.reg hc).state.continuousAt.mono_left hl
    have v := apply_limit ((r.cd_evolve r.center).continuousAt.mono_left hl)
      (mst.prodMk_nhds (pt.add f))
    have q : Tendsto (fun y => (r.g.q y : ℂ)) l (𝓝 0) := by
      have t := (cplx (r.rad r.center).q).continuousAt.mono_left hl
      simpa only [r.hp.q_c, Complex.ofReal_zero] using t
    have k := q.smul v
    rw [zero_smul] at k
    refine k.congr' ?_
    filter_upwards [off] with y hy
    rw [(hy.2.2.1.evo ((h.at_site hy.1).deck hy.2.1).ne).dw]
    rfl

/-! ## Collar -/

structure Port (r : Ride) (m : ℕ) (b δ M : ℝ) : Prop where
  pos : 0 < δ
  left : -4 < r.c-δ
  right : r.c+δ < b
  endpt : b < r.endpt
  sites : ∀ y ∈ Icc (r.c-δ) b, r.site y
  lo : r.Short m (r.c-δ) M
  hi : r.Short m (r.c+δ) M

variable {b δ M : ℝ}

theorem c_low (r : Ride) : -4 < r.c :=
  lt_trans (by norm_num) (r.hp.c_lower _)

theorem ports (r : Ride) (m : ℕ) (hc : r.c < b) (hb : b < r.endpt) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ M, r.Port m b δ M := by
  obtain ⟨M, H⟩ := (r.ready m).short
  have x : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have p : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have l : Tendsto (fun δ => r.c-δ) (𝓝[>] 0) (𝓝[≠] r.c) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using x.const_sub r.c, p.mono fun _ h => (sub_lt_self _ h).ne⟩
  have g : Tendsto (fun δ => r.c+δ) (𝓝[>] 0) (𝓝[≠] r.c) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using x.const_add r.c,
      p.mono fun _ h => (lt_add_of_pos_right _ h).ne'⟩
  filter_upwards [p, l.eventually H, g.eventually H,
    (l.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds r.c_low),
    (g.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hc),
    x.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.05))]
    with δ hp hl hg hleft hright hsmall
  refine ⟨M, hp, hleft, hright, hb, fun _ hy => ?_, hl, hg⟩
  have lt := hy.2.trans_lt hb
  exact ⟨r.hp, lt, r.hp.q_near _ _ ((sub_le_sub_left hsmall.le _).trans hy.1) lt⟩

variable (r)
abbrev minus (δ : ℝ) := uIcc r.c (r.c-δ)
abbrev plus (δ : ℝ) := uIcc r.c (r.c+δ)
abbrev collar (δ : ℝ) := Icc (r.c-δ) (r.c+δ)
abbrev span (b δ : ℝ) := Ico (r.c-δ) b
abbrev bay (b : ℝ) := Ico r.c b

/-- Abbreviations for the solver properties. -/
abbrev Input (b δ : ℝ) (F : Force m) := Solver.Input r.g r.c r.n b δ F
abbrev Left (F : Force m) := Solver.Left r.g r.c r.lam r.n F
abbrev Right (b : ℝ) (F : Force m) := Solver.Right r.g r.c r.lam r.n b F

variable {r}

namespace Port

variable (h : r.Port m b δ M)
include h

theorem lc : r.c-δ < r.c := sub_lt_self _ h.pos
theorem rc : r.c < r.c+δ := lt_add_of_pos_right _ h.pos
theorem cb : r.c < b := h.rc.trans h.right

theorem minus_eq : r.minus δ = Icc (r.c-δ) r.c := uIcc_of_ge h.lc.le
theorem plus_eq : r.plus δ = Icc r.c (r.c+δ) := uIcc_of_le h.rc.le

theorem collar_sub : r.collar δ ⊆ r.span b δ :=
  fun _ t => ⟨t.1, t.2.trans_lt h.right⟩

theorem union : r.minus δ ∪ r.plus δ = r.collar δ := by
  rw [h.minus_eq, h.plus_eq, Icc_union_Icc_eq_Icc h.lc.le h.rc.le]

theorem inter : r.minus δ ∩ r.plus δ = {r.c} := by
  rw [h.minus_eq, h.plus_eq, Icc_inter_Icc, sup_eq_right.mpr h.lc.le, inf_eq_left.mpr h.rc.le, Icc_self]

theorem minus_in : r.minus δ ⊆ r.collar δ :=
  fun _ t => h.union.subset (.inl t)

theorem plus_in : r.plus δ ⊆ r.collar δ :=
  fun _ t => h.union.subset (.inr t)

theorem plus_bay : r.plus δ ⊆ r.bay b := by
  rw [h.plus_eq]; exact fun _ t => ⟨t.1, t.2.trans_lt h.right⟩

theorem bay_sub : r.bay b ⊆ r.span b δ :=
  fun _ t => ⟨h.lc.le.trans t.1, t.2⟩

theorem minus_mem : y ∈ r.minus δ → y ≠ r.c → y ∈ Ioo (-4) r.c := by
  rw [h.minus_eq]; exact fun t n => ⟨h.left.trans_le t.1, lt_of_le_of_ne t.2 n⟩

theorem plus_mem : y ∈ r.plus δ → y ≠ r.c → y ∈ Ioo r.c b := by
  rw [h.plus_eq]; exact fun t n => ⟨lt_of_le_of_ne t.1 n.symm, t.2.trans_lt h.right⟩

theorem near : r.collar δ ∈ 𝓝 r.c := Icc_mem_nhds h.lc h.rc

theorem calm (hf : r.Input b δ F) : r.Calm F (r.span b δ) where
  at_site hy := h.sites _ ⟨hy.1, hy.2.le⟩
  reg_near hy := by
    filter_upwards [Ioo_mem_nhds (h.left.trans_le hy.1) hy.2] with t ht using hf.reg t ht
  dry _ := by
    filter_upwards [Ioo_mem_nhds r.c_low h.rc] with t ht using hf.dry t ⟨ht.1, ht.2.le⟩

theorem dry (hf : r.Input b δ F) (y) (hy : y ∈ r.collar δ) : Dry F y :=
  hf.dry y ⟨h.left.trans_le hy.1, hy.2⟩

theorem plus_near : r.plus δ ∈ 𝓝[r.bay b] r.c := by
  rw [h.plus_eq]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.rc)]
    with t ht lt using ⟨ht.1, lt.le⟩

end Port

theorem bay_arm (r : Ride) (b : ℝ) : r.bay b \ {r.c} = Ioo r.c b := by
  ext
  exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩

/-! ## Lifting either side -/

open Damping

private theorem draw {a} (calm : r.Calm F (uIcc r.c a)) (sh : r.Short m a M)
    (red : ∀ y ∈ arm r.c a, ∀ᶠ t in 𝓝 y, ReducedAt r.g r.lam r.n F P t)
    (hl : l ≤ 𝓝 r.c) (ha : arm r.c a ∈ l) :
    ∃ w, r.Path F w (uIcc r.c a) ∧ EqOn w (r.embark P) (arm r.c a) ∧
      Trace r.g r.c l P (state (w r.c)) (trPath w r.c) ∧
      ContDiff ℝ r.n (trPath w r.c) := by
  obtain ⟨w, k, e⟩ := calm.extend sh (Subset.refl _) self_mem_nhdsWithin
    ((calm.mono sdiff_subset).embark (fun l => l.2 rfl) red)
  refine ⟨w, k, e, k.trace left_mem_uIcc hl ?_, ?_⟩
  · filter_upwards [ha] with y hy
    have h := (red y hy).self_of_nhds
    exact ⟨hy.1, hy.2, h, (picture_embark ((k.at_site hy.1).deck hy.2) h.reg (e hy)).symm⟩
  · have endpt := arm_end sh.ne
    have c : r.Clear (w a) := by
      rw [e endpt]
      exact clear_embark ((k.at_site endpt.1).deck endpt.2) ((red a endpt).mono fun _ h => h.reg)
    exact k.tr_carry (uIcc_comm a r.c).subset c.tr

theorem Port.draw_left (h : r.Port m b δ M) (hf : r.Input b δ F)
    (red : ∀ y ∈ Ioo (-4) r.c, ReducedAt r.g r.lam r.n F P y) :
    ∃ w, r.Path F w (r.minus δ) ∧ EqOn w (r.embark P) (arm r.c (r.c-δ)) ∧
      r.Left F P (state (w r.c)) (trPath w r.c) ∧ ContDiff ℝ r.n (trPath w r.c) := by
  have off : ∀ y ∈ arm r.c (r.c-δ), ∀ᶠ t in 𝓝 y, ReducedAt r.g r.lam r.n F P t := by
    intro y hy
    filter_upwards [isOpen_Ioo.mem_nhds (h.minus_mem hy.1 hy.2)] using red
  have near : arm r.c (r.c-δ) ∈ 𝓝[<] r.c := by
    filter_upwards [Ioo_mem_nhdsLT h.lc] with y hy using
      ⟨h.minus_eq.symm.subset (Ioo_subset_Icc_self hy), hy.2.ne⟩
  obtain ⟨w, k, e, t, c⟩ := draw ((h.calm hf).mono (h.minus_in.trans h.collar_sub)) h.lo off
    nhdsWithin_le_nhds near
  exact ⟨w, k, e, ⟨red, t⟩, c⟩

theorem left_trace (r : Ride)
    {P : Profile m} (red : ∀ y ∈ Ioo (-4) r.c, ReducedAt r.g r.lam r.n 0 P y) :
    ∃ S b, Trace r.g r.c (𝓝[<] r.c) P S b := by
  obtain ⟨t, hc, ht⟩ := exists_between r.center.lt
  obtain ⟨δ, M, h⟩ := (r.ports m hc ht).exists
  have i : r.Input t δ (0 : Force m) :=
    ⟨fun _ _ => Fields.regAt_zero .., Eventually.of_forall (Fields.isAt_self _), fun _ _ _ _ => rfl⟩
  obtain ⟨_, -, -, l, -⟩ := h.draw_left i red
  exact ⟨_, _, l.trace⟩

private theorem trace_unique {S S' : State m} {f f' : BandData m} [l.NeBot]
    (h : Trace r.g r.c l P S f) (k : Trace r.g r.c l P S' f') :
    S = S' ∧ f = f' :=
  ⟨tendsto_nhds_unique h.state k.state,
    Packet.ext_band fun _ he => tendsto_nhds_unique (h.tr _ he) (k.tr _ he)⟩

/-! ## Matching -/

private theorem both (c : ℝ) (P Q R : Profile m) :
    ∃ S : Profile m,
      (∀ y, y < c → S.IsAt y P) ∧ (∀ y, c < y → S.IsAt y Q) ∧ S.IsAt c R := by
  let A (y : ℝ) := if y < c then P else if c < y then Q else R
  let S : Profile m := (fun y => (A y).state y, fun y => (A y).gas y)
  have f (y) : S.IsAt y (A y) := ⟨rfl, fun _ _ => rfl⟩
  exact ⟨S, fun y hy => by simpa [A, hy] using f y,
    fun y hy => by simpa [A, hy.not_gt, hy] using f y, by simpa [A] using f c⟩

private theorem embark_congr {Q : Profile m} (d : r.deck y) (eq : P.IsAt y Q) :
    r.embark P y = r.embark Q y := by
  rw [embark, embark, packets, packets, eq.state, pack_congr (d.both tr) eq,
    pack_congr (d.both ta) eq]

theorem Port.upgrade (h : r.Port m b δ M) (hf : r.Input b δ F)
    {Q : Profile m} {S S' : State m} {v : BandData m}
    (hp : r.Left F P S v) (hq : r.Right b F Q S' v)
    (e : S.1 = S'.1) (g : S.2.1 = S'.2.1) :
    ∃ R, Solver.Through r.g r.c r.lam r.n b F R ∧ R.state r.c = S' ∧
      (∀ y ∈ Ioo (-4) r.c, R.IsAt y P) ∧ (∀ y ∈ Ioo r.c b, R.IsAt y Q) := by
  obtain ⟨u, ku, eu, l, c⟩ := h.draw_left hf hp.reduced
  have off : ∀ y ∈ arm r.c (r.c+δ), ∀ᶠ t in 𝓝 y, ReducedAt r.g r.lam r.n F Q t := by
    intro y hy
    filter_upwards [isOpen_Ioo.mem_nhds (h.plus_mem hy.1 hy.2)] using hq.reduced
  have near : arm r.c (r.c+δ) ∈ 𝓝[>] r.c := by
    filter_upwards [Ioo_mem_nhdsGT h.rc] with y hy using
      ⟨h.plus_eq.symm.subset (Ioo_subset_Icc_self hy), hy.1.ne'⟩
  obtain ⟨w, kw, ew, t, -⟩ := draw ((h.calm hf).mono (h.plus_in.trans h.collar_sub)) h.hi off
    nhdsWithin_le_nhds near
  obtain ⟨rfl, rfl⟩ := trace_unique hp.trace l.trace
  obtain ⟨rfl, k⟩ := trace_unique hq.trace t
  obtain ⟨z, kz, zu, zw⟩ := ku.glue kw isClosed_Icc isClosed_Icc h.inter
    (Prod.ext e (Prod.ext g k))
  obtain ⟨R, le, ri, eq⟩ := both r.c P Q (r.picture z)
  have ml y (hy : y ∈ Ioo (-4) r.c) : ReducedAt r.g r.lam r.n F R y :=
    (hp.reduced y hy).congr ((gt_mem_nhds hy.2).mono le) (F.isAt_self y)
  have mr y (hy : y ∈ Ioo r.c b) : ReducedAt r.g r.lam r.n F R y :=
    (hq.reduced y hy).congr ((lt_mem_nhds hy.1).mono ri) (F.isAt_self y)
  have cz : ContDiff ℝ r.n (trPath z r.c) := by
    rw [trPath, zu left_mem_uIcc]
    exact c
  have nz : r.minus δ ∪ r.plus δ ∈ 𝓝 r.c := by rw [h.union]; exact h.near
  obtain ⟨cm, cs⟩ := kz.seal nz cz (by
    filter_upwards [nz] with y hy ne
    have d := (kz.at_site hy).deck ne
    rcases hy with hy | hy
    · have t := h.minus_mem hy ne
      rw [zu hy, eu ⟨hy, ne⟩, embark_congr d (le y t.2)]
      refine ⟨?_, rfl⟩
      filter_upwards [isOpen_Ioo.mem_nhds t] with x hx using (ml x hx).reg
    · have t := h.plus_mem hy ne
      rw [zw hy, ew ⟨hy, ne⟩, embark_congr d (ri y t.1)]
      refine ⟨?_, rfl⟩
      filter_upwards [isOpen_Ioo.mem_nhds t] with x hx using (mr x hx).reg) eq
  refine ⟨R, ⟨fun y hy => ?_, cs⟩, eq.state.trans (congrArg state (zw left_mem_uIcc)),
    fun y hy => le y hy.2, fun y hy => ri y hy.1⟩
  rcases lt_trichotomy y r.c with v|v|v
  · exact ml y ⟨hy.1, v⟩
  · exact v ▸ cm
  · exact mr y ⟨v, hy.2⟩

/-! ## Right segments -/

theorem Path.right (h : r.Path F w (r.bay b))
    {a a'} (ha : a ∈ Ioo r.c b) (ha' : a' ∈ r.bay b)
    (et : ∀ s, ContDiff ℝ r.n (etaPath w s a))
    (tr : ContDiff ℝ r.n (trPath w a')) :
    r.Right b F (r.picture w) (state (w r.c)) (trPath w r.c) ∧
      ContDiff ℝ r.n (trPath w r.c) := by
  have hb := ha.1.trans ha.2
  have tc y (hy : y ∈ r.bay b) :=
    h.tr_carry (ordConnected_Ico.uIcc_subset ha' hy) tr
  have ec y (hy : y ∈ Ioo r.c b) (s) : ContDiff ℝ r.n (etaPath w s y) := by
    have sub := ordConnected_Ioo.uIcc_subset ha hy
    exact h.eta_carry (sub.trans Ioo_subset_Ico_self) (fun h => (sub h).1.false) (et s)
  have red (y) (hy : y ∈ Ioo r.c b) : ReducedAt r.g r.lam r.n F (r.picture w) y := by
    have nh := isOpen_Ioo.mem_nhds hy
    refine h.picture_reduced (mem_of_superset nh Ioo_subset_Ico_self) hy.1.ne' ?_
    filter_upwards [nh] with t ht using
      ⟨tc t (Ioo_subset_Ico_self ht), ec t ht⟩
  have hc : r.c ∈ r.bay b := ⟨le_rfl, hb⟩
  refine ⟨⟨red, h.trace hc nhdsWithin_le_nhds ?_⟩, tc _ hc⟩
  filter_upwards [Ioo_mem_nhdsGT hb] with y hy
  exact ⟨Ioo_subset_Ico_self hy, hy.1.ne', red y hy, Fields.isAt_self _ _⟩

end
end Ride

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run
