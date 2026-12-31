module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel.VelocityTable -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

-- internal

/-!
# Smooth finite jet prescription [V] F3
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped EO

open Filter Topology Cyl ER VelJet

variable {c : Config} {f : Frozen} {g : TenF} {v : Rates} {t : ℝ} {s : Slots c} {k l : ℕ∞}

-- begin internal

open Kernel hiding velocity column

private lemma Usable.ok (h : Usable k f g v t s) :
    Ok k (c := c) ⟨f.data, g, v, t, s.1⟩ :=
  ⟨h.good, h.valid, h.temporal, h.reg, h.data⟩

-- end internal

theorem Usable.of_le (h : Usable k f g v t s) (hl : l ≤ k) :
    Usable l f g v t s := /-impl-/
  ⟨h.good, h.valid, h.temporal, h.reg.lower hl, h.data.lower hl⟩

theorem Usable.eventually (h : Usable k f g v t s) (hk : k ≠ ⊤) :
    ∀ᶠ p in 𝓝 (v, t, s), Usable k f g p.1 p.2.1 p.2.2 := /-impl-/ by
  have hv : ∀ᶠ v in 𝓝 v, Good c v := (isOpen_good c).mem_nhds h.good
  filter_upwards [continuousAt_fst.eventually hv,
    continuousAt_snd.eventually (h.ok.ev hk s.2)] with y hy hr
  exact ⟨hy, hr.valid, hr.temp, hr.reg, hr.data⟩

theorem Usable.change (h : Usable k f g v t s) (w : Voices c) :
    Usable k f g v t (s.1, w) := /-impl-/
  ⟨h.good, h.valid, h.temporal, h.reg, h.data⟩

theorem smooth_column {b : Ten ℝ} (ht : Temporal (unpack b)) (hs : s.Valid) :
    CAt ⊤ (fun p => column p.1 p.2) (b, s) := /-impl-/ by
  exact smooth_col ht hs

theorem velocityTape_spec : VelSpec (velocityTape (c := c)) := /-impl-/ by
  apply Classical.epsilon_spec
  by_cases ho : order c < c.arity
  · have H := (((Factors.z1.raise order_ok).pair velocity_note.smooth).raise ho.le).upgrade
    obtain ⟨M, he, hm⟩ := H
    exact ⟨fun a b v s => M (a, b, v, s), fun h => (he h.ok _).symm, fun a b v s => hm (a, b, v, s)⟩
  · exact ⟨0, fun h => (ho (order_lt h.good)).elim, fun _ _ _ _ hv => (ho (order_lt hv)).elim⟩

theorem velocity_eq (h : Usable c.arity f g v t s) :
    velocity f g v t s =
      velocityTape (tape _ f.data (s.pose.event t)) (tape _ g (s.pose.event t)) v s :=
  velocityTape_spec.eq h

theorem smooth_velocityTape (a : DTape c.arity) {b : GTape c.arity}
    (hv : Good c v) (ht : Temporal (unpack b.value)) (hs : s.Valid) :
    CAt ⊤ (fun x => velocityTape x.1 x.2.1 x.2.2.1 x.2.2.2) (a, b, v, s) :=
  velocityTape_spec.smooth a hv ht hs

-- begin internal

private abbrev Input (c : Config) := Bundle c c.arity

private def V (p : Input c) := velocityTape p.1 p.2.1 p.2.2.1 p.2.2.2

private def args (f : Frozen) (g : TenF) (v : Rates) (t : ℝ) (s : Slots c) : Input c :=
  (tape _ f.data (s.pose.event t), tape _ g (s.pose.event t), v, s)

private lemma Usable.model (h : Usable k f g v t s) :
    CAt ⊤ V (args f g v t s) :=
  smooth_velocityTape _ h.good h.temporal h.valid

-- end internal

/-- Affine dependence on wave slots. -/
theorem voiceVel_eq (h : Usable c.arity f g v t s) :
    voiceVel f g v t s = voiceVel f g v t (s.1, 0) + voiceLin f g v t s.1 s.2 := /-impl-/ by
  let r : Scene c := ⟨f.data, g, v, t, s.1⟩
  have hh : Ok (order c) r := h.ok.lower (Nat.cast_le.mpr (order_lt h.good).le)
  exact affine_eq (velocity_note.affine r hh) s.2

theorem VelJet.pushDir_apply {n : ℕ} {b : Bundle c (n+1)} (hb : b.2.2.2.Valid) (d : Dir c n) :
    pushDir b d = displacement b d := /-impl-/ by
  -- Smooth homogeneous displacement: its derivative at 0 equals itself.
  have hp := Run.line 0 d
  have he := hp.map ((displacement_reg b hb 0).right.diff le_top)
  refine he.der.unique ((Run.line 0 (displacement b d)).der.congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun a => by
    simp [displacement, jump, tapeSlope, X.cons_smul, smul_add, mul_smul, Finset.smul_sum]

theorem smooth_velJac (a : DTape (c.arity+1)) {b : GTape (c.arity+1)}
    (hv : Good c v) (ht : Temporal (unpack b.value)) (hs : s.Valid) :
    CAt ⊤ (fun x => velJac (c := c) x.1 x.2.1 x.2.2.1 x.2.2.2) (a, b, v, s) := /-impl-/ by
  let x := (a, b, v, s)
  have d := (displacement_reg x hs 0).fderiv (m := ↑(⊤ : ℕ∞)) contDiffAt_const (by simp)
  have e : CAt ⊤ V (truncate (Nat.le_succ _) x) := smooth_velocityTape _ hv ht hs
  exact ((truncate_reg _ x).thenPost (e.fderiv_c le_top)).clm_comp d

section Plot
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Frozen} {g : E → TenF} {p : E}

theorem usable_family_ev
    (h : Usable k (f p) (g p) v t s) (hk : k ≠ ⊤)
    (hf : CAt k (fun x => (f x.1).data x.2) (p, s.pose.event t))
    (hg : CAt k (Function.uncurry g) (p, s.pose.event t)) :
    ∀ᶠ q in 𝓝 (p, v, t, s), Usable k (f q.1) (g q.1) q.2.1 q.2.2.1 q.2.2.2 := /-impl-/ by
  have hv : ∀ᶠ v in 𝓝 v, Good c v := (isOpen_good c).mem_nhds h.good
  have hx : Tendsto (fun q => (q.1, point q.2.2)) (𝓝 (p, v, t, s)) (𝓝 (p, s.pose.event t)) :=
    continuousAt_fst.prodMk
      ((point_reg (t, s) h.valid).continuousAt.comp (x := (p, v, t, s))
        (f := fun q : E × Rates × State c => q.2.2) continuousAt_snd.snd)
  have hs : Tendsto (fun q => q.2.2.2.1.1) (𝓝 (p, v, t, s)) (𝓝 s.pose) :=
    continuousAt_snd.snd.snd.fst.fst
  filter_upwards [continuousAt_snd.fst.eventually hv, hs.eventually h.valid.eventually,
    hx.eventually (hg.ev hk), hx.eventually (hf.ev hk),
    hx.eventually (hg.continuousAt.eventually (temporal_eventually h.temporal))]
    with q hv hs hg hf ht
  exact ⟨hv, hs, ht, hg.right, hf.right⟩

/-- Joint dependence. -/
theorem velocity_family_reg
    (h : Usable (k+c.arity) (f p) (g p) v t s)
    (hf : CAt (k+c.arity) (fun x => (f x.1).data x.2) (p, s.pose.event t))
    (hg : CAt (k+c.arity) (Function.uncurry g) (p, s.pose.event t)) :
    CAt k (fun q => velocity (f q.1) (g q.1) q.2.1 q.2.2.1 q.2.2.2) (p, v, t, s) := /-impl-/ by
  have hx : CAt k (fun q => (q.1, point q.2.2)) (p, v, t, s) :=
    contDiffAt_fst.prodMk (CAt.thenPost contDiffAt_snd.snd ((point_reg _ h.valid).lower le_top))
  have hi : CAt k (fun q => args (f q.1) (g q.1) q.2.1 q.2.2.1 q.2.2.2) (p, v, t, s) :=
    (hx.thenPost (CAt.tape_joint (h := fun p => (f p).data) hf _ le_rfl)).prodMk
      ((hx.thenPost (hg.tape_joint _ le_rfl)).prodMk
        (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.snd))
  have low : (c.arity : ℕ∞) ≤ k+c.arity := by enat_omega
  refine (hi.thenPost (h.model.lower le_top)).congr_of_eventuallyEq ?_
  filter_upwards [usable_family_ev (h.of_le low) (by simp) (hf.lower low) (hg.lower low)]
    with q hq using velocity_eq hq

end Plot

-- begin internal

private lemma live {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ℝ → X 4 → Y} {x : X 4} {n : ℕ}
    (h : CAt (↑n+1) (Function.uncurry g) (0, x))
    {X : ℝ → X 4} {dx} (hx : Run 0 X x dx) :
    Run 0 (fun a => tape n (g a) (X a)) (tape n (g 0) x)
      (tapeSlope (tape (n+1) (g 0) x) dx + tape n (fun y => deriv (fun u => g u y) 0) x) := by
  have h := h.lower (l := ↑(n+1)) (by simp)
  have d := (h.tape_joint n (by enat_omega)).diff1
  have hd := ((Run.here (hasDerivAt_id' _)).pair hx).map d
  rw [fderiv_split d] at hd
  dsimp only at hd
  rw [tapeSlope_eq (f := g 0) h.right, add_comm] at hd
  simp only [← pd_real, ← pd_tape_family () h]
  exact hd

-- end internal

/-- Linearization on a path. Both field changes enter the RHS via their
tapes at the ray event; event displacement is handled inside `velJac`. -/
theorem velocity_derivative {f : ℝ → Frozen} {g : ℝ → TenF}
    {V : ℝ → Rates} {S : ℝ → Slots c} {T : ℝ → ℝ} {dv ds dt}
    (h : Usable (c.arity+1) (f 0) (g 0) (V 0) (T 0) (S 0))
    (hf : CAt (c.arity+1) (fun p => (f p.1).data p.2) (0, (S 0).pose.event (T 0)))
    (hg : CAt (c.arity+1) (Function.uncurry g) (0, (S 0).pose.event (T 0)))
    (dv' : HasDerivAt V dv 0) (dt' : HasDerivAt T dt 0) (ds' : HasDerivAt S ds 0) :
    let x := (S 0).pose.event (T 0)
    HasDerivAt (fun u => velocity (f u) (g u) (V u) (T u) (S u))
      (velJac (tape _ (f 0).data x) (tape _ (g 0) x) (V 0) (S 0)
        (tape _ (fun y => deriv (fun u => (f u).data y) 0) x,
         tape _ (fun y => deriv (fun u => g u y) 0) x, dv, dt, ds)) 0 := /-impl-/ by
  intro x
  have rt := Run.here dt'
  have rv := Run.here dv'
  have rs := Run.here ds'
  have pose := Run.here ds'.fst.fst
  have event := rt.cons (pose.map ((center_reg h.valid).diff le_top))
  -- Chain rule through the input bundle. `live`: combines path
  -- variation at the fixed event x and event variation.
  have hd := live (g := fun u => (f u).data) hf event
  have motion := hd.pair ((live hg event).pair (rv.pair rs))
  have hp := ((Run.here (hasDerivAt_id' (0 : ℝ))).pair (rv.pair (rt.pair rs))).tend
  rw [velJac, ContinuousLinearMap.comp_apply, pushDir_apply (by exact h.valid)]
  refine (motion.map (h.model.diff le_top)).der.congr_of_eventuallyEq ?_
  filter_upwards [hp.eventually (usable_family_ev (f := f) h (by simp) hf hg)] with a ha
    using velocity_eq (ha.of_le (by enat_omega))

/-- Specialization to fixed settings and fixed time. -/
theorem velocity_curve {g : ℝ → TenF} {V : ℝ → Rates} {S : ℝ → Slots c}
    {dv : Rates} {ds : Slots c}
    (h : Usable (c.arity+1) f (g 0) v t s)
    (hg : CAt (c.arity+1) (Function.uncurry g) (0, s.pose.event t))
    (dv' : HasDerivAt V dv 0) (ds' : HasDerivAt S ds 0)
    (hv : V 0 = v) (hs : S 0 = s) :
    HasDerivAt (fun u => velocity f (g u) (V u) t (S u))
      (velJac (tape _ f.data (s.pose.event t)) (tape _ (g 0) (s.pose.event t)) v s
        (0, tape _ (fun x => deriv (fun u => g u x) 0) (s.pose.event t), dv, 0, ds)) 0 := /-impl-/ by
  subst v s
  let F (_ : ℝ) := f
  have hf : CAt (c.arity+1) (fun p => (F p.1).data p.2) (0, (S 0).pose.event t) :=
    CAt.thenPost (g := f.data) contDiffAt_snd h.data
  have df : (fun x => deriv (fun u => (F u).data x) 0) = (fun _ => 0) := by simp [F]
  exact (velocity_derivative (f := F) h hf hg dv' (hasDerivAt_const ..) ds').congr_deriv
    (by rw [df, tape_zero])

section
open scoped Est
variable (h : Usable (c.arity+1) f g v t s)
    {dg : TenF} (hd : CAt (c.arity+1) dg (s.pose.event t)) (dv : Rates) (ds : Slots c)
include h hd

theorem hasDerivAt_velocity :
    HasDerivAt (fun a : ℝ => velocity f (g + a • dg) (v + a • dv) t (s + a • ds))
      (velJac (tape _ f.data (s.pose.event t)) (tape _ g (s.pose.event t)) v s
        (0, tape _ dg (s.pose.event t), dv, 0, ds)) 0 := /-impl-/ by
  let G (a : ℝ) := g + a • dg
  have he : G 0 = g := by simp [G]
  have hu : Usable (c.arity+1) f (G 0) v t s := by rw [he]; exact h
  have hg : CAt (c.arity+1) (Function.uncurry G) (0, s.pose.event t) := by
    have := h.reg
    change CAt _ (fun p : ℝ × X 4 => g p.2 + p.1 • dg p.2) _
    est
  have dG : (fun x => deriv (fun q => G q x) 0) = dg :=
    funext fun x => (Run.line (g x) (dg x)).der.deriv
  have hx := Run.line v dv
  have hy := Run.line s ds
  exact (velocity_curve hu hg hx.der hy.der hx.eq hy.eq).congr_deriv (by rw [he, dG])

theorem linVelocity_eq :
    linVelocity f g dg v dv t s ds =
    velJac (tape _ f.data (s.pose.event t)) (tape _ g (s.pose.event t)) v s
      (0, tape _ dg (s.pose.event t), dv, 0, ds) :=
  (hasDerivAt_velocity h hd dv ds).deriv

theorem linVelocity_hasDerivAt :
    HasDerivAt (fun a : ℝ => velocity f (g + a • dg) (v + a • dv) t (s + a • ds))
      (linVelocity f g dg v dv t s ds) 0 :=
  (hasDerivAt_velocity h hd dv ds).differentiableAt.hasDerivAt

end

theorem velocity_reg (h : Usable (k+c.arity) f g v t s) :
    CAt k (fun p => velocity f g p.1 p.2.1 p.2.2) (v, t, s) := /-impl-/ by
  exact (velocity_family_reg (f := fun _ : ℝ => f) (g := fun _ => g) (p := 0) h
    (CAt.thenPost contDiffAt_snd h.data) (CAt.thenPost contDiffAt_snd h.reg)).right

/-- Voice block of linearized velocity, from affine dependence. -/
theorem linVelocity_voice (h : Usable c.arity f g v t s) (y) :
    linVelocity f g 0 v 0 t s (0, y) = (0, voiceLin f g v t s.1 y) := /-impl-/ by
  let A := voiceLin f g v t s.1
  have eq (r : ℝ) : velocity f g v t (s + r • (0, y)) =
      velocity f g v t s + r • (0, A y) := by
    rw [show s + r • (0, y) = (s.1, s.2 + r • y) from Prod.ext (by simp) rfl]
    refine Prod.ext ?_ ?_
    · simp [velocity]
    · change voiceVel _ _ _ _ _ = voiceVel f g v t s + _
      rw [voiceVel_eq (h.change _), voiceVel_eq h]
      change _ + A (_ + _) = _ + A s.2 + r • A y
      rw [map_add, map_smul, add_assoc]
  simp only [linVelocity, smul_zero, add_zero, eq]
  exact (Run.line _ ((0 : Frame c), A y)).der.deriv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
