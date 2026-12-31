module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.SecondRawRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice

/-!
# Seam matching: nonlinear argument and linear reduction

Part of implementation of Seam. We recover ordinary metric Cauchy
data, and then spacetime jets, from the matching of snapshots for
solutions of the augmented system.

First the cusp value vanishes on the ray; hence the metric value there
matches. Thus cusp and metric values match on the slice. The pose velocity,
depending only on spatial jets, matches as well. Hence **tail** Cauchy data
match, even in lab frame. This determines spatial jets of the **metric**
Cauchy data on the ray (by cusp flatness). There we can recover metric
spacetime jets using the wave equation, so get matching of all slot velocities.
Now cusp and hence metric Cauchy data match on the entire slice, so wave
equation and slot ODE give all jets up to the required orders.

For linear recovery we reduce here to a statement on the slice alone
(`initial`, recovery of the Cauchy data). Variation will do this key
step also for uniqueness modulo negligible errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open StableAttractors.Extensions
open scoped Source.Config

open Set _root_.Filter Topology Cyl ER
open Source (Config Slots Pose)
open JointModel

variable {c : Config} {p q : Play c} {x y : Run c ℝ} {u : Feed ℝ}
  {I J : Set ℝ} {k n : ℕ} {t : ℝ} {z : X 4}

/-! ## Slice jets -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma lab_time (hz : z ∈ p.lab {t}) : z 0 = t := ((lab_full p z).mp hz).2

lemma cons_reg (j : ℕ∞) (t) (w : X 3) : CAt j (X.cons t) w :=
  contDiffAt_const.xcons contDiffAt_id

lemma phi_cons (p : Play c) (t w) : p.phi (X.cons t w) = X.cons t ((p.pose t).fwd w) := by
  simp [Play.phi, Source.chart]

lemma cons_lab (p : Play c) {w : X 3} (hw : w ∈ p.slice t) :
    X.cons t ((p.pose t).fwd w) ∈ p.lab {t} :=
  phi_cons p t w ▸ lab_in p (slab_in p hw rfl)

lemma of_lab (hz : z ∈ p.lab {t}) :
    ∃ w ∈ p.slice t, z = X.cons t ((p.pose t).fwd w) := by
  obtain ⟨a, ⟨ha, ht : a 0 = t⟩, rfl⟩ := hz
  subst t
  exact ⟨_, show X.cons (a 0) a.tail ∈ p.D by simpa,
    by rw [← phi_cons, X.cons_tail]⟩

lemma Base.slice_jets (b : Base p {t} k) {f g : X 4 → E} (he : EqOn f g (p.lab {t}))
    (hz : z ∈ p.lab {t}) {j : ℕ} (hf : CAt j f z) (hg : CAt j g z) :
    JEq z.tail j (f ∘ X.cons (z 0)) (g ∘ X.cons (z 0)) := by
  rw [lab_time hz]
  obtain ⟨w, hw, rfl⟩ := of_lab hz
  let s := p.pose t
  have hs : s.Valid := b.ok.pose t rfl
  have hl : CAt j (X.cons t ∘ s.fwd) w :=
    chain ((hs.fwd_reg _).lower le_top) (cons_reg _ _ _)
  have hj := jet_unique ((b.stage.lip_slice t).uniqueDiffOn) hw (chain hl hf) (chain hl hg)
    (eventually_mem_nhdsWithin.mono fun _ ha => he (cons_lab p ha))
  rw [← hs.back_fwd w] at hj
  rw [X.tail_cons]
  simpa [Function.comp_def, hs.fwd_back] using hj.pre ((hs.back_reg _).lower le_top)

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ι κ : Type} [Axes E ι] [Axes F κ]
  {f g : E → F} {a : E} {j : ℕ∞}

omit [Axes F κ] in
lemma jet_one (hf : CAt 1 f a) (hg : CAt 1 g a) (he : f a = g a)
    (hd : ∀ i, pd i f a = pd i g a) : JEq a 1 f g := by
  refine ⟨hf, hg, ?_⟩
  rintro (_|⟨i, _|w⟩) h
  · exact he
  · exact hd i
  · norm_cast at h

lemma jet_chain [Fintype ι] [Fintype κ] (hf : JEq a j f g)
    {r s : F → G} (hr : JEq (f a) j r s) : JEq a j (r ∘ f) (s ∘ g) :=
  (hr.pre hf.left).trans (hf.post hr.right)

end

lemma aligned_one {s : Stage} (hs : s.Valid) {f g : X 4 → E}
    (h : ∀ w ∈ s.slice t, f (X.cons t w) = g (X.cons t w) ∧
      pd 0 f (X.cons t w) = pd 0 g (X.cons t w))
    (hz : z ∈ s.slab {t}) (hf : CAt 1 f z) (hg : CAt 1 g z) :
    JEq z 1 f g := by
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ s.slice t, z = X.cons t w := by
    have ht : z 0 = t := hz.2
    subst t
    exact ⟨_, show X.cons (z 0) z.tail ∈ s.D by simpa using hz.1, by simp⟩
  refine jet_one hf hg (h _ hw).1 (Fin.cases (h _ hw).2 fun i => ?_)
  have hd := fderiv_unique (Wave.cAt_slice hf).diff1 (Wave.cAt_slice hg).diff1
    (hs.lip_slice t).uniqueDiffOn hw (eventually_mem_nhdsWithin.mono fun _ ha => (h _ ha).1)
  rw [← Wave.pd_slice _ hf.diff1, ← Wave.pd_slice _ hg.diff1, pd, pd, hd]

/-! ## Holding the metric constant in time for pose velocity -/

def hold (t : ℝ) (f : X 4 → E) := f ∘ X.cons t ∘ X.tail

lemma hold_reg (hz : z 0 = t) {j} {f : X 4 → E} (hf : CAt j f z) : CAt j (hold t f) z := by
  subst t
  exact chain (chain ((X.tailL 3).contDiff.contDiffAt) (cons_reg _ _ _))
    (show CAt j f (X.cons (z 0) z.tail) by simpa)

lemma velocity_hold (d : Frozen) (g v t) (s : Slots c) :
    (Source.velocity d (hold t g) v t s).pose = (Source.velocity d g v t s).pose := by
  change Source.poseVel (fun w => tensor (hold t g) (X.cons t w)) v s.pose =
    Source.poseVel (fun w => tensor g (X.cons t w)) v s.pose
  simp [tensor, hold]

lemma Base.hold_use (b : Base p I k) (hs : SmoothBase p) (ht : t ∈ I) :
    Source.Usable k p.par.base (hold t p.g) p.rates t (p.slots t) := by
  have h := b.usable hs ht
  have hz : (p.slots t).pose.event t 0 = t := by simp [event]
  have hh : hold t p.g ((p.slots t).pose.event t) = p.g ((p.slots t).pose.event t) := by
    have hh := X.cons_tail ((p.slots t).pose.event t)
    rw [hz] at hh
    exact congrArg p.g hh
  exact ⟨h.good, h.valid, by simpa [tensor, hh] using h.temporal,
    hold_reg hz h.reg, h.data⟩

def dHold (p : Play c) (t : ℝ) : MotionJac c :=
  Source.velJac (tape _ p.par.base.data (p.ray t)) (tape _ (hold t p.g) (p.ray t)) p.rates (p.slots t)

lemma Base.linHold [c.Ready] (b : Base p I k) (hs : SmoothBase p) (ht : t ∈ I)
    (hx : p.Reg I c.W x) (u) :
    (p.linVelocity u x t).1.1 =
      (dHold p t (0, tape _ (hold t x.g) (p.ray t), u.rates, 0, x.slots t)).1.1 := by
  have hl := c.arity_one_W.trans (Nat.cast_le.mpr b.lo)
  have hu := (b.hold_use hs ht).of_le hl
  have hd := (hx.g _ ((event p t).symm ▸ b.ray_mem ht)).lower c.arity_one_W
  have hd' := hold_reg (t := t) (by simp [event]) hd
  have ha :=
    (Source.linVelocity_hasDerivAt ((b.usable hs ht).of_le hl) hd u.rates (x.slots t)).fst_val.fst_val
  have hb := (Source.hasDerivAt_velocity hu hd' u.rates (x.slots t)).fst_val.fst_val
  rw [event] at hb
  exact ha.unique (hb.congr_of_eventuallyEq (.of_forall fun _ =>
    (velocity_hold p.par.base ..).symm))

lemma Base.poseV [c.Ready] (b : Base p I k) (hs : SmoothBase p) (ht : t ∈ I) :
    (p.velocity t).pose = (Source.velocityTape (tape _ p.par.base.data (p.ray t))
      (tape _ (hold t p.g) (p.ray t)) p.rates (p.slots t)).pose := by
  rw [← event, ← Source.velocity_eq ((b.hold_use hs ht).of_le
    (le_self_add.trans (c.arity_one_W.trans (Nat.cast_le.mpr b.lo)))), velocity_hold]
  rfl

/-! ## ODE jet matching -/

lemma tape_jets {f g : X 4 → E} (h : JEq z n f g) {m} (hkm : k + m ≤ n) :
    JEq z k (tape m f) (tape m g) := by
  refine JEq.pi ?_
  rintro ⟨w, hw⟩
  have hl : (k : ℕ∞) + w.length ≤ n := by norm_cast; omega
  change JEq z k (pds w f) (pds w g)
  refine ⟨h.left.pds w hl, h.right.pds w hl, fun v hv => ?_⟩
  rw [← pds_append, ← pds_append]
  exact h.jets _ (by simpa using (add_le_add_left hv _).trans hl)

/-- The ODE gives derivatives on a determining interval. -/
def Drives (t : ℝ) (f v : ℝ → E) (n : ℕ) : Prop :=
  CAt n f t ∧ ∃ s, t ∈ s ∧ UniqueDiffOn ℝ s ∧ ∀ a ∈ s, HasDerivAt f (v a) a

namespace Drives

variable {f g u v : ℝ → E}

lemma deriv (h : Drives t f u n) : HasDerivAt f (u t) t := by
  obtain ⟨_, _, ht, _, he⟩ := h
  exact he _ ht

lemma jets (h : Drives t f u n) (hu : CAt k u t) (hk : k+1 ≤ n) :
    JEq t k (pd () f) u := by
  obtain ⟨hf, _, ht, hd, he⟩ := h
  refine jet_unique hd ht (hf.pd _ (by exact_mod_cast hk)) hu ?_
  rw [scalar_pd]
  exact eventually_mem_nhdsWithin.mono fun _ ha => (he _ ha).deriv

lemma matching (hf : Drives t f u n) (hg : Drives t g v n)
    (hk : k ≤ n) (he : f t = g t) (h : ∀ i : ℕ, i < k →
      JEq t i f g → JEq t i u v) :
    JEq t k f g := by
  suffices ∀ i : ℕ, i ≤ k → JEq t i f g from this _ le_rfl
  intro i
  induction i with
  | zero =>
    refine fun _ => ⟨hf.1.lower (by simp), hg.1.lower (by simp), ?_⟩
    rintro (_|_) hw
    · exact he
    · simp at hw
  | succ i ih =>
    intro hi
    have hl := hi.trans hk
    have he' := h i hi (ih (by omega))
    have hj := (hf.jets he'.left hl).trans (he'.trans (hg.jets he'.right hl).symm)
    refine ⟨hf.1.lower (Nat.cast_le.mpr hl), hg.1.lower (Nat.cast_le.mpr hl), ?_⟩
    intro w
    induction w using List.reverseRecOn with
    | nil => exact fun _ => he
    | append_singleton w i _ =>
      intro hw
      rw [pds_append, pds_append]
      exact hj.jets w (by simpa using hw)

end Drives

lemma ray_jets {j} (hs : JEq t j p.pose q.pose) (hv : (p.pose t).Valid) :
    JEq t j p.ray q.ray :=
  (hs.prodMk (JEq.refl focus_reg)).post ((P_reg hv _).lower le_top)

lemma Base.ray_reg (b : Base p I k) (ht : t ∈ I) : CAt k p.ray t :=
  chain focus_reg (b.preg (by simpa))

lemma V_jets (b : Base p {t} n) (hb : SmoothBase p)
    (hs : p.toStage = q.toStage) (hf : p.feed = q.feed)
    (hg : JEq (p.ray t) n p.g q.g) (hk : k + c.arity ≤ n)
    (hz : JEq t k p.slots q.slots) : JEq t k (V p) (V q) := by
  have hv := b.ok.pose t rfl
  have hr := b.ray_mem (t := t) rfl
  have hj := ray_jets (p := p) (q := q) (hz.post contDiffAt_fst.fst) hv
  unfold V Play.rates
  rw [← hs, ← hf]
  have hd := JEq.refl ((hb _ (b.small hr)).lower (show (n : ℕ∞) ≤ ⊤ from le_top))
  exact ((jet_chain hj (tape_jets hd hk)).prodMk ((jet_chain hj (tape_jets hg hk)).prodMk
    ((JEq.refl (CAt.const p.rates)).prodMk hz))).post
      ((Source.smooth_velocityTape (b := tape _ p.g (p.ray t)) (s := p.slots t)
        _ b.feed.rates (b.ok.temporal _ hr) hv).lower le_top)

/-! ## The two sides -/

/-- Data on one side of the seam, including jets of the equation without
feedback terms. We use this where such terms are dormant. -/
structure Side (p : Play c) (t : ℝ) : Prop where
  base : Base p {t} (5*c.W : ℕ)
  smooth : SmoothBase p
  slots : Drives t p.slots (V p) (5*c.W : ℕ)
  wave : ∀ z ∈ p.lab {t}, JEq z (5*c.W - 2 : ℕ) p.force (p.par.base.F p.g)

lemma Base.mono (b : Base p I k) (hi : J ⊆ I) : Base p J k :=
  ⟨b.stage, b.feed,
    b.ok.mono hi,
    b.reg.mono hi, b.lo, b.hi⟩

variable [c.Ready]

lemma deep1 (c : Config) [c.Ready] : ↑(5*c.W - 1 : ℕ) + 1 ≤ ((5*c.W : ℕ) : ℕ∞) := by
  budget c []

lemma deep2 (c : Config) [c.Ready] : ↑(5*c.W - 2 : ℕ) + 2 ≤ ((5*c.W : ℕ) : ℕ∞) := by
  budget c []

lemma deep_le (c : Config) [c.Ready] : ((5*c.W : ℕ) : ℕ∞) ≤ mid c := by
  budget c []

lemma side {a b : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (base : Base p (Icc a b) (5*c.W : ℕ)) (hs : SmoothBase p)
    (h : p.Sol (Icc a b)) (hq : ∀ z : X 4, z 0 = t → Quiet p z) :
    Side p t := by
  have hi := singleton_subset_iff.mpr ht
  refine ⟨base.mono hi, hs, ⟨base.reg.slots _ ht, Icc a b, ht, uniqueDiffOn_Icc hab,
    fun _ ha => base.VE hs ha ▸ h.slots _ ha⟩, fun z hz => ?_⟩
  have hm := Play.lab_restrict hi hz
  have hg := base.reg.g _ hm
  have ht' := base.ok.temporal _ hm
  have hd := hs _ (base.small hm)
  obtain ⟨_, hf⟩ := base.feed.force
  have hl : 5*c.W - 2 ≤ forceReg c := by budget c []
  have hf' : CAt (5*c.W - 2 : ℕ) p.force z :=
    (hf.reg.of_le (by exact_mod_cast hl)).contDiffAt
  exact jet_unique (base.lab_unique (base.stage.lip_Icc hab).uniqueDiffOn) hm hf'
    (Frozen.F_cAt (hg.lower (deep2 c)) ht' (hd.lower le_top))
    ((eventually_mem_nhdsWithin.and
      (((hq z (lab_time hz)).F p.g).filter_mono nhdsWithin_le_nhds)).mono
      fun _ hh => (h.wave hh.1).symm.trans hh.2)

structure Match (p q : Play c) (t : ℝ) : Prop where
  left : Side p t
  right : Side q t
  stage : p.toStage = q.toStage
  feed : p.feed = q.feed
  snap : Snap.Agree (p.slice t) (p.snap t) (q.snap t)

/-- Tail in lab frame. -/
def rem (p : Play c) := p.tail ∘ p.psi

omit [c.Ready] in
lemma Base.psi_reg (b : Base p I k) (hz : z 0 ∈ I) : CAt k p.psi z :=
  Source.unchart_reg (b.reg.slots _ hz).fst.fst (b.ok.pose _ hz)

omit [c.Ready] in
lemma Base.psi_mem (b : Base p I k) (hz : z ∈ p.lab I) : p.psi z ∈ p.slab I := by
  obtain ⟨w, hw, rfl⟩ := hz
  rwa [show p.psi (p.phi w) = w from Source.unchart_chart (b.ok.pose _ hw.2)]

lemma Base.rem_reg (b : Base p I k) (hz : z ∈ p.lab I) : CAt k (rem p) z :=
  chain (b.psi_reg ((lab_full p z).mp hz).2) (b.tail_reg (b.psi_mem hz))

omit [c.Ready] in
lemma Base.inverse (b : Base p I k) (hz : z 0 ∈ I) : p.phi ∘ p.psi =ᶠ[𝓝 z] id :=
  ((chain time_reg (b.reg.slots _ hz).fst.fst).continuousAt.eventually
    (b.ok.pose _ hz).eventually).mono fun _ hv => Source.chart_unchart hv

omit [c.Ready] in
lemma Base.rem_germ (b : Base p I k) (hz : z 0 ∈ I) :
    rem p =ᶠ[𝓝 z] p.g - p.cusp ∘ p.psi :=
  (b.inverse hz).mono fun _ he => congrArg (fun y => p.g y - _) he

lemma Base.rem_ray (b : Base p I k) (ht : t ∈ I) :
    JEq (p.ray t) k (rem p) p.g := by
  have hz : p.ray t 0 ∈ I := by simpa
  refine (JEq.of_eq (b.rem_reg (b.ray_mem ht)) (b.rem_germ hz)).trans ?_
  have he : p.psi (p.ray t) = X.cons t focus :=
    Source.unchart_chart (b.ok.pose _ (by simpa))
  have hf : JEq (p.psi (p.ray t)) k p.cusp 0 :=
    b.cusp_flat (by simpa) (by simp [he])
  have hh := (JEq.refl (b.reg.g _ (b.ray_mem ht))).sub (hf.pre (b.psi_reg hz))
  simpa using hh

namespace Match

variable (h : Match p q t)
include h

section
omit [c.Ready]

lemma slots : p.slots t = q.slots t := h.snap.1

lemma pose : p.pose t = q.pose t := congrArg _ h.slots

lemma phi (hz : z 0 = t) : p.phi z = q.phi z := by
  unfold Play.phi Source.chart
  rw [hz, h.pose]

lemma ray : p.ray t = q.ray t := h.phi (by simp)

lemma lab (hz : z ∈ p.lab {t}) : z ∈ q.lab {t} := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [h.phi hw.2]
  exact lab_in q (h.stage ▸ hw)

lemma regR (hz : z ∈ p.lab {t}) : CAt (5*c.W : ℕ) q.g z :=
  h.right.base.reg.g _ (h.lab hz)

lemma ray_mem : p.ray t ∈ p.lab {t} := h.left.base.ray_mem rfl

end

lemma tail (hz : z ∈ p.slab {t}) : JEq z 1 p.tail q.tail :=
  aligned_one h.left.base.stage (fun _ hw => Prod.mk.inj (h.snap.2 hw)) hz
    ((h.left.base.tail_reg hz).lower h.left.base.one)
    ((h.right.base.tail_reg (h.stage ▸ hz)).lower h.right.base.one)

lemma ray_val : p.g (p.ray t) = q.g (q.ray t) := by
  have hz := h.left.base.focus_mem (t := t) rfl
  have he : X.tail (X.cons t focus) = focus := by simp
  have hh := (h.tail hz).value
  rw [Play.tail, Play.tail, Pi.sub_apply, Pi.sub_apply,
    (h.left.base.cusp_flat hz.2 he).value,
    (h.right.base.cusp_flat hz.2 he).value] at hh
  exact sub_left_inj.mp hh

lemma value : EqOn p.g q.g (p.lab {t}) := by
  rintro _ ⟨w, hw, rfl⟩
  have hc : p.cusp w = q.cusp w := by
    unfold Play.cusp Play.profile Play.rates
    rw [show w 0 = t from hw.2, h.slots, h.stage, h.feed, h.ray_val]
  have he : p.G w - p.cusp w = q.G w - q.cusp w := (h.tail hw).value
  rw [hc] at he
  exact (sub_left_inj.mp he).trans (congrArg q.g (h.phi hw.2).symm)

lemma poseV : (V p t).pose = (V q t).pose := by
  have hj := h.left.base.slice_jets h.value h.ray_mem
    (h.left.base.reg.g _ h.ray_mem) (h.regR h.ray_mem)
  rw [lab_time h.ray_mem] at hj
  have hh : JEq (p.ray t) (5*c.W : ℕ) (hold t p.g) (hold t q.g) :=
    hj.pre ((X.tailL 3).contDiff.contDiffAt)
  rw [← h.left.base.VE h.left.smooth rfl, ← h.right.base.VE h.right.smooth rfl,
    h.left.base.poseV h.left.smooth rfl, h.right.base.poseV h.right.smooth rfl,
    h.slots, h.stage, hh.tape (by budget c []), h.ray]
  rw [Play.rates, Play.rates, h.feed]

lemma pose_one : JEq t 1 p.pose q.pose := by
  refine jet_one ((h.left.base.reg.slots _ rfl).lower h.left.base.one).fst.fst
    ((h.right.base.reg.slots _ rfl).lower h.right.base.one).fst.fst h.pose fun i => ?_
  rw [scalar_pd, scalar_pd]
  rw [show deriv p.pose t = _ from h.left.slots.deriv.fst_val.fst_val.deriv,
    show deriv q.pose t = _ from h.right.slots.deriv.fst_val.fst_val.deriv]
  exact h.poseV

lemma psi_one (hz : z 0 = t) : JEq z 1 p.psi q.psi := by
  subst t
  have ht : JEq z 1 (fun y => y 0) (fun y => y 0) := JEq.refl time_reg
  exact (ht.prodMk (((jet_chain ht h.pose_one).prodMk
    (JEq.refl ((X.tailL 3).contDiff.contDiffAt))).post
      (((h.left.base.ok.pose _ rfl).smooth_back z.tail).lower le_top))).post
      X.contDiff_cons.contDiffAt

lemma rem_one (hz : z ∈ p.lab {t}) : JEq z 1 (rem p) (rem q) :=
  jet_chain (h.psi_one (lab_time hz)) (h.tail (h.left.base.psi_mem hz))

lemma recover (hz : z ∈ p.lab {t}) (hd :
    JEq z.tail (5*c.W - 1 : ℕ) (pd 0 p.g ∘ X.cons (z 0)) (pd 0 q.g ∘ X.cons (z 0))) :
    JEq z (5*c.W : ℕ) p.g q.g := by
  have hp := h.left.base.reg.g _ hz
  have hq := h.regR hz
  have a : Frozen.Agree z (5*c.W : ℕ) p.g q.g :=
    ⟨by budget c [], hp, hq, h.left.base.slice_jets h.value hz hp hq, hd⟩
  refine a.raw (h.left.smooth _ (h.left.base.small hz)) (h.left.base.ok.temporal _ hz)
    ((h.left.wave _ hz).symm.trans ?_)
  unfold Play.force
  rw [h.stage, h.feed]
  exact h.right.wave _ (h.lab hz)

omit h [c.Ready] in
lemma spatial_pd {f g : X 4 → E} (hj : JEq z (5*c.W : ℕ) f g)
    (hl : ↑(n : ℕ) + 1 ≤ ((5*c.W : ℕ) : ℕ∞)) :
    JEq z.tail n (pd 0 f ∘ X.cons (z 0)) (pd 0 g ∘ X.cons (z 0)) := by
  have hh := hj.pd 0 hl
  rw [← X.cons_tail z] at hh
  exact hh.pre (cons_reg _ _ _)

lemma ray_jets : JEq (p.ray t) (5*c.W : ℕ) p.g q.g := by
  have hr := h.right.base.rem_ray (t := t) rfl
  rw [← h.ray] at hr
  have hl := deep1 c
  apply h.recover h.ray_mem
  refine (spatial_pd (h.left.base.rem_ray rfl) hl).symm.trans (JEq.trans ?_ (spatial_pd hr hl))
  exact h.left.base.slice_jets (fun _ hz => (h.rem_one hz).jets [0] (by simp)) h.ray_mem
    ((h.left.base.rem_reg h.ray_mem).pd 0 hl)
    ((h.right.base.rem_reg (h.lab h.ray_mem)).pd 0 hl)

lemma slots_jets : JEq t (4*c.W : ℕ) p.slots q.slots :=
  h.left.slots.matching h.right.slots (by omega) h.slots
    (fun _ hi => V_jets h.left.base h.left.smooth h.stage h.feed h.ray_jets
      (by budget c [hi]))

lemma cusp_one (hz : z 0 = t) : JEq z 1 p.cusp q.cusp := by
  subst t
  have hg := jet_chain (Jet.ray_jets h.pose_one (h.left.base.ok.pose _ rfl))
    (h.ray_jets.lower h.left.base.one)
  have hs := h.slots_jets.lower (show 1 ≤ _ by budget c [])
  have ht := JEq.refl (time_reg (z := z) (j := 1))
  have hr : p.rates = q.rates := congrArg Feed.rates h.feed
  have ha : JEq z 1 (A p) (A q) := by
    unfold A; rw [← hr]
    exact ((jet_chain ht hg).prodMk ((jet_chain ht hs).prodMk
      (JEq.refl (CAt.const p.rates)))).prodMk (JEq.refl contDiffAt_id)
  change JEq z 1 (C p.L p.profile ∘ A p) (C q.L q.profile ∘ A q)
  rw [← h.stage, ← show p.profile = q.profile from congrArg Feed.profile h.feed]
  exact ha.post ((h.left.base.C_reg h.left.base.feed.profile rfl).lower
    (h.left.base.one.trans (Nat.cast_le.mpr h.left.base.hi)))

lemma g_one (hz : z ∈ p.lab {t}) : JEq z 1 p.g q.g := by
  have ht := lab_time hz
  have hh := jet_add (h.rem_one hz)
    (jet_chain (h.psi_one ht) (h.cusp_one (by simpa)))
  refine (JEq.of_eq hh.left ?_).symm.trans (hh.trans (JEq.of_eq hh.right ?_))
  · exact (h.left.base.rem_germ ht).mono fun _ he => (eq_sub_iff_add_eq.mp he)
  · exact (h.right.base.rem_germ ht).mono fun _ he => (eq_sub_iff_add_eq.mp he)

lemma g_jets (hz : z ∈ p.lab {t}) : JEq z (5*c.W : ℕ) p.g q.g :=
  h.recover hz (h.left.base.slice_jets (fun _ ha => (h.g_one ha).jets [0] (by simp)) hz
    ((h.left.base.reg.g _ hz).pd _ (deep1 c)) ((h.regR hz).pd _ (deep1 c)))

end Match

lemma scalar_shift (f : ℝ → E) (a : ℝ) : tape n (fun x => f (x+a)) 0 = tape n f a := by
  refine tape_eq_iff.mpr fun w _ => ?_
  simp only [pds_comp_add_right, zero_add]

/-! ## Linear recovery -/

section
omit [c.Ready]

/-- Linearized local part, including the frozen settings. -/
def op (p : Play c) (f : TenF) := p.frozen.linF p.g f

lemma frozen_reg [c.Ready] (hp : p.Host) (hz : z ∈ p.lab I) : CAt ⊤ p.frozen.data z :=
  freeze_data hp.stage hp.settings _ ((host_base hp I).small hz)

lemma op_near {free : Bool} (hq : free = false → Quiet p z) (g) :
    op p g =ᶠ[𝓝 z] LRes p free p.g g := by
  cases free
  · exact ((hq rfl).L g).symm
  · exact .refl _ _

lemma reg_sub (hx : p.Reg I k x) (hy : p.Reg I k y) : p.Reg I k (x-y) :=
  ⟨fun _ ht => (hx.slots _ ht).sub (hy.slots _ ht), fun _ hz => (hx.g _ hz).sub (hy.g _ hz)⟩

/-- Linear analogue of the slice problem, localized at a single time.
No actual PDE is needed: just a residual jet at the ray. -/
structure Null (p : Play c) (t : ℝ) (x : Run c ℝ) : Prop where
  reg : p.Reg {t} c.W x
  slot : HasDerivAt x.slots (p.linVelocity 0 x t) t
  snap : Snap.Agree (p.slice t) (p.linSnap 0 x t) 0
  ray : tape c.arity (op p x.g) (p.ray t) = 0

def initial (p : Play c) : Prop :=
  ∀ t x, Null p t x → EqOn x.g 0 (p.lab {t}) ∧ EqOn (pd 0 x.g) 0 (p.lab {t})

end

lemma snap_diff (hp : p.Host) (hu : Source.Valid u.profile)
    (hx : p.Reg I c.W x) (hy : p.Reg I c.W y) (ht : t ∈ I)
    (he : Snap.Agree (p.slice t) (p.linSnap u x t) (p.linSnap u y t)) :
    Snap.Agree (p.slice t) (p.linSnap 0 (x-y) t) 0 := by
  have h := hp.linSnap_sub hu hx ht hu hy
  rw [sub_self] at h
  exact ⟨h.1.trans (sub_eq_zero.mpr he.1),
    fun _ hw => (h.2 hw).trans (sub_eq_zero.mpr (he.2 hw))⟩

lemma dV_reg (hp : p.Host) (hk : k+(c.arity+1) ≤ mid c) (t) : CAt k (dV p) t := by
  have b := host_base hp univ
  have hz := b.ray_mem (t := t) trivial
  have hl : (k : ℕ∞) ≤ mid c := by norm_cast; omega
  have hr := (b.ray_reg (t := t) trivial).lower hl
  exact chain ((chain hr ((smoothBase hp.settings _ (b.small hz)).tape _ le_top)).prodMk
    ((chain hr ((b.reg.g _ hz).tape _ (by exact_mod_cast hk))).prodMk
      ((CAt.const p.rates).prodMk ((b.reg.slots t trivial).lower hl))))
    ((Source.smooth_velJac (b := tape _ p.g (p.ray t)) (s := p.slots t)
      _ hp.feed.rates (b.ok.temporal _ hz) (b.ok.pose _ trivial)).lower le_top)

lemma jet_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] F} {f g} (ha : CAt k A t) (h : JEq t k f g) :
    JEq t k (fun y => A y (f y)) (fun y => A y (g y)) :=
  ((JEq.refl ha).prodMk h).post (contDiffAt_fst.clm_apply contDiffAt_snd)

lemma LV_jets (hp : p.Host) (hk : k < 4*c.W) (hg : JEq (p.ray t) (5*c.W : ℕ) x.g y.g)
    (hz : JEq t k x.slots y.slots) (u) :
    JEq t k (LV p u x) (LV p u y) := by
  have hr := ((host_base hp univ).ray_reg (t := t) trivial).lower
    (show (k : ℕ∞) ≤ mid c by budget c [hk])
  have hj := jet_chain (JEq.refl hr) (tape_jets (m := c.arity) hg (by budget c [hk]))
  exact jet_apply (dV_reg hp (by budget c [hk]) t)
    ((JEq.refl (CAt.const 0)).prodMk (hj.prodMk
      ((JEq.refl (CAt.const u.rates)).prodMk ((JEq.refl (CAt.const 0)).prodMk hz))))

structure LinSide (p : Play c) (t : ℝ) (u : Feed ℝ) (x : Run c ℝ) : Prop where
  reg : p.Reg {t} (5*c.W : ℕ) x
  slots : Drives t x.slots (LV p u x) (5*c.W : ℕ)
  wave : ∀ z ∈ p.lab {t}, JEq z (5*c.W - 2 : ℕ) (op p x.g) u.force

omit [c.Ready] in
lemma LinSide.low (h : LinSide p t u x) : p.Reg {t} c.W x :=
  h.reg.lower (by omega)

lemma lin_side (hp : p.Host) {free : Bool}
    (ht : free = false → ∃ i : ℤ, t = i*p.L)
    (hf : COn (5*c.W : ℕ) u.force (p.lab {t})) {a b : ℝ} (hab : a < b) (hm : t ∈ Icc a b)
    (hx : p.LinWith free (Icc a b) u x) (hr : p.Reg (Icc a b) (5*c.W : ℕ) x) :
    LinSide p t u x := by
  have base := host_base hp (Icc a b)
  refine ⟨hr.mono (singleton_subset_iff.mpr hm),
    ⟨hr.slots _ hm, Icc a b, hm, uniqueDiffOn_Icc hab, fun _ hd =>
      base.LE (smoothBase hp.settings) u hx.reg hd ▸ hx.slots _ hd⟩, fun z hz => ?_⟩
  have hm' := Play.lab_restrict (singleton_subset_iff.mpr hm) hz
  have he := deep2 c
  refine jet_unique (base.lab_unique (base.stage.lip_Icc hab).uniqueDiffOn) hm'
    (Frozen.linF_reg_at (base.ok.temporal _ hm') ((base.reg.g _ hm').lower (he.trans (deep_le c)))
      ((frozen_reg hp hz).lower le_top) ((hr.g _ hm').lower he))
    ((hf _ hz).lower (le_self_add.trans he)) ?_
  have hq : free = false → Quiet p z := by
    intro h
    obtain ⟨i, hi⟩ := ht h
    exact quiet_seam hp.stage hp.settings i ((lab_time hz).trans hi)
  exact ((op_near hq _).filter_mono nhdsWithin_le_nhds).trans
    (eventually_mem_nhdsWithin.mono fun _ hh => LWave hx hh)

lemma null_of (hp : p.Host) (hu : Source.Valid u.profile)
    (hx : LinSide p t u x) (hy : LinSide p t u y)
    (he : Snap.Agree (p.slice t) (p.linSnap u x t) (p.linSnap u y t)) :
    Null p t (x-y) := by
  have b := host_base hp {t}
  have hs := smoothBase hp.settings
  have hd := reg_sub hx.low hy.low
  refine ⟨hd, ?_, snap_diff hp hu hx.low hy.low rfl he, ?_⟩
  · have hh := b.L_add hs 0 u hd hy.low (t := t) rfl
    rw [zero_add, sub_add_cancel, b.LE hs u hx.low rfl, b.LE hs u hy.low rfl] at hh
    rw [show p.linVelocity 0 (x-y) t = LV p u x t - LV p u y t from eq_sub_of_add_eq hh.symm]
    exact hx.slots.deriv.sub hy.slots.deriv
  · have hz := b.ray_mem (t := t) rfl
    have hj := ((hx.wave _ hz).trans (hy.wave _ hz).symm).lower
      (show (c.arity : ℕ∞) ≤ _ by budget c [])
    exact (tape_congr (p.frozen.linF_germ_sub p.g
      ((hx.low.g _ hz).lower c.two_W) ((hy.low.g _ hz).lower c.two_W))).trans
        ((tape_sub hj.left hj.right).trans (sub_eq_zero.mpr (hj.tape le_rfl)))

lemma lin_matching (hp : p.Host) (hi : initial p) (hu : Source.Valid u.profile)
    (hx : LinSide p t u x) (hy : LinSide p t u y)
    (he : Snap.Agree (p.slice t) (p.linSnap u x t) (p.linSnap u y t)) :
    tape (4*c.W) x.slots t = tape (4*c.W) y.slots t ∧
    ∀ z ∈ p.lab {t}, tape (4*c.W) x.g z = tape (4*c.W) y.g z := by
  obtain ⟨hg, hv⟩ := hi _ _ (null_of hp hu hx hy he)
  have hg' : EqOn x.g y.g (p.lab {t}) := fun _ hz => sub_eq_zero.mp (hg hz)
  have hl := deep1 c
  have hh : 1 ≤ ((5*c.W : ℕ) : ℕ∞) := le_add_self.trans hl
  have hv' : EqOn (pd 0 x.g) (pd 0 y.g) (p.lab {t}) :=
    fun _ hz => sub_eq_zero.mp ((pd_sub _ ((hx.reg.g _ hz).diff hh)
      ((hy.reg.g _ hz).diff hh)).symm.trans (hv hz))
  have b := host_base hp {t}
  have hk : 4*c.W ≤ (5*c.W : ℕ) := by omega
  suffices h : ∀ z ∈ p.lab {t}, JEq z (5*c.W : ℕ) x.g y.g from
    ⟨(hx.slots.matching hy.slots hk he.1
      (fun _ ha hs => LV_jets hp ha (h _ (b.ray_mem rfl)) hs _)).tape le_rfl,
      fun _ hz => (h _ hz).tape (Nat.cast_le.mpr hk)⟩
  intro z hz
  have rx := hx.reg.g _ hz
  have ry := hy.reg.g _ hz
  have ht := b.ok.temporal _ hz
  have hr := (b.reg.g _ hz).lower (deep_le c)
  have hd := frozen_reg hp hz
  have hj := (hx.wave _ hz).trans (hy.wave _ hz).symm
  have a : Frozen.Agree z (5*c.W : ℕ) x.g y.g :=
    ⟨by budget c [], rx, ry, b.slice_jets hg' hz rx ry,
      b.slice_jets hv' hz (rx.pd _ hl) (ry.pd _ hl)⟩
  exact a.linear hd hr ht hj

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet
