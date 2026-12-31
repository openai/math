module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCorrectAnalysis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Torus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPiece
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Low
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Boot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.PersistRim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriodExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.FIRRobust
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustGain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighDomain

/-!
# Periodic closure of exterior correction

Contractible energy on long windows gives both uniqueness among
eternal small solutions and decay of chains for the actual periodic
linearization. Use E5 for existence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig

noncomputable section
open scoped Dominance
set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

section
open Wave ER Cyl Filter Set MeasureTheory Torus Robust
open scoped Topology

/-! ### Closing via the torus -/

variable {b : Rig}

lemma compiled {f : TenF} {k : ℕ∞}
    (hc : E5.Cycle k .supp b.R 0 b.L b.par f) (hk : 32 ≤ k) :
    Compiled 30 .supp b.R 0 b.L (b.par.eBlock f)
      ((b.law.freeze f).eWave f) (b.law.linF f) := by
  simpa only [zero_add] using hc.piece.e (l := 30) hk

section
variable (c : E5.Taper b.R b.buffer)

def coat (c : E5.Taper b.R b.buffer) (A : LinearEq IdS) : LinearEq IdS :=
  A ∘ c.move

lemma coat_wrap (A : LinearEq IdS) : Wrap (coat c A) := by
  intro t x m
  have he : X.cons t (x + step m) = E5.hop (X.cons t x) m := by
    simp [E5.hop, ← X.cons_add]
  simp [coat, slice, he]

lemma coat_here (A : LinearEq IdS) {x : X 4} (hx : rad x ≤ b.R) :
    coat c A =ᶠ[𝓝 x] A :=
  (c.move_id hx).fun_comp A

namespace Sound
variable (h : b.Sound)
include h

lemma taper : Nonempty (E5.Taper b.R b.buffer) :=
  E5.Radius.taper ⟨h.cycle.radius.1.trans h.width,
    h.small.trans_le Real.two_le_pi⟩ ⟨h.cycle.radius.1, h.width⟩

omit h in
lemma coat_wp (x : X 4) :
    (coat c b.ref x).p = wp (b.g (c.move x)) := rfl

lemma coat_ref : Reference 102 (coat c b.ref) := by
  have hk := h.high
  refine ⟨fun x _ => ((h.ref_reg _ (c.moved x)).lower (by norm_cast0; omega)).comp x c.move_cAt,
    coat_wrap c _, fun x => ?_⟩
  rw [coat_wp]
  exact wp_good (h.temporal _ (c.moved x))

lemma coat_periodic : Periodic (coat c b.ref) b.L := by
  intro x
  simp [coat, h.ref_periodic (c.move x)]

lemma coat_out (t : ℝ) :
    Outflow (coat c b.ref).prin (Icc 0 t) (fun _ => Boundary.supp.side b.disk) := by
  refine E5.Flux.outflow (E5.Flux.of_strict ?_) h.cycle.radius ?_
  · intro x _ hx
    refine ⟨b.g x, ?_, h.cycle.temporal x hx.le, h.cycle.rim x hx⟩
    change (coat c b.ref x).p = _
    rw [coat_wp, (c.move_id hx.le).eq_of_nhds]
  · exact fun t _ x k => congrArg (·.p) (coat_wrap c b.ref t x k)

lemma coat_damped (d : ℕ) (hd : d ≤ b.q) :
    Damped d b.disk b.L (coat c b.ref) := by
  refine ⟨h.coat_ref c, h.cycle.period, h.coat_periodic c, fun ε hε => ?_⟩
  have hc := E5.Radius.domain h.cycle.radius
  have hr := (h.coat_ref c).ready (by decide) univ
  have hp : Periodic (coat c b.ref) (b.L-0) := by simpa using h.coat_periodic c
  have hm := compiled h.cycle (by norm_cast0; omega)
  have ht := LinearBlock.torDecay_of (c := ⟨coat c b.ref, []⟩) (b := b.par.eBlock b.g)
    (s := d+1) hc h.cycle.period hr hp (fun _ _ => rfl)
    (fun _ hx => (hm.eqn hx).trans (coat_here c _ hx.2).eq_of_nhds.symm)
    (by simpa [E5.Decay] using h.decay (d+1) (by omega) (by omega))
  obtain ⟨n, hn, hg⟩ := ((eventually_gt_atTop 0).and (ht.gain hε)).exists
  simp only [sub_zero, zero_add] at hg
  have hr := (h.coat_ref c).ready (by decide) (Icc 0 (n*b.L))
  exact ⟨n, hn, fun z hz hx => hg z hz (hr.ray_forward
    (mul_nonneg (by positivity) h.cycle.period.le)
    (D := fun _ => b.disk) (h.coat_out c _) _ hz hx)⟩

end Sound

lemma lift_germ {ι : Type} [DecidableEq ι] {A L : LinearEq ι} {x : X 4}
    (h : A =ᶠ[𝓝 x] L) : lift A =ᶠ[𝓝 x] lift L := by
  have hp : A.wp =ᶠ[𝓝 x] L.wp := h.fun_comp (·.p)
  filter_upwards [h, eventually_eventually_nhds.mpr hp] with y hy he
  simp [lift, extra, hy, pd_congr _ he]

lemma liftN_germ {ι : Type} [DecidableEq ι] {A L : LinearEq ι} {x : X 4}
    (h : A =ᶠ[𝓝 x] L) (d : ℕ) : liftN d A =ᶠ[𝓝 x] liftN d L := by
  induction d with
  | zero => exact h
  | succ d ih => exact lift_germ ih

lemma coat_bill (A : LinearEq IdS) (u : TenF) (d : ℕ) (t : ℝ) :
    billEq b.disk (coat c A) u d t = billEq b.disk A u d t :=
  norm2_congr_ae ((ae_restrict_mem (ball_compact _).measurableSet).mono fun _ hx =>
    err_congr (liftN_germ (coat_here c A (by simpa [rad, ball] using hx)) d).eq_of_nhds
      EventuallyEq.rfl)

variable {x : ℋ (X 4)}

-- Fixed spatial retraction: bounded positive-order derivatives, including at unlimited x.

lemma coat_move : Drift 6 c.move x 1 1 := by
  let k : ℋ (Z 3) := (existsUnique_cube x.tail).exists.choose
  have hk : Ev (x.tail + step k ∈ closure (cube 3)) :=
    Ev.all (subset_closure (existsUnique_cube _).exists.choose_spec)
  obtain ⟨p, _, hc⟩ := exists_cv_mem (isBounded_cube 3).isCompact_closure hk
  let v : ℋ (X 4) := X.cons 0 (step k) + X.cons (-x 0) 0
  have he : Cv (x + v) (X.cons 0 p) := by
    have := hc.post (f := X.cons (0:ℝ)) (by fun_prop)
    apply Tendsto.congr' _ this
    exact Ev.all (by intro; apply X.ext_tail <;> simp [v])
  have hs : Sym 6 c.move (x+v) 1 1 := (CvJet.fixed c.move_cAt he).sym
  refine (hs.translate.drift.sub (.const (X.cons (-x 0) 0))).congr
    (Ev.all (Eventually.of_forall fun y => ?_))
  change c.move y = c.move (y + v) - _
  simp only [v, ← add_assoc, c.move_shift, add_sub_cancel_right]
  exact (c.move_hop y k).symm

variable {S : Scale} {g : ℋ TenF}

lemma wp_coat (A : LinearEq IdS) : (coat c A).wp = A.wp ∘ c.move := rfl

lemma coat_jac (hb : b.Sound) (ha : Aligned b S g (c.move x)) :
    ¬ S.Lo 0 (fderiv ℝ (coat c (b.vary g)).wp x - fderiv ℝ (coat c b.ref).wp x,
      (coat c (b.vary g) x).low - (coat c b.ref x).low) := by
  change ¬ S.Lo 0 (_, (coat c b.ref x).low - (coat c b.ref x).low)
  simp only [sub_self, wp_coat]
  have hm : ordinary.Dom (fderiv ℝ c.move x) 1 := (coat_move c).d1_one (by decide)
  have he : Ev (‖fderiv ℝ (LinearEq.wp (b.vary g) ∘ c.move) x - fderiv ℝ (b.ref.wp ∘ c.move) x‖ ≤
      ‖fderiv ℝ (wp ∘ g) (c.move x) - fderiv ℝ (wp ∘ b.g) (c.move x)‖ * ‖fderiv ℝ c.move x‖) := by
    evt [ha.sym.uc.diff (by decide)] with hd
    have dh : DifferentiableAt ℝ c.move x := (c.move_cAt (k := 1)).diff1
    have hr : DifferentiableAt ℝ b.ref.wp (c.move x) :=
      ((hb.ref_reg _ (c.moved _)).differentiableAt (by simp)).fst
    have ha : DifferentiableAt ℝ (LinearEq.wp (b.vary g)) (c.move x) := hd.fst
    rw [fderiv_comp _ ha dh, fderiv_comp _ hr dh, ← ContinuousLinearMap.sub_comp]
    exact ContinuousLinearMap.opNorm_comp_le ..
  dominance only [he, ha.jac, hm]

lemma coat_close (hb : b.Sound) {I : ℋ (Set ℝ)}
    (ha : ∀ x : ℋ (X 4), Ev (x 0 ∈ I) → Ev (x ∈ b.bufferSet) → Aligned b S g x) :
    GlobalClose S I (coat c (b.vary g)) (coat c b.ref) := by
  have hm (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I)) : Aligned b S g (c.move x) :=
    ha _ (by simpa) (Ev.all (c.moved _))
  have hs (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I)) : Sym 6 (coat c (b.vary g)) x S.val 1 :=
    (hm x hx).sym.comp (((coat_move c).raise_unit S.one_dom).fits (fun _ => by dominance only))
  refine ⟨⟨Ev.forall_iff.mpr (fun x => Ev.imp_iff.mpr (fun hx => (hs x hx).uc.ev_nat)),
    Ev.all (fun t _ => coat_wrap c _ t), ?_, ?_⟩, Ev.all (coat_wrap c _), ?_,
    fun x hx => coat_jac c hb (hm x hx)⟩
  · exact Ev.forall_iff.mpr (fun x => Ev.imp_iff.mpr (fun hx =>
      (hm x hx).temp.mono fun ht => (wp_good ht).1))
  · intro x hx w hw
    dominance! only [(hs x hx).bound_iso w (by exact_mod_cast hw)]
  · intro x hx
    simp only [Sound.coat_wp]
    exact (hm x hx).wp

end

variable {S : Scale} {a g u p : ℋ TenF} {D ε δ T : ℋ ℝ} {k : ℕ}

lemma Lab.endpoint (h : Lab b S a D ε δ p k (Icc 0 T))
    (hu : Ev (b.Attempt k S.val ε (Icc 0 T) a g u)) (ht : Ev (0 < T))
    (hs : Ev (ydata u 0 = 0 ∨ S.val ≤ T))
    {r : ℝ} (hr : 0 < r) : Ev (Energy k S.val u T r) := by
  obtain ⟨c⟩ := h.sound.taper
  refine Finisher.terminal (L := coat c b.ref) (A := coat c (b.vary g))
    ?_ h.sound.shape (fun d _ hd => h.sound.coat_damped c d (hd.trans h.max)) hr
  have hr := hu.mono (·.run)
  refine ⟨ht, coat_close c h.sound (h.aligned hu), fun hbd => ?_,
    hr.mono (·.reg), hr.mono (·.supp), hr.mono (·.energy), h.low hu ht hs, ?_⟩
  · exact (Ev.or_iff.mp hs).resolve_right (by dominance only [hbd])
  · intro d hd hk t ht
    simp only [coat_bill]
    exact h.forcing hu d hd hk ht

/-! ### Output -/

/-- The needed ordinary improvement (instantiate separately at k=q and k=18). -/
def Shrinks (b : Rig) (k : ℕ) (s ε : ℝ) (a : TenF) :=
  ∀ T > 0, ∀ g u, b.Attempt k s ε (Icc 0 T) a g u →
    ydata u 0 = 0 ∨ s ≤ T →
      Energy k s u T (1/2)

theorem Ready.shrinks (h : b.Ready S a D ε δ p) (hb : b.Sound) (hl : 18 ≤ k) (hk : k ≤ b.q) :
    Ev (b.Shrinks k S.val ε a) := by
  refine Ev.forall_iff.mpr fun T => Ev.imp_iff.mpr fun ht =>
    Ev.forall_iff.mpr fun g => Ev.forall_iff.mpr fun u =>
      Ev.imp_iff.mpr fun hu => Ev.imp_iff.mpr fun hs => ?_
  have hL : Lab b S a D ε δ p k (Icc 0 T) :=
    ⟨hb, h, ht.mono (fun ht => .inr ⟨_, ht, rfl⟩), hl, hk⟩
  exact hL.endpoint hu ht hs (by norm_num)

end

section
open ER Wave Cyl Set Filter
open scoped Topology

variable {b : Rig}

/-! ### Ordinary setup for E5 -/

structure Kit (b : Rig) (s ε B : ℝ) (a : TenF) : Prop where
  sound : b.Sound
  large : 1 ≤ s
  small : 0 < ε
  buffer : 0 < B
  regular : COn (b.q+300) a b.bufferSet
  periodic : Periodic a b.L
  collar : ∃ r < b.r, ∀ x ∈ Cyl.tube b.R, r ≤ rad x → b.law.F a x = 0
  safe : ∀ x ∈ Cyl.tube b.R, ∀ z : V, ‖z‖ ≤ B → Temp (a x + z)
  rim : E5.Rim .supp b.r a
  outer : E5.Rim .supp b.R a
  bound {u : TenF} {t : ℝ} : AtSlice b.disk 1 u t → Energy 1 s u t ε →
    ∀ x, ‖u (X.cons t x)‖ ≤ B/2
  full : b.Shrinks b.q s ε a
  low : b.Shrinks 18 s ε a

namespace Ready

variable {S : Scale} {a p : ℋ TenF} {D ε δ : ℋ ℝ}
variable (h : b.Ready S a D ε δ p) (hb : b.Sound)
include h hb

lemma safe :
    Ev (∀ x ∈ Cyl.tube b.R, ∀ z : V, ‖z‖ ≤ S.val⁻¹ → Temp (a x + z)) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
  obtain ⟨v, hv, _, ha⟩ := (h.aligned hb (hx.mono fun h => le_trans h hb.width.le)).common
  have hz' : Cv z 0 := by rw [cv_zero_iff]; dominance only [hz]
  exact (by simpa using ha.add hz' : Cv _ v) (temp_open.mem_nhds hv)

lemma rim {r : ℝ} (hr : r ≤ b.R) (hrim : E5.Rim .supp r b.g) :
    Ev (E5.Rim .supp r a) := by
  refine hrim.persists hb.cycle.period h.periodic fun x hx y hy hc => ?_
  obtain ⟨v, _, hv, ha⟩ := (h.aligned hb
    (hx.mono fun h => le_trans h (hr.trans hb.width.le))).common
  rwa [tendsto_nhds_unique hv (hc.post (hb.cycle.field _ (le_trans hy hr)).continuousAt)] at ha

lemma kit : Ev (Kit b S.val ε S.val⁻¹ a) := by
  have hq : 18 ≤ b.q := le_trans (by decide) hb.high
  obtain ⟨C, hc, hC⟩ := point_energy (E := V) hb.shape
  have he : Ev (C*ε*S.val^(0.6 : ℝ) ≤ S.val⁻¹/2) := by
    dominance! only [(Ev.and_iff.mp h.tiny).1, (Ev.and_iff.mp h.tiny).2, hc]
  have hs : Ev (1 ≤ S.val) := by dominance
  evt [hs, h.tiny, he, h.smooth, h.periodic, h.collar, h.safe hb,
      h.rim hb hb.room.le hb.rim, h.rim hb le_rfl hb.cycle.rim,
      h.shrinks hb hq le_rfl, h.shrinks hb le_rfl hq] with hs ht he ha hp hh hsafe hr ho hf hl
  exact ⟨hb, hs, ht.1, by positivity, ha, hp, hh, hsafe, hr, ho,
    fun hu hh x => (hC hs hu hh x).trans he, hf, hl⟩

end Ready

/-! ### Bridges for E5 -/

variable {u v w a : TenF} {x : X 4} {k : ℕ} {s ε B M t : ℝ} {I : Set ℝ}

lemma bridge (hu : AtSlice b.disk k u t) :
    E5.Energy k s u t M ↔ Energy k s u t M := by
  unfold E5.Energy Energy bill
  exact forall_congr' fun _ => forall_congr' fun h => by rw [hu.reg.beam_comm h]

abbrev Small (b : Rig) (k : ℕ) (s ε B : ℝ) (a : TenF) :=
  E5.Corrects k s ε B b.r 0 b.L b.par a

namespace Kit
variable (h : Kit b s ε B a)
include h

lemma trial : E5.Trial (b.q+30 : ℕ) b.r 0 b.L B b.par a := by
  have hi := h.sound.one
  have he : Cyl.tube b.r ⊆ Cyl.tube b.R := fun _ hx => le_trans hx h.sound.room.le
  have hc := h.sound.cycle
  have hq : ((b.q+30 : ℕ) : ℕ∞) ≤ b.q+300 := by norm_cast0; omega
  refine ⟨⟨zero_lt_one.trans hi, h.sound.room.trans hc.radius.2⟩, hc.period, h.rim, hc.periodic,
    hc.cap rfl, ?_, (hc.base.mono he).lower hq, h.periodic,
    fun x hx => (h.regular x (le_trans (he hx) h.sound.width.le)).lower hq,
    fun _ hx => h.safe _ (he hx), ?_⟩
  · obtain ⟨d, hd, hh⟩ := h.sound.channels
    exact ⟨d, hd, hh.weaken le_top (interior_mono (E5.box_mono hi.le)) le_rfl⟩
  · obtain ⟨r, hr, hh⟩ := h.collar
    exact ⟨max 1 r, ⟨by positivity, max_lt hi hr⟩, fun _ hx hx' =>
      hh _ (he hx) ((le_max_right ..).trans hx')⟩

variable (hw : b.Small k s ε B a I w)
include hw

lemma supp : Supported b.disk w := fun x hx =>
  hw.supp x (h.sound.room.trans (lt_of_not_ge hx))

lemma slice_ok (ht : t ∈ I) : AtSlice b.disk k w t :=
  ⟨fun x => (hw.reg _ (by simpa [Wave.slab] using ht)).lower (by norm_cast0; omega), h.supp hw⟩

lemma energy (ht : t ∈ I) : Energy k s w t ε :=
  (bridge (h.slice_ok hw ht)).mp (hw.energy _ ht)

lemma solves (hx : x ∈ b.box I) : b.law.F (a+w) x = 0 := by
  rcases le_or_gt (rad x) b.r with hr | hr
  · exact hw.solves _ hr hx.1
  obtain ⟨r, hr', ha⟩ := h.collar
  rw [← ha _ hx.2 (hr'.trans hr).le]
  have he : a+w =ᶠ[𝓝 x] a :=
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hr)).mono fun y hy => by
      simp [hw.supp y hy]
  exact h.sound.F_local he (.inl (h.sound.one.trans hr))

lemma single : b.Single k s ε I a (a+w) (ε⁻¹ • w) := by
  have reg : COn (k+5 : ℕ) (ε⁻¹ • w) (Wave.slab I) :=
    fun _ hx => (hw.reg _ hx).const_smul ε⁻¹
  refine ⟨⟨reg.lower (by norm_cast0; omega), ?_, ?_⟩,
    by rw [smul_inv_smul₀ h.small.ne'], fun _ => h.solves hw⟩
  · intro x hx
    simp [h.supp hw x hx]
  · intro t ht
    rw [Energy.rescale h.small, mul_one]; exact h.energy hw ht

omit hw in
lemma improves : E5.Improves b.q s ε B b.r 0 b.L b.par a := by
  intro T hT w hz hw
  have hq := h.sound.high
  have ht := right_mem_Icc.mpr hT.le
  have h0 := h.slice_ok hw ht
  have hu := h.full _ hT _ _ (.inl (h.single hw))
    (.inl (by rw [ydata_smul, hz, smul_zero]))
  rw [Energy.rescale h.small, mul_one_div] at hu
  exact ⟨(bridge h0).mpr hu, h.bound (h0.lower (by omega)) ((h.energy hw ht).lower (by omega))⟩

end Kit

/-! ### Shrinking from any integer-period start -/

lemma UnitRun.shifted (hu : b.UnitRun k s I u) {r : ℝ} {I' : Set ℝ}
    (hi : ∀ t ∈ I', t+r ∈ I) : b.UnitRun k s I' (shift r u) := by
  have hm {x : X 4} (hx : x ∈ Wave.slab I') : x + X.cons r 0 ∈ Wave.slab I := by
    simpa [Wave.slab] using hi _ hx
  refine ⟨fun x hx => (hu.reg _ (hm hx)).comp x (by fun_prop),
    fun x hx => hu.supp _ (by simpa using hx),
    fun _ ht => (Energy.slide _).mpr (hu.energy _ (hi _ ht))⟩

namespace Kit
variable (h : Kit b s ε B a)
include h

lemma shrink {f g : TenF} (hu : b.Next 18 s ε I a f g u M) (n : ℤ)
    (hi : Icc (n*b.L) t ⊆ I) (ht : n*b.L + s ≤ t) :
    Energy 18 s u t (1/2) := by
  let r := n*b.L
  have hi' (z) (hz : z ∈ Icc 0 (t-r)) : z+r ∈ I :=
    hi ⟨by simpa [r] using hz.1, le_sub_iff_add_le.mp hz.2⟩
  have hm {x} (hx : x ∈ b.box (Icc 0 (t-r))) : x + X.cons r 0 ∈ b.box I :=
    ⟨by simpa using hi' _ hx.1, by simpa using hx.2⟩
  have hs : s ≤ t-r := le_sub_iff_add_le'.mpr ht
  rw [← sub_add_cancel t r]
  refine (Energy.slide r).mp (h.low _ (zero_lt_one.trans_le (h.large.trans hs)) (shift r g) (shift r u)
    (.inr ⟨shift r f, M, ?_⟩) (.inr hs))
  refine ⟨hu.room, ?_, hu.run.shifted hi', by rw [hu.update]; rfl, hu.size, ?_⟩
  · obtain ⟨v, hv⟩ := hu.past
    refine ⟨shift r v, hv.run.shifted hi', ?_, fun y hy => ?_⟩
    · rw [hv.update]
      change shift r a + ε • shift r v = _
      rw [show shift r a = a from funext (h.periodic.int_mul n)]
    · rw [← h.sound.F_shift]; exact hv.exact_sol _ (hm hy)
  · rcases hu.equation with ⟨hn, he⟩|⟨hz, he⟩
    · refine .inl ⟨hn, fun y hy => ?_⟩
      rw [← h.sound.F_shift]; exact he _ (hm hy)
    · refine .inr ⟨hz, fun y hy => ?_⟩
      rw [← h.sound.linF_shift]; exact he _ (hm hy)

end Kit

abbrev Eternal (b : Rig) (s ε B : ℝ) (a : TenF) :=
  b.Small (b.q-10) s ε B a univ

structure Runner (b : Rig) (I : Set ℝ) (u : TenF) : Prop where
  reg : COn 20 u (Wave.slab I)
  supp : Supported b.disk u

lemma Runner.slice (h : b.Runner I u) (ht : t ∈ I) : AtSlice b.disk 18 u t :=
  ⟨fun x => (h.reg _ (by simpa [Wave.slab] using ht)).lower (by decide), h.supp⟩

lemma Runner.unit (h : b.Runner I u) (hM : 0 < M)
    (hu : ∀ t ∈ I, Energy 18 s u t M) : b.UnitRun 18 s I (M⁻¹ • u) := by
  have he : COn 20 (M⁻¹ • u) (Wave.slab I) := fun _ hx => (h.reg _ hx).const_smul M⁻¹
  exact ⟨he, fun x hx => by simp [h.supp x hx], fun t ht => by
    rw [Energy.rescale hM, mul_one]; exact hu t ht⟩

lemma descend (P : ℝ → Prop) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : P x)
    (h : ∀ z, y < z → z ≤ x → P z → P (z/2)) : ∃ z, 0 < z ∧ z ≤ y ∧ P z := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x/y) (show (1:ℝ)<2 by norm_num)
  by_contra! h0
  have hi (n : ℕ) : P (x/2^n) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ, ← div_div]
      exact h _ (lt_of_not_ge fun he => h0 _ (by positivity) he ih)
        (div_le_self hx.le (one_le_pow₀ (by norm_num))) ih
  exact h0 _ (by positivity) ((div_lt_comm₀ hy (by positivity)).mp hn).le (hi n)

namespace Kit
variable (h : Kit b s ε B a) (hw : b.Eternal s ε B a w)
include h hw

lemma past : ∃ v, b.Single 21 s ε I a (a+w) v := by
  have hq := h.sound.high
  have hw' := h.single hw
  have hr := hw'.run
  exact ⟨_, ⟨fun x _ => (hr.reg x trivial).lower (by norm_cast0; omega),
    hr.supp, fun t _ => (hr.energy t trivial).lower (by omega)⟩,
    hw'.update, fun x hx => hw'.exact_sol x ⟨trivial, hx.2⟩⟩

omit hw in
lemma tiny {δ : ℝ} (hd : 0 < δ) :
    ∃ M > 0, ∀ (u : TenF) (x : X 4), AtSlice b.disk 18 u (x 0) →
      Energy 18 s u (x 0) M → ‖u x‖ < δ := by
  obtain ⟨C, hc, hC⟩ := point_energy (E := V) h.sound.shape
  have hs := h.large
  refine ⟨δ/((C+1)*s^((0.6):ℝ)), by positivity, fun u x hu he => ?_⟩
  have hb := hC hs (hu.lower (by decide)) (he.lower (by decide)) (X.tail x)
  simp at hb
  exact hb.trans_lt (by field_simp; linarith)

/-! ### Uniqueness and existence -/

lemma unique (hv : b.Eternal s ε B a v) : w = v := by
  let u := v-w
  have hq := h.sound.high
  have hr : b.Runner univ u :=
    ⟨fun x hx => (hv.reg.lower (by norm_cast0; omega) x hx).sub
      (hw.reg.lower (by norm_cast0; omega) x hx),
      fun x hx => by simp [u, h.supp hw x hx, h.supp hv x hx]⟩
  funext x
  symm
  rw [← sub_eq_zero]
  by_contra hn
  obtain ⟨m, hm, hb⟩ := h.tiny (norm_pos_iff.mpr hn)
  let P M := ∀ t, Energy 18 s u t M
  have hs := h.large
  have hp : P (2*ε) := by
    intro t
    rw [two_mul]
    exact ((h.energy hv trivial).sub (h.energy hw trivial) (h.slice_ok hv trivial)
      (h.slice_ok hw trivial) h.sound.shape).lower (by omega)
  have step M (hm' : m < M) (hle : M ≤ 2*ε) (hp : P M) : P (M/2) := by
    have hM := hm.trans hm'
    have hu : b.Next 18 s ε univ a (a+w) (a+v) (M⁻¹ • u) M :=
      ⟨by omega, h.past hw, hr.unit hM (fun t _ => hp t), by
        rw [smul_inv_smul₀ hM.ne']; unfold u; abel,
        ⟨hM.le, hle⟩, .inl ⟨hM.ne', fun _ => h.solves hv⟩⟩
    intro t
    rw [← mul_one_div M, ← Energy.rescale hM]
    exact h.shrink hu _ (subset_univ _)
      (le_sub_iff_add_le.mp ((le_div_iff₀ h.sound.cycle.period).mp (Int.floor_le _)))
  obtain ⟨M, _, hm, hM⟩ := descend P (by linarith only [h.small]) hm hp step
  exact lt_irrefl _ (hb u x (hr.slice trivial) ((hM _).mono (zero_le_one.trans hs) hm))

omit hw in
lemma exists_periodic : ∃ w, b.Eternal s ε B a w ∧ Periodic w b.L :=
  E5.boot_periodic ((by decide : 20 ≤ 500).trans h.sound.high)
    (zero_lt_one.trans_le h.large) h.small h.buffer h.trial h.improves (fun _ _ => h.unique)

lemma cycle (hp : Periodic w b.L) :
    E5.Cycle 40 .supp b.R 0 b.L b.par (a+w) := by
  have hc := h.sound.cycle
  have hq := h.sound.high
  refine ⟨hc.radius, hc.period, ?_, hc.periodic, hc.ends, hc.cap, hc.channels,
    hc.base.lower (by norm_cast0; omega), ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa [hw.supp x (h.sound.room.trans_eq hx.symm)] using h.outer x hx
  · intro x; simp [hp x, h.periodic x]
  · intro x hx
    exact ((h.regular x (le_trans hx h.sound.width.le)).lower (by norm_cast0; omega)).add
      ((hw.reg x trivial).lower (by norm_cast0; omega))
  · exact fun x hx => h.safe _ hx _ (hw.safe _ trivial)
  · exact fun x hx => h.solves hw ⟨trivial, hx⟩

end Kit

/-! ### Evolution of linear tests -/

lemma wave_smul (p u : TenF) (c : ℝ) : wave p (c • u) = c • wave p u := by
  funext x
  simp [wave, Hess_smul, pds_const_real_smul, smul_sub]

structure Forward (b : Rig) (s ε B : ℝ) (a w u : TenF) : Prop where
  kit : b.Kit s ε B a
  eternal : b.Eternal s ε B a w
  runner : b.Runner (Ici 0) u
  solves (x : X 4) : x ∈ b.box (Ici 0) → b.law.linF (a+w) u x = 0

namespace Forward
variable (h : Forward b s ε B a w u)
include h

lemma shrink (n : ℤ) (hn : 0 ≤ n*b.L) (ht : n*b.L+s ≤ t)
    (hM : 0 < M) (hu : ∀ z ∈ Icc (n*b.L) t, Energy 18 s u z M) :
    Energy 18 s u t (M/2) := by
  have hr : b.Runner (Icc (n*b.L) t) u :=
    ⟨fun _ hx => h.runner.reg _ (hn.trans hx.1), h.runner.supp⟩
  have hnext : b.Next 18 s ε (Icc (n*b.L) t) a (a+w) (a+w) (M⁻¹ • u) 0 := by
    refine ⟨le_trans (by decide) h.kit.sound.high, h.kit.past h.eternal,
      hr.unit hM hu, by simp, ⟨le_rfl, by linarith only [h.kit.small]⟩, .inr ⟨rfl, ?_⟩⟩
    intro x hx
    rw [h.kit.sound.linF_smul, Pi.smul_apply,
      h.solves x ⟨hn.trans hx.1.1, hx.2⟩, smul_zero]
  rw [← mul_one_div, ← Energy.rescale hM]
  exact h.kit.shrink hnext n (Subset.refl _) ht

lemma finite (t : ℝ) : ∃ M > 0, ∀ z ∈ Icc 0 t, Energy 18 s u z M :=
  finite_energy isCompact_Icc h.kit.sound.shape (fun _ ht => h.runner.slice ht.1) h.kit.large

lemma bounded : ∃ M > 0, ∀ᶠ t in atTop, Energy 18 s u t M := by
  obtain ⟨A, hA, ha⟩ := h.finite s
  have hs : 0 ≤ s := zero_le_one.trans h.kit.large
  refine ⟨2*A, by positivity, eventually_atTop.2 ⟨0, fun t ht => ?_⟩⟩
  let P m := ∀ z ∈ Icc 0 t, Energy 18 s u z m
  obtain ⟨M, hM, hm⟩ := h.finite t
  have step (m : ℝ) (hm : 2*A < m) (_ : m ≤ M) (hp : P m) : P (m/2) := by
    intro z hz
    rcases le_total z s with hzs | hzs
    · exact (ha z ⟨hz.1, hzs⟩).mono hs (by linarith only [hm])
    · refine h.shrink 0 (by simp) (by simpa) (by linarith only [hm, hA]) ?_
      simpa using (fun q (hq : q ∈ Icc 0 z) => hp q ⟨hq.1, hq.2.trans hz.2⟩)
  obtain ⟨m, _, hle, hp⟩ := descend P hM (by positivity) hm step
  exact (hp t ⟨ht, le_rfl⟩).mono hs hle

lemma smaller (hM : 0 < M) (he : ∀ᶠ t in atTop, Energy 18 s u t M) :
    ∀ᶠ t in atTop, Energy 18 s u t (M/2) := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp he
  let n : ℤ := ⌈max 0 r / b.L⌉
  obtain ⟨hn, hn'⟩ := max_le_iff.mp (show max 0 r ≤ n*b.L from
    (div_le_iff₀ h.kit.sound.cycle.period).mp (Int.le_ceil _))
  exact eventually_atTop.2 ⟨n*b.L+s, fun t ht =>
    h.shrink n hn ht hM (fun z hz => hr z (hn'.trans hz.1))⟩

lemma decay {δ : ℝ} (hd : 0 < δ) : ∃ T, ∀ x : X 4, T ≤ x 0 → ‖u x‖ < δ := by
  obtain ⟨M, hM, hm⟩ := h.bounded
  obtain ⟨m, hp, ht⟩ := h.kit.tiny hd
  obtain ⟨z, _, hle, he⟩ := descend (fun A => ∀ᶠ t in atTop, Energy 18 s u t A) hM hp hm
    (fun _ hz _ => h.smaller (hp.trans hz))
  obtain ⟨r, hr⟩ := eventually_atTop.mp he
  exact ⟨max 0 r, fun x hx => ht _ x (h.runner.slice (le_of_max_le_left hx))
    ((hr _ (le_of_max_le_right hx)).mono (zero_le_one.trans h.kit.large) hle)⟩

end Forward

/-! ### Gluing a classical chain -/

structure Stack (b : Rig) (f : TenF) (p : ℕ → TenF) : Prop where
  sound : b.Sound
  cycle : E5.Cycle 40 .supp b.R 0 b.L b.par f
  chain : ClassicalChain (b.law.linF f) 30 .supp b.disk 0 b.L p

namespace Stack

variable {f : TenF} {p : ℕ → TenF} (h : Stack b f p)
include h

lemma glue : ∃ u, b.Runner (Ici 0) u ∧ ∀ n : ℕ,
    EqOn (shift (n*b.L) u) (p (n+1)) (Wave.cyl b.disk 0 b.L) := by
  have hm := compiled h.cycle (by decide)
  have hc : ClassicalChain (b.par.eBlock f).resid 30 .supp b.disk 0 b.L p :=
    ⟨fun n => (hm.sol_iff (by decide)).mpr (h.chain.sol n), h.chain.seam, h.chain.seam_vel⟩
  obtain ⟨v, hv, he, hsupp⟩ := hm.valid.domain.glue_nat hm.valid.lt
    (bc := .supp) (k := 30) (h := p)
    (fun n => ⟨(h.chain.sol n).reg, (h.chain.sol n).supported⟩)
    (hm.valid.chain_seam (k := 30) (by decide) le_rfl hm.seam hc)
  let B := Wave.slab (Ici 0)
  refine ⟨shift b.L (B.indicator v), ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have hz : B ∈ 𝓝 (x + X.cons b.L 0) :=
      (continuous_apply 0).continuousAt (Ici_mem_nhds (by
        simpa using add_pos_of_nonneg_of_pos (show 0 ≤ x 0 from hx) h.cycle.period))
    exact (((hv _ (mem_of_mem_nhds hz)).lower (by decide)).congr_of_eventuallyEq
      (show B.indicator v =ᶠ[𝓝 _] v from mem_of_superset hz
        fun _ h => indicator_of_mem h _)).comp x (by fun_prop)
  · intro x hx
    exact indicator_apply_eq_zero.mpr fun hy => hsupp rfl _ hy (by simpa using hx)
  · intro n x hx
    rw [shift, shift, add_assoc, ← X.cons_add, add_zero, indicator_of_mem]
    · simpa [add_mul] using he (n+1) x hx
    · simpa [B, Wave.slab] using add_nonneg hx.1.1
        (show 0 ≤ n*b.L+b.L from by have := h.cycle.period; positivity)

/-- The linearized equation sees only the chain piece. -/
lemma piece (n : ℕ) (hx : x ∈ b.box (Icc 0 b.L))
    (hu : CAt 2 u x) (he : EqOn u (p n) (Wave.cyl b.disk 0 b.L)) :
    b.law.linF f u x = 0 := by
  have hv : CAt 2 (p n) x := ((h.chain.sol n).reg x hx).lower (by decide)
  have hi : Span (Icc 0 b.L) := .inr ⟨_, h.cycle.period, rfl⟩
  exact (h.sound.linF_box hi hx _ hu hv he).trans ((h.chain.sol n).solves x hx)

lemma solves (hu : b.Runner (Ici 0) u)
    (he : ∀ n : ℕ, EqOn (shift (n*b.L) u) (p (n+1)) (Wave.cyl b.disk 0 b.L))
    (hx : x ∈ b.box (Ici 0)) : b.law.linF f u x = 0 := by
  obtain ⟨n, y, hy, rfl⟩ : ∃ n : ℕ, ∃ y ∈ b.box (Icc 0 b.L), x = y + X.cons (n*b.L) 0 := by
    let n := ⌊x 0 / b.L⌋₊
    have hL := h.cycle.period
    refine ⟨n, _, ⟨?_, by simpa using hx.2⟩, (sub_add_cancel ..).symm⟩
    simp only [Pi.sub_apply, X.cons_zero, mem_Icc, sub_nonneg]
    exact ⟨(le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hx.1 hL.le)), by
      linarith only [(div_lt_iff₀ hL).mp (show x 0 / b.L < n + 1 from Nat.lt_floor_add_one _)]⟩
  change shift (n*b.L) (b.law.linF f u) y = _
  rw [← Int.cast_natCast, h.sound.linF_shift,
    show shift _ f = f from funext (h.cycle.periodic_g.int_mul n), Int.cast_natCast]
  exact h.piece (n+1) hy (((hu.reg _ hx.1).lower (by decide)).comp y (by fun_prop)) (he n)

end Stack

namespace Kit

variable (h : Kit b s ε B a) (hw : b.Eternal s ε B a w) (hp : Periodic w b.L)
include h hw hp

lemma stable : Dies (b.law.linF (a+w)) 30 .supp b.disk 0 b.L := by
  intro p hc x hx
  have stack : Stack b (a+w) p := ⟨h.sound, h.cycle hw hp, hc⟩
  obtain ⟨u, hu, he⟩ := stack.glue
  have hf : Forward b s ε B a w u := ⟨h, hw, hu, fun _ => stack.solves hu he⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  obtain ⟨r, hr⟩ := hf.decay hd
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((r-x 0)/b.L))] with n hn
  rw [dist_zero_right, ← he n hx]
  exact hr _ (by simpa using sub_le_iff_le_add'.mp ((div_le_iff₀ stack.cycle.period).mp hn))

lemma fixed : b.Fixed a w := by
  have hq := h.sound.high
  refine ⟨fun x _ => (hw.reg x trivial).lower (by norm_cast0; omega), ?_, hp,
    (h.cycle hw hp).solves, h.stable hw hp⟩
  intro x hx
  by_contra hn
  have hm : x ∈ interior (Cyl.tube b.r) := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset ((hw.reg x trivial).continuousAt.eventually_ne hn)
      fun y hy => le_of_not_gt fun he => hy (hw.supp _ he))
  rw [tube_interior] at hm
  exact not_lt_of_ge hx hm

end Kit

/-! ### Mixed derivatives of the correction -/

end

open ER Wave Cyl Set Filter

variable {b : Rig} {S : Scale} {p a w : ℋ TenF} {D ε δ : ℋ ℝ}

/-- Envelope bounds in addition to periodic chain stability. -/
public structure Estimates (b : Rig) (S : Scale) (p a w : ℋ TenF) (ε : ℋ ℝ) : Prop where
  fixed : Ev (b.Fixed a w)
  sites_bd (t : ℋ ℝ) : ∀ᶠ e in sites b.disk S t,
    Sym (b.q-20) (J w) e.pt S.val (ε*e.m) ∧
    Sym (b.q-20) w e.pt S.val (ε*e.height) ∧
    (@p = (fun _ => b.g) → Sym (b.q-21) (wave b.g w) e.pt S.val (ε*e.m))

public theorem Sound.estimates (hb : b.Sound) (h : b.Ready S a D ε δ p) :
    ∃ w : ℋ TenF, Estimates b S p a w ε := by
  have hq := hb.high
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp (show Ev (∃ u, b.Fixed a (ε • u) ∧
    b.Attempt (b.q-10) S.val ε univ a (a+ε • u) u) by
      evt [h.kit hb] with hk
      obtain ⟨w, hw, hp⟩ := hk.exists_periodic
      refine ⟨ε⁻¹ • w, ?_⟩
      rw [smul_inv_smul₀ hk.small.ne']
      exact ⟨hk.fixed hw hp, .inl (hk.single hw)⟩)
  obtain ⟨hw, hu⟩ := Ev.and_iff.mp hu
  have lab : b.Lab S a D ε δ p (b.q-10) univ :=
    ⟨hb, h, Ev.all (.inl rfl), by omega, by omega⟩
  refine ⟨ε • u, hw, fun t => ?_⟩
  filter_upwards [lab.bounds (l := b.q-20) (t := t) hu (by omega) (by omega) (Ev.all trivial)]
    with e he
  simp only [J_smul, wave_smul]
  have hc {k} : Sym k (fun _ => ε) e.pt S.val ε := .const (by dominance)
  rw [show b.q-21 = b.q-20-1 by omega]
  exact ⟨hc.smul he.1, hc.smul he.2.1, fun h => hc.smul (he.2.2 h)⟩

lemma Fixed.supp {a w : TenF} (h : b.Fixed a w) (hb : b.Sound) : Supported b.disk w :=
  fun x hx => h.support x (hb.room.trans (lt_of_not_ge hx)).le

public theorem Estimates.correction (h : Estimates b S p a w ε) (hb : b.Sound) :
    b.Correction S a w ε := by
  have hd := hb.shape
  refine ⟨h.fixed, fun x => ?_, fun i hi t => ?_⟩
  · by_cases hx : Ev (X.tail x ∈ b.disk)
    · obtain ⟨v, hv, _, hs, _⟩ := at_site (h.sites_bd (x 0)) hx
      have hp := (⟨_, v, hx, hv⟩ : Site b.disk S (x 0)).prices
      simp only [Site.pt, X.cons_tail] at hs
      exact hs.mono (by dominance only [hp])
    · refine Gauge.Sym.zero.congr ?_
      evt [h.fixed, Ev.not_iff.mpr hx] with hf hx
      exact (hf.supp hb).germ hd.compact.isClosed hx
  · obtain ⟨e, he, hp⟩ := probe hd.compact hb.ne (h.sites_bd t) (slice (pds i (J w)) t)
    have hd' := he.1.bound_iso i (by norm_cast0; omega)
    have hc := hd.compact.isClosed
    have hu : ordinary.Dom (‖pds i (J w) e.pt‖/e.w) (ε * S.val ^ i.length) := by
      dominance! only [hd', e.prices, e.one]
    refine (hp.trans hu).congr ?_
    evt [h.fixed] with hf
    refine (n2_region (f := slice (pds i (J w)) t) ?_ hc.measurableSet).symm
    exact fun y hy => ((hf.supp hb).J hc).pds hc i (X.cons t y) (by simpa)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig
