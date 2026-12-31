module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamPrism
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamStamp
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Repeats
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

/-!
# Lane criterion for exterior waves

For exterior fields supported on the lanes we give a sleeve criterion for
the usual sound estimates. This works in families. An application is to
the raw phase and amplitude remainder. Conversely the sleeve estimates are
necessary even without a support restriction; for instance, we can use them
for sources in the transport solver.

As well as the lens-scale comparison, it's important here that sending
a wave to its echo by the repetition law exactly matches the time weight
in the bounds.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

attribute [local irreducible] AllJetAt

variable {θ : Turf} {B : Board θ}

namespace Globe

variable (G : B.Globe)
include G

/-! ## Echo -/

lemma echo_fee {z : ℂ} (hz : z ≠ 0) (i k y) :
    B.fee z (B.deploy i k y) = ‖z ^ k‖ * B.fee z y := by
  rw [fee, deploy_time, G.period, fare_step G.P_pos.ne' hz, mul_comm, fee]

lemma step_zsmul (k : ℤ) :
    B.fleet.step k = k • tx B.P 0 := by
  rw [Fleet.step, G.period]
  simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul B.P (0 : V 3) (k : ℝ)

section
variable {F : Type} [AddCommGroup F] [Module ℝ F]
  {z : ℂ} {i : Fin B.count} {s : Half} {w : ℝ} {y : Sp}

lemma turns_echo {f : Duo (Sp → F)} (hz : z ≠ 0) (hf : Repeats z (tx B.P 0) B.E f)
    (hy : y ∈ B.sleeve i s w) (k) :
    Turns (z ^ k) (fun j => f j (B.fleet.map i y)) (fun j => f j (B.deploy i k y)) := by
  simp only [deploy, G.step_zsmul]
  exact hf.zsmul hz G.E_per k _ hy.2.2

lemma turns_echoA {f : Duo (Pad → F)} (hz : z ≠ 0)
    (hf : Repeats z (tx B.P 0, 0) (padded B.E) f)
    (hy : y ∈ B.sleeve i s w) (k t) :
    Turns (z ^ k) (fun j => f j (B.fleet.map i y, t)) (fun j => f j (B.deploy i k y, t)) := by
  exact G.turns_echo (f := fun j x => f j (x,t)) hz
    (hf.comp (fun _ h => h) (fun _ _ => Prod.ext rfl (add_zero _).symm)) hy k

end

lemma away_lanes {x : Sp} {w v : ℝ}
    (hx : x ∈ B.E) (hn : x ∉ B.rays w) (hv : v < w) (hc : v < 16) :
    ∀ᶠ x in 𝓝 x, x ∈ B.E ∧ x ∉ B.rays v := by
  refine (G.isOpen_E.eventually_mem hx).and ?_
  let g := G.fleet_core.toGeometry
  refine (g.off (G.in_field hx) (G.fleet_core.finite hx.1) hc ?_ ?_).mono
    fun _ a h => (a h.2.1).asymm h.2.2
  · exact fun hl => lt_of_not_ge fun h => hn ⟨hx, hl, h.trans_lt hv⟩
  · rintro i k l hl e
    apply hx.2 i k
    rw [e]
    exact g.center_hole _ ((g.short (hl.trans_lt hc)).le.trans (by linarith only [g.L_pos]))

lemma away_cam {ℓ : Lens} {v w} (hℓ : B.Uses ℓ) (hn : ℓ.x ∉ B.rays w)
    (hv : v < w) (hc : v < 16) :
    ∀ᶠ q in 𝓝 ℓ.dot, ℓ.cam q ∈ B.E ∧ ℓ.cam q ∉ B.rays v :=
  (G.cam_cd hℓ).continuous.continuousAt.eventually
    (G.away_lanes (G.used hℓ) hn hv hc)

variable {i : Fin B.count} {s : Half} {y : Hy Sp} {ℓ : Hy Lens}
  {z : Hy ℂ} {k : Hy ℤ} {v w : ℝ}

lemma fee_fundamental (hℓ : Ev (B.Uses ℓ)) (e : Ev (B.fleet.map i y = ℓ.x))
    (hr : B.rayD y ≐ ℓ.r) (z : Hy ℂ) (d : ℝ) :
    B.rayFee z d y ≐ B.fee z ℓ.x * ℓ.r ^ d :=
  .mul (.of_ev_eq (e.mono fun e => by rw [← e]; rfl))
    (Wedge.rpow_same hr (.of_forall (B.rayD_pos _)) (hℓ.mono G.r_pos) (.const d))

lemma fee_echo (hℓ : Ev (B.Uses ℓ)) (hy : Ev (y ∈ B.sleeve i s w)) (hz : Ev (z ≠ 0))
    (e : Ev (B.deploy i k y = ℓ.x)) (d : ℝ) (A : Hy ℝ) :
    ‖z^k‖ * (A * B.rayFee z d y) ≐ A * (B.fee z ℓ.x * ℓ.r ^ d) := by
  have hd := Wedge.rpow_same (G.scale hy hℓ e)
    (.of_forall (B.rayD_pos _)) (hℓ.mono G.r_pos) (.const d)
  refine SameOrder.trans (.of_ev_eq ?_) (.mul .rfl (.mul .rfl hd))
  filter_upwards [e,hz] with _ e hz
  rw [← e, G.echo_fee hz, rayFee]
  ring

end Globe

/-! ## Tests on fundamental sleeves -/

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable (B)

/-- The usual jet estimates, restricted to fundamental sleeves of a
given width, in label coordinates. -/
def Heard (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set X) (w d : ℝ)
    (f : Hy (X → Sp → F)) : Prop :=
  ∀ {p : Hy X}, Ev (p ∈ U) →
    ∀ {i s} {y : Hy Sp}, Ev (y ∈ B.sleeve i s w) →
      AllJetAt β (A * B.rayFee z d y)
        (fun q : X × Sp => f q.1 (B.fleet.map i q.2)) (p,y)

def HeardA (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set X) (w d : ℝ)
    (f : Hy (X → Pad → F)) : Prop :=
  ∀ {p : Hy X}, Ev (p ∈ U) →
    ∀ {i s} {y : Hy Sp}, Ev (y ∈ B.sleeve i s w) → ∀ t : Hy ℝ,
      AllJetAt β (A * B.rayFee z d y)
        (fun q : X × Pad => f q.1 (B.fleet.map i q.2.1, q.2.2)) (p,y,t)

end

variable {β : Budget} {A : Hy ℝ} {z : Hy ℂ} {U : Set X} {w d : ℝ}

namespace Globe

variable (G : B.Globe)
include G

lemma heard {f : Hy (X → Sp → F)} (h : B.Sound β A z U d f) (hw : w < 16) :
    B.Heard β A z U w d f := by
  intro p hp i s y hy
  obtain ⟨ℓ,hl,e,hr,r⟩ := G.sleeve_lens hw hy
  exact ((r.withLeft p).pull (q := Function.uncurry f) (h.uses hp hl)).mono
    (β.of_bound (.mul .rfl (G.fee_fundamental hl e hr ..).2))

lemma heard_on {f : Hy (X → Sp → F)} (h : B.RaySound β A z U w d f) (hw : w < 16) :
    B.Heard β A z U w d f := by
  intro p hp i s y hy
  obtain ⟨ℓ,hl,e,hr,r⟩ := G.sleeve_lens hw hy
  have hx : Ev (ℓ.x ∈ B.rays w) := by
    filter_upwards [e,hy] with _ e hy
    rw [← e, ← deploy_zero]
    exact G.deploy_mem hy _
  exact ((r.withLeft p).pull (q := Function.uncurry f) (h.uses hp hl hx)).mono
    (β.of_bound (.mul .rfl (G.fee_fundamental hl e hr ..).2))

lemma heardA {f : Hy (X → Pad → F)} (h : B.SoundA β A z U d f) (hw : w < 16) :
    B.HeardA β A z U w d f := by
  intro p hp i s y hy t
  obtain ⟨ℓ,hl,e,hr,r⟩ := G.sleeve_lens hw hy
  exact (((r.withRight t).withLeft p).pull (q := Function.uncurry f) (h.uses hp hl t)).mono
    (β.of_bound (.mul .rfl (G.fee_fundamental hl e hr ..).2))

lemma sound_of_heard {f : Hy (Duo (X → Sp → F))}
    (ho : IsOpen U) (hw : w < 16) (hz : Ev (z ≠ 0))
    (rep : Ev (∀ p ∈ U, Repeats z (tx B.P 0) B.E (fun j => f j p)))
    (h : ∀ j, B.Heard β A z U w d (f j)) {v} (hv : v < w) (j)
    (supp : Ev (∀ p ∈ U, ∀ x ∈ B.E, x ∉ B.rays v → f j p x = 0)) :
    B.Sound β A z U d (f j) := by
  apply sound_of_uses
  intro p hp ℓ hl
  by_cases hr : Ev (ℓ.x ∈ B.rays w)
  · obtain ⟨i, s, k, y, hy, e⟩ := G.address_hy hr
    refine ((G.portal hw hy hl e).symm.withLeft p).pull (q := Function.uncurry (f j)) ?_
    exact (turns_jet
      (z := z^k)
      (f := fun j (q : X × Sp) => f j q.1 (B.fleet.map i q.2))
      (g := fun j (q : X × Sp) => f j q.1 (B.deploy i k q.2))
      (by
        filter_upwards [hp,hy,hz,rep] with _ hp hy hz rep
        exact ((ho.eventually_mem hp).prodMk_nhds (G.isOpen_sleeve.eventually_mem hy)).mono
          fun _ ⟨hp,hy⟩ => G.turns_echo hz (rep _ hp) hy k)
      (fun j => h j hp hy) j).mono (β.of_bound (G.fee_echo hl hy hz e d A).1)
  refine AllJetAt.zero.congr ?_
  filter_upwards [hp,hl,ev_not.mpr hr,supp] with _ hp hl hr supp
  exact ((ho.eventually_mem hp).prodMk_nhds (G.away_cam hl hr hv (hv.trans hw))).mono
    fun _ ⟨hp,hx,hn⟩ => supp _ hp _ hx hn

lemma soundA_of_heard {f : Hy (Duo (X → Pad → F))}
    (ho : IsOpen U) (hw : w < 16) (hz : Ev (z ≠ 0))
    (rep : Ev (∀ p ∈ U, Repeats z (tx B.P 0, 0) (padded B.E) (fun j => f j p)))
    (h : ∀ j, B.HeardA β A z U w d (f j)) {v} (hv : v < w) (j)
    (supp : Ev (∀ p ∈ U, ∀ x ∈ B.E, x ∉ B.rays v → ∀ t, f j p (x,t) = 0)) :
    B.SoundA β A z U d (f j) := by
  apply soundA_of_uses
  intro p hp ℓ hl t
  by_cases hr : Ev (ℓ.x ∈ B.rays w)
  · obtain ⟨i, s, k, y, hy, e⟩ := G.address_hy hr
    refine (((G.portal hw hy hl e).symm.withRight t).withLeft p).pull (q := Function.uncurry (f j)) ?_
    exact (turns_jet
      (z := z^k)
      (f := fun j (q : X × Pad) => f j q.1 (B.fleet.map i q.2.1, q.2.2))
      (g := fun j (q : X × Pad) => f j q.1 (B.deploy i k q.2.1, q.2.2))
      (by
        filter_upwards [hp,hy,hz,rep] with _ hp hy hz rep
        have hs := (continuous_fst.tendsto (y,t)).eventually (G.isOpen_sleeve.eventually_mem hy)
        exact ((ho.eventually_mem hp).prodMk_nhds hs).mono
          fun _ ⟨hp,hy⟩ => G.turns_echoA hz (rep _ hp) hy k _)
      (fun j => h j hp hy t) j).mono (β.of_bound (G.fee_echo hl hy hz e d A).1)
  refine AllJetAt.zero.congr ?_
  filter_upwards [hp,hl,ev_not.mpr hr,supp] with _ hp hl hr supp
  have hs := (continuous_fst.tendsto (ℓ.dot,t)).eventually
    (G.away_cam hl hr hv (hv.trans hw))
  exact ((ho.eventually_mem hp).prodMk_nhds hs).mono
    fun _ ⟨hp,hx,hn⟩ => supp _ hp _ hx hn _

end Globe

/-! ## Raw phase and amplitude estimates -/

lemma rpow_reduce {x : Hy ℝ} (bx : x ≲ 1) (hx : Ev (0 < x)) {p q : ℝ} (hle : p ≤ q) :
    x ^ q ≲ x ^ p := by
  have b := Wedge.rpow_bound bx (.of_forall zero_le_one)
    (.const (q-p)) (.of_forall (sub_nonneg.mpr hle))
  simp only [Real.one_rpow] at b
  have h := b.mul (Bound.refl (x ^ p))
  simp only [one_mul] at h
  refine Bound.trans (SameOrder.of_ev_eq (hx.mono ?_)).1 h
  intro _ h
  rw [← Real.rpow_add h, sub_add_cancel]

namespace PhaseBounds

variable {pin : Bool} {f : Hy (X → Duo (PhRaw B.count))}
  (h : B.PhaseBounds β A z U pin f)
include h

lemma limit_fee (ho : IsOpen U) {p : Hy X} (hp : Ev (p ∈ U)) (j i) (l : Hy Label) (x : Hy Sp) :
    AllJetAt β (A * B.fee z x)
      (fun q : X × Label => (f q.1 j).2 i q.2) (p,l) := by
  by_cases hz : Ev (‖z‖ = 1)
  · refine (h.limit j i hp l).mono (.of_ev_eq (hz.mono ?_))
    intro _ hz
    rw [fee, fare_of_unit _ hz, mul_one]
  refine AllJetAt.zero.congr ?_
  filter_upwards [hp,h.rule j,ev_not.mpr hz] with _ hp hr hz
  exact ((continuous_fst.tendsto (p,l)).eventually (ho.eventually_mem hp)).mono
    fun q hq => by dsimp; rw [(hr _ hq).pinned (.inr hz)]; rfl

lemma heard (G : B.Globe) (ho : IsOpen U) (j) :
    B.Heard β A z U 12 0 (fun p => (f p j).1) := by
  intro p hp i s y hy
  have t :=
    (h.sleeve j hp hy).mono (β.of_bound (.mul .rfl (.mul .rfl
      (rpow_reduce (G.rayD_bound hy) (.of_forall (B.rayD_pos _)) B.beamGain_pos.le))))
  cases s with
  | out => simpa only [phaseTail, sub_zero, rayFee] using t
  | back =>
    have a := ((Globe.route_unpack y).withLeft p).pull
      (h.limit_fee ho hp j i (Label.unpack y) y)
    simp only [Real.rpow_zero, mul_one] at t
    simpa only [Function.comp_def, phaseTail, sub_add_cancel, rayFee, Real.rpow_zero, mul_one]
      using t.add a

lemma sound (G : B.Globe) (ho : IsOpen U) (hz : Ev (z ≠ 0)) (j) :
    B.Sound β A z U 0 (fun p => (f p j).1) :=
  G.sound_of_heard ho (by norm_num) hz h.echo (h.heard G ho)
    (show (11:ℝ) < 12 by norm_num) j ((h.rule j).mono fun h p hp _ => (h p hp).support)

end PhaseBounds

lemma AmpBounds.sound {silent : Bool} {f : Hy (X → Duo (AmpRaw B.count))}
    (h : B.AmpBounds β A z U silent f) (G : B.Globe) (ho : IsOpen U)
    (hz : Ev (z ≠ 0)) (j) :
    B.SoundA β A z U B.beamRemainder (fun p => (f p j).1) :=
  G.soundA_of_heard ho (by norm_num) hz h.echo
    (fun j _ hp _ _ _ hy t => h.sleeve j hp hy t)
    (show (1:ℝ) < 12 by norm_num) j
    ((h.rule j).mono fun h p hp _ => (h p hp).duty.field)

/-! ## Smoothness, for low tests -/

private lemma coord_nontiny (G : B.Globe) {x} (hx : x ∈ B.E) :
    1 ≲ ‖B.tag.coord x‖ :=
  .of_big (Asymptotics.isBigO_const_const _ (norm_ne_zero_iff.mpr (G.coord_ne hx.1)) _)

lemma jet_cd_const {f : X → F} {x : X} (h : AllJetAt β A f x) :
    ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun n => ev_const.mp (all_cd h n)

variable [FiniteDimensional ℝ X]

lemma Globe.sound_cd (G : B.Globe) {f : X → Sp → F} (h : B.Sound β A z U d f)
    {p x} (hp : p ∈ U) (hx : x ∈ B.E) :
    ContDiffAt ℝ ∞ (Function.uncurry f) (p,x) :=
  contDiffAt_infty.mpr fun n => ev_const.mp
    (G.sound_jet h (.of_forall hp) (.of_forall hx) n (.inl (coord_nontiny G hx))).cd

lemma Globe.soundA_cd (G : B.Globe) {f : X → Pad → F} (h : B.SoundA β A z U d f)
    {p x} (hp : p ∈ U) (hx : x ∈ B.E) (t) :
    ContDiffAt ℝ ∞ (Function.uncurry f) (p,x,t) :=
  contDiffAt_infty.mpr fun n => ev_const.mp
    (G.soundA_jet h (.of_forall hp) (.of_forall hx) t n (.inl (coord_nontiny G hx))).cd

/-! For the solvers. -/

private lemma phase_cd_low {pin} {z : ℂ} {f : Duo (PhRaw B.count)}
    (G : B.Globe) (hz : z ≠ 0)
    (h : (B.phaseRaw pin z).Ok .base 1 f) (j x) (hx : x ∈ B.E) :
    ContDiffAt ℝ ∞ (f j).1 x := by
  have a := (B.phaseRaw_valid ..).family (P := ℝ) (U := univ) h
  have g := (phase_bounds a.hi).sound G isOpen_univ (.of_forall hz) j
  exact (G.sound_cd g (mem_univ (0 : ℝ)) hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma amp_cd_low {silent} {z : ℂ} {f : Duo (AmpRaw B.count)}
    (G : B.Globe) (hz : z ≠ 0)
    (h : (B.weakAmp silent z).Ok .base 1 f) (j q) (hq : q ∈ padded B.E) :
    ContDiffAt ℝ ∞ (f j).1 q := by
  have a := (B.weakAmp_valid ..).family (P := ℝ) (U := univ) h
  have g := (amp_bounds a.hi).sound G isOpen_univ (.of_forall hz) j
  exact (G.soundA_cd g (mem_univ (0 : ℝ)) (x := q.1) hq q.2).comp q
    (contDiffAt_const.prodMk contDiffAt_id)

lemma Globe.phase_ok_cd {pin} {f : Hy (Duo (PhRaw B.count))}
    (G : B.Globe) (hz : Ev (z ≠ 0)) (h : (B.phaseRaw pin z).Ok β A f) :
    Ev (∀ j, ∀ x ∈ B.E, ContDiffAt ℝ ∞ (f j).1 x) :=
  (hz.and h.lo).mono fun ⟨hz,h⟩ => phase_cd_low G hz ⟨h,.of_forall h⟩

lemma Globe.amp_ok_cd {silent} {f : Hy (Duo (AmpRaw B.count))}
    (G : B.Globe) (hz : Ev (z ≠ 0)) (h : (B.ampRaw silent z).Ok β A f) :
    Ev (∀ j, ∀ q ∈ padded B.E, ContDiffAt ℝ ∞ (f j).1 q) :=
  (hz.and h.lo.left).mono fun ⟨hz,h⟩ => amp_cd_low G hz ⟨h,.of_forall h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
