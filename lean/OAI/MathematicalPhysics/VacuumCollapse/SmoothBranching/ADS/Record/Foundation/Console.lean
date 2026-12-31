module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation.Masks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc

/-!
# Assembling control estimates on a chamber

This file finishes the Foundation construction assuming a prepared
background (see Rack). For the controlled bottom simply add the
change of the lifted data to the mother state on the bottom. This is
correct since off the physical patch the change vanishes, and on the
patch the unperturbed lift already gives the mother.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PayGrade

open Set Filter Topology
open CEFE Sweep Constraint
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar

/-- Prepared background (prototype, with dummy control, and the periodic
data to feed into the solver); also a constraint bench and controls. -/
structure Rack (L : Lens) where
  margin : ℝ
  proto : Foundation ℝ
  v : Pair
  focus : L.Focus
  good : Margin L.B margin
  baseline : proto.Baseline L
  full : ∀ p ∈ band L.B.R ∩ drum.tube, proto.P.Full proto.mother 1 p
  cd : ContDiff ℝ ↑(order L+12 : ℕ) v
  tidy : Tidy L v
  shell : ∀ x ∈ base L.B, 4 * margin < rho x → ∀ᶠ y in 𝓝 x,
    data v y = proto.mother (tx 0 y) ∧ Phi v y = 0
  engine : console L margin v
  U : Set (Key (ink L.B 0))
  setup : engine.Setup U

namespace Rack
open SmoothBranching.Extensions

variable {L : Lens} (R : Rack L)

abbrev slab := R.proto.mother ∘ tx 0
abbrev lift := R.engine.lift R.v

def field : Foundation (Key (ink L.B 0)) where
  plate := R.proto.plate
  mother := R.proto.mother
  scale := R.proto.scale
  U := R.U
  bottom u := R.slab + (R.lift u - R.lift 0)
  vent := window R.engine
  σ := R.margin
  directions m := keys _ (ink L.B m)

lemma field_base : R.field.Baseline L where
  scale_cd := R.baseline.scale_cd
  scale_pos := R.baseline.scale_pos
  tag := R.baseline.tag
  metric := R.baseline.metric
  factor := R.baseline.factor
  regular := R.baseline.regular
  exact := R.baseline.exact
  smooth := R.baseline.smooth

variable {u w : Key (ink L.B 0)} {x : V 3}

lemma origin : R.field.bottom 0 = R.slab := by
  change R.slab + (R.lift 0 - _) = _
  rw [sub_self, add_zero]

lemma sec (w u) (t) :
    R.field.sec w u t = t⁻¹ • (R.lift w - R.lift u) := by
  change t⁻¹ • ((R.slab + (R.lift w - R.lift 0)) - (R.slab + (R.lift u - R.lift 0))) = _
  rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]

lemma mask {m} (hm : Box.Mask R.margin m)
    (hu : u ∈ R.U) (hw : w ∈ R.U)
    (hd : w-u ∈ R.field.directions m)
    (hx : x ∈ base L.B) (ha : L.B.A x < m x) :
    R.field.bottom w =ᶠ[𝓝 x] R.field.bottom u := by
  have hmiss : x ∉ ink L.B m := fun he => ha.not_ge ((R.good.bottom hx).mp he)
  have he : EqOn w.val u.val (ink L.B m)ᶜ := fun y hy => sub_eq_zero.mp (by
    have hz := hd y hy
    rwa [Future.Controls.Space.val_sub] at hz)
  have hz := R.setup.main.mask R.setup.main hw hu (mem_inks _ hm) hmiss
    (fun _ _ => rfl) he
  exact (.rfl : R.slab =ᶠ[𝓝 x] R.slab).add
    ((show R.lift w =ᶠ[𝓝 x] R.lift u from
      hz.eventuallyEq_nhds.mono fun _ hy => Bench.lift_eq hy).sub .rfl)

lemma pre (hu : u ∈ R.U) (hx : x ∈ base L.B) (ha : L.B.A x < 0) :
    R.field.bottom u =ᶠ[𝓝 x] R.field.bottom 0 :=
  R.mask R.good.black R.setup.main.zero hu
    (by rw [sub_zero]; exact (Key.good u).supp) hx ha

lemma clear (hx : x ∈ R.field.lit L) : x ∈ R.engine.clear L.mode.smooth :=
  (vent_bottom R.engine hx.2).2

include R in
lemma rim (hx : x ∈ drum.rim) : tx 0 x ∈ L.B.K ∧ tx 0 x ∈ L.clear := by
  have hz := mem_rim.mp hx
  have hb := R.good.bottom_iff.mpr
    (show rho x ∈ Icc _ _ from ⟨hz.ge,hz.le.trans R.good.Z_pos.le⟩)
  have hg : L.B.gap (tx 0 x) < 0 := by
    rw [Box.gap_tx, zero_add]; exact R.good.wall_neg hz
  exact ⟨hb,R.focus.pre _ hb hg⟩

private lemma carry {P : Problem} {b b' : V 3 → State}
    (h : P.Initial b 1 x) (he : b =ᶠ[𝓝 x] b') : P.Initial b' 1 x where
  constraint := h.constraint.congr (he.mono fun y e =>
    congrArg (fun z : State => (z.raw P.c (P.a (tx 0 y))).spatial) e)
  normEq := by rw [← he.self_of_nhds]; exact h.normEq
  ψ := by rw [← he.self_of_nhds]; exact h.ψ

lemma phase {k : ℕ} {φ : V 3 → ℝ} (hc : ContDiff ℝ k φ) :
    ∃ ψ, ContDiff ℝ k ψ ∧ PDE.IsPeriodic ψ ∧
      ∀ x, 0 ≤ rho x → ψ =ᶠ[𝓝 x] φ := by
  obtain ⟨f,hp,hf,-,he⟩ := PDE.exists_contDiff_periodic_local_id_ball 0
    (show (1:ℝ)/3 < 1/2 by norm_num) zero_lt_one (by norm_num)
  refine ⟨φ ∘ f,hc.comp (hf.of_le (nat_le_inf k)), hp.comp _, ?_⟩
  intro x hx
  have hy : x ∈ Metric.ball 0 (1/3) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_of_rho_nonneg hx) (by unfold radius; norm_num)
  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y h
    using congrArg φ (he (Metric.ball_subset_closedBall h))

lemma slab_smooth (hx : tx 0 x ∈ L.clear) : SmoothNear R.slab x :=
  (((continuous_const.tx continuous_id').tendsto x).eventually
    (R.field_base.smooth _ hx).1).mono fun _ h => cd_slice h

variable [Change.API]

lemma exposed (hx : x ∈ base L.B) (ha : 0 ≤ L.B.A x) :
    R.field.bottom u =ᶠ[𝓝 x] R.lift u ∧ ∀ᶠ y in 𝓝 x, Phi R.v y = 0 := by
  have hz := R.good.advance R.good.black (x := x) ⟨hx.1,fun _ => ha⟩
  have hs := R.shell x hx hz
  have he : R.lift 0 = data R.v :=
    congrArg data (R.setup.main.good _ R.setup.main.zero).z_zero
  refine ⟨?_,hs.mono fun _ h => h.2⟩
  filter_upwards [hs] with y hy
  change R.slab y + (R.lift u y - R.lift 0 y) = _
  rw [he, show data R.v y = R.slab y from hy.1, add_sub_cancel]

variable [InitialAPI] [StateAPI]

lemma initial (hu : u ∈ R.U) (hx : x ∈ R.field.lit L) :
    ∀ᶠ y in 𝓝[drum.base] x, R.field.P.Initial (R.field.bottom u) 1 y := by
  have hb := R.good.bottom_iff.mp hx.1
  rcases lt_or_ge (L.B.A x) 0 with ha|ha
  · have he := (R.pre hu hb ha).symm
    rw [R.origin] at he
    have band : ∀ᶠ y in 𝓝 x, tx 0 y ∈ band L.B.R :=
      (continuous_const.tx continuous_id').continuousAt
        (open_band.mem_nhds (R.good.K_band hx.1))
    filter_upwards [mem_nhdsWithin_of_mem_nhds band,
      mem_nhdsWithin_of_mem_nhds he.eventuallyEq_nhds,
      self_mem_nhdsWithin] with y hy he' hyb
    have hp := And.intro hy (Drum.tx_mem_tube (t := 0) |>.mpr hyb)
    exact carry ((R.full _ hp).initial (R.baseline.exact _ hp).1) he'
  · obtain ⟨he,hp⟩ := R.exposed (u := u) hb ha
    have hi := R.setup.main.good _ hu
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [he.symm.eventuallyEq_nhds, hp,
      mem_interior_iff_mem_nhds.mp (vent_bottom R.engine hx.2).1]
      with y he' hp' hf
    exact carry (compatible hi.valid (hi.z_cd R.setup.cd) ((hi.front hf).trans hp') rfl) he'

lemma smooth (s : L.mode.smooth) (hu : u ∈ R.U) (hx : x ∈ R.field.lit L) :
    SmoothNear (R.field.bottom u) x ∧
      ∀ n, Rises n (𝓝 u) R.field.bottom (R.field.bottom u) x := by
  have hs := R.slab_smooth (hx.2.1 s)
  have hc := R.clear hx
  have h0 := R.setup.smooth s R.setup.main.zero hc
  exact ⟨hs.add ((R.setup.smooth s hu hc).sub h0),
    fun n => (Rises.fixed (hs.cd.of_le (nat_le_inf n))).add
      ((R.setup.rises n s hu hc).sub (Rises.fixed (h0.cd.of_le (nat_le_inf n))))⟩

omit [Change.API] [InitialAPI] [StateAPI] in
lemma corner (hu : u ∈ R.U) (hx : x ∈ drum.rim) :
    SmoothNear (R.field.bottom u) x ∧ R.field.P.Corner drum (R.field.bottom u) x := by
  have hl := R.rim hx
  have hm := R.field_base.smooth _ hl.2
  have hb := R.good.K_band hl.1
  have hn := (R.field_base.exact (tx 0 x)
    ⟨hb, Drum.tx_mem_tube.mpr (drum.rim_subset_base hx)⟩).2
  have he := (R.pre hu (R.good.bottom_iff.mp hl.1)
    (R.good.wall_neg (mem_rim.mp hx))).symm
  rw [R.origin] at he
  have hs := (R.slab_smooth hl.2).congr he
  refine ⟨hs,Problem.corner_of_sol hx ?_ hm.1.cd (SmoothNear.cd hm.2.reg) hn hs.cd
    (mem_nhdsWithin_of_mem_nhds he)⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (open_band.mem_nhds hb),
    self_mem_nhdsWithin] with q hq hq' using (R.field_base.exact q ⟨hq,hq'⟩).1

lemma low (hu : u ∈ R.U) (hx : tx 0 x ∈ L.B.K) :
    ∀ᶠ y in 𝓝 x, TendsCAt (order L) (𝓝 u) R.field.bottom (R.field.bottom u) y := by
  filter_upwards [((continuous_const.tx continuous_id').tendsto x)
    (open_band.mem_nhds (R.good.K_band hx))] with y hy
  have hs := cd_slice (R.baseline.regular _ hy).1
  have hz := (R.setup.main.tends_lift R.cd R.setup.main.zero y trivial).contDiffAt
  exact hs.tendsCAt.add ((R.setup.main.tends_lift R.cd hu y trivial).sub hz.tendsCAt)

lemma ready [PaintAPI] : R.field.Ready L where
  vent := window_vent _ R.focus R.good R.tidy
  full := R.full
  toBaseline := R.field_base
  open_control := R.setup.main.openU
  zero := R.setup.main.zero
  positive := R.good.pos
  low _ hu _ hx := R.low hu hx
  corner _ hu _ hx := R.corner hu hx
  start _ _ := by rw [R.origin]; exact .rfl
  pre _ hu _ hx ha := R.pre hu (R.good.bottom_iff.mp hx) ha
  support _ hu _ hw _ hm hd _ hx ha := R.mask hm hu hw hd (R.good.bottom_iff.mp hx) ha
  smooth_lit s _ hu _ hx := (R.smooth s hu hx).1
  initial _ hu _ hx := R.initial hu hx
  rises s n _ hu _ hx := (R.smooth s hu hx).2 n
  stable n le _ hu _ _ _ _ _ hf hg ht hd _ hx := by
    simp only [R.sec]
    apply R.setup.stable (fun s => R.cd.of_le (by paygrade [s, le])) hu (R.clear hx) hf hg _ hd
    exact (ht.eventually self_mem_nhdsWithin).mono fun _ h => inv_ne_zero h
  launch n le u hu x hx ha m hm hm' ht ξ hw φ hc hg := by
    obtain ⟨ψ,hc',hp,he⟩ := phase hc
    have hb := R.good.bottom_iff.mp hx.1
    have hi : x ∈ interior (ink L.B 0 ∩ ink L.B m) := by
      rw [interior_inter]
      exact ⟨R.good.inside R.good.black hb ha, R.good.inside hm hb hm'⟩
    have hg' := (grad_congr (he _ hb.1)).trans hg
    have hw' : Wav (Symbol.metric (R.field.cof u x)) ξ := hw
    have he' : R.field.cof u x = (R.lift u x).cof (R.field.P.a (tx 0 x)) := by
      rw [cof, (R.exposed (u := u) hb ha.le).1.self_of_nhds]
    rw [he'] at ht hw' ⊢
    have hne : grad ψ x ≠ 0 := hg'.symm ▸ hw'.sp_ne (Symbol.sliced ht.toTimeFrame)
    obtain ⟨a,ha,-,hit⟩ := R.setup.packet
      (fun s => R.cd.of_le (by paygrade [s, le])) hu (R.clear hx) (mem_inks _ hm) hi
      hc' hp hne ht.toTimeFrame hw'.null hg'
    refine ⟨a,ha,?_⟩
    intro i r
    obtain ⟨dir,hd,hf⟩ := hit i r
    refine ⟨dir,hd,?_⟩
    intro y hy
    refine (hf y (R.clear hy)).congr ?_
    filter_upwards [tendsto_snd.eventually (he y (R.good.bottom_iff.mp hy.1).1)]
      with z hz
    rw [R.sec, Bench.noise, Pi.sub_apply, Pi.sub_apply]
    simp only [render, through, hz]
    rfl

open TopologicalSpace

include R in
lemma conclusion [PaintAPI] :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : TopologicalSpace E),
      IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ IsCompletelyMetrizableSpace E ∧
      ∃ F : Foundation E, F.Ready L :=
  ⟨Key (ink L.B 0), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, R.field, R.ready⟩

end Rack

lemma rack [Encoded.API] [Change.API]
    {L : Lens} (hl : L.Focus) {s : ℝ} (hs : Margin L.B s)
    {F : Foundation ℝ}
    (hb : F.Baseline L)
    (hf : ∀ p ∈ band L.B.R ∩ drum.tube, F.P.Full F.mother 1 p)
    {v : Pair} (hp : PDE.IsPeriodic v) (ho : OK v)
    (hc : ContDiff ℝ ↑(order L+12 : ℕ) v) (ht : Tidy L v)
    (he : ∀ x ∈ base L.B, 4 * s < rho x → ∀ᶠ y in 𝓝 x,
      data v y = F.mother (tx 0 y) ∧ Phi v y = 0) :
    Nonempty (Rack L) := by
  have hi : Primed v := ⟨ho,hp,hc.of_le (by paygrade)⟩
  obtain ⟨e⟩ := bench_exists hs.cones (mem_inks _ hs.black) hi
  obtain ⟨U,hU⟩ := e.setup hi
  exact ⟨s,F,v,hl,hs,hb,hf,hc,ht,he,e,U,hi,hc.of_le (by paygrade),(fun {_ _} => ink_inter),hU⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation
