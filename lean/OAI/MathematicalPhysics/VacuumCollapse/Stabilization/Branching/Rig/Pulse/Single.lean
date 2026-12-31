module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.PulseInner
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Individual pulses in the patch

Last part, through `makeSingleTheory`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

/-!
## Matching at the vertex and Picard in the patch

Upgrade WKB estimates by saturation and polarization. Prove the
comparison to the free flat wave with full field gain. Use the flat
inner solution as a first approximation, matching its equation as
well up to sources at the solver level. Then correct at that level. Picard is uniform in the two
modes; in weak the outstanding source after one step is actually
zero, so continuing (at most inserting approximate homogeneous
solutions) is just to simplify bookkeeping.
-/

section
open scoped SmoothBranching.Ultra.Plateau.Tac

variable [Zoom] [Depth] [Bench]
  {A : Hy Lot} {t : Hy Seat} {z : Hy X}
  {L M : ℝ} {B : Hy ℝ} {f g : Hy Fabric}

/-- Signal estimate, with axial gain in the strong mode. -/
abbrev Sounding (A : Hy Lot) (t : Hy Seat) (z : Hy X) (L : ℝ) :=
  SkySignal A t L z (weak = false)

/-- Drive estimate, with axial gain in the strong mode. -/
abbrev Impulse (A : Hy Lot) (t : Hy Seat) (z : Hy X) (L : ℝ) :=
  SkyDrive A t L z (weak = false)

/-- Level of corrections at patch scale. -/
def stepSize : Hy (X → ℝ) :=
  fun z => recoil (R r z) * ε z

/-- Field estimate with comparison to a flat field. -/
structure Coupled (A : Hy Lot) (t : Hy Seat) (z : Hy X) (L : ℝ)
    (f g : Hy Fabric) : Prop where
  wave : Sounding A t z L (ε z) f
  match_flat : Heart z → Sounding A t z L (stepSize z) (f - blow r⁻¹ g)

def free (A : Lot) (t : Seat) := Profile.wave (music A t)

/-- Pre-cut linear field. -/
structure Leading (A : Hy Lot) (t : Hy Seat) (z : Hy X) (f : Hy Fabric) : Prop
    extends Coupled A t z 0 f (free A t) where
  fast (n : ℕ) : Polar subp r (ε z * (r / d r z)^n / tail r z) f z
  dim (n : ℕ) : Shade r z (seatPlan A t) →
    Thin subp r ((ε z)^n / tail r z) f z
  residual (n : ℕ) : Pulse.Reg subp r (r^n / tail r z^3) (Lin (cloth A t) f) z

section

variable [Early]

lemma plat_wkb (A : Hy Lot) (n : ℕ) :
    Plateau (fun f : Hy (Seat → Fabric) => WKBLevel A f n) := by
  plateau [plat_seen]

omit [Bench] in
lemma sizes_r (z : Hy X) :
    Ev (0 < r ∧ r ≤ d r z ∧ d r z ≤ R r z ∧ ε z = r / R r z) :=
  (sizes r_pos z).mono fun g => ⟨g.1,g.2.1,g.2.2,rfl⟩

variable [Slow] [Brief]

lemma wkb_all [WKBTheory] (hK : Std 0 Depth.K) (ha : Sweep A) :
    ∃ f : Hy (Seat → Fabric), ∀ n, WKBLevel A f n := by
  refine Plateau.diag (plat_wkb A) (fun m => ?_)
  obtain ⟨f,h⟩ := WKBTheory.wkb hK ha m
  refine ⟨f,fun n hn => ⟨h.travel,?_⟩⟩
  intro t z ht hz
  have l := h.here ht hz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨l.wave.mono ?_,fun g => (l.quiet g).mono ?_,l.near,l.residual.mono ?_⟩
  · have u : r / d r z ≲[subp] 1 := by ugrow [sizes_r z]
    simp only [pow_add]; ugrow [budget_pow u k]
  · have u : ε z ≲[subp] 1 := by ugrow [sizes_r z]
    simp only [pow_add]; ugrow [budget_pow u k]
  · have u : r ≲[subp] 1 := by ugrow [r_lt,r_pos]
    simp only [pow_add]; ugrow [budget_pow u k]

end

variable [Early] [Slow] [Brief] (p : Landing A t z)

namespace Landing

include p

lemma step :
    Ev (stepSize z = recoil (R r z)*ε z) ∧ stepSize z ≲[subp] ε z ∧
    stepSize z ≲[subp] r ∧ r^2 ≲[subp] stepSize z := by
  unfold stepSize
  exact ⟨.of_forall rfl, by ugrow [p.tick]⟩

lemma absorb_r (h : ∀ n : ℕ, Thin subp r (r^n * B) f z) (m : ℕ) :
    Pulse.Reg subp r (r^m * B) f z := by
  have l : r ≲[subp] d r z / R r z := by ugrow [p.tick]
  exact absorb r_pos (fun k => (h (m+k)).mono (by simp only [pow_add]; ugrow [l.pow k]))

lemma sound_of_polar (hb : r^2 ≲[subp] B)
    (hf : Polar subp r (B / tail r z) f z)
    (hs : Shade r z (seatPlan A t) →
      ∀ n : ℕ, Thin subp r ((ε z)^n / tail r z) f z) :
    Sounding A t z 0 B f := by
  have g (q : Shade r z (seatPlan A t)) : Pulse.Reg subp r (B / tail r z) f z := by
    by_cases h : 1 ≲[subp] ε z
    · refine absorb r_pos fun n => hf.thin.mono ?_
      have c : d r z / R r z ≐[subp] 1 := by ugrow [p.tick,h]
      ugrow [budget_pow' c n]
    have e (n : ℕ) : Thin subp r (r^n * (tail r z)⁻¹) f z :=
      let ⟨j,d⟩ := wins_r p.depth (x := ε z) (by ugrow [h]) n
      (hs q j).mono (by ugrow [d])
    exact (p.absorb_r e 2).mono (by ugrow [hb])
  refine ⟨hf, fun q => g (q.shade le_rfl),fun hw => ⟨hf.thin,?_⟩⟩
  intro h σ hc ha
  by_cases lo : 1 ≲[subp] σ
  · exact ((hf.thin.pd r_pos 0).narrow r_pos (opens subp ha).upper).mono (by ugrow [lo])
  have q : Shade r z (seatPlan A t) := by
    refine shade_axis hw hc ?_
    have u : Ev (σ ≤ 0.0015) := by ugrow [lo]
    exact (ha.and u).mono fun d => d.1.2.2.2.trans d.2
  exact ((g q).ax r_pos).axis hc ha

lemma flat_wave (h : Window z) (hg : Melody (seatPlan A t) L 1 g) :
    Sounding A t z L (ε z) (blow r⁻¹ g) :=
  (p.take_signal h (hg.signal _)).mono (by ugrow [inner_eps z])

lemma initial (hg : Melody (seatPlan A t) L 1 g) :
    Coupled A t z L (hatch • blow r⁻¹ g) g where
  wave := (p.shade (hg.signal _)).mono (by ugrow [inner_eps z])
  match_flat h := (Signal.zero r_pos).congr ((h.hatch (blow r⁻¹ g)).mono fun e =>
    e.mono fun _ he => sub_eq_zero.mpr he)

variable [FourierTheory]

lemma flat_dim (h : Window z) (hs : Shade r z (seatPlan A t)) (n : ℕ) :
    Thin subp r ((ε z)^n / tail r z) (blow r⁻¹ (free A t)) z := by
  have g := ((p.sweep.entry p.seat).dim ((shade_scale inv_yes inv_r).mpr hs) n).mono_budget p.inner
  have e : Ev (1 / R 1 (r⁻¹ • z)^n = (ε z)^n) :=
    (inner_eps z).mono fun d => by rw [← d, div_pow, one_pow]
  exact (((Reg.congr_point g inv_r (.of_forall rfl)).blow inv_yes).thin r_pos).mono
    (by ugrow [e,h.light])

end Landing

/-! ## WKB estimate upgrade -/

structure Carrier (A : Hy Lot) (t : Hy Seat) (f : Hy Fabric) : Prop where
  here {z : Hy X} : Ev (z ∈ patchSet A t) → ∀ n, WKBAt (useKit A t) (lift0 t) f z n

namespace Carrier

variable (c : Carrier A t f)
include c p

omit [Early] [Slow] [Brief] in
lemma quick (n : ℕ) :
    Thin subp r (ε z * (r / d r z)^n / tail r z) f z :=
  (c.here p.mem n).wave.mono (by ugrow [])

omit [Early] [Slow] in
lemma dim (n : ℕ) (hs : Shade r z (seatPlan A t)) :
    Thin subp r ((ε z)^n / tail r z) f z := by
  obtain ⟨h,g⟩ := ev_exists.mp hs
  refine (c.here p.mem n).quiet (h := h) ?_
  filter_upwards [g,p.sweep.origin p.seat,δ_pos] with _ g o d
  rw [o] at g
  exact ⟨g.1,fun e => g.2 (Beam.sector_mono _ (by linarith only [d]) e)⟩

lemma residual (n : ℕ) :
    Pulse.Reg subp r (r^n / tail r z^3) (Lin (cloth A t) f) z := by
  simp only [div_eq_mul_inv]
  refine p.absorb_r (fun k => ?_) _
  exact (c.here p.mem k).residual.mono (by ugrow [])

lemma close (hs : R r z ≺[subp] 1) :
    Thin subp r (stepSize z / tail r z) (f - blow r⁻¹ (free A t)) z := by
  have h : Ev (rad z ≤ η / 100) := by
    have d : Ev (0 ≤ rad z ∧ rad z ≤ R r z) := .of_forall ⟨rad_nonneg _,rad_le_R _ _⟩
    ugrow [hs,d,η_tick]
  exact ((c.here p.mem 0).near h).mono
    (by ugrow [p.step,(heart_of_tiny hs).window.light])

variable [SceneTheory] [Gravity.API] [Calibrated]

lemma fast (n : ℕ) :
    Polar subp r (ε z * (r / d r z)^n / tail r z) f z := by
  refine ((venue_sky p.sweep).house p.seat).polar p.mem (c.quick p n) ?_
  intro _ _ y k d
  have q : Landing A t y := {p with mem := k.mem}
  refine ⟨(c.quick q n).mono ?_, ((c.residual q (n+1)).thin r_pos).mono ?_⟩
  · have g : r / Pulse.d r y ≲[subp] r / Pulse.d r z := by ugrow [d,sizes_r z]
    ugrow [k.comp,k.radial,g.pow n,sizes_r z,sizes_r y]
  · have g : r ≲[subp] r / Pulse.d r z := by ugrow [p.tick]
    simp only [pow_succ]; ugrow [k.comp,g.pow n,p.tick,q.tick]

lemma wave : Sounding A t z 0 (ε z) f :=
  p.sound_of_polar (by ugrow [p.step])
    ((c.fast p 0).mono (by ugrow [])) (fun h n => c.dim p n h)

variable [CovarianceAPI] [Profile.WaveTheory] [FourierTheory]

lemma flaw_gap (h : Window z) :
    Impulse A t z 0 (stepSize z) (Lin (cloth A t) (f - blow r⁻¹ (free A t))) := by
  have e := p.sweep.entry p.seat
  have w : Sounding A t z 0 (ε z) (blow r⁻¹ (free A t)) := p.flat_wave h e.melody
  have u : Ev (Lin 1 (blow r⁻¹ (free A t)) =ᶠ[𝓝 z] 0) := by
    have d := (e.melody.signal (r⁻¹ • z)).cd (.of_forall one_pos) 2
    filter_upwards [Lin.flat_blow inv_yes d, e.band.lin] with _ g l
    refine g.trans ?_
    rw [l]
    exact .of_forall fun y => by simp [blow]
  have m : Impulse A t z 0 (stepSize z) (Lin (cloth A t) f) :=
    Reg.drive ((c.residual p 2).mono (by ugrow [p.tick,p.step])) r_pos
  refine (m.sub (p.compare_lin h w)).congr ?_
  have s := Lin.sub p.medium.sound ((c.wave p).cd r_pos 2) (w.cd r_pos 2)
  filter_upwards [s,u] with _ s u
  filter_upwards [s,u] with y s u
  rw [s,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,u,Pi.zero_apply,sub_zero]

lemma match_flat (h : Heart z) :
    Sounding A t z 0 (stepSize z) (f - blow r⁻¹ (free A t)) := by
  by_cases hs : R r z ≺[subp] 1
  swap
  · exact ((c.wave p).sub (p.flat_wave h.window (p.sweep.entry p.seat).melody) r_pos).mono
      (by ugrow [hs,p.step,p.tick])
  refine p.sound_of_polar p.step.2.2.2 ?_
    (fun g n => (c.dim p n g).sub (p.flat_dim h.window g n))
  refine ((venue_sky p.sweep).house p.seat).polar p.mem (c.close p hs) ?_
  intro _ _ y k _
  have q : Landing A t y := {p with mem := k.mem}
  have hy : R r y ≺[subp] 1 := by ugrow [hs,k.radial]
  have m : stepSize y ≲[subp] stepSize z := by
    simp only [stepSize,recoil,ε]
    cases weak <;> simp <;> ugrow [k.radial,sizes_r z]
  exact ⟨(c.close q hy).mono (by ugrow [m,k.comp]),
    (c.flaw_gap q (heart_of_tiny hy).window).thin.mono (by ugrow [m,k.comp])⟩

lemma leading : Leading A t z f where
  wave := c.wave p
  match_flat := c.match_flat p
  fast := c.fast p
  dim := c.dim p
  residual := c.residual p

end Carrier

/-! ## Combination rules -/

omit [Early] [Slow] in
lemma Coupled.fade (hf : Coupled A t z L f g) (hl : L ≤ M) :
    Coupled A t z M f g where
  wave := hf.wave.fade hl
  match_flat h := (hf.match_flat h).fade hl

namespace Landing

include p

lemma amend {v : Hy Fabric} (hf : Coupled A t z L f g)
    (hv : Sounding A t z L (stepSize z) v) :
    Coupled A t z L (f+v) g where
  wave := hf.wave.add (hv.mono p.step.2.1) r_pos
  match_flat h := ((hf.match_flat h).add hv r_pos).congr
    (.of_forall (fun [_] => by rw [add_sub_right_comm]))

omit [Brief] in
lemma volume_size : volume A t ≲[subp] √b ∧ volume A t ≲[subp] gain ∧
    volume A t ≺[subp] 1 := by
  ugrow [p.sweep.volume_size p.seat,boxed (p.sweep.volume_box p.seat),gain_tick]

omit [Brief] in
lemma combine (hf : Sounding A t z L B f) (hg : Sounding A t z L B g) :
    Sounding A t z L B (blend f (volume A t) g) :=
  hf.add ((hg.const_smul p.volume_size.1 r_pos).mono (by ugrow [b_tick])) r_pos

omit [Brief] in
lemma coupled {e v : Hy Fabric} (hf : Coupled A t z L f e) (hg : Coupled A t z L g v) :
    Coupled A t z L (Pulse.blend f (volume A t) g) (Pulse.blend e (volume A t) v) where
  wave := p.combine hf.wave hg.wave
  match_flat h := (p.combine (hf.match_flat h) (hg.match_flat h)).congr
    (.of_forall (.of_forall fun _ => by simp only [Pulse.blend,blow,Pi.sub_apply,
      Pi.add_apply,Pi.smul_apply,smul_sub]; abel))

variable [SceneTheory]

lemma eligible (hf : Sounding A t z L (ε z) f) :
    Moment.Eligible subp r (tail r z) (cloth A t) z (Quiet r z (seatPlan A t) L)
      (weak = false) (ε z) (volume A t) f where
  medium := p.medium
  signal := hf
  level := by ugrow [p.tick]
  tiny := by ugrow [p.tick,p.volume_size]

lemma plays (hf : Sounding A t z L (ε z) f) :
    Ev (PlaysHere (volume A t • f z)) :=
  hf.plays (p.eligible hf).tiny

variable [Gravity.UltraAPI] [CovarianceAPI]

lemma emit (hf : Sounding A t z L (ε z) f) :
    Impulse A t z L (ε z) (nonlinear (cloth A t) f (volume A t)) :=
  (p.eligible hf).drive (by ugrow [p.tick])

lemma diff (hf : Sounding A t z L (ε z) f) (hg : Sounding A t z L (ε z) g)
    (hd : Sounding A t z L B (f-g)) :
    Impulse A t z L B (nonlinear (cloth A t) f (volume A t) -
      nonlinear (cloth A t) g (volume A t)) :=
  ((p.eligible hf).diff (C := B / ε z) (p.eligible hg)
    (by ugrow [p.tick]) (hd.mono (by ugrow [p.tick])) (by simp only [sub_self]; ugrow [])).mono
    (by ugrow [])

lemma diff_flat (h : Window z)
    (hf : Sounding A t z L (ε z) f) (hg : Sounding A t z L (ε z) g)
    (hd : Sounding A t z L (stepSize z) (f-g)) :
    Impulse A t z L (stepSize z)
      (nonlinear (cloth A t) f (volume A t) - nonlinear 1 g (volume A t)) := by
  have e {s : Hy Co} (m : Medium subp r 1 s z) {v : Hy Fabric}
      (hv : Sounding A t z L (ε z) v) :
      Moment.Eligible subp r 1 s z (Quiet r z (seatPlan A t) L)
        (weak = false) (ε z) (volume A t) v :=
    ⟨m,hv.change (by ugrow [h.light]),(p.eligible hv).level,by ugrow [p.tick,p.volume_size]⟩
  have w := p.waver h
  have m : Medium subp r 1 (cloth A t) z := ⟨r_pos,w.toSturdy,p.medium.ride⟩
  unfold stepSize at hd ⊢
  exact ((e m hf).diff_flat (e (medium_one _ r_pos _) hg) (by ugrow [p.tick]) w
    (hd.change (by ugrow [h.light]))).change (by ugrow [h.light])

end Landing

omit [Slow] [Brief] in
lemma Melody.blow_eq [CovarianceAPI]
    {P : Hy Plan} {a : Hy ℝ} (hg : Melody P L 1 g) (ha : a ≲[subp] gain) :
    Ev (nonlinear 1 (blow r⁻¹ g) a = r⁻¹^2 • blow r⁻¹ (nonlinear 1 g a)) := by
  refine ev_forall.mpr ?_ |>.mono (fun h => funext h)
  intro z
  filter_upwards [hg.note.cd 2,hg.plays ha (r⁻¹ • z),inv_yes] with _ d q i
  change ContDiff ℝ 2 g at d
  have b : ContDiff ℝ 2 (blow r⁻¹ g) := d.comp (contDiff_id.const_smul _)
  have m := nonlinear_rescale (x := z) one_ne_zero i.ne'
    (.of_forall fun _ => (one_smul _ _).symm) (.of_forall fun _ => rfl) (sound_one z) (sound_one _)
    b.contDiffAt d.contDiffAt a q
  simpa only [div_one] using! m

/-! ## Matched equation -/

namespace Landing

variable [SceneTheory] [CovarianceAPI]
include p

lemma nonlinear_gap [Gravity.UltraAPI] (h : Heart z) (hf : Coupled A t z L f g)
    (hg : Melody (seatPlan A t) L 1 g) :
    Impulse A t z L (stepSize z) (nonlinear (cloth A t) f (volume A t) -
      r⁻¹^2 • blow r⁻¹ (nonlinear 1 g (volume A t))) :=
  (p.diff_flat h.window hf.wave (p.flat_wave h.window hg) (hf.match_flat h)).congr
    ((hg.blow_eq p.volume_size.2.1).mono fun e => by rw [e])

variable [Gravity.API] [Calibrated]

lemma lin_gap (h : Heart z) (hf : Coupled A t z L f g)
    (hg : Melody (seatPlan A t) L 1 g) :
    Impulse A t z L (stepSize z)
      (Lin (cloth A t) f - r⁻¹^2 • blow r⁻¹ (Lin 1 g)) := by
  have w := p.flat_wave h.window hg
  refine ((p.medium.lin_drive (hf.match_flat h)).add (p.compare_lin h.window w)).congr ?_
  have k := Lin.flat_blow inv_yes ((hg.signal (r⁻¹ • z)).cd (.of_forall one_pos) 2)
  filter_upwards [Lin.sub p.medium.sound (hf.wave.cd r_pos 2) (w.cd r_pos 2),k] with _ e k
  filter_upwards [e,k] with y e k
  rw [Pi.sub_apply,← k,Pi.add_apply,e,Pi.sub_apply,Pi.sub_apply]
  abel

variable [Gravity.UltraAPI] [Profile.WaveTheory] [FourierTheory]

lemma matched (hf : Leading A t z f)
    {v : Hy Fabric}
    (hi : Inner (music A t) (seatPlan A t) L (volume A t) v)
    (hg : Coupled A t z L g v) (hl : 0 ≤ L) :
    Impulse A t z L (stepSize z) (flaw (cloth A t) f (volume A t) g) := by
  have m := p.coupled (hf.toCoupled.fade hl) hg
  by_cases h : Heart z
  swap
  · exact ((p.medium.lin_drive hg.wave).add (p.emit m.wave)).mono
      (by ugrow [p.wide h,p.tick,p.step])
  have b : Melody (seatPlan A t) L 1 (free A t) :=
    (p.sweep.entry p.seat).melody.fade hl
  have e := p.nonlinear_gap h m (b.blend p.volume_size.2.1 hi.melody)
  have d := (p.lin_gap h hg hi.melody).add e
  have n := p.take_drive h.window (hi.residual.drive _)
  refine (d.add (n.mono ?_)).congr ?_
  · ugrow [p.step, sizes (.of_forall one_pos) (r⁻¹ • z)]
  · exact .of_forall (.of_forall fun y => by
      simp only [flaw,load,free,blow,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_add]
      abel)

end Landing

/-! ## Picard on the curved patch -/

section

omit [Early] [Slow] [Brief] in section

lemma Scraps.zero : Scraps B 0 z := by
  unfold Scraps
  split
  · exact .zero
  · exact fun _ => .zero

lemma Scraps.mono {B' : Hy ℝ} (hf : Scraps B f z) (h : B ≲[subp] B') :
    Scraps B' f z := by
  unfold Scraps
  cases hw : weak
  · exact fun n => (hf.regular hw n).mono (by ugrow [h])
  · exact (hf.thin hw).mono (by ugrow [h])

lemma Scraps.add (hf : Scraps B f z) (hg : Scraps B g z) :
    Scraps B (f+g) z := by
  unfold Scraps
  cases hw : weak
  · exact fun n => (hf.regular hw n).add (hg.regular hw n)
  · exact (hf.thin hw).add (hg.thin hw)

end

omit [Slow] [Brief] in
lemma plat_scraps {ι : Type} (g : Hy (ι → Fabric)) (x : Hy (ι → X)) :
    Plateau (fun i : Hy ι => Scraps 1 (g i) (x i)) := by
  unfold Scraps
  cases weak
  · simp only [Bool.false_eq_true, ↓reduceIte]
    plateau [plat_seen]
  · simp only [↓reduceIte]
    plateau [plat_seen]

namespace Landing

include p

lemma absorb_gains
    (h : ∀ n : ℕ, Impulse A t z L (gain^n * stepSize z) f) :
    Scraps 1 f z := by
  have g := p.absorb_r (B := r / tail r z^3) (f := f) (fun n =>
    let ⟨m,e⟩ := wins_r p.depth gain_tick.2.1 (n+2)
    (h m).thin.mono (by simp only [pow_add] at e; ugrow [p.tick,p.step,e]))
  unfold Scraps
  split
  · exact ((g 0).thin r_pos).mono (by ugrow [p.tick])
  · intro n
    have u : r ≲[subp] R r z := by ugrow [p.tick]
    exact (g n).mono (by ugrow [u.pow n])

end Landing

/-- Current correction `g`; `s` is the outstanding source. -/
structure Adjustment (A : Hy Lot) (t : Hy Seat) (z : Hy X) (L : ℝ) (n : ℕ)
    (v f g s : Hy Fabric) : Prop where
  wave : Coupled A t z L g v
  source : Impulse A t z L (gain^n * stepSize z) s
  residual : Scraps 1 (flaw (cloth A t) f (volume A t) g - s) z

namespace Landing

variable {n : ℕ} {v u s : Hy Fabric}

include p

variable [SceneTheory] [Gravity.UltraAPI] [CovarianceAPI]

lemma advance (hf : Leading A t z f) (hg : Adjustment A t z L n v f g s)
    (hl : Fades L M)
    (hu : Sounding A t z M (gain^n * recoil (R r z) * ε z) u)
    (hs : Scraps (gain^n) (s - Lin (cloth A t) u) z) :
    Adjustment A t z M (n+1) v f (g + -u)
      (load (cloth A t) f (volume A t) (g + -u) - load (cloth A t) f (volume A t) g) := by
  have c : gain^n ≲[subp] 1 := budget_pow (by ugrow [gain_tick]) n
  have w := hg.wave.fade hl.lt.le
  have w' := p.amend w ((hu.neg r_pos).mono (by ugrow [p.step,c]))
  have h := hf.wave.fade (hl.zero.trans hl.lt.le)
  refine ⟨w',p.diff (p.combine h w'.wave) (p.combine h w.wave) ?_,?_⟩
  · simp only [blend_sub]
    exact ((hu.neg r_pos).const_smul p.volume_size.2.1 r_pos).mono
      (by simp only [pow_succ]; ugrow [p.step])
  · refine (hg.residual.add (hs.mono c)).congr ?_
    have e := Lin.add p.medium.sound (w.wave.cd r_pos 2) ((hu.neg r_pos).cd r_pos 2)
    filter_upwards [e] with _ e
    filter_upwards [e] with y e
    simp only [flaw,Pi.add_apply,Pi.sub_apply,e,Lin.neg,Pi.neg_apply]
    abel

end Landing
end

/-! ### Families and saturation -/

abbrev Voices := Seat → Fabric

def Patchwise (A : Hy Lot) (p : Hy Seat → Hy X → Prop) : Prop :=
  ∀ ⦃t : Hy Seat⦄, Ev (t ∈ seats A) → ∀ ⦃z : Hy X⦄, Ev (z ∈ patchSet A t) → p t z

structure Launch (A : Hy Lot) (k : Hy Keys) (v f : Hy Voices) : Prop where
  depth : Std 0 Depth.K
  sweep : Sweep A
  stock : Stock A (1/2) k v
  travel : journey A f
  lead : Patchwise A fun t z => Leading A t z (f t)

structure Season (A : Hy Lot) (k : Hy Keys) (v f g : Hy Voices) : Prop
    extends Launch A k v f where
  travel₂ : journey A g
  result : Patchwise A fun t z => Coupled A t z 1 (g t) (v t) ∧
    Scraps 1 (flaw (cloth A t) (f t) (volume A t) (g t)) z

structure Step (A : Hy Lot) (L : ℝ) (n : ℕ) (v f g s : Hy Voices) : Prop where
  travel : journey A g
  source : journey A s
  adjustment : Patchwise A fun t z => Adjustment A t z L n (v t) (f t) (g t) (s t)

omit [Brief] [Slow] in
lemma plat_step (A : Hy Lot) (L : ℝ) (n : ℕ) (v f : Hy Voices) :
    Plateau (fun x : Hy (Voices × Voices) => Step A L n v f x.1 x.2) := by
  plateau [plat_polar,plat_ax,plat_seen,plat_scraps]

namespace Launch

variable {k : Hy Keys} {v f g s : Hy Voices} (h : Launch A k v f)
include h

omit [Early] [Slow] [Brief] in
lemma point (ht : Ev (t ∈ seats A)) (hz : Ev (z ∈ patchSet A t)) :
    Landing A t z :=
  ⟨h.depth,h.sweep,ht,hz⟩

variable [SceneTheory]

lemma arrives (ht : Ev (t ∈ seats A)) (hz : Ev (z ∈ patchSet A t))
    (hl : 0 ≤ L)
    (hg : Sounding A t z L (ε z) (g t))
    (c : Arrives (seats A) g t z) :
    Arrives (seats A) (fun t => load (cloth A t) (f t) (volume A t) (g t)) t z := by
  have a := h.sweep.volume_cont ht
  have p := h.point ht hz
  exact ((venue_sky h.sweep).travel ht hz).nonlinearize
    (Arrives.blend a (h.travel ht hz) c) a p.medium.sound
    (p.plays (p.combine ((h.lead ht hz).wave.fade hl) hg))

variable [Gravity.UltraAPI] [CovarianceAPI]

lemma advance [SolverTheory] {n : ℕ} (hg : Step A L n v f g s) (hl : Fades L M) :
    ∃ g' s', Step A M (n+1) v f g' s' := by
  obtain ⟨u,c,e⟩ := SolverTheory.solve_curved h.depth h.sweep hl (gain_pos n) hg.source
    (fun _ ht _ hz => (hg.adjustment ht hz).source.mono (by unfold stepSize; ugrow []))
  refine ⟨g + -u,
    fun t => load (cloth A t) (f t) (volume A t) (g t + -(u t)) -
      load (cloth A t) (f t) (volume A t) (g t), ?_⟩
  have d : journey A (g + -u) := hg.travel.add c.neg
  have r (t : Hy Seat) (ht : Ev (t ∈ seats A)) (z : Hy X) (hz : Ev (z ∈ patchSet A t)) :=
    (h.point ht hz).advance (h.lead ht hz) (hg.adjustment ht hz) hl
      (e _ ht _ hz).1 (e _ ht _ hz).2
  refine ⟨d,?_,r⟩
  intro t ht z hz
  exact (h.arrives ht hz (hl.zero.trans hl.lt.le) (r t ht z hz).wave.wave (d ht hz)).sub
    (h.arrives ht hz hl.zero (hg.adjustment ht hz).wave.wave (hg.travel ht hz))

variable [Gravity.API] [Calibrated] [Profile.WaveTheory] [FourierTheory]

lemma start (hl : 1/2 ≤ M) :
    ∃ g s, Step A M 0 v f g s := by
  let g : Hy Voices := fun t => hatch • blow r⁻¹ (v t)
  have d : journey A g := (hatch_cut (h.stock.stream.blow _).focus).focus
  have r : Patchwise A (fun t z => Coupled A t z (1/2) (g t) (v t)) :=
    fun _ ht _ hz => (h.point ht hz).initial (h.stock.inner ht).melody
  refine ⟨g,fun t => flaw (cloth A t) (f t) (volume A t) (g t),d,?_,?_⟩
  · intro t ht z hz
    have c := (venue_sky h.sweep).travel ht hz
    exact (c.linearize (d ht hz) ht (h.point ht hz).medium.sturdy.det).add
      (h.arrives ht hz (by norm_num) (r ht hz).wave (d ht hz))
  · intro t ht z hz
    have m := (h.point ht hz).matched (h.lead ht hz) (h.stock.inner ht)
      (r ht hz) (by norm_num)
    refine ⟨(r ht hz).fade hl, (m.fade hl).mono (by ugrow []),?_⟩
    simp only [sub_self]
    exact .zero

variable [SolverTheory]

lemma picard (hl : Fades (1/2) M) (n : ℕ) :
    ∃ g s, Step A M n v f g s := by
  induction n generalizing M with
  | zero => exact h.start hl.lt.le
  | succ n ih =>
    obtain ⟨x,l,r⟩ := hl.split
    obtain ⟨_,_,u⟩ := ih l
    exact h.advance u r

lemma finish : ∃ g, Season A k v f g := by
  obtain ⟨x,hx⟩ := Plateau.diag (fun n => plat_step A 1 n v f) (fun m => by
    obtain ⟨g,s,c⟩ := h.picard (M := 1) (by constructor <;> norm_num) m
    refine ⟨(g,s),fun n hn => ⟨c.travel,c.source,?_⟩⟩
    intro t ht z hz
    have d := c.adjustment ht hz
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨d.wave,d.source.mono (by
      have u : gain ≲[subp] 1 := by ugrow [gain_tick]
      simp only [pow_add]; ugrow [budget_pow u j]),d.residual⟩)
  refine ⟨x.1,h,(hx 0).travel,?_⟩
  intro t ht z hz
  have c := (hx 0).adjustment ht hz
  have d := (h.point ht hz).absorb_gains fun n => ((hx n).adjustment ht hz).source
  refine ⟨c.wave,(c.residual.add d).congr ?_⟩
  simp only [sub_add_cancel]
  exact .of_forall .rfl

end Launch

variable [SceneTheory] [Gravity.API] [Gravity.UltraAPI] [CovarianceAPI] [Calibrated]
  [Profile.WaveTheory] [FourierTheory] [GeometryAPI] [CurvatureAPI] [SolverTheory] [WKBTheory]

lemma season (hK : Std 0 Depth.K) (ha : Sweep A) :
    ∃ k v f g, Season A k v f g := by
  obtain ⟨k,v,s⟩ := ha.stock (L := 1/2) hK (by constructor <;> norm_num)
  obtain ⟨f,h⟩ := wkb_all hK ha
  refine ⟨k,v,f,Launch.finish ⟨hK,ha,s,(h 0).travel,?_⟩⟩
  intro t ht z hz
  have c : Carrier A t (f t) := ⟨fun h' n => (h n).here ht h'⟩
  exact c.leading ⟨hK,ha,ht,hz⟩

end

/-!
## Cutting off and completing individual pulses

Last step of within-patch construction: trim to required tubes,
including age cutoff. Thus get `Staged` in patch coordinates. Apply
physical transfer, completing SingleTheory.
-/

section
open scoped SmoothBranching.RealArith

variable [Zoom] [Depth] [Bench]
  {A : Hy Lot} {t : Hy Seat} {z : Hy X}
  {L M : ℝ} {B : Hy ℝ} {f g : Hy Fabric}

def fadeOut : Hy (Lot → Seat → X → ℝ) :=
  fun A t => tubeSep (1/2) 1 (useKit A t) (lift0 t)

def trim : Hy (Lot → Seat → Fabric → Fabric) :=
  fun A t f => fadeOut A t • f

def Interior (A : Hy Lot) (t : Hy Seat) (z : Hy X) :=
  Ev (z ∈ (tube (useKit A t) (lift0 t) (1/2)).region)

def Low (A : Hy Lot) (t : Hy Seat) (z : Hy X) :=
  Ev (lat ((patch A t).ψ z) ≤ protectMargin)

def Late (z : Hy X) := Ev ((1/2)*T ≤ ρ z)

lemma Interior.eq (h : Interior A t z) (f : Hy Fabric) : Ev (trim A t f =ᶠ[𝓝 z] f) :=
  (h.and tubeSep_one).mono fun e =>
    (e.2 _ 1 _ _ _ e.1).mono fun y g => by
      have ge : fadeOut A t y = 1 := g
      change fadeOut A t y • f y = f y
      rw [ge,one_smul]

variable [Early] [Slow] [Brief] (p : Landing A t z)

omit [Early] [Slow] in
lemma Heart.interior (h : Heart z) : Interior A t z :=
  (h.and δ_pos).mono fun e =>
    .inl (Tube.center_of_rad (show rad z < 1/2 * δ by rarith [e.1,e.2]))

omit [Bench] [Brief] in
lemma Late.payment (h : Late z) (n : ℕ) :
    (tail r z)⁻¹ ≲[subp] r^n := by
  unfold Late at h
  have d : Ev (ρ z ≤ R r z) := .of_forall (ρ_le_R ..)
  have e := exp_tail (x := R r z / √2) (by ugrow [h,d,T_tick]) (by ugrow [sizes_r z]) n
  simp only [Real.exp_neg,Real.rpow_natCast] at e
  unfold tail
  ugrow [e,show Ev (0 < Real.exp (R r z / √2)) from .of_forall (Real.exp_pos _)]

/-- In the region where cutoff can matter for the equations. -/
structure Shore (A : Hy Lot) (t : Hy Seat) (z : Hy X) : Prop
    extends Landing A t z where
  edge : ¬ Interior A t z
  low : Low A t z

namespace Shore

variable (s₀ : Shore A t z)
include s₀

lemma wide : R r z ≐[subp] 1 :=
  s₀.toLanding.wide fun h => s₀.edge h.interior

lemma quiet (hl : ¬ Late z) (hd : ¬ 1 ≲[subp] d r z) :
    Quiet r z (seatPlan A t) 1 := by
  obtain ⟨h,hc⟩ := (cone_cases r z).resolve_right fun g =>
    hd (by ugrow [off_sizes r_pos g,s₀.wide,s₀.tick])
  have hw : Ev (|s h z| < (1/2)*δ/32) := by
    ugrow [hd,cone_sizes r_pos hc,δ_tick,mac_subp]
  have deep := ((s₀.sweep.seat_prism s₀.seat).here s₀.mem).deep
  unfold Quiet
  have low := s₀.low
  unfold Low patch at low
  filter_upwards [hc,hw,δ_pos,deep,low,ev_not.mpr s₀.edge,ev_not.mpr hl]
    with _ hc hw d g l e n
  refine ⟨h,hc, of_not_not fun q => e ((Tube.onCone_iff hc).mpr ?_)⟩
  refine .inr ⟨hw,?_,Plan.fills d q⟩
  dsimp only [tube, Beam.tube]
  split_ifs with c
  · have v : 0 ≤ z 0 := by simpa [c.2] using hc.time.le
    have f : ρ z < 1-4*δ := not_le.mp fun y => (g c.1 v y).not_ge l
    rarith [d,f]
  · exact not_le.mp n

lemma tiny (hf : Leading A t z f) (n : ℕ) :
    Pulse.Reg subp r (r^n) f z := by
  have h (k : ℕ) : Thin subp r (r^k * 1) f z := by
    by_cases l : Late z
    · exact hf.wave.thin.mono (by ugrow [l.payment k,s₀.tick])
    by_cases d : 1 ≲[subp] d r z
    · have g : r / Pulse.d r z ≲[subp] r := by ugrow [d]
      exact (hf.fast k).thin.mono (by ugrow [s₀.tick,g.pow k])
    · have g : ε z ≲[subp] r := by ugrow [s₀.tick,s₀.wide]
      exact (hf.dim k ((s₀.quiet l d).shade zero_le_one)).mono (by ugrow [s₀.tick,g.pow k])
  exact (s₀.absorb_r h n).mono (by ugrow [])

lemma soot (hf : Impulse A t z 1 B f) :
    Pulse.Reg subp r (B / tail r z^2) f z := by
  by_cases l : Late z
  · have h (k : ℕ) : Thin subp r (r^k * (B / tail r z^2)) f z := by
      have g := l.payment (k+1)
      simp only [pow_succ] at g
      exact hf.thin.mono (by ugrow [s₀.tick,s₀.wide,g])
    exact (s₀.absorb_r h 0).mono (by ugrow [])
  by_cases hd : 1 ≲[subp] d r z
  · have g : d r z / R r z ≐[subp] 1 := by ugrow [s₀.tick,hd]
    exact absorb r_pos fun k => hf.thin.mono (by ugrow [s₀.tick,hd,budget_pow' g k])
  · exact (hf.quiet (s₀.quiet l hd)).mono (by ugrow [s₀.tick,s₀.wide])

end Shore

namespace Landing

include p

lemma fade_reg : Pulse.Reg subp r 1 (fadeOut A t) z :=
  tubeSep_reg (by norm_num) _ _ p.narrow

lemma trim_wave (hf : Coupled A t z L f g) :
    Coupled A t z L (trim A t f) g where
  wave := (hf.wave.smul p.fade_reg r_pos).mono (by ugrow [])
  match_flat h := (hf.match_flat h).congr (((h.interior (A := A) (t := t)).eq f).mono fun e =>
    e.sub .rfl)

variable [SceneTheory] [Gravity.API] [Calibrated]

lemma trim_lin (hf : Leading A t z f) (hl : Low A t z) (n : ℕ) :
    Pulse.Reg subp r (r^n / tail r z ^ 2) (Lin (cloth A t) (trim A t f)) z := by
  by_cases h : Interior A t z
  · exact ((hf.residual n).mono (by ugrow [p.tick])).congr (Lin.congr _ (h.eq f))
  have s : Shore A t z := ⟨p,h,hl⟩
  have m : Signal subp r (tail r z) z True False (r^n * tail r z) (trim A t f) :=
    Reg.signal ((p.fade_reg.smul (s.tiny hf n)).mono (by ugrow [p.tick])) r_pos
  exact ((p.medium.lin_drive m).quiet trivial).mono (by ugrow [s.wide,p.tick])

variable [Gravity.UltraAPI] [CovarianceAPI] {v : Hy Fabric}

lemma trim_flaw (hf : Leading A t z f) (hg : Coupled A t z 1 g v)
    (hs : Scraps 1 (flaw (cloth A t) f (volume A t) g) z) (hl : Low A t z) :
    Scraps (tail r z)
      (flaw (cloth A t) (trim A t f) (volume A t) (trim A t g)) z := by
  by_cases h : Interior A t z
  · refine (hs.mono (by ugrow [p.tick])).congr ?_
    filter_upwards [Lin.congr (cloth A t) (h.eq g), h.eq f, h.eq g] with _ e u v
    filter_upwards [e,(u.add (v.const_smul (volume A t))).eventuallyEq_nhds] with y e k
    rw [flaw,flaw,Pi.add_apply,Pi.add_apply,e]
    exact congrArg (_ + ·) (nonlinear_congr .rfl k _)
  have s : Shore A t z := ⟨p,h,hl⟩
  have m := (p.trim_wave hg).wave
  have w := ((p.trim_wave hf.toCoupled).fade zero_le_one).wave
  have d := s.soot ((p.medium.lin_drive m).add (p.emit (p.combine w m)))
  unfold Scraps
  split
  · exact (d.thin r_pos).mono (by ugrow [p.tick])
  · intro n
    exact d.mono (by ugrow [p.tick,s.wide,budget_pow' s.wide n])

end Landing

/-! ## Defects -/

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma op_total {S : Hy Co} (hs : Ev (Sound S z))
    (hf : Ev (ContDiffAt ℝ 2 f z)) (hg : Ev (ContDiffAt ℝ 2 g z)) (a : Hy ℝ) :
    Ev (Op S (total f a g) =ᶠ[𝓝 z] a • Lin S f + a^2 • flaw S f a g) := by
  filter_upwards [hs,hf,hg] with _ hs hf hg
  filter_upwards [hs.nhds,hf.eventually (by decide),hg.eventually (by decide)] with y hs hf hg
  have d : ContDiffAt ℝ 2 (a • g) y := hg.const_smul a
  rw [total,op_expansion hs (show ContDiffAt ℝ 2 (blend f a g) y from hf.add d),
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,flaw,Pi.add_apply,load,blend,lin_add hs hf d,
    lin_smul,Pi.smul_apply,smul_add,smul_add,smul_smul,sq,add_assoc]

namespace Landing

include p

variable {v : Hy Fabric}

lemma defects [SceneTheory]
    (hf : Sounding A t z 1 (ε z) f)
    (hg : Sounding A t z 1 (ε z) g)
    (d : ∀ n : ℕ, Pulse.Reg subp r (r^n / tail r z^2) (Lin (cloth A t) f) z)
    (hs : Scraps (tail r z) (flaw (cloth A t) f (volume A t) g) z) :
    Defects (useKit A t) (lift0 t) f g (total f (volume A t) g) z where
  first := d
  second hw := by
    have h := hs.thin hw
    simp only [volume,hw,↓reduceIte,flaw_zero] at h
    exact h.mono (by ugrow [p.tick])
  full m hw := by
    have rr : r ≲[subp] R r z := by ugrow [p.tick]
    have c : volume A t ^ 2 ≲[subp] b := by ugrow [p.volume_size,b_tick]
    refine ((((d (m+2)).const_smul p.volume_size.1).mono ?_).add
      (((hs.regular hw m).const_smul c).mono ?_)).congr
        (op_total p.medium.sound (hf.cd r_pos 2) (hg.cd r_pos 2) _)
    · simp only [pow_add]; ugrow [rr.pow m,r_tick,b_tick]
    · ugrow [p.tick]

/-! ## Verse -/

lemma verse {k : Hy Keys}
    (hf : Coupled A t z 1 f (free A t)) (hg : Coupled A t z 1 g v)
    (fast : ∀ n : ℕ, Polar subp r (ε z * (r / d r z)^n) f z)
    (hk : weak = false → Ev (k (seatPlan A t).side (volume A t) =
      total (free A t) (volume A t) v)) :
    Verse (useKit A t) t.2 k v f g (total f (volume A t) g) z := by
  have h := p.coupled hf hg
  have c : volume A t ≲[subp] volume A t := by ugrow []
  have m : Signal subp r 1 z (Quiet r z (seatPlan A t) 1) (weak = false)
      (volume A t * ε z) (total f (volume A t) g) :=
    (h.wave.const_smul c r_pos).change (by ugrow [p.tick])
  have e (hw : weak = false) : Ev (amp (useKit A t) t.2 = volume A t) :=
    .of_forall fun [_] => by simp [volume,hw]
  refine ⟨fast, fun hz => (hf.match_flat hz).polar.mono (by ugrow [p.tick,p.step]),
    fun _ => hg.wave.polar.mono (by ugrow [p.tick]),
    fun _ hz => (hg.match_flat hz).polar.mono (by ugrow [p.tick,p.step]),
    fun hw => m.polar.mono (by ugrow [e hw]),?_,?_,
    fun hw => (m.ax hw).mono (by ugrow [e hw]),?_⟩
  · intro hw
    refine (((hg.wave.const_smul c r_pos).const_smul c r_pos).polar.mono
      (by ugrow [p.tick,e hw])).congr ?_
    exact (e hw).mono fun e => by rw [total,blend,e,smul_add,add_sub_cancel_left]
  · intro hw hz
    refine (((h.match_flat hz).const_smul c r_pos).polar.mono
      (by ugrow [p.tick,p.step,e hw])).congr ?_
    filter_upwards [hk hw, e hw] with _ k e
    rw [e, show (useKit A t).quiet t.2 = (seatPlan A t).side from rfl, k]
    exact .of_forall fun y => by
      simp only [Pi.sub_apply,Pi.smul_apply,total,blow,smul_sub]
  · intro hw hx
    have q : Quiet r z (seatPlan A t) 1 := by
      unfold Quiet
      rw [hw]
      filter_upwards [δ_tick.1,hx] with _ d x
      exact ⟨_,x.1, Plan.side_quiet d.1 d.2 _ x.2⟩
    exact (m.quiet q).mono (by ugrow [e hw])

end Landing

/-! ## Assembly -/

lemma trim_region (A : Hy Lot) (t : Hy Seat) (f : Hy Fabric) :
    Ev (tsupport (trim A t f) ⊆ (tube (useKit A t) (lift0 t) 1).region) :=
  tubeSep_support.mono fun h => (tsupport_smul_subset_left (fadeOut A t) f).trans
    (h _ _ _ _ (by norm_num) le_rfl)

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma support_total (u : Set X) (a : ℝ) {f g : Fabric}
    (hf : tsupport f ⊆ u) (hg : tsupport g ⊆ u) :
    tsupport (total f a g) ⊆ u :=
  (tsupport_smul_subset_right (fun _ => a) _).trans ((tsupport_add f (a • g)).trans
    (union_subset hf ((tsupport_smul_subset_right (fun _ => a) g).trans hg)))

omit [Early] [Slow] [Brief] in
lemma trim_travel (ha : Sweep A) {f : Hy Voices} (hf : journey A f) :
    journey A (fun t => trim A t (f t)) :=
  fun _ ht _ hz => ((tubeSep_travels ha _ _).arrives ht _).smul (hf ht hz)

namespace Season

variable [SceneTheory] [Gravity.API] [Calibrated] [Gravity.UltraAPI] [CovarianceAPI]
    {v f g : Hy Voices} {k : Hy Keys}
    (h : Season A k v f g)
include h

lemma script (ht : Ev (t ∈ seats A)) :
    Script (useKit A t) (lift0 t) k (v t) (trim A t (f t)) (trim A t (g t))
      (total (trim A t (f t)) (volume A t) (trim A t (g t))) where
  region := by
    filter_upwards [trim_region A t (f t),trim_region A t (g t)] with _ r s
    exact ⟨r,s,support_total _ _ r s⟩
  verse hz := by
    have p := h.point ht hz
    have w := h.lead ht hz
    refine p.verse (p.trim_wave (w.toCoupled.fade zero_le_one))
      (p.trim_wave (h.result ht hz).1) ?_ (fun hw => h.stock.key hw ht)
    intro n
    exact ((w.fast n).smul p.fade_reg r_pos).mono (by ugrow [p.tick])
  defects hz := by
    obtain ⟨m,l⟩ := ev_and.mp hz
    have p := h.point ht m
    have w := h.lead ht m
    have d := h.result ht m
    exact p.defects (p.trim_wave (w.toCoupled.fade zero_le_one)).wave
      (p.trim_wave d.1).wave (p.trim_lin w l)
      (p.trim_flaw w d.1 d.2 l)
  score := h.stock.score ht

lemma staged : ∃ u, Staged A u := by
  let F : Hy Voices := fun t => trim A t (f t)
  let G : Hy Voices := fun t => trim A t (g t)
  have c : journey A F := trim_travel h.sweep h.travel
  have d : journey A G := trim_travel h.sweep h.travel₂
  refine ⟨⟨F,G,fun t => total (F t) (volume A t) (G t),v,k⟩,c,d,?_,fun ht => h.script ht⟩
  intro t ht z hz
  have e := h.sweep.volume_cont ht
  exact (Arrives.const e).smul (Arrives.blend e (c ht hz) (d ht hz))

end Season

end

theorem makeSingleTheory [SceneTheory] [Gravity.API] [Gravity.UltraAPI]
    [CovarianceAPI] [Calibrated] [Profile.WaveTheory] [FourierTheory]
    [GeometryAPI] [CurvatureAPI] [SolverTheory] [WKBTheory] [PhysicalTheory] :
    SingleTheory where
  single := by
    intro _ _ _ _ _ _ hK _ ha
    obtain ⟨_,_,_,_,h⟩ := season hK ha
    obtain ⟨_,p⟩ := h.staged
    exact PhysicalTheory.physical hK ha p

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Pulse.makeSingleTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
