module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.EstimatesAwayFromSupport
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.PacketAlgebra
public import OAI.Analysis.Fourier.RectangularTorus.Integral


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter Metric

namespace PressureFeedback.ChamberPackets.Z

open scoped FastNormed FastVector FastPacket ContDiff Topology

-- For uniformity the readiness hypothesis (and vector space assumptions
-- on outputs) may be in scope even on intermediate lemmas not needing them.

variable {p : CostBounds} [p.Ready] {c : Camera p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
## Averaging tuples

Conditional mean. We average to remove dependence on wrong
angles, rather than freeze them, to preserve compensation.
-/

section Average

open _root_.MeasureTheory ContinuousLinearMap

variable (j : Option (Lane c))

/-- A shift varying all angles except possibly lane j. -/
def perturb : V (c.lanes * 19) →L[ℝ] Angles c :=
  pi fun d => if j = some d then 0 else pi fun i => EuclideanSpace.proj (finProdFinEquiv (d, i))

omit [p.Ready] in
theorem perturb_apply (v d i) :
    perturb j v d i = if j = some d then 0 else v (finProdFinEquiv (d, i)) := by
  by_cases h : j = some d <;> simp [perturb, h]

omit [p.Ready] in
theorem keeps (v b d) (hd : j = some d) : (b + perturb j v) d = b d := by
  funext i; simp [perturb_apply, hd]

/-- Conditional mean with at most one angle retained.
Average over a single Euclidean box, including redundant coordinates
when a lane is retained. -/
def average (f : Multi c → E) (z : Multi c) := ∫ v in perBox 1, f (z.1, z.2 + perturb j v)

variable {f : Multi c → E}

section

omit [p.Ready]

theorem average_zero {x} (h : ∀ b, f (x, b) = 0) (b) : average j f (x, b) = 0 := by
  simp [average, h]

theorem average_loop (h : Loop f) : Loop (average j f) := by
  intro x b b' hb
  refine integral_congr_ae (.of_forall (fun v => h _ _ _ (fun d i => ?_)))
  obtain ⟨n, hn⟩ := hb d i
  exact ⟨n, by simp [hn]; ring⟩

theorem average_keep (h : Loop f) {x b b'} (he : ∀ d, j = some d → b d = b' d) :
    average j f (x, b) = average j f (x, b') := by
  let w : V (c.lanes * 19) := WithLp.toLp 2 ((uncurry (b - b')) ∘ finProdFinEquiv.symm)
  have hw : b = b' + perturb j w := by
    funext d i; simp [perturb_apply, w]; split
    · rw [add_zero, he d (by assumption)]
    · ring
  have hp : IsPer 1 (fun v => f (x, b' + perturb j v)) := by
    refine isPer_iff.mpr (fun v k => h x _ _ (fun d i => ?_))
    refine ⟨if j = some d then 0 else k (finProdFinEquiv (d, i)), ?_⟩
    simp [perturb_apply, perShift]; split <;> ring
  rw [hw]
  simpa [average, add_assoc] using integral_perBox_comp_add_left one_pos hp w

end

variable [CompleteSpace E]

private theorem restrict_box {d} :
    (volume.restrict (perBox 1 : Set (V d))).restrict (closure (perBox 1)) =
      volume.restrict (perBox 1) := by
  rw [Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_self_of_subset_right subset_closure]

omit [p.Ready] in
theorem good_average {f : ℝ → Multi c → E} (h : Good f) :
    Good (fun t => average j (f t)) := by
  unfold average
  rw [← restrict_box]
  have s : ContDiff ℝ ∞ (fun z : Multi c × _ => (z.1.1, z.1.2 + perturb j z.2)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.add ((perturb j).contDiff.comp contDiff_snd))
  exact (h.comp (.of_contDiff s)).setIntegral
    (volume.restrict (perBox 1)) (isCompact_closure_perBox 1)

omit [p.Ready] in
theorem smooth_average (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (average j f) :=
  (good_average j (.of_contDiff h)).smooth 0

omit [CompleteSpace E] in
private theorem integrand {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d} {g : V d → X → E} (h : ContDiff ℝ ∞ (uncurry g)) {n : ℕ∞ω} (hn : n ≤ ∞) :
    SmoothIntegrand n g (volume.restrict (perBox 1)) univ := by
  rw [← restrict_box]
  exact (cxOn_of_contDiff (h.of_le hn)).smoothIntegrand hn (isCompact_closure_perBox 1) isOpen_univ

variable {k : ℕ} {A : ℝ}

omit [p.Ready] [CompleteSpace E] in
private theorem smooth_shift (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (uncurry (fun v (z : Multi c) => f (z.1, z.2 + perturb j v))) :=
  h.comp (contDiff_snd.fst.prodMk (contDiff_snd.snd.add ((perturb j).contDiff.comp contDiff_fst)))

omit [p.Ready] in
theorem multiQC_average (h : MultiQC c k f A) : MultiQC c k (average j f) A := by
  apply (QC.integral (integrand (smooth_shift j h.smooth) le_rfl) (integrable_const A) _).weaken
  · rw [setIntegral_const, real_volume_perBox one_pos, one_pow, one_smul]
  · refine .of_forall (fun v => ?_)
    convert h.shift (0, perturb j v) (mapsTo_univ ..) (mapsTo_univ ..) using 1
    exact funext fun _ => congrArg f (Prod.ext (zero_add _).symm (add_comm ..))

omit [p.Ready] in
theorem average_error (sf : ContDiff ℝ ∞ f) (b)
    (h : ∀ b', (∀ d, j = some d → b' d = b d) → Sharp p k (slice f b' - slice f b) A) :
    Sharp p k (slice (average j f) b - slice f b) A := by
  let g v (z : Multi c) := f (z.1, z.2 + perturb j v) - f z
  have sm := smooth_shift j sf
  have sg : ContDiff ℝ ∞ (uncurry g) := sm.sub (sf.comp contDiff_snd)
  have eq : slice (average j f) b - slice f b = fun x => ∫ v in perBox 1, g v (x, b) := by
    funext x
    have ct : Continuous (fun v => f (x, b + perturb j v)) :=
      sf.continuous.comp (continuous_const.prodMk (continuous_const.add (perturb j).continuous))
    unfold g
    rw [integral_sub (continuous_integrableOn_perBox (hf := ct) 1) (integrable_const _),
      setIntegral_const, real_volume_perBox one_pos, one_pow, one_smul]; rfl
  rw [eq]
  have u : SmoothIntegrand k (fun v x => g v (x, b)) (volume.restrict (perBox 1)) univ :=
    integrand (g := fun v x => g v (x, b))
      (sg.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := b))))) (nat_le_infty k)
  apply (HolderJetOn.integral (fun _ hx => SmoothIntegrand.integralJetAt u hx)
    (integrable_const A) _).weaken
  · rw [setIntegral_const, real_volume_perBox one_pos, one_pow, one_smul]
  · exact .of_forall fun v => h _ (keeps j v b)

end Average

/-!
## Blending angles

Discard angle dependence by averaging; retain a single angle
where appropriate. This commutes with flattening because the old label
depends only on the retained angle wherever the mask is active. So we
inherit QC with all compensations. For an echo, the change is exponentially
small by lane suppression.
-/

section Blend

theorem good_sum [CompleteSpace E] {ι : Type} {u : Finset ι}
    {f : ι → ℝ → World → E} (h : ∀ i ∈ u, Good (f i)) :
    Good (fun t x => ∑ i ∈ u, f i t x) :=
  (Good.sum h).congr (by simp)

namespace Margin

variable (r : Margin c) (j : Option (Lane c))

def patch (f : Multi c → E) (z : Multi c) := r.flag .target j z.1 • f z

def piece (f : Multi c → E) := average j (r.patch j f)

/-- A single-angle replacement. -/
def blend (f : Multi c → E) (z : World) := ∑ j, diag (r.piece j f) z

variable {f : Multi c → E}

section

omit [p.Ready]

private theorem loop_patch (h : Loop f) : Loop (r.patch j f) :=
  fun x _ _ he => congrArg (r.flag .target j x • ·) (h x _ _ he)

theorem cyclic_blend (h : Loop f) : Cyclic (r.blend f) :=
  .sum (fun j _ => (average_loop j (r.loop_patch j h)).cyclic)

theorem blend_vanish {x} (hz : ∀ b, f (x, b) = 0) (a) : r.blend f (x, a) = 0 :=
  Finset.sum_eq_zero (fun _ _ => average_zero (f := r.patch _ f) _ (by simp [patch, hz]) _)

end

private theorem piece_dep (h : Loop f) {x b b'}
    (he : ∀ d, x ∈ r.outerZone ∧ lead c x = d → b d = b' d) :
    r.piece j f (x, b) = r.piece j f (x, b') := by
  by_cases hx : r.flag .target j x = 0
  · have hz : ∀ b, r.patch j f (x, b) = 0 := by simp [patch, hx]
    rw [piece, average_zero _ hz, average_zero _ hz]
  refine average_keep j (r.loop_patch j h) ?_
  rintro d rfl
  exact he d (r.flag_some hx)

private theorem byHeight_piece (h : Loop f) :
    byHeight c (diag (r.piece j f)) = r.piece j f :=
  funext fun ⟨_, b⟩ => r.piece_dep j h (b := sync c _) (fun _ hd => congrArg b hd.2)

private theorem piece_zoned (h : Loop f) :
    Zoned (diag (r.piece j f)) r.outerZone :=
  fun _ hx _ _ => r.piece_dep j h (fun _ hd => (hx hd.1).elim)

theorem zoned_blend (h : Loop f) : Zoned (r.blend f) r.outerZone :=
  .sum (fun _ _ => r.piece_zoned _ h)

variable [CompleteSpace E]

private theorem good_patch {f : ℝ → Multi c → E} (h : Good f) :
    Good (fun t => r.patch j (f t)) :=
  (Good.of_contDiff ((smooth_slice (r.ultra_flag .target j).smooth 0).comp contDiff_fst)).smul h

private theorem smooth_patch (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (r.patch j f) :=
  (r.good_patch j (.of_contDiff h)).smooth 0

theorem good_blend {f : ℝ → Multi c → E} (h : Good f) :
    Good (fun t => r.blend (f t)) :=
  good_sum (fun j _ => good_diag (good_average j (r.good_patch j h)))

variable (s : Scene c) (t : ℝ)

omit [CompleteSpace E] in
/-- Flattening commutes with this masked averaging. -/
private theorem flat_piece :
    s.flat t (r.piece j f) = r.piece j (s.flat t f) := by
  funext ⟨x, b⟩
  refine MeasureTheory.integral_congr_ae (.of_forall fun v => ?_)
  simp only [patch, r.flag_old s t, Scene.flat]
  by_cases hx : r.flag .target j x = 0
  · simp [hx]
  rw [r.fixed_old s t hx (keeps j v b)]

variable {A : ℝ} {k : ℕ}

private theorem ultra_piece (hk : k ≤ 397) (h : Loop f) (sf : ContDiff ℝ ∞ f)
    (q : MultiQC c k (s.flat t f) A) :
    Ultra c k (diag (r.piece j f)) (p.a 880.82 * A) := by
  have qc := multiQC_average j
    ((multiQC r.ok ((r.ultra_flag .target j).order (hk.trans (by decide))) (zoned_blank _)).smul q)
  have sm := smooth_diag (smooth_average j (r.smooth_patch j sf))
  change MultiQC _ _ (r.piece j (s.flat t f)) _ at qc
  rw [← r.flat_piece, ← r.byHeight_piece j h] at qc
  exact (s.recover t hk sm ((r.piece_zoned j h).mono r.wide_out) qc).weaken (by spend [q.nonneg])

theorem ultra_blend (hk : k ≤ 397) (h : Loop f) (sf : ContDiff ℝ ∞ f)
    (q : MultiQC c k (s.flat t f) A) :
    Ultra c k (r.blend f) (p.a 880.83 * A) :=
  (Ultra.sum (fun _ _ => r.ultra_piece _ s t hk h sf q)).weaken (by
    simp [Lane]; spend [q.nonneg, r.ok.lanes])

open Scene

/-- Cost in plain E to blend. -/
theorem blend_error (ha : 0 ≤ A) (sf : ContDiff ℝ ∞ f)
    (h : ∀ {j b b'}, (∀ d, j = some d → b d = b' d) → Soft k f (r.flag .target j) b b' A)
    (a) :
    Sharp p k (slice (r.blend f) a - slice (diag f) a) (p.a 701 * A) := by
  let b := sync c a
  have est j : Sharp p k (slice (r.piece j f) b - slice (r.patch j f) b) A :=
    average_error j (r.smooth_patch j sf) b (fun _ he => h he)
  have eq : slice (r.blend f) a - slice (diag f) a =
      fun x => ∑ j, (slice (r.piece j f) b - slice (r.patch j f) b) x := by
    funext x
    simp [slice, blend, diag, patch, b, Finset.sum_sub_distrib, ← Finset.sum_smul, r.flags]
  rw [eq]
  exact (HolderJetOn.sum (fun j _ => est j)).weaken (by
    simp [Lane]; spend [ha, r.ok.lanes])

end Margin

end Blend

/-!
## Probe locality

Raw single-angle operator on pure probe modes. Positive modes respect
height locality up to errors. Thus we can pay weight locally even at
high modes.
-/

section Local

variable {k l : ℕ} {A B i : ℝ} {K : Op E} {m : World → R3}

variable {n : ℕ}

def Tariff (c : Camera p) (w : Weight) : Prop := w = 1 ∨ ∃ i, w = c.w i

variable {w : Weight}

omit [p.Ready] in
theorem Tariff.law (ok : c.Ok) (h : Tariff c w) : Subrate w := by
  rcases h with rfl | ⟨i, rfl⟩
  · exact subrate_one
  exact ok.weights.law i

theorem Tariff.high (ok : c.Ok) (h : Tariff c w) (hn : n ≤ 1000 * p.M) (t z) :
    w t z n ≤ p.x 1.16 := by
  rcases h with rfl | ⟨i, rfl⟩
  · simp only [Pi.one_apply]; spend []
  exact ok.weights.upper i t z hn

omit [p.Ready] in
private theorem rate_near (ok : c.Ok) (h : Tariff c w) (hn : n ≤ 1000 * p.M)
    (t) {z z'} (hz : |z - z'| ≤ (p.a 814)⁻¹) :
    w t z n ≤ 2 * w t z' n := by
  rcases h with rfl | ⟨i, rfl⟩
  · norm_num
  exact ok.weights.near hz i t hn

private theorem strip_away {z z'} (hz : ¬ |z - z'| ≤ (p.a 814)⁻¹)
    {x} (hx : x ∈ strip p z') :
    ribbon p z 10 =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [near_center hx] with y hy
  by_contra h
  apply hz
  apply (abs_sub_le _ (y 2) _).trans
  rw [abs_sub_comm z]
  exact (add_le_add (ribbon_support (by norm_num) h) hy).trans (by spend [])

private theorem ribbon_price (ok : c.Ok) (hk : k ≤ 400)
    (hw : Tariff c w) (hn : n ≤ 1000 * p.M)
    {t} (hb : 0 ≤ B) (hp : ∀ z a, EOn p k (slice m a) (strip p z) (B / w t z n))
    (z a) :
    Sharp p k (slice (blank (ribbon p z 10) • m) a) (p.a 816.1 * B / w t z n) := by
  have pos := (hw.law ok).pos t z n
  refine (sharp_of_strips (A := p.a 816 * B / w t z n) p.V_pos
    (fun z' => ?_)).weaken (by spend [pos, hb])
  by_cases hz : |z - z'| ≤ (p.a 814)⁻¹
  · have rib := ribbon_ultra c (z := z) (i := 10) (by norm_num)
    have sh := (rib.sharp p.V_pos 0).order hk
    exact ((sh.subset (subset_univ _)).smul (hp z' a)).weaken
      (by spend [pos, hb, rate_near ok hw hn t hz, (hw.law ok).pos t z' n])
  refine (HolderJetOn.zero.weaken (by spend [pos, hb])).congr (fun x hx => ?_)
  filter_upwards [strip_away hz hx] with y hy
  simp [slice, blank, hy]

namespace Scene

variable (s : Scene c) (t : ℝ)

variable (hi : window i) (hK : Kernel p k l K) (h : Seed c k m A)
include hi hK h

/-- Probe frequency is preserved by each exact diagonal angle
response: linearity and invariance of geometry under probe shifts. -/
theorem raw_wave (hw : Waveform n m) : Waveform n (s.raw t K i m) := by
  rintro v ⟨x, a⟩
  let b r := a + Pi.single probe r
  have same r : slice (s.Y t) (b r) = slice (s.Y t) a :=
    funext fun y => s.look.quiet t r (y, a)
  have test a : Test (c.push (slice m a)) :=
    .ball (s.ok.smooth_push (smooth_slice h.smooth a))
      (push_port s.ok ((h.lives.support a).trans (s.ok.C.mono (by norm_num))))
  have eq : c.push (slice m (b v)) = cosine n v • c.push (slice m a) +
      sine n v • c.push (slice m (b (quarter n))) := by
    funext y
    simp only [Camera.push, Pi.add_apply, Pi.smul_apply]
    rw [show slice m (b v) (c.h y) = cosine n v • slice m a (c.h y) +
      sine n v • slice m (b (quarter n)) (c.h y) from hw v (c.h y, a)]
    module
  have ha : Acts (seen K (slice (s.Y t) a)) := hK.toActs.seen (s.multiY_moves (sync c a)) t
  simp only [probeShift, s.raw_seen t hi]
  rw [same v, same (quarter n), eq, ha.add ((test _).smul _) ((test _).smul _),
    ha.smul, ha.smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  module

variable [CompleteSpace E]

/-- Locality at a probe frequency n > 0: a half-period shift
negates the signal, so its small variation from `probe_soft`
controls it absolutely. Compare inputs agreeing near a target
height band by applying this to their difference. -/
theorem raw_close (r : Margin c) {g} (hg : Seed c k g B)
    (hz : Zoned m r.innerZone) (hz' : Zoned g r.innerZone)
    (hn : 0 < n) (hm : Waveform n m) (hw : Waveform n g)
    {z} (he : ∀ x ∈ band p z 10, ∀ a, m (x, a) = g (x, a)) (a) :
    EOn p l (slice (s.raw t K i m) a - slice (s.raw t K i g) a)
      (strip p z) ((A + B) / p.x 160) := by
  let v := (2 * (n : ℝ))⁻¹
  let f := s.raw t K i (m - g)
  have hf : Waveform n f := s.raw_wave t hi hK (h.sub hg) (by
    intro r x; simp only [Pi.sub_apply, hm r x, hw r x]; module)
  have hv : Real.pi * 2 * n * v = Real.pi := by
    have : 0 < (n : ℝ) := by exact_mod_cast hn
    unfold v; field_simp
  have eq : slice (s.raw t K i m) a - slice (s.raw t K i g) a =
      (-(1 / 2 : ℝ)) • (slice f (a + Pi.single probe v) - slice f a) := by
    have eq : slice (s.raw t K i m) a - slice (s.raw t K i g) a = slice f a :=
      congrArg (slice · a) (s.raw_sub t hK i h hg).symm
    rw [eq]
    funext x
    change f (x, a) = (_ : ℝ) • (f (probeShift v (x, a)) - f (x, a))
    rw [hf v, cosine, sine, hv, Real.cos_pi, Real.sin_pi]
    module
  rw [eq]
  exact ((s.probe_soft t r hi hK (h.sub hg) (hz.sub hz')
    (fun x hx a => sub_eq_zero.mpr (he x hx a)) a v).const_smul _).weaken
      (by spend [(h.sub hg).nonneg])

/-- Charge a single mode locally, by splitting off a source near
the test strip. In mode zero no height-sensitive charge is needed. -/
theorem raw_price (r : Margin c) (hz : Zoned m r.innerZone)
    (hn : n ≤ 1000 * p.M) (hm : Waveform n m) (hw : Tariff c w)
    (hb : 0 ≤ B) (hp : ∀ z a, EOn p k (slice m a) (strip p z) (B / w t z n))
    (z a) :
    EOn p l (slice (s.raw t K i m) a) (strip p z)
      (p.a 880.52 * B / w t z n + A / p.x 150) := by
  have ha := h.nonneg
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · simp only [(hw.law s.ok).zero, div_one] at hp ⊢
    exact ((s.sharp_echo t h hK hi (fun a => sharp_of_strips p.V_pos
      (fun z => hp z a)) (sync c a)).subset (subset_univ _)).weaken (by spend [ha, hb])
  have hk := hK.lower.trans (show _ ≤ 400 by decide)
  let g := blank (ribbon p z 10) • m
  have hg : Seed c k g _ := h.mask hk ((ribbon_ultra c (by norm_num)).weaken (by spend []))
  have near := s.raw_close t hi hK h r hg hz ((zoned_blank _).smul hz) hn' hm (hm.mask _)
    (z := z) (fun x hx a => by simp [g, blank, ribbon_one hx]) a
  have sh := s.sharp_echo t hg hK hi (ribbon_price s.ok hk hw hn hb hp z) (sync c a)
  rw [← sub_add_cancel (slice (s.raw t K i m) a) (slice (s.raw t K i g) a)]
  exact (near.add (sh.subset (subset_univ _))).weaken (by spend [ha, hb, (hw.law s.ok).pos t z n])

end Scene

end Local

/-!
## Propagation of packets

The approximate one-angle response for each kernel on a whole packet.
Works also for Newton-div with one more order.
-/

section Propagation

variable [CompleteSpace E]

/-- Packet, operator, and setup. -/
structure KernelPacket (s : Scene c) (r : Margin c) (k l : ℕ) (K : Op E) (i : ℝ)
    (w : Weight) (N : ℕ) (m : ℝ → World → R3) (B Q : ℝ) : Prop where
  win : window i
  kernel : Kernel p k l K
  size : N ≤ 1000 * p.M
  tariff : Tariff c w
  input : Packet c k w N m B Q
  support (t) : Lives (m t) (c.C 500)
  zone (t) : Zoned (m t) r.innerZone

namespace KernelPacket

variable {s : Scene c} {r : Margin c} {k l : ℕ} {K : Op E} {i : ℝ}
    {w : Weight} {N : ℕ} {m : ℝ → World → R3} {B Q : ℝ}
    (h : KernelPacket s r k l K i w N m B Q) (t : ℝ)

def sectionField (_ : KernelPacket s r k l K i w N m B Q) (t : ℝ) (n) :=
  r.blend (s.echo t K i (mode n (m t)))

/-- The blended response to each input mode has the right probe
frequency up to tiny errors, since this is exact for `raw` and
the blend correction is tiny. Project to enforce this exactly. -/
def outputMode (n) := mode n (h.sectionField t n)

/-- Reconstructed packet. -/
def output (x) := ∑ n ∈ Finset.range (N + 1), h.outputMode t n x

include h

omit [CompleteSpace E] in
theorem seed : Seed c k (m t) Q :=
  ⟨h.input.ultra t, h.input.cyclic t, (h.zone t).mono r.wide_in, h.support t⟩

omit [CompleteSpace E] in
theorem nonneg : 0 ≤ Q := (h.seed 0).nonneg

variable (n : ℕ)

omit [CompleteSpace E] in
theorem part : Seed c k (mode n (m t)) (2 * Q) :=
  ⟨(h.seed t).ultra.mode n, (h.seed t).cyclic.mode n,
   (h.seed t).wide.mode n, (h.seed t).lives.mode n⟩

omit [CompleteSpace E] in
theorem wave : Waveform n (mode n (m t)) :=
  waveform_mode n (h.seed t).smooth.continuous (h.seed t).cyclic

private theorem good_echo : Good (fun t => s.echo t K i (mode n (m t))) :=
  s.good_echo h.kernel h.win (h.input.good.mode n) (fun t => h.part t n)

omit [CompleteSpace E] in
private theorem loop : Loop (s.echo t K i (mode n (m t))) :=
  s.loop_echo t (h.part t n) h.win

omit [CompleteSpace E] in
private theorem cyclic : Cyclic (h.sectionField t n) := r.cyclic_blend (h.loop t n)

private theorem ultra : Ultra c l (h.sectionField t n) (p.a 880.85 * Q) :=
  (r.ultra_blend s t (h.kernel.upper.trans (by decide)) (h.loop t n)
    ((h.good_echo n).smooth t)
    (s.echo_multiQC t (h.part t n) h.kernel h.win)).weaken (by spend [h.nonneg])

omit [CompleteSpace E] [p.Ready] in
theorem lives : Lives (h.output t) (c.C (i + p.tick)) := by
  have van n : Lives (h.sectionField t n) (c.C (i + p.tick)) := by
    intro x hx
    apply r.blend_vanish
    have hz : c.C.cut i x = 0 := by_contra fun hg => hx (s.ok.C.supp h.win.level hg)
    simp [Scene.echo, Scene.recordField, hz]
  exact .sum (fun n _ => (van n).mode n)

omit [CompleteSpace E] in
theorem zoned : Zoned (h.output t) r.outerZone :=
  .sum (fun n _ => (r.zoned_blend (h.loop t n)).mode n)

private theorem good : Good h.output := by
  have g n : Good (fun t => h.sectionField t n) :=
    r.good_blend (h.good_echo n)
  exact good_sum (fun n _ => (g n).mode n)

omit [CompleteSpace E] in
private theorem high (hn : N < n) : h.outputMode t n = 0 := by
  have hz : mode n (m t) = 0 :=
    (h.input.through t).high (h.seed t).smooth.continuous (h.seed t).cyclic hn
  have eq : h.sectionField t n = 0 := by
    rw [sectionField, hz, s.echo_zero t h.kernel]
    exact funext fun _ => r.blend_vanish (fun _ => rfl) _
  rw [outputMode, eq]
  exact mode_zero_fun n

private theorem mode_output : mode n (h.output t) = h.outputMode t n := by
  unfold output
  rw [mode_sum (f := h.outputMode t) n _ (fun j _ => cont_mode (h.ultra t j).smooth.continuous j)]
  have eq j : mode n (h.outputMode t j) = if n = j then h.outputMode t j else fun _ => 0 :=
    mode_mode n j (h.ultra t j).smooth.continuous (h.cyclic t j)
  funext x
  rcases le_or_gt n N with hn | hn
  · simp [eq, ite_apply, hn]
  · simp [eq, ite_apply, h.high t n hn]

private theorem through : Through N (h.output t) := by
  unfold Through lowPass; simp_rw [mode_output]; rfl

private theorem outputMode_error (a) :
    Sharp p l (slice (h.outputMode t n) a - slice (s.raw t K i (mode n (m t))) a)
      (Q / p.x 170) := by
  let f := s.raw t K i (mode n (m t))
  let g := h.sectionField t n
  have sm := (h.good_echo n).smooth t
  have sf : ContDiff ℝ ∞ f := smooth_diag sm
  have sg : ContDiff ℝ ∞ g := (h.ultra t n).smooth
  have eq : mode n f = f :=
    (mode_self_iff n sf.continuous (h.loop t n).cyclic).mpr
      (s.raw_wave t h.win h.kernel (h.part t n) (h.wave t n))
  have sub : mode n (g - f) = h.outputMode t n - f := by
    change mode n (fun z => g z - f z) = _
    rw [mode_sub n sg.continuous sf.continuous, eq]; rfl
  change Sharp _ _ (slice (h.outputMode t n - f) a) _
  rw [← sub]
  exact (eOn_mode (sg.sub sf) (r.blend_error (by spend [h.nonneg]) sm
    (fun hne => s.flag_soft t r h.win h.kernel (h.part t n) ((h.zone t).mode n) hne))
    n a).weaken (by spend [h.nonneg])

theorem mode_error (a) :
    Sharp p l (slice (mode n (h.output t)) a - slice (s.raw t K i (mode n (m t))) a)
      (Q / p.x 170) := by
  rw [mode_output]; exact h.outputMode_error t n a

omit [CompleteSpace E] in
private theorem span : (N : ℝ) ≤ p.a 880.2 := by
  have : (N : ℝ) ≤ _ := Nat.cast_le.mpr h.size
  push_cast at this
  spend [this]

theorem error (a) :
    Sharp p l (slice (h.output t) a - slice (s.raw t K i (m t)) a)
      (Q / p.x 160) := by
  let u := Finset.range (N + 1)
  let f j := s.raw t K i (mode j (m t))
  have msum : ∑ j ∈ u, mode j (m t) = m t :=
    funext fun x => (Finset.sum_apply ..).trans (congrFun (h.input.through t) x)
  have eq : slice (h.output t) a - slice (s.raw t K i (m t)) a =
      fun x => ∑ j ∈ u, (slice (h.outputMode t j) a - slice (f j) a) x := by
    rw [← msum, s.raw_sum t h.kernel i u (h.part t)]
    funext x
    simp [slice, output, Finset.sum_sub_distrib, u, f]
  rw [eq]
  exact (HolderJetOn.sum (fun j _ => h.outputMode_error t j a)).weaken (by
    simp [u]; spend [h.nonneg, h.span])

/-- Propagation: packet prices from height-wise locality at
each probe price, uniform errors globally. -/
theorem packet : Packet c l w N h.output (p.a 881 * B + Q / p.x 140) (p.a 881 * Q) where
  nonneg := by spend [h.nonneg, h.input.nonneg]
  good := h.good
  cyclic t := .sum (fun j _ => (h.cyclic t j).mode j)
  through := h.through
  ultra t := (Ultra.sum (fun j _ => (h.ultra t j).mode j)).weaken (by
    simp; spend [h.nonneg, h.span])
  priced t z n a := by
    have pos := (h.tariff.law s.ok).pos t z n
    rcases le_or_gt n N with hn | hn
    · have hp := s.raw_price t h.win h.kernel (h.part t n) r ((h.zone t).mode n)
        (hn.trans h.size) (h.wave t n) h.tariff h.input.nonneg
        (fun z => h.input.priced t z n) z a
      rw [← sub_add_cancel (slice (mode n (h.output t)) a) (slice (s.raw t K i (mode n (m t))) a)]
      exact (((h.mode_error t n a).subset (subset_univ _)).add hp).weaken (by
        spend [h.nonneg, h.input.nonneg, pos, h.tariff.high s.ok (hn.trans h.size) t z])
    · rw [mode_output, h.high t n hn]
      exact HolderJetOn.zero.weaken (by spend [h.nonneg, h.input.nonneg, pos])

end KernelPacket

end Propagation

/-!
## Packet vent law

Specialize the multi-angle kernel argument to the active Leray operator.
-/

section VentLaw

omit [p.Ready] in
theorem Seed.const_smul {k A m} (h : Seed c k m A) (a : ℝ) :
    Seed c k (a • m) (|a| * A) where
  ultra z := (h.ultra z).const_smul a
  cyclic x _ _ he := congrArg (a • ·) (h.cyclic x _ _ he)
  wide _ hx _ _ := congrArg (a • ·) (h.wide _ hx _ _)
  lives _ hx b := by rw [Pi.smul_apply, h.lives _ hx b, smul_zero]

namespace KernelPacket

variable [CompleteSpace E]
variable {s : Scene c} {r : Margin c} {k l : ℕ} {K : Op E} {i : ℝ}
    {w : Weight} {N : ℕ} {m : ℝ → World → R3} {B Q : ℝ}
    (h : KernelPacket s r k l K i w N m B Q) (t : ℝ)

theorem near {n} (hn : 0 < n) {g R} (hg : Seed c k g R)
    (pure : mode n g = g) (r' : Margin c)
    (sub : r.innerZone ⊆ r'.innerZone) (hz : Zoned g r'.innerZone)
    {z} (a : ℝ)
    (he : ∀ y : R3, |y 2 - z| ≤ (p.a 814)⁻¹ →
      ∀ b, g (y, b) = a • mode n (m t) (y, b))
    (b) :
    EOn p l (slice (s.raw t K i g) b - a • slice (mode n (h.output t)) b)
      (strip p z) ((R + |a| * Q) / p.x 50) := by
  have close := s.raw_close t h.win h.kernel hg r' ((h.part t n).const_smul a) hz
    (fun _ hx _ _ => congrArg (a • ·) (((h.zone t).mode n).mono sub _ hx _ _)) hn
    ((mode_self_iff n hg.smooth.continuous hg.cyclic).mp pure)
    ((h.wave t n).mask (fun _ => a))
    (z := z) (fun _ hx => he _ (hx.trans (by spend []))) b
  let u := slice (s.raw t K i g) b
  let v := slice (s.raw t K i (mode n (m t))) b
  let w := slice (mode n (h.output t)) b
  rw [s.raw_smul t h.kernel] at close
  rw [show u - a • w = (u - a • v) - a • (w - v) by rw [smul_sub]; abel]
  exact (close.sub (((h.mode_error t n b).const_smul a).subset (subset_univ _))).weaken
    (by spend [hg.nonneg, h.nonneg])

end KernelPacket

private def activeMargin (ok : c.Ok) {l} (hl : l ∈ Icc (50 : ℝ) 150) : Margin c where
  ok := ok
  nest := c.A
  valid := ok.A
  base := l
  range := ⟨by linarith only [hl.1], by linarith only [hl.2]⟩
  inner := ok.A.mono (by linarith only [hl.1])
  outer := ok.AW.trans (ok.W.mono (by norm_num))

theorem Scene.vent [KernelTheory] [RatesCZ p] (s : Scene c) : VentBound c s.Y := by
  constructor
  intro k N l w m B Q hk hN hl hw hm lives zoned
  let r := activeMargin s.ok hl
  have h : KernelPacket s r k k P 800 w N m B Q :=
    ⟨win, kernel_P hk, hN, hw, hm, lives, zoned⟩
  refine ⟨h.output, ?_, ?_,
    h.packet.weaken (h.tariff.law s.ok) (by spend [hm.nonneg, h.nonneg]) (by spend [h.nonneg]),
    ?_, ?_⟩
  · exact fun t => (h.lives t).mono (s.ok.C.mono (by linarith only [p.tick_le]))
  · have le : r.target + p.tick ≤ l + 1 := by
      change l + p.tick + p.tick + p.tick ≤ _; linarith only [p.tick_le]
    exact fun t => (h.zoned t).mono (s.ok.A.mono le)
  · intro t b; rw [← s.raw_vent t (h.seed t)]
    exact (h.error t b).weaken (by spend [h.nonneg])
  · intro n hn t g R cy ul li zo pure z a he b
    let r' := activeMargin s.ok (l := 150) (by constructor <;> norm_num)
    have zo : Zoned g r'.innerZone := zo
    have hg : Seed c k g R := ⟨ul, cy, zo.mono r'.wide_in, li⟩
    rw [← s.raw_vent t hg]
    exact h.near t hn hg pure r' (s.ok.A.mono hl.2) zo a he b

end VentLaw

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
