module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.Movement


open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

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
## Core kernel bound through movement

A seed is a core input. Push to physical space through the core
and record the whole-space kernel response: the echo. It has flattened
QC (all simultaneous generators), with no angular error. The key
is to prove dynamics (quality after movement): move the query and
source at once.
-/

section Echo

/-- Input packet at a single time, stripped of probe weights. -/
structure Seed (c : Camera p) (k : ℕ) (m : World → R3) (A : ℝ) : Prop where
  ultra : Ultra c k m A
  cyclic : Cyclic m
  wide : Wide c m
  lives : Lives m (c.C 500)

variable {k l : ℕ} {A B i : ℝ} {K : Op E} {m : World → R3}

section

omit [p.Ready]

theorem Seed.smooth (h : Seed c k m A) : ContDiff ℝ ∞ m := h.ultra.smooth
theorem Seed.nonneg (h : Seed c k m A) : 0 ≤ A := h.ultra.nonneg

/-- The tiny movements act by bijections near parameter zero. -/
theorem Movement.injective {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : ι → B} {δ} (h : Movement p g δ) :
    ∀ᶠ v in 𝓝 (0 : B), Injective (fun y => y + δ (y, v)) := by
  filter_upwards [h.regular] with v hv
  let f := slice δ v
  have sf : ContDiff ℝ ∞ f := smooth_slice h.family.smooth v
  refine (label_bijective (X := id + f) (r := reach p) (contDiff_id.add sf) ?_ ?_).injective
  · intro x
    rw [fderiv_add differentiableAt_id (sf.differentiable (by simp) _), fderiv_id]
    exact hv x
  · intro x hx
    exact (congrArg (x + ·) (h.family.zero
      (mt mem_closedBall_zero_iff.mp hx.not_ge) v)).trans (add_zero _)

end

namespace Scene

variable (s : Scene c) (t : ℝ)

/-- Push a core seed to physical space. -/
def source (m : World → R3) (x : Multi c) :=
  s.pack t x.2 (slice (byHeight c m) x.2) x.1

/-- Kernel response in physical space. -/
def radiate (K : Op E) (m : World → R3) :=
  applySlices K (s.source t m)

/-- Exact response in flat labels through tuples. -/
def echo (K : Op E) (i : ℝ) (m : World → R3) :=
  s.recordField t i (s.radiate t K m)

/-- Data written in the tuple chart after relabeling. -/
def sheet (m : World → R3) := s.flat t (byHeight c m)

theorem sheet_eq : s.sheet t m = byHeight c (m ∘ s.back t) :=
  funext (s.byHeight_back t m)

theorem source_send (m : World → R3) (b) :
    slice (s.source t m) b = s.send t b (slice (s.sheet t m) b) := by
  unfold send
  have he : slice (s.sheet t m) b ∘ slice (s.newPt t) b = slice (byHeight c m) b := by
    funext; simp [sheet, flat, slice, s.old_new t]
  rw [he]; rfl

private theorem good_source {m : ℝ → World → R3}
    (hg : Good m) (hs : ∀ t, Seed c k (m t) A) :
    Good (fun t => s.source t (m t)) :=
  (s.invY_good.post s.ok.edge).smul ((good_byHeight s.ok hg (fun t => (hs t).wide)).comp
    ((s.invY_good.post s.ok.h).prodMk (.of_contDiff contDiff_snd)))

variable {g : Gen → Multi c} {η : R3 → ℝ} (h : Seed c k m A)

include h

omit [p.Ready] in
theorem byHeight_supp (b) : support (slice (byHeight c m) b) ⊆ c.C 500 :=
  fun x hx => h.lives.support (b (lead c x)) hx

theorem sheet_supp (b) : support (slice (s.sheet t m) b) ⊆ c.C 500 :=
  fun x hx => (s.old_mem t (x := (x, b)) (s.active_core (by norm_num))).mp (byHeight_supp h b hx)

theorem family_source : Family (s.source t m) (reach p) where
  smooth := (s.good_source (.of_contDiff h.smooth) (fun _ => h)).smooth t
  supp b := s.pack_reach t b ((byHeight_supp h b).trans (s.ok.C.mono (by norm_num)))

theorem sheet_multiQC (hk : k ≤ 397) :
    MultiQC c k (s.sheet t m) (2 * (p.a 880.81 * A)) := by
  rw [s.sheet_eq]
  exact multiQC s.ok (s.flatten t hk h.ultra)
    (s.zoned_back t (s.active_wide (by norm_num)) h.wide)

theorem sharp_radiate (hK : Kernel p k l K)
    (hs : ∀ a, Sharp p k (slice m a) B) (b) :
    Sharp p l (slice (s.radiate t K m) b) (p.a 880.5 * B) :=
  (hK.sharp ((s.family_source t h).test b) ((s.family_source t h).supp b)
    (s.pack_sharp t b (hK.lower.trans (by decide))
      ((byHeight_supp h b).trans (s.ok.C.mono (by norm_num)))
      (sharp_byHeight s.ok hs h.wide b))).weaken (by spend [(hs 0).nonneg univ_nonempty])

theorem sharp_echo (hK : Kernel p k l K) (hi : window i)
    (hs : ∀ a, Sharp p k (slice m a) B) (b) :
    Sharp p l (slice (s.echo t K i m) b) (p.a 880.51 * B) :=
  (s.record_sharp t hi (hK.upper.trans (by decide)) b (s.sharp_radiate t h hK hs b)).weaken
    (by spend [(hs 0).nonneg univ_nonempty])

omit h in
private theorem supported_eq {f g : R3 → R3} {U}
    (hf : support f ⊆ U) (hg : support g ⊆ U) (he : EqOn f g U) : f = g := by
  rw [← indicator_eq_self.mpr hf, ← indicator_eq_self.mpr hg]
  exact indicator_congr he

/-- Moving this physical field is like shifting its flattened data.
On matching support points the movements are exact; and support
pulls back by bijectivity near zero. -/
private theorem moved_eq (ht : Taper c g η)
    (hu : ∀ a, Buffer p η (support (slice (s.sheet t m) a))) (b) :
    ∀ᶠ v in 𝓝 (0 : Multi c),
      slice (moved (s.swing t b η) (modulate b (s.source t m))) v =
        s.send t b (fun x => η x • sample b (s.sheet t m) (x, v)) := by
  filter_upwards [(s.movement t b ht).injective, small_translation c] with v hin hd
  let b' := b + v.2
  let u := slice (s.sheet t m) b'
  let w x := η x • u (x + v.1)
  change (slice (s.source t m) b' ∘ _) = s.send t b w
  rw [s.source_send]
  let U := {x | u (x + v.1) ≠ 0}
  have shift {x} (hx : x ∈ U) : η x = 1 :=
    hu b' (x + v.1) hx _ (by simpa using hd)
  have us : support u ⊆ c.C 960 := (s.sheet_supp t h b').trans (s.ok.C.mono (by norm_num))
  have ws : support w ⊆ U := fun x hx he => hx (by simp [w, he])
  have sub : U ⊆ c.C 960 := fun x hx =>
    s.ok.C.mono (by norm_num) (ht.supp (ne_zero_of_eq_one (shift hx)))
  -- Both sides supported in the same physical image, and agree there.
  apply supported_eq (U := slice (s.chart t) b '' U)
  · intro y hy
    obtain ⟨x', hx', he⟩ := s.send_support t b' us hy
    let x := x' - v.1
    have eq : x + v.1 = x' := sub_add_cancel _ _
    have hx : x ∈ U := by change u _ ≠ 0; rw [eq]; exact hx'
    exact ⟨x, hx, hin ((s.swing_on t b ht (shift hx) v).trans (by
      change s.chart t (x + v.1, b') = _
      rw [eq]
      exact he))⟩
  · exact (s.send_support t b (ws.trans sub)).trans (image_mono ws)
  · rintro _ ⟨x, hx, rfl⟩
    rw [comp_apply, slice, s.swing_on t b ht (shift hx)]
    change s.send t b' u (s.chart t (x + v.1, b')) = _
    rw [s.send_chart t _ _ (us hx), s.send_chart t _ _ (sub hx)]
    simp [w, shift hx]

theorem source_dynamic (hk : k ≤ 397) (ht : Taper c g η)
    (hu : ∀ a, Buffer p η (support (slice (s.sheet t m) a))) :
    s.Dynamic t g η k (s.source t m) (p.a 880.82 * A) := by
  have fs := (s.family_source t h).smooth
  refine ⟨ht, fs, fun b => ?_⟩
  -- `moved_eq` lets us send the *translated* sheet through a fixed
  -- chart. Germ at translation zero suffices, since Dynamic tests there.
  have q := s.qc_send t b hk ((qc_still _ ht.smooth
    (ht.sharp.order (hk.trans (by decide)))).smul
    (qc_sample (ht.qc (s.sheet_multiQC t h hk)) b))
    (fun _ _ hx => s.ok.C.mono (by norm_num) (ht.supp (fun he => hx (by
      simp [slice, still, he]))))
  refine ((q.subset subset_rfl (subset_univ _)).weaken
    (show _ ≤ p.a 880.82 * A by spend [h.nonneg])).congr
      ((s.movement t b ht).smooth (modulate_smooth fs b)) ?_
  rintro x _ v hv
  change v = 0 at hv; subst v
  filter_upwards [continuous_snd.continuousAt.eventually (s.moved_eq t h ht hu b)] with z hz
  exact congrFun hz z.1

/-- Core QC conclusion, without canonicalization. -/
theorem echo_multiQC (hK : Kernel p k l K) (hi : window i) :
    MultiQC c l (s.flat t (s.echo t K i m)) (p.a 880.84 * A) := by
  have lev : (900 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩
  have hd := s.source_dynamic t h (hK.lower.trans (by decide))
    (Taper.core s.ok (l := 900) (by constructor <;> norm_num))
    (fun b => (buffer_cut s.ok.C (by constructor <;> norm_num) lev
      (by linarith only [p.tick_le])).subset (s.sheet_supp t h b))
  exact (s.record_multiQC t hi (hK.upper.trans (by decide))
    (hi.buffer s.ok lev (by linarith only [hi.2, p.tick_le]))
    (s.dynamic_kernel t hK (s.family_source t h) hd)).weaken (by spend [h.nonneg])

omit h in
theorem good_echo [CompleteSpace E] {m : ℝ → World → R3}
    (hK : Kernel p k l K) (hi : window i) (hg : Good m) (hs : ∀ t, Seed c k (m t) A) :
    Good (fun t => s.echo t K i (m t)) :=
  s.record_good hi (hK.good_joint (s.good_source hg hs) (isCompact_closedBall ..)
    (fun t => (s.family_source t (hs t)).supp))

end Scene

end Echo

/-!
## The exact many-angle kernel — identities

Diagonal angle, periods, and linearity. Exact one-angle response is the
diagonal. We also get independence of lanes when absent from the source
and observation.
-/

section Exact

variable {k l : ℕ} {A B i : ℝ} {K : Op E} {m g : World → R3}

/-- Same offsets modulo periods. -/
def PeriodRel (b b' : Angles c) : Prop :=
  ∀ d i, ∃ n : ℤ, b d i = b' d i + n

/-- Many-angle periodicity. -/
def Loop (f : Multi c → E) : Prop :=
  ∀ x b b', PeriodRel b b' → f (x, b) = f (x, b')

omit [p.Ready] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Loop.cyclic {f : Multi c → E} (h : Loop f) : Cyclic (diag f) :=
  fun _ _ _ ha => h _ _ _ (fun _ => ha)

variable {ι : Type}

namespace Scene

variable (s : Scene c) (t : ℝ)

/-- One-angle kernel. -/
def raw (K : Op E) (i) (m) := diag (s.echo t K i m)

theorem raw_seen (hi : window i) (x a) :
    s.raw t K i m (x, a) =
      c.C.cut i x • seen K (slice (s.Y t) a) (c.push (slice m a)) (c.e x) :=
  s.record_multiY t hi (s.radiate t K m) x (sync c a)

theorem raw_vent [KernelTheory] (h : Seed c k m A) (a) :
    slice (s.raw t P 800 m) a = c.vent (slice (s.Y t) a) (slice m a) :=
  funext fun x => (s.raw_seen t win x a).trans (vent_eq s.ok (s.multiY_moves (sync c a))
    (smooth_slice h.smooth a)
    ((h.lives.support a).trans (s.ok.C.mono (by norm_num))) x).symm

section

omit [p.Ready]

private theorem echo_apply (K : Op E) (i m x b) :
    s.echo t K i m (x, b) = c.C.cut i x • K (slice (s.source t m) b) (s.site t (x, b)) :=
  rfl

theorem echo_smul (hK : Kernel p k l K) (i m) (r : ℝ) :
    s.echo t K i (r • m) = r • s.echo t K i m := by
  funext ⟨_, b⟩
  have e : slice (s.source t (r • m)) b = r • slice (s.source t m) b :=
    funext fun _ => smul_comm (_ : ℝ) r (_ : R3)
  rw [s.echo_apply, e, hK.smul, Pi.smul_apply, smul_comm]
  rfl

theorem echo_zero (hK : Kernel p k l K) (i) : s.echo t K i 0 = 0 := by
  simpa using s.echo_smul t hK i 0 0

end

theorem echo_sub (hK : Kernel p k l K) (i) (hm : Seed c k m A) (hg : Seed c k g B) :
    s.echo t K i (m - g) = s.echo t K i m - s.echo t K i g := by
  funext ⟨_, b⟩
  have e : slice (s.source t (m - g)) b =
      slice (s.source t m) b - slice (s.source t g) b :=
    funext fun _ => smul_sub ..
  rw [s.echo_apply, e, hK.toActs.sub ((s.family_source t hm).test b) ((s.family_source t hg).test b),
    Pi.sub_apply, smul_sub]
  rfl

theorem raw_sub (hK : Kernel p k l K) (i) (hm : Seed c k m A) (hg : Seed c k g B) :
    s.raw t K i (m - g) = s.raw t K i m - s.raw t K i g :=
  congrArg diag (s.echo_sub t hK i hm hg)

omit [p.Ready] in
theorem raw_smul (hK : Kernel p k l K) (i m) (r : ℝ) :
    s.raw t K i (r • m) = r • s.raw t K i m :=
  congrArg diag (s.echo_smul t hK i m r)

theorem echo_sum (hK : Kernel p k l K) (i) (u : Finset ι)
    {m : ι → World → R3} (hm : ∀ j, Seed c k (m j) A) :
    s.echo t K i (∑ j ∈ u, m j) = ∑ j ∈ u, s.echo t K i (m j) := by
  funext ⟨x, a⟩
  have e : slice (s.source t (∑ j ∈ u, m j)) a =
      ∑ j ∈ u, slice (s.source t (m j)) a := by
    funext y
    simp [slice, source, pack, Camera.push, byHeight, Finset.smul_sum]
  rw [Finset.sum_apply]
  simp only [s.echo_apply]
  rw [e, hK.toActs.sum u (fun j => (s.family_source t (hm j)).test _),
    Finset.sum_apply, Finset.smul_sum]

theorem raw_sum (hK : Kernel p k l K) (i) (u : Finset ι)
    {m : ι → World → R3} (hm : ∀ j, Seed c k (m j) A) :
    s.raw t K i (∑ j ∈ u, m j) = ∑ j ∈ u, s.raw t K i (m j) := by
  rw [raw, s.echo_sum t hK i u hm]
  ext; simp [diag, raw]

/-! ### Dependence through selected lanes -/

variable {b b' : Angles c}

private theorem pack_same {g : R3 → R3} (hg : support g ⊆ c.C 960)
    (he : ∀ x ∈ support g, s.site t (x, b) = s.site t (x, b')) :
    s.pack t b g = s.pack t b' g := by
  have eq : EqOn (slice (s.site t) b) (slice (s.site t) b') (support g) := fun _ => he _
  apply supported_eq (s.pack_support t b hg)
  · rw [eq.image_eq]; exact s.pack_support t b' hg
  · rintro _ ⟨x, hx, rfl⟩
    rw [slice, s.pack_site t b g (hg hx), he x hx, s.pack_site t b' g (hg hx)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem radiate_same (h : Seed c k m A)
    (hm : ∀ x, byHeight c m (x, b) = byHeight c m (x, b'))
    (he : ∀ x, byHeight c m (x, b) ≠ 0 → s.site t (x, b) = s.site t (x, b'))
    (y) :
    s.radiate t K m (y, b) = s.radiate t K m (y, b') := by
  have eq : slice (byHeight c m) b = slice (byHeight c m) b' := funext hm
  change K (s.pack t b (slice (byHeight c m) b)) y = K (s.pack t b' (slice (byHeight c m) b')) y
  rw [← eq, s.pack_same t ((byHeight_supp h b).trans (s.ok.C.mono (by norm_num))) he]

omit [p.Ready] in
theorem multiY_periodic (h : PeriodRel b b') (x) : s.multiY t (x, b) = s.multiY t (x, b') :=
  s.look.cyclic t _ _ _ (h _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem loop_radiate (h : Seed c k m A) : Loop (s.radiate t K m) := by
  intro y b b' he
  refine s.radiate_same t h (b := b) (b' := b') (fun _ => h.cyclic _ _ _ (he _)) ?_ y
  intro x hx
  have hx : x ∈ c.C 960 := s.ok.C.mono (by norm_num) (byHeight_supp h b hx)
  rw [← s.multiY_core t hx, ← s.multiY_core t hx]
  exact s.multiY_periodic t he _

theorem loop_echo (h : Seed c k m A) (hi : window i) : Loop (s.echo t K i m) := by
  intro x b b' he
  rw [echo, s.record_multiY t hi, s.record_multiY t hi,
    s.multiY_periodic t he, s.loop_radiate t h _ _ _ he]

end Scene

end Exact

/-!
## Quiet observations and exterior kernel sources

Fields seen in the original single-angle coordinates through a window.
For sources supported clear of core we have QC on the windowed response,
since the source in physical coordinates is already invariant under
the movement.
-/

section Exterior

namespace Scene

variable (s : Scene c) (t : ℝ)

variable {i A : ℝ} {k l : ℕ}

variable {K : Op E} {m : R3 → R3}

private theorem exterior_dynamic {j : ℝ} (hj : j ∈ Icc (80 : ℝ) 920)
    {f : R3 → R3} (hs : ContDiff ℝ ∞ f) (h : Sharp p k f A)
    (hz : ∀ b x, x ∈ c.C (j + p.tick) → f (s.chart t (x, b)) = 0) :
    s.Dynamic t (syncGen c) (c.C.cut j) k (still f) A := by
  have ht := Taper.core s.ok hj
  have sm : ContDiff ℝ ∞ (still (B := Angles c) f) := hs.comp contDiff_fst
  have lev : j ∈ levels := by constructor <;> linarith only [hj.1, hj.2]
  refine ⟨ht, sm, fun b => (qc_still _ hs h).congr
    ((s.movement t b ht).smooth (modulate_smooth sm b)) ?_⟩
  rintro y _ v hv
  change v = 0 at hv; subst v
  filter_upwards [continuous_snd.continuousAt.eventually (s.movement t b ht).injective]
  rintro ⟨z, v⟩ hin
  let d y := s.swing t b (c.C.cut j) (y, v)
  have zero (y) (hy : d y ≠ 0) : f y = 0 := by
    obtain ⟨x, hx, rfl⟩ := s.swing_support t b ht v hy
    exact hz b x (s.ok.C.supp lev hx)
  change f (z + d z) = f z
  by_cases he : d z = 0
  · rw [he, add_zero]
  rw [zero z he]
  apply zero
  intro ho
  have eq : z = z + d z := hin (by change _ = z + d z + d (z + d z); rw [ho, add_zero])
  exact he (eq.symm ▸ ho)

/-- Exterior kernel input in wall coordinates; the window observes
strictly inside the clearing surrounding the source. -/
theorem exterior (hi : window i) (hK : Kernel p k l K)
    (hs : ContDiff ℝ ∞ m) (hu : support m ⊆ port c) (hm : Sharp p k m A)
    (hz : ∀ x ∈ c.C (i + 3 * p.tick), m (c.e x) = 0) :
    Ultra c l (s.observe t i (K (m ∘ slice (s.invY t) 0))) (p.a 880.84 * A) := by
  let f := m ∘ slice (s.invY t) 0
  have g := s.gate t 0
  have fs : ContDiff ℝ ∞ f := hs.comp g.smooth_inv
  have fam : Family (still (B := Angles c) f) (reach p) :=
    ⟨fs.comp contDiff_fst, fun _ => g.export_reach hu⟩
  let j := i + 2 * p.tick
  have tp := p.tick_pos
  have hj : j ∈ Icc (80 : ℝ) 920 := by
    constructor <;> dsimp [j] <;> linarith only [hi.1, hi.2, tp, p.tick_le]
  have zero b x (hx : x ∈ c.C (j + p.tick)) : f (s.chart t (x, b)) = 0 := by
    let y := s.oldPt t (x, b)
    have pos : 0 ≤ i + 3 * p.tick := by linarith only [hi.1, tp]
    have hy : y ∈ c.C (i + 3 * p.tick) :=
      (s.old_mem t (s.active_core pos)).mpr (s.ok.C.mono (by dsimp [j]; linarith) hx)
    rw [← s.site_old, ← s.multiY_core t
      (s.ok.C.mono (by linarith only [hi.2, p.tick_le]) hy)]
    let q := s.multiY t (c.e y, b)
    let r := s.invY t (q, 0)
    change m r = 0
    by_cases hr : r ∈ c.e '' c.A 0
    · obtain ⟨z, ha, e⟩ := hr
      rw [← e]; exact hz z (s.active_core pos ha)
    have he : s.multiY t (r, b) = q :=
      (show _ = s.multiY t (r, 0) from s.look.zoned t r hr _ _).trans (s.multiY_invY t q 0)
    have re : r = c.e y := (s.gate t b).left.injective he
    rw [re]; exact hz y hy
  have hu' := s.exterior_dynamic t hj fs (g.export_sharp (hK.lower.trans (by decide)) hu hm) zero
  have con := s.record_multiQC t hi (hK.upper.trans (by decide))
    (hi.buffer s.ok (show j ∈ levels by constructor <;> linarith only [hj.1, hj.2]) le_rfl)
    (s.dynamic_kernel t hK fam hu')
  have sm : ContDiff ℝ ∞ (s.observe t i (K f)) :=
    ((cut_smooth s.ok.C hi.level).comp contDiff_fst).smul
      ((hK.smooth (fam.test 0)).comp (s.smooth_y t))
  have w := (s.observe_zoned t i (K f)).mono (s.active_wide (by norm_num : (0 : ℝ) ≤ 1000))
  exact (s.recover t (hK.upper.trans (by decide)) sm w con).weaken
    (by spend [hm.nonneg univ_nonempty])

end Scene

end Exterior

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
