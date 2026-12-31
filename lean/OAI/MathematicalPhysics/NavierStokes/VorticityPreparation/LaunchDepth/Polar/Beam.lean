module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Polar.UntwistingAcrossGap
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.PolarMotion

/-!
# A decoupled shell ray

This is the horizontal average (a ray) after untwisting. To each of the
shallow and deep grid phases we allow independent input. We decouple
three other parameters: the source twists (shallow and deep) and the
source vertical shift.

We prove:
* how this reduces to the actual ray, including periodicity rules;
* basic estimates (NI, bounded);
* analytic behavior in four shifts (keep deep grid input fixed);
* if the vertical shift fits the averaging radius, membership in
  the destination thread, including for cross-room interactions;
* spectral behavior at fixed parameters.

For the varying-gap problem the next step is to substitute for those
parameters.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.Polar

open Analysis.AsymptoticField Asymptotic.Wind Set Memory
open scoped FastCol Matrix Matrix.Norms.Elementwise Asymptotic.Hyper

variable [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀] [Nonempty I]

variable {g : GapEvent I} {s : Signal g}

/-- Parameters of a single contribution, besides the lens and gap index. -/
structure Port (s : Signal g) where
  θ : 𝓡
  φ : 𝓡
  obs : Bool
  bro : Bool
  src : Bool
  sub0 : Bool
  τ : 𝓡
  mem : τ ∈ uIcc (-g.M.P.span bro) (g.M.P.span bro)

namespace Port
variable (P : Port s)

abbrev Ready (i : I) (j : Lens) : Prop :=
  Access g.M (g.o.ins i g.a) P.obs P.bro P.src P.sub0 j

lemma norm_tau : ‖P.τ‖ ≤ 1 := g.good.profile.norm_le_of_mem_span P.mem

abbrev K (i : I) (j : Lens) (ζ u : 𝓡) (y h : AsymptoticVector2) :=
  g.M.kernel (g.μ i) (g.visit (i, P.θ, P.φ)) P.bro P.obs P.src j (g.offset i ζ u) y h P.τ

def pixel (i : I) (j : Lens) (ζ u x y z : 𝓡) (p : AsymptoticVector3) (h : AsymptoticVector2) :=
  P.K i j ζ u (hor p) h *ᵥ
    (s.hat P.src i (P.θ + x) (P.φ + y) (p + mk3 (j.r • h) z)
     - if P.sub0 then s.hat P.src i P.θ P.φ p else 0)

/-- Untwisted ray, with grid offsets ζ (shallow), u (deep), and further
parameters x y z: source twist shifts and source vertical shift. -/
def beam (i : I) (j : Lens) (ζ u x y z : 𝓡) (p : AsymptoticVector3) :=
  spaceIntegral (P.pixel i j ζ u x y z p)

def delta (i : I) (j : Lens) := j.subcell g.s (g.o.ins i g.a) P.τ

/-- Untwisted ray with two grid parameters. -/
def spread (i : I) (j : Lens) (ζ u : 𝓡) :=
  P.beam i j ζ u (ζ + P.delta i j) (u + g.D i * P.delta i j) (ζ + P.delta i j)

variable {P} {i : I} {j : Lens} (ready : P.Ready i j)

include ready in
lemma Ready.norm_delta : ‖P.delta i j‖ ≤ ‖j.r‖ :=
  ready.fits.subcell_le g.good.profile (g.fitDepth i) P.norm_tau

include ready in
lemma Ready.absolute : j.Fits g.M.P P.bro (g.visit (i, P.θ, P.φ)).depth :=
  (g.depth _).symm ▸ ready.fits

include ready in
/-- This is why we look at the beam: after longitude untwist, the
ray is an actual instance with particular twist and vertical shifts.
This applies even after separately modifying deep grid angles in the
obvious periodic fashion. -/
lemma Ready.ray (p ζ u) (h : g.D i * ζ - u ∈ cInt) :
    g.M.ray (g.μ i) (g.visit (g.undo i P.θ P.φ p)) P.bro P.obs P.src P.sub0 j
      (s.f (g.undo i P.θ P.φ p) P.src) p P.τ ζ =
    P.spread i j ζ u p := by
  let q := g.undo i P.θ P.φ p
  let w := (g.visit q).atZ g.s (p 2)
  have wd : w.depth = g.o.ins i g.a := g.depth q
  have same : Visit.Same (g.μ i) w (g.visit (i, P.θ, P.φ)) := g.same ..
  have ker := g.good.kernel_congr same (g.fit q)
    (φ := Lens.gridPhase g.s (g.o.ins i g.a) ζ) (φ' := g.offset i ζ u)
    (by rw [wd]; exact g.offset_grid i ζ u h)
    P.bro P.obs P.src (j := j) (wd.symm ▸ ready.fits.le)
  unfold Memory.ray spread beam
  refine congrArg spaceIntegral (funext fun h' => ?_)
  unfold Memory.pixel
  rw [g.undo_depth, ker, sample, s.shift]
  unfold pixel
  have eqp : (P.φ + g.D i * (ζ + P.delta i j)) -
      (P.φ + (u + g.D i * P.delta i j)) ∈ cInt := by
    rw [mul_add, add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]
    exact h
  rw [← s.phi_eq _ _ _ _ (.inl eqp)]
  rfl

include ready in
lemma Ready.period (p u) : Function.Periodic (fun ζ => P.spread i j ζ u p) 1 := by
  intro ζ
  have ker := g.good.kernel_congr
    (show Visit.Same (g.μ i) (g.visit (i, P.θ, P.φ)) (g.visit (i, P.θ, P.φ)) from
      ⟨rfl, rfl, by simp⟩)
    (g.fit _) (φ := g.offset i (ζ + 1) u) (φ' := g.offset i ζ u)
    (by rw [g.depth]; exact g.offset_period i ζ u)
    P.bro P.obs P.src ready.absolute.le
  unfold spread beam
  refine congrArg spaceIntegral (funext fun h => ?_)
  unfold pixel K
  rw [ker, add_right_comm ζ 1, ← mk3_add_asymptoticUnitVec_two, ← add_assoc
    p, ← add_assoc P.θ, s.period]

variable (P)

lemma pixel_cut {i j ζ u x y z p} (h) (hh : 1 < ‖h‖) :
    P.pixel i j ζ u x y z p h = 0 := by
  rw [pixel, K, g.good.kernel_cut hh, Matrix.zero_mulVec]

lemma pixel_bound (i j ζ u x y z p h) :
    ‖P.pixel i j ζ u x y z p h‖ ≤ s.A :=
  mul_sample_bound (g.good.kernel_bound ..) (s.bound ..) (s.bound ..) _

section
variable {J : Type} {J₀ : ℕ → Type} [Model J J₀]
variable {i : J → I} (hi : NearlyInternal i) {j : J → Lens} (hj : NearlyInternal j)
  (hr : ∀ a, P.Ready (i a) (j a)) {ζ u : J → 𝓡} (hv : NearlyInternal ζ) (hu : NearlyInternal u)

include hi hj hr hv hu

lemma ni_kernel {y h : J → AsymptoticVector2} (hy : NearlyInternal y) (hh : NearlyInternal h) :
    NearlyInternal (fun a => P.K (i a) (j a) (ζ a) (u a) (y a) (h a)) :=
  g.good.kernel_ni (g.maskNI.after hi)
    (g.family.comp (hi.prod (.const (P.θ, P.φ))) (mapsTo_univ ..))
    (fun _ _ => g.fit _) P.bro P.obs P.src hj
    (fun a _ => ⟨(hr a).absolute.fit (g.fit _),
      ((hr a).absolute.d_pos g.good.profile).ne'⟩)
    (g.o.niOn_offset g.s g.valid.ni g.fitStart g.fitCap (hi.after NearlyInternalOn.id.fst)
      (hv.after NearlyInternalOn.id.fst) (hu.after NearlyInternalOn.id.fst) NearlyInternalOn.id.snd)
    hy hh (.const _)

variable {x y z : J → 𝓡} (hx : NearlyInternal x) (hy : NearlyInternal y) (hz : NearlyInternal z)
  {p : J → AsymptoticVector3} (hp : NearlyInternal p)

include hp

include hx hy hz in
lemma ni_pixel {h : J → AsymptoticVector2} (hh : NearlyInternal h) :
    NearlyInternal (fun a => P.pixel (i a) (j a) (ζ a) (u a) (x a) (y a) (z a) (p a) (h a)) := by
  refine NearlyInternalOn.mulVec (P.ni_kernel hi hj hr hv hu (hp.clm hor) hh)
    ((s.ni _ hi ((NearlyInternalOn.const _).add hx) ((NearlyInternalOn.const _).add hy)
      (hp.add (NearlyInternalOn.mk3 (hj.snd.fst.smul hh) hz))).sub ?_)
  by_cases e : P.sub0 = true
  · simp only [ite_eq_left e]; exact s.ni _ hi (.const _) (.const _) hp
  · simp only [ite_eq_right e]; exact NearlyInternalOn.const _

include hx hy hz in
lemma ni_beam :
    NearlyInternal (fun a => P.beam (i a) (j a) (ζ a) (u a) (x a) (y a) (z a) (p a)) := by
  refine NearlyInternalOn.spaceIntegral ?_ ⟨1, fun _ _ _ hh => by
    dsimp only
    exact P.pixel_cut _ hh⟩
  exact (P.ni_pixel (hi.after NearlyInternalOn.id.fst)
    (hj.after NearlyInternalOn.id.fst) (fun _ => hr _)
    (hv.after NearlyInternalOn.id.fst) (hu.after NearlyInternalOn.id.fst)
      (hx.after NearlyInternalOn.id.fst)
    (hy.after NearlyInternalOn.id.fst) (hz.after NearlyInternalOn.id.fst)
      (hp.after NearlyInternalOn.id.fst)
    NearlyInternalOn.id.snd).mono (subset_univ _)

lemma ni_spread :
    NearlyInternal (fun a => P.spread (i a) (j a) (ζ a) (u a) (p a)) := by
  have hd : NearlyInternal (fun a => P.delta (i a) (j a)) :=
    Lens.ni_subcell hj ((g.o.ni_ins g.valid.ni).after (hi.prod (.const g.a)))
      (fun a _ => g.fitDepth (i a)) (fun a _ => ((hr a).fits.d_pos g.good.profile).ne')
      (.const _)
  exact P.ni_beam hi hj hr hv hu (hv.add hd) (hu.add ((g.stretchNI.after hi).mul hd))
    (hv.add hd) hp

end

namespace Ready
variable {P}
include ready

lemma ni (ζ u x y z p) : NearlyInternal (P.pixel i j ζ u x y z p) :=
  P.ni_pixel (.const _) (.const _) (fun _ => ready) (.const _) (.const _)
    (.const _) (.const _) (.const _) (.const _) .id

lemma bound (ζ u x y z p) : ‖P.beam i j ζ u x y z p‖ ≤ s.A := by
  simpa only [beam, one_pow, one_mul] using
    norm_spaceIntegral_le (ready.ni ζ u x y z p) zero_le_one P.pixel_cut
      (fun _ => P.pixel_bound ..)

lemma disc_kernel (ζ u) {δ} (hδ : ‖δ‖ * g.C ≤ 1) {y h : 𝓡 → AsymptoticVector2}
    (hy : BDisc (fun t => y t - y 0) 1) (hh : BDisc (fun t => h t - h 0) 1) :
    BDisc (fun t => P.K i j (ζ + t * δ) u (y t) (h t)) 1 :=
  g.good.kernel_plot (g.fit _) (Visit.slide_const (g.angle _) g.good.backdrop.pos.le)
    (g.μ i) P.bro P.obs P.src ready.absolute (fun _ _ => g.ni_offset ..)
    (by rw [g.depth]; exact g.offset_disc i ζ u hδ)
    hy hh ((BDisc.const _).weaken P.norm_tau)

lemma disc_xy (ζ u x y z p a b c)
    (ha : ‖a‖ * g.C ≤ 1) (hb : ‖b‖ * g.C ≤ 1) (hc : ‖c‖ * g.Freq ≤ 1) :
    BDisc (fun t => P.beam i j (ζ + t * a) u (x + t * b) (y + t * c) z p) s.A := by
  have pix h : BDisc (fun t => P.pixel i j (ζ + t * a) u (x + t * b) (y + t * c) z p h) s.A := by
    refine (Disc.mulVec ?_ (Disc.sub ?_ (Disc.const _))).bdisc (fun _ _ => P.pixel_bound ..)
    · refine (ready.disc_kernel ζ u ha ?_ ?_).disc
      all_goals exact (BDisc.const _).weaken (by simp)
    · simp only [← add_assoc]
      exact s.line _ _ _ _ _ _ _ hb hc
  simpa only [beam, one_pow, one_mul] using BDisc.spaceIntegral zero_le_one pix
    (fun _ _ => ready.ni ..) (fun _ _ => P.pixel_cut)

lemma disc_x (ζ u x y z p) {δ} (hδ : ‖δ‖ * g.C ≤ 1) :
    BDisc (fun t => P.beam i j ζ u (x + t * δ) y z p) s.A := by
  simpa using ready.disc_xy ζ u x y z p 0 δ 0 (by simp) hδ (by simp)

lemma disc_y (ζ u x y z p) {δ} (hδ : ‖δ‖ * g.Freq ≤ 1) :
    BDisc (fun t => P.beam i j ζ u x (y + t * δ) z p) s.A := by
  simpa using ready.disc_xy ζ u x y z p 0 0 δ (by simp) (by simp) hδ

end Ready

def kernel (P : Port s) (i : I) (j : Lens) (ζ u : 𝓡)
    (k l : Fin 3) (q : AsymptoticVector2 × AsymptoticVector2) :=
  P.K i j ζ u q.1 q.2 k l

def compensate (P : Port s) (i : I) (p : AsymptoticVector3) :=
  if P.sub0 then s.hat P.src i P.θ P.φ p else 0

namespace Ready
variable {P}
include ready

lemma window (ζ u k l) : Window (P.kernel i j ζ u k l) 1 := by
  constructor
  · exact (P.ni_kernel (.const _) (.const _) (fun _ => ready) (.const _) (.const _)
      NearlyInternalOn.id.fst NearlyInternalOn.id.snd).entry k l
  · intro q _ v hv
    have line (y d : AsymptoticVector2) (hd : ‖d‖ ≤ 1) :
        BDisc (fun t : 𝓡 => y + t • d - (y + (0 : 𝓡) • d)) 1 := by
      simp only [zero_smul, add_zero, add_sub_cancel_left]
      exact (BDisc.id.smul (BDisc.const _)).weaken (by simpa)
    have h := ready.disc_kernel ζ u (δ := 0) (by simp)
      (line q.1 v.1 ((norm_fst_le _).trans hv)) (line q.2 v.2 ((norm_snd_le _).trans hv))
    simp only [mul_zero, add_zero] at h
    refine (h.disc.entry k l).bdisc fun _ ht => ?_
    exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans (h.norm_le ht)
  · intro y h hh
    rw [kernel, K, g.good.kernel_cut hh]
    rfl

omit ready in
lemma ni_component (θ φ l) :
    NearlyInternal (fun q => s.hat P.src i θ φ q l) :=
  (s.ni _ (.const _) (.const _) (.const _) .id).apply l

/-- Row by row, this is a combination of horizontal averages. -/
lemma rows (ζ u x y z p k) :
    P.beam i j ζ u x y z p k = ∑ l,
      (hAvg j.r z (P.kernel i j ζ u k l)
        (fun q => s.hat P.src i (P.θ + x) (P.φ + y) q l) p -
      P.compensate i p l * hAvg j.r 0 (P.kernel i j ζ u k l) (fun _ => 1) p) := by
  let a l h := P.kernel i j ζ u k l (hor p, h)
  let b l h := a l h * s.hat P.src i (P.θ + x) (P.φ + y) (p + mk3 (j.r • h) z) l
  let c l h := P.compensate i p l • (a l h * 1)
  have ha l : Spaceable (fun h => a l h * 1) :=
    (ready.window ζ u k l).space (.const _) j.r 0 p
  have hb l : Spaceable (b l) :=
    (ready.window ζ u k l).space (ni_component ..) j.r z p
  have hc l : Spaceable (c l) := (ha l).smul_left (.const _)
  have pix : Spaceable (P.pixel i j ζ u x y z p) :=
    ⟨ready.ni .., 1, P.pixel_cut⟩
  refine (spaceIntegral_map pix (L := ContinuousLinearMap.proj k)
    (NearlyInternalOn.eval k)).symm.trans ?_
  refine Eq.trans ?_ ((spaceIntegral_sum (s := Finset.univ)
    (fun l _ => (hb l).sub (hc l))).trans ?_)
  · refine congrArg spaceIntegral (funext fun h => ?_)
    change P.pixel _ _ _ _ _ _ _ _ _ _ = _
    unfold pixel Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.sub_apply, mul_sub]
    simp only [c, mul_one]
    exact congrArg _ (mul_comm _ (P.compensate i p l))
  · refine Finset.sum_congr rfl fun l _ => ?_
    exact (spaceIntegral_sub (hb l) (hc l)).trans (congrArg _ (spaceIntegral_smul (ha l) _))

/-- A row piece has analytic width at least the horizontal averaging
radius. In particular, for a unit-radius crossing it even lands in the
destination thread. -/
lemma row (ζ u x y k l) {z} (hz : ‖z‖ ≤ ‖j.r‖) :
    let f := fun p => s.hat P.src i (P.θ + x) (P.φ + y) p l
    let F := hAvg j.r z (P.kernel i j ζ u k l) f
    (g.T P.obs).has F ∧ DiscMap 𝓡 univ {v | ‖v‖ ≤ ‖j.r‖} F (1 * s.A) := by
  intro f F
  have hf : NearlyInternal f := ni_component ..
  have W := ready.window ζ u k l
  obtain ⟨has, disc⟩ := (g.T P.src).average hf
    (fun p => (norm_le_pi_norm (s.hat _ _ _ _ p) l).trans (s.bound ..))
    (s.thread ..) ready.ne ready.fits.r_le hz W
  refine ⟨?_, disc⟩
  by_cases h : P.obs = P.src
  · rw [h]
    exact has
  · have full : ‖j.r‖ = 1 := by rw [(ready.cross h).2, norm_one]
    rw [full] at disc
    exact (g.T P.obs).of_slow ⟨W.ni_avg hf .., _, disc⟩

lemma thread (ζ u x y) {z} (hz : ‖z‖ ≤ ‖j.r‖) :
    (g.T P.obs).shade.vfit (P.beam i j ζ u x y z) 0 := by
  let T := g.T P.obs
  intro k
  simp only [ready.rows]
  refine T.shade.sum fun l _ =>
    T.shade.sub (ready.row ζ u x y k l hz).1 (T.shade.mul0 ?_ ?_)
  · by_cases h : P.sub0 = true
    · have same : P.obs = P.src := by
        by_contra ne
        rw [(ready.cross ne).1] at h
        contradiction
      simp only [T, same, compensate, h, ↓reduceIte]
      exact s.thread _ _ _ _ _
    · simp only [compensate, ite_eq_right h]
      exact T.shade.zero _
  · have W := ready.window ζ u k l
    exact (T.average (.const 1) (fun _ => le_rfl) (T.shade.const 1)
      ready.ne ready.fits.r_le (by simp) W).1

/-- Moving z is just a vertical translation for the uncompensated
part, with known width. -/
lemma disc_z (ζ u x y z) {δ} (hδ : ‖δ‖ ≤ ‖j.r‖) (p) :
    BDisc (fun t => P.beam i j ζ u x y (z + t * δ) p) s.A := by
  refine Disc.bdisc (Disc.pi fun k => ?_) (fun _ _ => ready.bound ..)
  simp only [ready.rows]
  refine Disc.sum _ fun l _ => Disc.sub ?_ (Disc.const _)
  have hv : ‖mk3 0 δ‖ ≤ ‖j.r‖ := by simpa using hδ
  have d := (ready.row ζ u x y k l (z := 0) (by simp)).2 (mem_univ (p + mk3 0 z)) hv
  refine d.disc.congr (fun t _ => ?_)
  unfold hAvg
  simp only [← mk3_smul, smul_zero, map_add, hor_mk3, add_zero, add_assoc, ← mk3_add, zero_add]

/-- Combine the separate discs when actually moving the shallow
grid shift. This is for the case when b, lens depth, is deep: then
radius r is 1. This estimate is what makes decimation exact. -/
lemma spread_disc (wide : j.r = 1) (p ζ u)
    {δ} (hδ : ‖δ‖ * g.C ≤ 1) :
    BDisc (fun t => P.spread i j (ζ + t * δ) u p) s.A := by
  let X := ζ + P.delta i j
  let Y := u + g.D i * P.delta i j
  let F (a b) := P.beam i j (ζ + a * δ) u (X + a * δ) Y (X + b * δ) p
  have d1 (b) : BDisc (fun a => F a b) s.A := by
    simpa [F] using ready.disc_xy ζ u X Y (X + b * δ) p δ δ 0 hδ hδ (by simp)
  have nd : ‖δ‖ ≤ ‖j.r‖ := by
    rw [wide, norm_one]
    exact (le_mul_of_one_le_right (norm_nonneg _) (g.s.norm_len_ge g.fitStart)).trans hδ
  refine (BDisc.diag (fun b _ => d1 b)
    (fun _ _ => ready.disc_z _ _ _ _ _ nd _)).congr fun t _ => ?_
  rw [spread, add_right_comm ζ (t * δ) (P.delta i j)]

lemma ray_thread {ζ} (hz : ‖ζ‖ ≤ ‖j.r‖) :
    (g.T P.obs).shade.vfit (fun p =>
      g.M.ray (g.μ i) (g.visit (g.undo i P.θ P.φ p)) P.bro P.obs P.src P.sub0 j
        (s.f (g.undo i P.θ P.φ p) P.src) p P.τ ζ) 0 := by
  simp only [ready.ray _ _ (g.D i * ζ) (by rw [sub_self]; exact cInt.zero_mem), spread]
  exact ready.thread _ _ _ _ (um_add hz ready.norm_delta)

end Ready

/-- Rate semantics for beam at fixed parameters. -/
lemma beam_spec {b r d} (ready : ∀ i, P.Ready i (lens g.o b r d i))
    (ζ u x y z p) :
    g.S.vfit (fun i => P.beam i (lens g.o b r d i) ζ u x y z p) s.w := by
  refine g.S.vspace (fun h => ?_) ?_ (fun _ _ => P.pixel_bound ..)
    ⟨1, fun _ _ _ hh => by
      dsimp only [Function.uncurry]
      exact P.pixel_cut _ hh⟩
  · refine g.S.vmul ((g.samples P.θ P.φ).kernel P.bro P.obs P.src
      (fun i => (ready i).absolute) (fun _ => rfl) (g.offset_fixed ζ u)
      _ _ (abs_span g.good P.mem)) ?_
    simp only [lens, Lens.r]
    exact g.S.vsub (s.spec _ _ _ _) (s.spec _ _ _ _) _
  · have ni := ni_lens g.valid.ni b r d
    exact P.ni_pixel NearlyInternalOn.id.fst (ni.after NearlyInternalOn.id.fst) (fun _ => ready _)
      (.const _) (.const _) (.const _) (.const _) (.const _) (.const _) NearlyInternalOn.id.snd

end Port

lemma node_norm {n k : Hyper ℕ} (hn : n.Poly) (hk : k ∈ n.range) :
    ‖k.colNat / n.colNat‖ ≤ 1 := by
  have hk := (Hyper.mem_range.mp hk).le
  have nz := (hn.mono hk).colNat_nonneg
  simpa only [norm_one] using norm_mono (div_nonneg nz hn.colNat_nonneg)
    (div_le_one_of_le₀ (hn.colNat_mono hk) hn.colNat_nonneg)

lemma grid_norm {j : Lens} {prof bro a} (hj : j.Fits prof bro a)
    {s : Single} (ha : s.fits a) {k} (hk : k ∈ (s.m.ipow j.b).range) :
    ‖k.colNat / s.len j.b‖ ≤ ‖j.r‖ := by
  rcases (show 0 ≤ j.b from zero_le).eq_or_lt with eq | lt
  · rw [← eq, Asymptotic.Hyper.ipow_zero, Hyper.mem_range, ← zero_add 1, Hyper.lt_hsucc_iff] at hk
    simp [hk.antisymm zero_le]
  · rw [hj.far lt, norm_one]
    exact node_norm (hj.fit ha) hk

lemma Signal.project_thread
    (s : Signal g) {stride} (hs : g.M.Steps stride) (i θ φ obs) :
    (g.T obs).shade.vfit (fun p =>
      g.M.project stride (g.μ i) (g.visit (g.undo i θ φ p))
        (s.f (g.undo i θ φ p)) obs p) 0 := by
  refine (s.scan_thread i θ φ obs).fixed_project hs (g.undo_depth i θ φ)
    (fun _ => (g.T obs).shade.const _) ?_
  intro bro src sub0 j access τ ht k hk
  let P : Port s := ⟨θ, φ, obs, bro, src, sub0, τ, ht⟩
  have ready : P.Ready i j := by
    have h := access 0
    rw [g.undo_depth] at h
    exact h
  exact ready.ray_thread (grid_norm ready.fits (g.fitDepth i) hk)

end VorticityPreparation.LaunchDepth.Polar

end

end OAI.MathematicalPhysics.NavierStokes
