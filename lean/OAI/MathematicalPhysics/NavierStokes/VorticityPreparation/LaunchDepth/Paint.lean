module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Plant
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.KernelTruncationAndCalibration
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Shade
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ToolsForCancellationOfAlias
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Pair sparsity from shells

Show that inverse distance of two normalized material points fits the sparse
shade. All twist angles are genuine sightings. Use that the low-removed
Newton Hessian can be synthesized, a shell at a time, from memory samples.
For two distinct points finitely many (hyperfinite) shells suffice,
uniformly across all twists.

This anticipates the metric issue in the opened solver: over the very long
dissimilar scales in the coils, simply having positions in a filtered algebra
does not mean we can put displacement into a denominator. The pointwise
shell decomposition lets us capitalize on the work already done for Leray.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth

open Set Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

open scoped Asymptotic.Hyper

/-! ## Portrait

The algebraic scene memory also gives absolute positions. These bodies fit
with sparse notch frequency by design. Here we establish reusable tools for
positions (and for building pair data).

In particular, even synthetic visit angles are always those of a genuine
configuration for our purpose: realize modulo full turns.
-/

@[expose] public section

namespace Memory

open Geo

/-- Realize NI angle families by actual turns, modulo full turns. -/
theorem liftAngles {f : Hyper ℕ → 𝓡} (ni : NearlyInternal f) :
    ∃ σ : Hyper (ℕ → Ang), ∀ t : Hyper ℕ, Asymptotic.Hyper.colAng (σ t) - f t ∈ cInt := by
  obtain ⟨F, h⟩ := ni
  let g : Hyper (ℕ → ℝ) := Hyper.mk F
  let σ := ⌜fun i => (↧g i : Ang)⌝
  refine ⟨σ, fun t => ?_⟩
  have rep : (g t).ProjectsTo (f t) := by
    conv_lhs => rw [← t.mk_seq]
    exact Hyper.projectsTo_mk.mpr (h trivial t.mk_seq)
  have e : σ t = ⌜(↧(g t) : Ang)⌝ := by transfer i; rfl
  rw [← rep.col, e]
  exact Asymptotic.Hyper.colAng_mk _ rep.moderate

theorem realizeVisit (s : Single) {v : Visit} (ni : NearlyInternal v.angle) :
    ∃ l θ, v.Sighting s l θ 0 := by
  obtain ⟨σ, h⟩ := liftAngles ni
  let l := ⌜(List.range ↧v.depth).map ↧σ⌝
  refine ⟨l, v.angle l.length, ?_, ?_, by simp⟩
  · transfer i
    simp
  · intro t ht
    have get : l.get t = σ t := by
      transfer i [ht]
      simp at ht
      simp [ht]
    rw [mul_zero, add_zero, get, ← neg_sub]
    exact cInt.neg_mem (h t)

theorem safe : strip (3 / 4) ⊆ strip edge :=
  tube_mono (by unfold edge; tiny_linarith)

structure Shot (M : Memory) (v : Visit) : Prop where
  fit : M.s.fits v.depth
  ni : NearlyInternal v.angle
  good : M.Good
  law : M.s.Law

variable {M : Memory} {v w : Visit}

theorem portrait_ni {I : Type} {I₀} [Model I I₀] {S : Set I} {v : I → Visit}
    (good : M.Good) (fam : Visit.Family v S) (fit : ∀ i ∈ S, M.s.fits (v i).depth) (b p) :
    NearlyInternalOn (fun i => M.portrait (v i) b p) S := by
  have fam' := fam.family_atZ fit (.const (p 2))
  have m := mark_ni good (.const Mask.clear) fam' fit (.const (hor p))
  exact (good.backdrop.ni b).after
    (fam'.time.prod (NearlyInternalOn.mk3 m (angle_ni fam')))

namespace Shot
variable (h : M.Shot v)
include h

theorem congr (eq : v.Same Mask.clear w) (b p) :
    M.portrait v b p = M.portrait w b p := by
  have e := eq.same_atZ h.fit (z := p 2) (z' := p 2) (by simp)
  have r := e.angle _ le_rfl (.inl rfl)
  nth_rw 2 [e.depth] at r
  unfold portrait position
  rw [mark_congr e h.fit, e.time]
  refine Eq.trans ?_ (h.good.backdrop.periodic b _ _ r _)
  rw [shift, ← mk3_add_height, add_sub_cancel]

theorem portrait_cam {l θ} (see : v.Sighting M.s l θ 0)
    {p} (hp : p ∈ strip edge) (b) :
    M.portrait v b p = cam M.s M.b l θ v.time b p := by
  have e := h.good.sight_eq see h.fit hp (M.s.size v.depth)⁻¹ b
  rw [Backdrop.sight, Backdrop.Y, ← see.depth, shift_zero] at e
  dsimp only at e
  rw [inv_mul_cancel₀ (M.s.size_pos h.fit).ne', one_smul, one_smul] at e
  exact e.symm

theorem bound (b p) : ‖M.portrait v b p‖ ≤ 1 :=
  ψ_bound h.good.backdrop _ _ _

theorem repeats {p q} (hp : p ∈ strip edge) (same : Same p q) (b) :
    M.portrait v b p = M.portrait v b q := by
  obtain ⟨l, θ, s⟩ := realizeVisit M.s h.ni
  obtain ⟨n, hn, rfl⟩ := same
  rw [h.portrait_cam s hp, h.portrait_cam s (shift_mem_strip n hp)]
  exact (Geo.repeats h.good.backdrop (s.depth ▸ h.fit) _ _ _ n hn _).symm

/-- If portraits are close then the labels were close. -/
theorem sharp {i j p q} (hp : p ∈ strip edge) (hq : q ∈ strip edge)
    (hz : |q 2 - p 2| ≤ 1 / 2)
    (hx : ‖M.portrait v j q - M.portrait v i p‖ < ‖M.s.wid v.depth‖) :
    i = j ∧ max (‖M.s.wid v.depth‖ * ‖q - p‖) (‖M.s.len v.depth‖ * ‖q 2 - p 2‖) =
      ‖M.portrait v j q - M.portrait v i p‖ := by
  obtain ⟨l, θ, s⟩ := realizeVisit M.s h.ni
  rw [h.portrait_cam s hp, h.portrait_cam s hq, s.depth] at hx ⊢
  exact Geo.sharp h.law h.good.backdrop (s.depth ▸ h.fit) hp hq hz hx

end Shot

structure Twist (M : Memory) (sh : Shade 𝓡) where
  v : Visit
  shot : M.Shot v
  l : Hyper ℕ
  r : Hyper ℕ
  fr : M.s.fits r
  sparse : M.Sparse sh

namespace Twist
variable {sh : Shade 𝓡} (w : M.Twist sh)

def twist (z : 𝓡) := w.v.turn (M.s.ripple w.l w.r z)
abbrev depth := w.v.depth

theorem family : Visit.Family w.twist univ :=
  (Visit.Family.const w.shot.ni).turn
    (M.s.niOn_ripple (.const _) (.const _)
      (fun _ _ => w.fr) NearlyInternalOn.id.fst NearlyInternalOn.id.snd)

theorem valid (z) : M.Shot (w.twist z) :=
  { w.shot with ni := w.family.angle_at (mem_univ z) }

def pic (b p) (z : 𝓡) := M.portrait (w.twist z) b p

theorem ni (b p) : NearlyInternal (w.pic b p) :=
  portrait_ni w.shot.good w.family (fun _ _ => w.shot.fit) b p

/-- Periodicity in the twist. -/
theorem periodic (b p z) {n} (hn : n ∈ cInt) : w.pic b p (z + n) = w.pic b p z :=
  (w.valid _).congr (w.v.turn_same Mask.clear (fun t _ => by
    rw [M.s.ripple_add, Pi.add_apply, add_sub_cancel_left]
    exact M.s.ripple_int w.fr w.l hn t)) b p

theorem samples (t) :
    M.Samples sh (fun _ => Mask.clear) (fun z => (w.twist z).atZ M.s t) := by
  simp only [twist, Visit.turn_atZ]
  exact w.sparse.samples _ (v := w.v.atZ M.s t) w.shot.fit
    (Visit.ni_atZ w.shot.ni w.shot.fit t) _ w.fr

/-- Position fits in the same sparse shade. -/
theorem fit_pic (b p i) : sh.fit (fun z => w.pic b p z i) 0 :=
  (w.samples (p 2)).pos b (hor p) i

end Twist
end Memory
end

/-! ## Inverse distance -/

open Function Filter
open scoped Topology

namespace Trunc
variable {x : AsymptoticVector3} {r : 𝓡}

theorem radial (hx : x ≠ 0) : dirDerivWithin univ x N x = -N x := by
  have hn := regularAt_clen hx
  have hc := (clen_pos.mpr hx).ne'
  unfold N
  rw [(hn.inv hc).cdr.dirDerivWithin_const_mul, hn.cdr.dirDerivWithin_inv hc, dirDerivWithin_clen hx,
    ← sq_clen, div_right_comm, div_self (pow_ne_zero 2 hc), one_div, mul_neg]

/-- Contract the Hessian against the displacement twice. -/
theorem contract (hr : 0 < r) (hx : r < clen x) :
    (2 * c)⁻¹ * (x ⬝ᵥ ((K r x)ᵀ *ᵥ x)) = (clen x)⁻¹ := by
  have hne := clen_pos.mp (hr.trans hx)
  have g : RegularAt N x :=
    (RegularAt.const _).mul ((regularAt_clen hne).inv (hr.trans hx).ne')
  have eq : (K r x)ᵀ *ᵥ x = dirDerivWithin univ x (cgrad univ N) x := by
    funext j
    rw [← g.cgrad.cdr.dirDerivWithin_apply, ← cgrad_dotProduct]
    exact congrArg (· ⬝ᵥ x) (funext fun i =>
      cds_congr_nhds (outer hr hx) [asymptoticUnitVec i, asymptoticUnitVec j])
  have h : dirDerivWithin univ x (fun y => y ⬝ᵥ cgrad univ N y) x =
      dirDerivWithin univ x (fun y => -N y) x :=
    cds_congr_nhds ((eventually_ne_nhds hne).mono fun y hy =>
      (dotProduct_cgrad _ _ _ _).trans (radial hy)) [x]
  rw [RegularAt.id.dirDerivWithin_dotProduct g.cgrad, dirDerivWithin_id_univ, dotProduct_cgrad,
      g.cdr.dirDerivWithin_neg, radial hne, neg_neg] at h
  have cn : (c : 𝓡) ≠ 0 :=
    (norm_pos_iff.mp (by rw [c, norm_fixed (by positivity)]; exact one_pos))
  have ne := mul_ne_zero two_ne_zero cn
  rw [inv_mul_eq_iff_eq_mul₀ ne, mul_assoc, eq, ← N, two_mul]
  exact neg_add_eq_iff_eq_add.mp h

theorem K_joint (i j) :
    NearlyInternalOn (fun x => K x.1 x.2 i j) (Ioi 0 ×ˢ univ) := by
  simp only [K, Matrix.of_apply]
  have n : NearlyInternalOn (fun x : 𝓡 × AsymptoticVector3 => (x.1 / 2, x.2)) (Ioi 0 ×ˢ univ) :=
    (NearlyInternalOn.id.fst.div (.const _) (fun _ _ => two_ne_zero)).prod NearlyInternalOn.id.snd
  have h := (NearlyInternal.regularOn_cds_cFar [asymptoticUnitVec i, asymptoticUnitVec j]).ni.comp n
    (fun _ h => ⟨half_pos h.1, trivial⟩)
  exact h

end Trunc

/-- Telescoping across a possibly nonstandard number of shells. -/
theorem Shade.telescope (s : Shade 𝓡) {f : 𝓡 → Hyper ℕ → 𝓡} {n : Hyper ℕ}
    (hn : n.Poly) (ni : NearlyInternalOn (uncurry f) (univ ×ˢ Iic n))
    (per : Periodic f 1)
    (inc : ∀ i < n, s.fit (fun z => f z (i + 1) - f z i) 0)
    (start : s.fit (fun z => f z 0) 0) :
    s.fit (fun z => f z n) 0 := by
  let g z i := f z (i + 1) - f z i
  have joint : NearlyInternalOn (uncurry g) (univ ×ˢ Iio n) := by
    have a : NearlyInternal (fun i : Hyper ℕ => i + 1) := by ni_hyper
    exact (ni.comp (NearlyInternalOn.id.fst.prod (a.after NearlyInternalOn.id.snd)) (fun _ h =>
      ⟨h.1, Hyper.hsucc_le h.2⟩)).sub
      (ni.mono (prod_mono Subset.rfl Iio_subset_Iic_self))
  have k : KSet (Icc (0 : 𝓡) (0 + 1) ×ˢ Iio n) := kSet_Icc.prod (Hyper.kSet_Iio _)
  obtain ⟨B, -, hB⟩ := k.exists_bound (joint.mono (prod_mono (subset_univ _) Subset.rfl))
  have bound z i (hi : i < n) : ‖g z i‖ ≤ B := by
    have h : NearlyInternal (fun z => g z i) :=
      joint.comp (NearlyInternalOn.id.prod (.const i)) (fun _ _ => ⟨trivial, hi⟩)
    obtain ⟨y, hy, eq⟩ := exists_Ico_period h (fun z => by simp only [g, per z]) one_pos 0 z
    rw [eq]
    exact hB (y, i) ⟨Ico_subset_Icc_self hy, hi⟩
  refine s.congr (s.add (s.hsum_range (f := g) hn inc joint bound) start) fun z => ?_
  have fz : NearlyInternalOn (f z) (Iic n) :=
    ni.comp ((NearlyInternalOn.const z).prod .id) (fun _ hi => ⟨trivial, hi⟩)
  rw [show _ = _ from Hyper.sum_range_sub hn fz, sub_add_cancel]

theorem Lens.RealFit.cover {j : Lens} {P : Profile} {bro a} {s : Single}
    (hj : j.RealFit P bro a) (hp : P.Good) (fit : s.fits a) (p q : AsymptoticVector3) :
    ∃ z τ h, s.len j.b * z ∈ cInt ∧ |τ| ≤ j.half s a ∧
      q = j.source s a p z τ h := by
  let t := (q - p) 2
  obtain ⟨k, hk, le⟩ := exists_nearest_cInt (s.len j.b * t)
  let z := k / s.len j.b
  have e : s.len j.b * z = k :=
    mul_div_cancel₀ _ (s.len_pos (fit.mono hj.le)).ne'
  let τ := (t - z) / (j.rho s a * (s.len a)⁻¹)
  have b : j.subcell s a τ = t - z :=
    mul_div_cancel₀ _ (mul_pos (hj.rho_pos hp fit) (inv_pos.mpr (s.len_pos fit))).ne'
  refine ⟨z, τ, j.r⁻¹ • hor (q - p), e.symm ▸ hk, (hj.cell hp fit τ).mp ?_, ?_⟩
  · rwa [b, mul_sub, e]
  · rw [Lens.source, b, add_sub_cancel, smul_inv_smul₀ hj.pos.ne', mk3_hor, add_sub_cancel]

namespace Memory

open Photo LaunchDepth.Trunc Geo

structure Pair (M : Memory) (sh : Shade 𝓡) extends Twist M sh where
  act : M.Actual
  obs : Bool
  src : Bool
  p : AsymptoticVector3
  q : AsymptoticVector3
  hp : p ∈ strip (3 / 4)
  hq : q ∈ strip (3 / 4)

variable {M : Memory} {sh : Shade 𝓡}

namespace Pair
variable (w : Pair M sh)

def x (z) := w.pic w.obs w.p z - w.pic w.src w.q z

def film (z : 𝓡) : M.Photo :=
  let h := realizeVisit M.s (w.valid z).ni
  ⟨w.act.toCalibration, w.twist z, _, _, 0,
    (M.s.size w.depth)⁻¹, inv_pos.mpr (M.s.size_pos w.shot.fit),
    by rw [norm_inv, M.s.norm_size w.shot.fit, inv_one],
    w.shot.fit, (w.valid z).ni, h.choose_spec.choose_spec⟩

abbrev ref := w.film 0

theorem aperture : Photo.aperture w.q = 1 :=
  aperture_one (tube_mono (by tiny_linarith) w.hq)

theorem obs_mem : w.p ∈ tube (17 / 20) :=
  tube_mono (by tiny_linarith) w.hp

theorem sparse_x (i) : sh.fit (fun z => w.x z i) 0 :=
  sh.sub (w.fit_pic ..) (w.fit_pic ..)

theorem periodic : Periodic w.x 1 := by
  intro z
  rw [x, x, Twist.periodic _ _ _ _ cInt.one_mem, Twist.periodic _ _ _ _ cInt.one_mem]

theorem ni : NearlyInternal w.x := (w.toTwist.ni ..).sub (w.toTwist.ni ..)

theorem physical_x (z) : w.x z = (w.film z).Y w.obs w.p - (w.film z).Y w.src w.q := by
  have e : (w.film z).H = 1 :=
    inv_mul_cancel₀ (M.s.size_pos w.shot.fit).ne'
  have ep {p} (hp : p ∈ strip edge) (b) : w.pic b p z = (w.film z).Y b p := by
    rw [(w.film z).Y_eq, e, one_smul, Y₀, show (w.film z).δ = 0 from rfl, shift_zero]
    exact (w.valid z).portrait_cam (w.film z).see hp _
  exact congrArg₂ _ (ep (safe w.hp) _) (ep (safe w.hq) _)

theorem eq_of_zero {z} (h : w.x z = 0) (z') : w.x z' = 0 := by
  rw [w.physical_x, sub_eq_zero] at h
  obtain ⟨e, s⟩ := (w.film z).inj (into (safe w.hp)) (into (safe w.hq)) h
  rw [x, e, sub_eq_zero]
  exact (w.valid z').repeats (safe w.hp) s _

-- These are definitionally equal; pass through an independent expression
-- so as not to invite costly comparison between two instances of film.
lemma depth_eq (z) : (w.film z).a = w.depth := rfl

lemma depth_fixed (z) : (w.film z).a = w.ref.a :=
  (w.depth_eq z).trans (w.depth_eq 0).symm

lemma rad_eq (z j) : (w.film z).rad j =
    ((M.s.size w.depth)⁻¹ * M.s.size w.depth) * j.rho M.s w.depth := rfl

lemma rad_fixed (z j) : (w.film z).rad j = w.ref.rad j :=
  (w.rad_eq z j).trans (w.rad_eq 0 j).symm

lemma annular_fixed (z bro j) : (w.film z).annular bro j = w.ref.annular bro j :=
  congrArg (fun r => ann r (r * M.ratio bro)) (w.rad_fixed z j)

theorem shell {bro} {j : Lens} (hj : j.RealFit M.P bro w.depth) (i k) :
    sh.fit (fun z => w.ref.annular bro j (w.x z) i k) 0 := by
  obtain ⟨a, τ, h, ha, ht, he⟩ := hj.cover w.ref.prop w.shot.fit w.p w.q
  let F z := (w.film z).physical bro w.obs w.src j w.p w.q
  have e z : F z = w.ref.annular bro j (w.x z) := by
    rw [w.physical_x]
    simp only [F, Photo.physical, w.aperture, one_smul, w.annular_fixed z]
  simp only [← e]
  by_cases hz : ∀ z, F z = 0
  · simp only [hz, Matrix.zero_apply]
    exact sh.zero 0
  obtain ⟨z, ne⟩ := not_forall.mp hz
  obtain ⟨ho, t, _⟩ := (w.film z).physical_restrict hj w.obs_mem ha ht he ne
  let G z := (w.film z).echoK bro w.obs w.src j w.p a τ h
  have n : NearlyInternal (Lens.gridPhase M.s w.depth a) :=
    Lens.ni_gridPhase (.const _) (fun _ _ => w.shot.fit) (.const _) .id
  have s : sh.fit (fun z => G z i k) 0 :=
    (w.samples (w.p 2)).kernel bro w.obs w.src (fun _ => hj.toFits) n (hor w.p) h t i k
  refine sh.congr (sh.const_mul ((w.ref.rad j) ^ 3)⁻¹ s) fun y => ?_
  have eq : w.ref.rad j ^ 3 • F y = G y := by
    rw [← w.rad_fixed y]
    exact (w.film y).physical_eq hj w.obs_mem ha ht he w.act ho
  rw [← eq, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀
    (pow_ne_zero 3 (w.ref.rad_pos hj).ne')]

theorem broad (i k) :
    sh.fit (fun z => K (w.ref.stage 0) (w.x z) i k) 0 := by
  have j := Lens.real_broad M.P w.ref.a
  refine sh.congr (w.shell j i k) fun z => ?_
  rw [annular, ann, w.ref.stage_broad, inner_K (w.ref.rad_pos j), sub_zero]
  rw [w.physical_x, ← w.depth_fixed z, ← w.rad_fixed z]
  exact (w.film z).diam_broad ..

theorem lens {n} (hn : M.s.fits n) :
    ∃ j : Lens, j.RealFit M.P false w.ref.a ∧ w.ref.rad j = w.ref.stage n := by
  rcases le_total n w.ref.a with h | h
  · exact ⟨_, Lens.real_far w.ref.prop (tsub_le_self (b := n)),
      (w.ref.stage_far _).trans (by rw [tsub_tsub_cancel_of_le h])⟩
  · exact ⟨_, Lens.real_near w.ref.good (hn.sub w.ref.a) _,
      (w.ref.stage_near (n - w.ref.a)).trans (by rw [add_tsub_cancel_of_le h])⟩

theorem stage {n} (hn : M.s.fits n) (i k) :
    sh.fit (fun z => K (w.ref.stage n) (w.x z) i k) 0 := by
  let f z a := K (w.ref.stage a) (w.x z) i k
  have per : Periodic f 1 := fun z => funext fun a => by simp only [f, w.periodic z]
  refine sh.telescope hn.small.poly ?_ per ?_ (w.broad i k)
  · have ni : NearlyInternalOn (fun p : 𝓡 × Hyper ℕ => w.ref.stage p.2) (univ ×ˢ Iic n) :=
      w.ref.stage_ni.after NearlyInternalOn.id.snd
    have hz := (K_joint i k).comp (ni.prod (w.ni.after NearlyInternalOn.id.fst))
      (fun _ h => ⟨w.ref.stage_pos (hn.mono h.2), trivial⟩)
    exact hz
  · intro a ha
    obtain ⟨j, hj, e⟩ := w.lens (hn.mono ha.le)
    refine sh.congr (w.shell hj i k) fun z => ?_
    rw [annular, e, w.ref.stage_succ]
    rfl

theorem small (hne : ∀ z, w.x z ≠ 0) :
    ∃ n, M.s.fits n ∧ ∀ z, w.ref.stage n < clen (w.x z) := by
  obtain ⟨y, _, h⟩ := kSet_Icc.exists_isMinOn (nonempty_Icc.mpr
    (show (0 : 𝓡) ≤ 0 + 1 by simp)) (w.ni.clen.mono (subset_univ _))
  obtain ⟨d, hs⟩ := M.exists_steps
  obtain ⟨n, lt⟩ := ((w.ref.radii hs).eventually (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (clen_pos.mpr (hne y))))).exists
  refine ⟨_, w.ref.fit.add (hs.fits.add (hs.fits.natMul n)), fun z => lt.trans_le ?_⟩
  obtain ⟨u, hu, e⟩ := exists_Ico_period w.ni w.periodic one_pos 0 z
  rw [e]
  exact h (Ico_subset_Icc_self hu)

theorem sparse_length : sh.fit (fun z => (clen (w.x z))⁻¹) 0 := by
  by_cases h : ∃ z, w.x z = 0
  · obtain ⟨z, h⟩ := h
    simp only [w.eq_of_zero h]
    exact sh.const _
  obtain ⟨n, fit, lt⟩ := w.small (not_exists.mp h)
  suffices s : sh.fit (fun z => w.x z ⬝ᵥ
      ((K (w.ref.stage n) (w.x z))ᵀ *ᵥ w.x z)) 0 from
    sh.congr (sh.const_mul _ s) fun z =>
      contract (w.ref.stage_pos fit) (lt z)
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  exact sh.sum fun i _ => sh.mul0 (w.sparse_x i)
    (sh.sum fun k _ => sh.mul0 (w.stage fit k i) (w.sparse_x k))

end Pair

public theorem Actual.pair_sparse (act : M.Actual)
    (s : M.Sparse sh) :
    M.PairSparse sh :=
  fun {v} fit ni l {r} fr i j {a b} ha hb =>
    Pair.sparse_length (M := M)
      ⟨⟨v, ⟨fit, ni, act.good, act.law⟩, l, r, fr, s⟩, act, i, j, a, b, ha, hb⟩

end Memory
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
