module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNormal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFastJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK

/-!
# Overlap edges of laser expansions

`Face`: coincident WKB data over an overlap.
`Seen`: coincident *histories*, on a punctured parameter interval.

For use during the construction (Hl; [V].K7), we also specify the sources
at a putative next step over the overlap. We use the convention that the
source is the current *defect*, the equation ahead of the correction.
`Key.radar` recovers the sources from whichever sides' histories are used.
It consists of three parts:

* mean deleted-residual defect
* eikonal defect
* oscillatory deleted-residual defect

all at the order and log-value under consideration. We need these for
matching: on each side independently we can solve with sources agreeing
with `radar`, so if our solutions themselves agree on the relevant ray
sections, they'll agree over the whole overlap by uniqueness of transport.
Agreement on sections will be imposed by explicit messages passed between
cells (expansion regions).
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ SmoothBranching.Stab.Laser.Ray SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- A history is indexed by an ordinary signed frequency parameter. -/
abbrev Hist (R : Type*) := Hy (ℝ → R)

/-- Nonzero parameter values at or below the designated scale in magnitude. -/
def SmallB (a b : ℝ) : Prop := b ≠ 0 ∧ |b| ≤ a

lemma eventually_smallB {a : ℝ} (h : 0 < a) :
    ∀ᶠ b in 𝓝[≠] (0 : ℝ), SmallB a b := by
  have h' : ∀ᶠ b in 𝓝 (0 : ℝ), |b| < a :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [self_mem_nhdsWithin, h'.filter_mono nhdsWithin_le_nhds] with b hn hb
  exact ⟨hn, hb.le⟩

namespace Key

/-! ## Agreement -/

section

variable (K : Key) (i : Fin K.count) (T : ℝ)

/-- Coincidence on an overlap. -/
structure Face (u v : View) : Prop where
  mean : Set.EqOn u.1 v.1 (K.overlap i T)
  phase : Set.EqOn u.2.1 v.2.1 (K.aperture i T)
  wave : Set.EqOn u.2.2 v.2.2 (Prod.fst ⁻¹' K.overlap i T)

/-- Two histories see each other on an edge throughout the
punctured parameter interval. -/
def Seen (u v : Hist View) : Prop :=
  Ev (∀ b, SmallB K.ω.a b → K.Face i T (u b) (v b))

lemma overlap_mono : Monotone (K.overlap i) :=
  fun _ _ h => Set.inter_subset_inter_left _ (K.fleet.diamond_mono i h)

lemma aperture_mono : Monotone (K.aperture i) :=
  fun _ _ h _ hx => ⟨K.overlap_mono i h hx.1, hx.2⟩

end

namespace Face

variable {K : Key} {i : Fin K.count} {T T' : ℝ} {u v w x : View}

lemma refl (u : View) : K.Face i T u u := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma symm (h : K.Face i T u v) : K.Face i T v u :=
  ⟨h.mean.symm, h.phase.symm, h.wave.symm⟩

lemma trans (h : K.Face i T u v) (l : K.Face i T v w) : K.Face i T u w :=
  ⟨h.mean.trans l.mean, h.phase.trans l.phase, h.wave.trans l.wave⟩

lemma restrict (h : K.Face i T u v) (le : T' ≤ T) : K.Face i T' u v :=
  ⟨h.mean.mono (K.overlap_mono i le), h.phase.mono (K.aperture_mono i le),
   h.wave.mono (Set.preimage_mono (K.overlap_mono i le))⟩

lemma add (h : K.Face i T u v) (l : K.Face i T w x) : K.Face i T (u+w) (v+x) :=
  ⟨fun _ hx => congrArg₂ (· + ·) (h.mean hx) (l.mean hx),
   fun _ hx => congrArg₂ (· + ·) (h.phase hx) (l.phase hx),
   fun _ hx => congrArg₂ (· + ·) (h.wave hx) (l.wave hx)⟩

lemma smul (h : K.Face i T u v) (c : ℝ) : K.Face i T (c • u) (c • v) :=
  ⟨fun _ hx => congrArg (c • ·) (h.mean hx),
   fun _ hx => congrArg (c • ·) (h.phase hx),
   fun _ hx => congrArg (c • ·) (h.wave hx)⟩

lemma sum {ι : Type*} {s : Finset ι} {f g : ι → View} (h : ∀ a ∈ s, K.Face i T (f a) (g a)) :
    K.Face i T (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (refl (K := K) (i := i) (T := T) 0)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end Face

namespace Seen

variable {K : Key} {i : Fin K.count} {T T' : ℝ} {u v w x : Hist View}

lemma refl (u : Hist View) : K.Seen i T u u := Ev.of_forall fun _ _ => .refl _

lemma of_ev (h : Ev (∀ b, u b = v b)) : K.Seen i T u v := by
  filter_upwards [h] with _ h b _
  rw [h b]
  exact .refl _

lemma symm (h : K.Seen i T u v) : K.Seen i T v u := by
  filter_upwards [h] with _ h b hb
  exact (h b hb).symm

lemma trans (h : K.Seen i T u v) (l : K.Seen i T v w) : K.Seen i T u w := by
  filter_upwards [h, l] with _ h l b hb
  exact (h b hb).trans (l b hb)

lemma restrict (h : K.Seen i T u v) (le : T' ≤ T) : K.Seen i T' u v := by
  filter_upwards [h] with _ h b hb
  exact (h b hb).restrict le

lemma eval (h : K.Seen i T u v) : Ev (K.Face i T (u K.ω.a) (v K.ω.a)) := by
  filter_upwards [h, K.ω.a_pos] with _ h hp
  exact h _ ⟨hp.ne', (abs_of_pos hp).le⟩

lemma add (h : K.Seen i T u v) (l : K.Seen i T w x) : K.Seen i T (u+w) (v+x) := by
  filter_upwards [h, l] with _ h l b hb
  exact (h b hb).add (l b hb)

lemma smul (h : K.Seen i T u v) (c : Hist ℝ) :
    K.Seen i T (fun b => c b • u b) (fun b => c b • v b) := by
  filter_upwards [h] with _ h b hb
  exact (h b hb).smul _

lemma sum {ι : Type*} [Fintype ι] {f g : ι → Hist View} (h : ∀ j, K.Seen i T (f j) (g j)) :
    K.Seen i T (fun b => ∑ j, f j b) (fun b => ∑ j, g j b) := by
  have e : Ev (∀ j b, SmallB K.ω.a b → K.Face i T (f j b) (g j b)) :=
    eventually_all.mpr h
  filter_upwards [e] with _ he b hb
  exact Face.sum fun j _ => he j b hb

lemma logmix {d : ℕ} {f g : Fin (d+1) → Hist View}
    (h : ∀ j, K.Seen i T (f j) (g j)) :
    K.Seen i T (GlobalK.logmix fun j => f j) (GlobalK.logmix fun j => g j) :=
  sum fun j => (h j).smul _

/-- Map a log-mixed increment forward to an edge. -/
lemma map_logmix {R : Type*} [AddCommGroup R] [Module ℝ R]
    (π : R →ₗ[ℝ] View)
    {d : ℕ} {r : Fin (d+1) → Hist R} {g : Fin (d+1) → Hist View}
    (h : ∀ j, K.Seen i T (fun b => π (r j b)) (g j)) :
    K.Seen i T (fun b => π (GlobalK.logmix (fun j => r j) b)) (GlobalK.logmix fun j => g j) := by
  refine Seen.trans ?_ (logmix h)
  exact Seen.of_ev (Ev.of_forall fun b => map_pmix π _ _)

end Seen

end Key

/-! ## Pointwise readings -/

def eik (x : Ten ℝ × V 4) : ℝ :=
  symb (Reduced.psym x.1) x.2

def dEik (x : Ten ℝ × V 4) : (Ten ℝ × V 4) →L[ℝ] ℝ :=
  fderiv ℝ eik x

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def traceCoeff (n : ℕ) (f : ℝ → E) : ℝ → E := Classical.epsilon (Trace n f)

lemma traceCoeff_eq {n : ℕ} {f c : ℝ → E} (h : Trace n f c) : traceCoeff n f = c :=
  (Classical.epsilon_spec ⟨c,h⟩ : Trace n f (traceCoeff n f)).unique h

lemma traceCoeff_congr (n : ℕ) {f g : ℝ → E} (h : f =ᶠ[𝓝[≠] 0] g) :
    traceCoeff n f = traceCoeff n g :=
  congrArg Classical.epsilon (funext fun _ => propext ⟨fun t => t.congr h, fun t => t.congr h.symm⟩)

end

namespace Key

open Classical

variable (K : Key) (i : Fin K.count) (T : ℝ)

/-- Add the background to a view. -/
def full (v : View) : View :=
  (K.base + v.1, K.fleet.phase + v.2.1, v.2.2)

def phaseJet (v : View) (x : V 4) : Ten ℝ × V 4 :=
  (v.1 x, grad v.2.1 x)

/-- Arguments for the deleted residual. Phase jet irrelevant off
the aperture (amplitudes there are to vanish germwise). -/
def waveArgs (p : ℝ) (y : Reduced.Param) (v : View) (z : V 4 × ℝ) :
    QForm.Args Reduced.Param SymIx :=
  ((p, y, j2 v.1 z.1),
    if z.1 ∈ K.aperture i T then jCov v.2.1 z.1 else 0,
    jFast v.2.2 z)

def phaseDefect (k : Kind) (bg a : View) (x : V 4) : ℝ :=
  if k = .nonlinear then
    eik (phaseJet (K.full a) x)
  else
    dEik (phaseJet (K.full bg) x) (phaseJet a x)

/-- In a linear role, insert the requested force. -/
def waveDefect (k : Kind) (force : MeanFn) (b : ℝ) (bg a : View)
    (z : V 4 × ℝ) : Ten ℝ :=
  let F := Reduced.qform
  if k = .nonlinear then
    F.Del (K.waveArgs i T (b^4) (K.param z.1) (K.full a) z)
  else
    F.dDel (K.waveArgs i T (b^4) (K.param z.1) (K.full bg) z)
      (K.waveArgs i T 0 0 a z) - b^4 • force z.1

variable (k : Kind) (force : MeanFn) (n : ℕ) (bg a : ℝ → View)

def phaseReading (ℓ : ℝ) (x : V 4) : ℝ :=
  if x ∈ K.aperture i T then
    traceCoeff n (fun b => K.phaseDefect k (bg b) (a b) x) ℓ
  else 0

def waveReading (ℓ : ℝ) (z : V 4 × ℝ) : Ten ℝ :=
  if z.1 ∈ K.overlap i T then
    traceCoeff n (fun b => K.waveDefect i T k force b (bg b) (a b) z) ℓ
  else 0

def split (e : PhaseFn) (w : WaveFn) : View :=
  let g x := circleMean fun t => w (x,t)
  (g, e, fun z => w z - g z.1)

def reading (ℓ : ℝ) : View :=
  split (K.phaseReading i T k n bg a ℓ) (K.waveReading i T k force n bg a ℓ)

section

variable {K i T k force n bg a} {x : V 4}

lemma reading_phase (hx : x ∈ K.aperture i T)
    {c : ℝ → ℝ} (h : Trace n (fun b => K.phaseDefect k (bg b) (a b) x) c)
    (ℓ : ℝ) (force : MeanFn) :
    (K.reading i T k force n bg a ℓ).2.1 x = c ℓ := by
  exact (ite_eq_left hx).trans (congrFun (traceCoeff_eq h) ℓ)

lemma reading_wave (hx : x ∈ K.overlap i T)
    {c : ℝ → ℝ → Ten ℝ}
    (h : ∀ θ, Trace n (fun b => K.waveDefect i T k force b (bg b) (a b) (x, θ))
      (fun ℓ => c ℓ θ))
    (ℓ : ℝ) :
    (K.reading i T k force n bg a ℓ).1 x = circleMean (c ℓ) ∧
    ∀ θ, (K.reading i T k force n bg a ℓ).2.2 (x,θ) = c ℓ θ - circleMean (c ℓ) := by
  have hw θ : K.waveReading i T k force n bg a ℓ (x,θ) = c ℓ θ :=
    (ite_eq_left hx).trans (congrFun (traceCoeff_eq (h θ)) ℓ)
  have hm := circleMean_congr hw
  exact ⟨hm, fun θ => congrArg₂ (· - ·) (hw θ) hm⟩

end

/-- Read the defects at order n and hypothetical log-value ℓ
from a background and active history. `bg` ignored in the nonlinear role. -/
def radar (r : Role) (n : ℕ) (bg a : Hist View) (ℓ : ℝ) : Hy View :=
  K.reading i T r.kind r.force n bg a ℓ

end Key

namespace Key

/-! ## Edge geometry -/

variable {K : Key} {i : Fin K.count} {T : ℝ}

lemma Range.to_max (hT : K.Range T) : T ≤ K.fleet.maxT := by
  unfold Fleet.maxT
  linarith only [hT.1, hT.2]

namespace Core

variable (h : K.Core)
include h

lemma overlap_open (i) (hT : K.Range T) : IsOpen (K.overlap i T) :=
  (h.geometry.diamond_open i hT.to_max).inter h.geometry.exterior_open

private lemma overlap_zoneEdge (i) (hT : K.Range T) : K.overlap i T ⊆ K.zone :=
  fun _ hx => h.geometry.diamond i (K.fleet.diamond_mono i hT.to_max hx.1)

/-- Lane neighborhoods through the zone, even at points that are not in
the overlap. -/
lemma lane_nhds {x} {w s} (hx : x ∈ K.zone) (hl : x ∈ K.lane i s w) :
    K.lane i s w ∈ 𝓝 x := by
  obtain ⟨l, hon, hs⟩ := hl
  have hc := (K.fleet.cd_size (m := ∞)).continuous.continuousAt.comp
    (h.geometry.smooth.label hon.lanes (Or.inl hx)).continuousAt
  have hn : ∀ᶠ y in 𝓝 x, K.fleet.size (K.fleet.label y) < w :=
    hc.eventually (gt_mem_nhds (by simpa only [Function.comp_apply, h.geometry.on_label hon]))
  filter_upwards [hn, h.geometry.near_on hon] with y hs hy
  exact ⟨_, hy, hs⟩

lemma side_open (i) (hT : K.Range T) (s w) :
    IsOpen (K.overlap i T ∩ K.lane i s w) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem ((h.overlap_open i hT).mem_nhds hx.1)
      (h.lane_nhds (h.overlap_zoneEdge i hT hx.1) hx.2)

lemma aperture_open (i) (hT : K.Range T) : IsOpen (K.aperture i T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,s,hl⟩
  filter_upwards [(h.side_open i hT s 10).mem_nhds ⟨hx,hl⟩] with y hy
  exact ⟨hy.1,s,hy.2⟩

lemma unique_side {x s w t z} (hx : x ∈ K.lane i s w) (hy : x ∈ K.lane i t z) : s = t := by
  obtain ⟨_,h₁,_⟩ := hx
  obtain ⟨_,h₂,_⟩ := hy
  exact (h.geometry.unique h₁.echo h₂.echo).2.2.1

lemma combine_lane (ψ : Half → PhaseFn)
    {x s} (hx : x ∈ K.lane i s 10) :
    K.combine i (ψ .back) (ψ .out) x = ψ s x := by
  cases s
  · exact ite_eq_left hx
  · exact ite_eq_right fun hy => Half.noConfusion (h.unique_side hx hy)

end Core

/-! ## Radar depends only on the overlap -/

namespace Face

variable {u v : View}

lemma full (h : K.Face i T u v) : K.Face i T (K.full u) (K.full v) :=
  ⟨fun _ hx => congrArg (_ + ·) (h.mean hx),
   fun _ hx => congrArg (_ + ·) (h.phase hx), h.wave⟩

lemma phase_jet (h : K.Face i T u v) (c : K.Core) (hT : K.Range T)
    {x} (hx : x ∈ K.aperture i T) : phaseJet u x = phaseJet v x :=
  Prod.ext (h.mean hx.1)
    (congrArg Prod.fst (jCov_congr
      (h.phase.eventuallyEq_of_mem ((c.aperture_open i hT).mem_nhds hx))))

lemma wave_args (h : K.Face i T u v) (c : K.Core) (hT : K.Range T)
    {z : V 4 × ℝ} (hz : z.1 ∈ K.overlap i T)
    (p) (y) : K.waveArgs i T p y u z = K.waveArgs i T p y v z := by
  have nh := (c.overlap_open i hT).mem_nhds hz
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Prod.ext rfl (Prod.ext rfl (j2_congr (h.mean.eventuallyEq_of_mem nh)))
  · simp only [waveArgs]
    split
    · rename_i hx
      exact jCov_congr (h.phase.eventuallyEq_of_mem ((c.aperture_open i hT).mem_nhds hx))
    · rfl
  · exact jFast_congr (h.wave.eventuallyEq_of_mem (continuous_fst.continuousAt nh))

end Face

lemma Core.reading_congr (c : K.Core) (hT : K.Range T)
    {bg bg' a a' : ℝ → View}
    (h : ∀ᶠ b in 𝓝[≠] 0, K.Face i T (bg b) (bg' b))
    (ha : ∀ᶠ b in 𝓝[≠] 0, K.Face i T (a b) (a' b))
    (k : Kind) (force : MeanFn) (n : ℕ) (ℓ : ℝ) :
    K.reading i T k force n bg a ℓ = K.reading i T k force n bg' a' ℓ := by
  refine congrArg₂ split (funext fun x => ?_) (funext fun z => ?_)
  · rw [phaseReading, phaseReading]
    split
    · rename_i hx
      refine congrFun (traceCoeff_congr n ?_) ℓ
      filter_upwards [h, ha] with b h ha
      rw [phaseDefect, phaseDefect, ha.full.phase_jet c hT hx, h.full.phase_jet c hT hx,
        ha.phase_jet c hT hx]
    · rfl
  · rw [waveReading, waveReading]
    split
    · rename_i hz
      refine congrFun (traceCoeff_congr n ?_) ℓ
      filter_upwards [h, ha] with b h ha
      rw [waveDefect, waveDefect, ha.full.wave_args c hT hz, h.full.wave_args c hT hz,
        ha.wave_args c hT hz]
    · rfl

lemma Core.radar_congr (c : K.Core) (hT : K.Range T) {bg bg' a a' : Hist View}
    (h : K.Seen i T bg bg') (ha : K.Seen i T a a')
    (r : Role) (n : ℕ) (ℓ : ℝ) :
    Ev (K.radar i T r n bg a ℓ = K.radar i T r n bg' a' ℓ) := by
  filter_upwards [h, ha, K.ω.a_pos] with _ h ha hp
  exact c.reading_congr hT ((eventually_smallB hp).mono h) ((eventually_smallB hp).mono ha)
    _ _ _ _

end Key

/-! ## Eikonal derivative -/

lemma eik_cd {x : Ten ℝ × V 4} (h : Reduced.Good x.1) :
    ContDiffAt ℝ ∞ eik x :=
  cd_symb (Reduced.psym_cd contDiffAt_id.fst h) contDiffAt_id.snd

lemma dEik_cd {x : Ten ℝ × V 4} (h : Reduced.Good x.1) :
    ContDiffAt ℝ ∞ dEik x :=
  (eik_cd h).fderiv_right (by simp)

lemma symb_eq (A : Mat 4 4) (k : V 4) : symb A k = k ⬝ᵥ A *ᵥ k := by
  simp only [symb, boxJet, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp only [mul_left_comm]

lemma dEik_formula {u : Ten ℝ} (h : Reduced.Good u) (v : Ten ℝ) (k dk : V 4) :
    dEik (u,k) (v,dk) =
      ((Reduced.psym u + (Reduced.psym u)ᵀ) *ᵥ k) ⬝ᵥ dk +
        symb (fderiv ℝ Reduced.psym u v) k := by
  have l := Varies.line (u,k) (v,dk)
  have hd := l.map ((eik_cd (x := (u,k)) h).differentiableAt (by simp))
  simp only [eik, symb_eq] at hd
  refine (hd.unique (l.snd.dot ((l.fst.map (Reduced.psym_diff h)).mv l.snd))).trans ?_
  rw [Matrix.add_mulVec, add_dotProduct, dotProduct_add, symb_eq,
    dotProduct_comm dk, dot_mv k (Reduced.psym u) dk]
  exact (add_assoc _ _ _).symm.trans (add_right_comm ..)

namespace Key

lemma Core.dEik_origin {K : Key} (c : K.Core) {x} (hx : x ∈ K.zone) (φ ψ : PhaseFn)
    (g : MeanFn) :
    dEik (K.base x, grad φ x) (g x, grad ψ x) = K.D φ ψ x + K.h φ g x := by
  rw [dEik_formula (c.base_good hx), D, LC.vec, neg_dotProduct, neg_neg]
  rfl

/-! ## Physical realization -/

section

variable (K : Key)

def realize (b : ℝ) (v : View) (x : V 4) : Ten ℝ :=
  K.base x + v.1 x + b^4 • v.2.2 (x, (K.fleet.phase x + v.2.1 x) / b^4)

def variation (b : ℝ) (v w : View) (x : V 4) : Ten ℝ :=
  deriv (fun t : ℝ => K.realize b (v + t • w) x) 0

variable {K} {i : Fin K.count} {T : ℝ} {u v w w' : View} {x : V 4}

lemma Face.realize (h : K.Face i T u v) (b : ℝ) (hx : x ∈ K.overlap i T)
    (hout : x ∉ K.aperture i T → ∀ t, u.2.2 (x,t) = 0) :
    K.realize b u x = K.realize b v x := by
  have e (t) : v.2.2 (x,t) = u.2.2 (x,t) := (h.wave hx).symm
  rw [Key.realize, Key.realize, h.mean hx, e]
  by_cases hp : x ∈ K.aperture i T
  · rw [h.phase hp]
  rw [hout hp, hout hp]

lemma Face.variation (h : K.Face i T u v) (l : K.Face i T w w')
    (b : ℝ) (hx : x ∈ K.overlap i T)
    (hout : x ∉ K.aperture i T → ∀ t, u.2.2 (x,t) = 0)
    (wout : x ∉ K.aperture i T → ∀ t, w.2.2 (x,t) = 0) :
    K.variation b u w x = K.variation b v w' x := by
  unfold Key.variation
  refine congrArg (fun f => deriv f 0) (funext fun t => (h.add (l.smul t)).realize b hx ?_)
  intro hp θ
  change u.2.2 (x,θ) + t • w.2.2 (x,θ) = _
  rw [hout hp, wout hp, smul_zero, add_zero]

end

end Key

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK
