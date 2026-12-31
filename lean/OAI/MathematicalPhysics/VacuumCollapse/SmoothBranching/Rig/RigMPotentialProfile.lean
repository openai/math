module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreFlightDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Optical impulses: profiles, potentials, end-phase data

Common quantities for the pulse construction and optical design. See Mj3,
Mp1, Nd1. We always use positive-temporal plane frequencies; optical
directions (`n`) and directions describing spectral support point
along **future** velocities. Positions are in a vertex frame, in units
of the pulse width.

The impulse potential is a normalized Poisson solution; it depends just
on the free profile and test direction. We use it as a function of all
four coordinates, constant along `(1,n)`.

Regularity on families means regularity of the individual functions,
together with local continuous dependence through derivatives. The
parameter domain need not be open.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open EAlg Filter Set MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ContDiff Topology

sb_fix_matrix

/-- Spectral amplitude, packed symmetric matrix. See `Profile.Good`. -/
abbrev Profile := V 3 → Ten ℂ

namespace Profile

def L (n : V 3) : V 4 := tx 1 n

def U (n : V 3) (z : V 4) : ℝ := tx 1 (-n) ⬝ᵥ z

def freq (ξ : V 3) : V 4 := tx (rad ξ) (-ξ)

def re (a : Ten ℂ) : Ten ℝ := fun j => (a j).re

def im (a : Ten ℂ) : Ten ℝ := fun j => (a j).im

/-- Free pulse in Minkowski space. Spectral measure is `dξ / rad ξ`.
The real field includes both signs of temporal frequency. -/
def wave (p : Profile) (z : V 4) : Ten ℝ :=
  (2 : ℝ) • re (∫ ξ, (Complex.exp (Complex.I * (freq ξ ⬝ᵥ z : ℝ)) / (rad ξ : ℂ)) • p ξ)

/-- Spectral support away from zero and infinity. -/
def Band (p : Profile) (B : ℝ) : Prop :=
  ∀ ξ, p ξ ≠ 0 → rad ξ ∈ Icc B⁻¹ B

structure Good (p : Profile) : Prop where
  cd : ContDiff ℝ ∞ p
  band : ∃ B > 0, Band p B
  re : ∀ ξ, Pulse.TT (dir ξ) (re (p ξ))
  im : ∀ ξ, Pulse.TT (dir ξ) (im (p ξ))

structure Family {X : Type*} [TopologicalSpace X] (p : X → Profile) (s : Set X) : Prop where
  good : ∀ x ∈ s, Good (p x)
  band : ∃ B > 0, ∀ x ∈ s, Band (p x) B
  tends : ∀ x ∈ s, ∀ ξ, TendsCAt ∞ (𝓝[s] x) p (p x) ξ

/-- Spectral support direction constraint. -/
def Support (p : Profile) (s : Set (V 3)) : Prop :=
  ∀ ξ, p ξ ≠ 0 → dir ξ ∈ s

/-- Quarter-turn symmetry about the reference axis. -/
structure Quarter (p : Profile) : Prop where
  re : ∀ ξ, Pulse.action Pulse.turn4 *ᵥ re (p (Pulse.turn *ᵥ ξ)) = re (p ξ)
  im : ∀ ξ, Pulse.action Pulse.turn4 *ᵥ im (p (Pulse.turn *ᵥ ξ)) = im (p ξ)

/-! ## Poisson characterization -/

/-- Linearized eikonal with data at one infinity. -/
structure LinearPhase (p : Profile) (n : V 3) (ψ : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ 2 ψ
  origin : ψ 0 = 0
  transport : ∀ z, fderiv ℝ ψ z (L n) = bil (mat (wave p z)) (L n) (L n) / 2
  decay : ∀ z, Tendsto (fun t : ℝ => fderiv ℝ ψ (z + t • L n)) atTop (𝓝 0)

def hessian (u : V 4 → ℝ) (z : V 4) : Mat 4 4 :=
  .of fun i j => pd i (pd j u) z

/-- Linearized null second form (unrestricted spacetime indices). -/
def shear (p : Profile) (n : V 3) (ψ : V 4 → ℝ) (z : V 4) : Mat 4 4 :=
  .of fun i j =>
    let dh v := mat (fderiv ℝ (wave p) z v)
    hessian ψ z i j + (dh (L n) i j -
      (dh (Pi.single i 1) *ᵥ L n) j - (dh (Pi.single j 1) *ᵥ L n) i) / 2

def energy (p : Profile) (n : V 3) (ψ : V 4 → ℝ) (z : V 4) : ℝ :=
  let B := eta 4 * shear p n ψ z
  Matrix.trace (B * B)

/-- Normalized solution to a transverse Poisson equation. Here
the flat wave operator on functions constant along `L` stands for
the transverse Laplacian. -/
structure Potential (p : Profile) (n : V 3) (Φ : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ 2 Φ
  origin : Φ 0 = 0
  invariant : ∀ z (t : ℝ), Φ (z + t • L n) = Φ z
  decay : Tendsto (fun x => fderiv ℝ Φ (tx 0 x)) (cocompact (V 3)) (𝓝 0)
  poisson : ∃ ψ, LinearPhase p n ψ ∧ ∀ z,
    -Matrix.trace (eta 4 * hessian Φ z) = ∫ t : ℝ, energy p n ψ (z + t • L n)

/-- Impulse potential. Use for good profiles and unit n; there exists
a unique solution in that case. -/
def phi (p : Profile) (n : V 3) : V 4 → ℝ :=
  Classical.epsilon (Potential p n)

end Profile

/-! ## End phases of strong leg tests -/

/-- Half phases, in width units, indexed by half and incoming sky
direction (meaning the future velocity of the test plane ray in the frame).
See `EndPhase`. -/
abbrev HalfPhase := Half → V 3 → V 4 → ℝ

/-- Smallness, normalization and comparison of the end phases
on a given seam through zero with conormal `t` (Nd1). Estimates use
full spacetime derivatives there, hence can also bound restrictions.

In `corner`, after accounting for change of the bare planes, the
difference of the phases gives the on-axis impulse, with a gradient error
smaller than the design scale `b`. -/
structure EndPhase (J : ℕ) (b A : ℝ) (p : Profile) (t : V 4) (H : HalfPhase) : Prop where
  cd : ∀ h n, rad n = 1 → ContDiff ℝ ((J+1 : ℕ) : ℕ∞ω) (H h n)
  zero : ∀ h n, rad n = 1 → H h n 0 = 0
  small : ∀ h n, rad n = 1 → ∀ z, t ⬝ᵥ z = 0 →
    jnorm J (H h n - Profile.U n) z ≤ b ^ (0.4 : ℝ)
  corner : ∀ n n', rad n = 1 → rad n' = 1 →
    ‖n - axis‖ ≤ b ^ (0.9 : ℝ) → ‖n' - axis‖ ≤ b ^ (0.9 : ℝ) →
    ∀ z, t ⬝ᵥ z = 0 →
      jnorm J (fderiv ℝ
        ((H .future n - Profile.U n) - (H .past n' - Profile.U n')
          - A^2 • Profile.phi p axis)) z ≤ b ^ (1.05 : ℝ)

/-! ## Elementary operations on profiles -/

namespace Pulse

lemma TT.zero {w : V 3} : TT w 0 := by
  constructor <;> simp

lemma TT.add {w : V 3} {h k : Ten ℝ} (hh : TT w h) (hk : TT w k) : TT w (h + k) := by
  constructor <;> rw [map_add]
  · rw [Matrix.add_mulVec, hh.time, hk.time, add_zero]
  · rw [Matrix.add_mulVec, hh.normal, hk.normal, add_zero]
  · rw [Matrix.trace_add, hh.trace, hk.trace, add_zero]

lemma TT.smul {w : V 3} {h : Ten ℝ} (hh : TT w h) (c : ℝ) : TT w (c • h) := by
  constructor <;> rw [map_smul]
  · rw [Matrix.smul_mulVec, hh.time, smul_zero]
  · rw [Matrix.smul_mulVec, hh.normal, smul_zero]
  · rw [Matrix.trace_smul, hh.trace, smul_zero]

end Pulse

namespace Profile
open SmoothBranching.Extensions

lemma re_zero : re 0 = 0 := rfl

lemma im_zero : im 0 = 0 := rfl

lemma re_add (a b) : re (a + b) = re a + re b := rfl

lemma im_add (a b) : im (a + b) = im a + im b := rfl

lemma re_smul (c : ℝ) (a) : re (c • a) = c • re a := by
  funext i
  simp [re]

lemma im_smul (c : ℝ) (a) : im (c • a) = c • im a := by
  funext i
  simp [im]

variable {p q : Profile} {A B : ℝ} {s t : Set (V 3)}

lemma Band.zero : Band 0 A := fun _ h => (h rfl).elim

lemma Band.mono (hp : Band p A) (ha : 0 < A) (h : A ≤ B) : Band p B :=
  fun ξ hξ => Icc_subset_Icc (show B⁻¹ ≤ A⁻¹ by simpa using one_div_le_one_div_of_le ha h) h (hp ξ hξ)

lemma Band.add (hp : Band p A) (hq : Band q A) : Band (p + q) A := by
  intro ξ h
  rcases eq_or_ne (p ξ) 0 with hξ|hξ
  · exact hq ξ (by simpa only [Pi.add_apply, hξ, zero_add] using h)
  · exact hp ξ hξ

lemma Band.smul (hp : Band p A) (c : ℝ) : Band (c • p) A := by
  intro ξ h
  apply hp
  intro e
  exact h (by rw [Pi.smul_apply, e, smul_zero])

lemma Good.zero : Good 0 where
  cd := contDiff_const
  band := ⟨1, one_pos, Band.zero⟩
  re := fun _ => Pulse.TT.zero
  im := fun _ => Pulse.TT.zero

lemma Good.add (hp : Good p) (hq : Good q) : Good (p + q) where
  cd := hp.cd.add hq.cd
  band := by
    obtain ⟨A, ha, h⟩ := hp.band
    obtain ⟨B, hb, k⟩ := hq.band
    exact ⟨max A B, ha.trans_le (le_max_left ..),
      (h.mono ha (le_max_left ..)).add (k.mono hb (le_max_right ..))⟩
  re ξ := (hp.re ξ).add (hq.re ξ)
  im ξ := (hp.im ξ).add (hq.im ξ)

lemma Good.smul (hp : Good p) (c : ℝ) : Good (c • p) where
  cd := contDiff_const.smul hp.cd
  band := by
    obtain ⟨A, ha, h⟩ := hp.band
    exact ⟨A, ha, h.smul c⟩
  re ξ := by rw [Pi.smul_apply, re_smul]; exact (hp.re ξ).smul c
  im ξ := by rw [Pi.smul_apply, im_smul]; exact (hp.im ξ).smul c

lemma Support.zero : Support 0 s := fun _ h => (h rfl).elim

lemma Support.mono (hp : Support p s) (h : s ⊆ t) : Support p t :=
  fun ξ hξ => h (hp ξ hξ)

lemma Support.add (hp : Support p s) (hq : Support q s) : Support (p + q) s := by
  intro ξ h
  rcases eq_or_ne (p ξ) 0 with hξ|hξ
  · exact hq ξ (by simpa only [Pi.add_apply, hξ, zero_add] using h)
  · exact hp ξ hξ

lemma Support.smul (hp : Support p s) (c : ℝ) : Support (c • p) s := by
  intro ξ h
  apply hp
  intro e
  exact h (by rw [Pi.smul_apply, e, smul_zero])

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {S T : Set X} {P Q : X → Profile}

lemma Good.family (hp : Good p) : Family (fun _ => p) S where
  good _ _ := hp
  band := by
    obtain ⟨A, ha, h⟩ := hp.band
    exact ⟨A, ha, fun _ _ => h⟩
  tends _ _ _ := hp.cd.contDiffAt.tendsCAt

lemma Family.zero : Family (fun _ => 0) S := Good.zero.family

lemma Family.comp {R : Set Y} {f : Y → X} (hp : Family P S)
    (hf : ContinuousOn f R) (hm : MapsTo f R S) :
    Family (fun y => P (f y)) R where
  good _ hy := hp.good _ (hm hy)
  band := by
    obtain ⟨A, ha, h⟩ := hp.band
    exact ⟨A, ha, fun y hy => h (f y) (hm hy)⟩
  tends y hy ξ := (hp.tends _ (hm hy) ξ).reindex ((hf y hy).tendsto_nhdsWithin hm)

lemma Family.mono (hp : Family P S) (h : T ⊆ S) : Family P T :=
  hp.comp continuousOn_id h

lemma Family.add (hp : Family P S) (hq : Family Q S) :
    Family (fun x => P x + Q x) S where
  good x hx := (hp.good x hx).add (hq.good x hx)
  band := by
    obtain ⟨A, ha, h⟩ := hp.band
    obtain ⟨B, hb, k⟩ := hq.band
    exact ⟨max A B, ha.trans_le (le_max_left ..), fun x hx =>
      ((h x hx).mono ha (le_max_left ..)).add ((k x hx).mono hb (le_max_right ..))⟩
  tends x hx ξ := (hp.tends x hx ξ).add (hq.tends x hx ξ)

lemma Family.smul (hp : Family P S) {c : X → ℝ} (hc : ContinuousOn c S) :
    Family (fun x => c x • P x) S where
  good x hx := (hp.good x hx).smul (c x)
  band := by
    obtain ⟨A, ha, h⟩ := hp.band
    exact ⟨A, ha, fun x hx => (h x hx).smul (c x)⟩
  tends x hx ξ := (tendsCAt_const (hc x hx)).smul (hp.tends x hx ξ)

lemma Family.congr (hp : Family P S) (h : EqOn P Q S) : Family Q S where
  good x hx := h hx ▸ hp.good x hx
  band := by
    obtain ⟨A, ha, hb⟩ := hp.band
    exact ⟨A, ha, fun x hx => h hx ▸ hb x hx⟩
  tends x hx ξ := (hp.tends x hx ξ).congr
    ((tendsto_fst.eventually self_mem_nhdsWithin).mono fun _ h' => congrFun (h h') _)
    (Eventually.of_forall <| congrFun (h hx))

lemma Family.sum {ι : Type*} {P : ι → X → Profile} {I : Finset ι}
    (h : ∀ i ∈ I, Family (P i) S) : Family (fun x => ∑ i ∈ I, P i x) S := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Family.zero
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Good.compactSupport (hp : Good p) : HasCompactSupport p := by
  obtain ⟨A, _, h⟩ := hp.band
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_rad_le A) fun ξ hξ => (h ξ hξ).2

lemma Good.eventually_zero (hp : Good p) : p =ᶠ[𝓝 0] 0 := by
  obtain ⟨A, ha, h⟩ := hp.band
  filter_upwards [continuous_rad.continuousAt.eventually
    (gt_mem_nhds (show rad (0 : V 3) < A⁻¹ by simpa using inv_pos.mpr ha))] with ξ hξ
  exact not_ne_iff.mp fun h' => not_lt_of_ge (h ξ h').1 hξ

lemma Good.continuous_weight (hp : Good p) {w : V 3 → ℂ} (hw : ∀ ξ, ξ ≠ 0 → ContinuousAt w ξ) :
    Continuous (fun ξ => w ξ • p ξ) := by
  apply continuous_iff_continuousAt.mpr
  intro ξ
  rcases eq_or_ne ξ 0 with rfl|hne
  · apply (continuousAt_const (y := 0)).congr
    filter_upwards [hp.eventually_zero] with ξ hξ
    rw [hξ, Pi.zero_apply, smul_zero]
  · exact (hw ξ hne).smul hp.cd.continuous.continuousAt

lemma Good.integrable_weight (hp : Good p) {w : V 3 → ℂ} (hw : ∀ ξ, ξ ≠ 0 → ContinuousAt w ξ) :
    Integrable (fun ξ => w ξ • p ξ) :=
  (hp.continuous_weight hw).integrable_of_hasCompactSupport (hp.compactSupport.smul_left (f := w))

lemma continuous_freq : Continuous freq := continuous_rad.tx continuous_id.neg

lemma Good.integrable_wave (hp : Good p) (z : V 4) :
    Integrable (fun ξ => (Complex.exp (Complex.I * (freq ξ ⬝ᵥ z : ℝ)) / (rad ξ : ℂ)) • p ξ) := by
  apply hp.integrable_weight
  intro ξ hξ
  have hd := continuous_freq.dotProduct (continuous_const (y := z))
  exact (continuousAt_const.mul hd.continuousAt.ofReal).cexp.div
    continuous_rad.continuousAt.ofReal (Complex.ofReal_ne_zero.mpr (rad_eq_zero.not.mpr hξ))

lemma wave_zero : wave 0 = 0 := by
  funext z
  simp [wave, re_zero]

lemma wave_add (hp : Good p) (hq : Good q) : wave (p + q) = wave p + wave q := by
  funext z
  simp only [wave, Pi.add_apply, smul_add]
  rw [integral_add (hp.integrable_wave z) (hq.integrable_wave z), re_add, smul_add]

lemma wave_smul (p : Profile) (c : ℝ) : wave (c • p) = c • wave p := by
  funext z
  simp only [Pi.smul_apply, wave, smul_comm (_ : ℂ) c, integral_smul, re_smul]
  exact smul_comm ..

variable {ι : Type*} {P : ι → Profile} {I : Finset ι}

lemma Good.sum (h : ∀ i ∈ I, Good (P i)) : Good (∑ i ∈ I, P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Good.zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Support.sum (h : ∀ i ∈ I, Support (P i) s) : Support (∑ i ∈ I, P i) s := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Support.zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma wave_sum (h : ∀ i ∈ I, Good (P i)) :
    wave (∑ i ∈ I, P i) = ∑ i ∈ I, wave (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, wave_zero]
  | @insert i I hi ih =>
    have hj := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      wave_add (h i (Finset.mem_insert_self ..)) (Good.sum hj), ih hj]

/-! ## Regularity and decay results -/

/-- Regularity of the free pulse. -/
class WaveTheory : Prop where
  cd_wave {p : Profile} : p.Good → ContDiff ℝ ∞ p.wave
  pds_wave {p : Profile} (hp : p.Good) (l : List (Fin 4)) (z : V 4) :
    pds l p.wave z = (2 : ℝ) • re (∫ ξ,
      ((l.map fun i => Complex.I * freq ξ i).prod *
        Complex.exp (Complex.I * (freq ξ ⬝ᵥ z : ℝ)) / (rad ξ : ℂ)) • p ξ)
  tends_wave {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} {p : X → Profile} (hp : Family p s) {x : X} (hx : x ∈ s) (z : V 4) :
    TendsCAt ∞ (𝓝[s] x) (fun y => (p y).wave) (p x).wave z

namespace Good
export WaveTheory (cd_wave pds_wave)
end Good
namespace Family
export WaveTheory (tends_wave)
end Family

/-- Impulse potential results (Mp1). -/
class PotentialTheory : Prop where
  potential_phi {p : Profile} (hp : p.Good) {n : V 3} (hn : rad n = 1) : Potential p n (p.phi n)
  eq_phi {p : Profile} (hp : p.Good) {n : V 3} (hn : rad n = 1)
    {Φ : V 4 → ℝ} (hΦ : Potential p n Φ) : Φ = p.phi n
  cd_phi {p : Profile} (hp : p.Good) {n : V 3} (hn : rad n = 1) : ContDiff ℝ ∞ (p.phi n)
  tends_phi {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} {p : X → Profile} (hp : Family p s)
    {x : X} (hx : x ∈ s) {n : V 3} (hn : rad n = 1) (z : V 4) :
    TendsCAt ∞ (𝓝[s] x ×ˢ 𝓝[{m : V 3 | rad m = 1}] n)
      (fun y => (p y.1).phi y.2) ((p x).phi n) z
  decay_phi {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} {p : X → Profile} (hp : Family p s) (hs : IsCompact s)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ x ∈ s, ∀ n : V 3, rad n = 1 → ∀ z : V 4, R ≤ ‖sp z - z 0 • n‖ →
      jnorm k (fderiv ℝ ((p x).phi n)) z ≤ ε

namespace Good
export PotentialTheory (potential_phi eq_phi cd_phi)
end Good
namespace Family
export PotentialTheory (tends_phi decay_phi)
end Family

end Profile

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
