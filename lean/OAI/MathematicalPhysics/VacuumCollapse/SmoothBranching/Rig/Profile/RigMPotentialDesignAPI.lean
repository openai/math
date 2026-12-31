module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMPotentialProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor

/-!
# Optical impulses: design tools

API for prescribing the impulse potential to finite order and for
making two special shapes: a focusing lens with a global Hessian bound,
and a long pulse with a nondegenerate maximum of the bend.

See Mp2–Mp3. We distinguish

* `WaveDesign` — realizing a *linear* wave jet; does not involve
  the potential at all;
* `ImpulseDesign` — prescribing jets and lenses for the potential;
* `LongDesign` — making a long profile (incl. charge bound), and
  qualitative properties of its ideal shape used for the aperture.

Using frames, take the optical test direction to be the reference axis
and the transverse coordinates simply the last two coordinates of the
frame. The signed longitudinal coordinate is `Profile.U axis`.
This gives coordinates `y = tx U x` for `Profile.slice`.

Design tweaks / conventions:

* Lens: do not require reflection symmetry or zero mixed part of
  the Hessian; this allows just a *single* patch of spectrum.
* Continuous rather than smooth family conclusions.
* Long profile approximation: use convergence on compacta combined
  with decay of positive derivatives when *both* `L` and the argument go
  to infinity. Drop exact symmetries of the actual potential. Use a charge
  bound `L ^ (-0.9)` in place of the sharper logarithmic bound.
* Sky patches: specify a unit direction in the interior (in the ambient
  vector space) of the allowed direction support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg Filter Set
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ContDiff Topology

sb_fix_matrix

/-- Prescription for a *linear* wave jet (used for tiny pulses). -/
class WaveDesign : Prop where
  plane_jet (J : ℕ) {k : ℕ} (hk : k ≤ J)
    {s : Set (V 3)} {w : V 3} (hu : rad w = 1) (hs : w ∈ interior s)
    {h : Ten ℝ} (ht : Pulse.TT w h) :
    ∃ p : Profile, p.Good ∧ p.Support s ∧
      Taylor.cut J p.wave = fun z => (U w z)^k • h

export WaveDesign (plane_jet)

/-- The potential for the axial direction in `(U, x)` coordinates. -/
def slice (p : Profile) (y : V 3) : ℝ := p.phi axis (tx (y 0) (tx 0 (sp y)))

/-- Second differential on the `(U, x)` space. -/
def d2 (F : V 3 → ℝ) := fderiv ℝ (fderiv ℝ F)

/-- Index set of a jet omitting the constant. -/
def marks (J : ℕ) : Finset (Multiset (Fin 3)) := (Taylor.through (Fin 3) J).erase 0

/-- Jet through order `J`, omitting the constant. -/
abbrev Shape (J : ℕ) := marks J → ℝ

lemma mem_marks {J : ℕ} {s : Multiset (Fin 3)} :
    s ∈ marks J ↔ s ≠ 0 ∧ s.card ≤ J := by
  rw [marks, Finset.mem_erase, Taylor.mem_through]

def shape (J : ℕ) (F : V 3 → ℝ) : Shape J := Taylor.pack (marks J) F

/-- Transverse trace of the Hessian in a jet. -/
def screenTrace {J : ℕ} (hJ : 2 ≤ J) (j : Shape J) : ℝ :=
  ∑ i : Fin 2, j ⟨{i.succ, i.succ}, mem_marks.mpr ⟨by simp, by simpa using hJ⟩⟩

/-- Lens properties; no zero mixed-block requirement. -/
structure Focus (F : V 3 → ℝ) (D : Mat 2 2) : Prop where
  critical : fderiv ℝ F 0 = 0
  transverse : ∀ x y, d2 F 0 (tx 0 x) (tx 0 y) = -bil D x y
  axial : -d2 F 0 axis axis ≤ D.trace
  bound : ∀ z v, |d2 F z v v| ≤ -d2 F 0 v v

/-- Prescription theorems of Mp2. -/
class ImpulseDesign : Prop where
  impulse_jet {J : ℕ} (hJ : 2 ≤ J)
    {s : Set (V 3)} {w : V 3} (hu : rad w = 1) (hs : w ∈ interior s)
    {j : Shape J} (hj : screenTrace hJ j < 0) :
    ∃ p : Shape J → Profile, ∃ t ∈ 𝓝 j, Family p t ∧
      ∀ i ∈ t, (p i).Support s ∧ shape J (p i).slice = i
  lens
    {s : Set (V 3)} {w : V 3} (hu : rad w = 1) (hs : w ∈ interior s) (ha : w 0 < 0)
    {D : Mat 2 2} (hd : D.PosDef) :
    ∃ p : Mat 2 2 → Profile, ∃ t ∈ 𝓝 D, Family p t ∧
      ∀ A ∈ t, (p A).Support s ∧ (A.IsSymm → Focus (p A).slice A)

export ImpulseDesign (impulse_jet lens)

/-! ## Long profile and the ideal bending shape -/

/-- Ordinary model profile. Here `μ` is the maximum of the first transverse
derivative of `F`, and the linear bias has slope one. -/
def ordinary (F : V 3 → ℝ) (μ : ℝ) (y : V 3) : ℝ :=
  (2 / μ) * F y - y 1

/-- An ideal profile, in stretched coordinates `y = (w, x)`.
Ordinary latest point `best` and aperture point `fold`. -/
structure Ideal where
  F : V 3 → ℝ
  μ : ℝ
  best : V 2
  fold : V 2
  cd : ContDiff ℝ ∞ F
  zero : F 0 = 0
  center : ∀ x, pd 0 F (tx 0 x) = 0
  sign : ∀ y, y 0 ≠ 0 → y 0 * pd 0 F y < 0

  /-- Mp3: the bend in transverse direction 1 has a unique strictly
    positive maximum at the fold, nondegenerate in all three variables. -/
  bend_peak : pd 1 F (tx 0 fold) = μ
  μ_pos : 0 < μ
  bend_strict : ∀ y, y ≠ tx 0 fold → pd 1 F y < μ
  bend_critical : fderiv ℝ (pd 1 F) (tx 0 fold) = 0
  bend_hess : ∀ v, v ≠ 0 → d2 (pd 1 F) (tx 0 fold) v v < 0
  fold_perp : pd 2 F (tx 0 fold) = 0
  fold_hess : pd 2 (pd 2 F) (tx 0 fold) < 0

  /-- Nd2: after the ordinary bias, the preferred branch attains
    a strictly higher stationary value than any other. -/
  best_strict : ∀ y, y ≠ tx 0 best →
    (∀ x, fderiv ℝ (ordinary F μ) y (tx 0 x) = 0) →
    ordinary F μ y < ordinary F μ (tx 0 best)
  best_critical : fderiv ℝ (ordinary F μ) (tx 0 best) = 0
  best_hess : ∀ v, v ≠ 0 → d2 (ordinary F μ) (tx 0 best) v v < 0

/-- Axial potential, stretched coordinates. -/
def stretched (p : Profile) (L : ℝ) (y : V 3) : ℝ :=
  p.slice (tx (L * y 0) (sp y))

/-- Long profiles approximating a fixed ideal shape, with small
frequency-change cost even for arbitrary test direction. -/
structure Long extends Ideal where
  p : ℝ → Profile
  good : ∀ᶠ L in atTop, (p L).Good
  quarter : ∀ᶠ L in atTop, (p L).Quarter
  support : ∀ s ∈ 𝓝 (-axis), ∀ᶠ L in atTop, (p L).Support s
  tends : ∀ y, TendsCAt ∞ atTop (fun L => (p L).stretched L) F y
  decay : ∀ k, Tendsto (fun x : ℝ × V 3 => jnorm k (fderiv ℝ ((p x.1).stretched x.1)) x.2)
    (atTop ×ˢ cocompact (V 3)) (𝓝 0)
  charge : ∀ᶠ L in atTop, ∀ n, rad n = 1 → ∀ z, |pd 0 ((p L).phi n) z| ≤ L ^ (-0.9 : ℝ)

class LongDesign : Prop where
  exists_long : Nonempty Long

export LongDesign (exists_long)

/-! ## Coordinate helpers -/

lemma axis_rad : rad axis = 1 := by
  simp [axis, rad]

lemma U_axis (z : V 4) : U axis z = z 0 - z 1 := by
  rw [← tx_sp z, U, Pulse.tx_dot, neg_dotProduct, axis, single_dotProduct]
  simp [sub_eq_add_neg]
  rfl

section
open SmoothBranching.Extensions

variable [PotentialTheory] {p : Profile}

lemma Good.cd_slice (hp : p.Good) : ContDiff ℝ ∞ p.slice :=
  (hp.cd_phi axis_rad).comp ((contDiff_apply ..).tx (contDiff_const.tx contDiff_id.sp))

lemma Good.slice_zero (hp : p.Good) : p.slice 0 = 0 := by
  rw [slice, Pi.zero_apply, sp_zero, tx_zero_zero, tx_zero_zero]
  exact (hp.potential_phi axis_rad).origin

lemma Good.phi_axis (hp : p.Good) (z : V 4) :
    p.phi axis z = p.slice (tx (z 0 - z 1) (sp (sp z))) := by
  rw [slice, tx_zero, sp_tx,
    ← (hp.potential_phi axis_rad).invariant (tx _ _) (z 1), L, axis, ← tx_single_zero,
    ← tx_smul, ← tx_smul, mul_one, smul_zero, ← tx_add, ← tx_add,
    add_zero, zero_add, sub_add_cancel]
  exact congrArg _ ((congrArg (tx (z 0)) (tx_sp _)).trans (tx_sp z)).symm

lemma Good.cd_stretched (hp : p.Good) (L : ℝ) : ContDiff ℝ ∞ (p.stretched L) :=
  hp.cd_slice.comp ((contDiff_const.mul (contDiff_apply ..)).tx contDiff_id.sp)

lemma Good.phi_stretched (hp : p.Good) {L : ℝ} (hL : L ≠ 0) (z : V 4) :
    p.phi axis z = p.stretched L (tx (U axis z / L) (sp (sp z))) := by
  rw [stretched, sp_tx, tx_zero, mul_div_cancel₀ _ hL, U_axis, hp.phi_axis]

end

variable {J : ℕ} {F G : V 3 → ℝ}

lemma cut_eq_iff :
    Taylor.cut J F = Taylor.cut J G ↔ F 0 = G 0 ∧ shape J F = shape J G := by
  rw [Taylor.cut_eq_iff]
  constructor
  · intro h
    refine ⟨by simpa only [Taylor.coeff_empty] using h 0 (by simp), ?_⟩
    exact funext fun s => h s (mem_marks.mp s.property).2
  · rintro ⟨h, h'⟩ s hs
    rcases eq_or_ne s 0 with rfl | hn
    · rw [Taylor.coeff_empty, Taylor.coeff_empty, h]
    · exact congrFun h' ⟨s, mem_marks.mpr ⟨hn, hs⟩⟩

lemma screenTrace_shape (hJ : 2 ≤ J) (h : ContDiffAt ℝ 2 F 0) :
    screenTrace hJ (shape J F) =
      ∑ i : Fin 2, d2 F 0 (tx 0 (Pi.single i 1)) (tx 0 (Pi.single i 1)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [d2, tx_single_succ, ← pd_pd_eq h]
  exact Taylor.coeff_coe (l := [i.succ, i.succ]) (by simpa using h)

lemma tendsto_shape {X : Type*} {l : Filter X} {f : X → V 3 → ℝ}
    (h : TendsCAt J l f F 0) :
    Tendsto (fun x => shape J (f x)) l (𝓝 (shape J F)) := by
  apply tendsto_pi_nhds.mpr
  intro s
  let L := s.val.toList
  have hk : (L.length : ℕ∞ω) ≤ J := by
    have : L.length ≤ J := by simpa [L] using (mem_marks.mp s.property).2
    exact_mod_cast this
  change Tendsto (fun x => pds L (f x) 0) l (𝓝 (pds L F 0))
  rw [pds_eq_iteratedFDeriv (h.contDiffAt.of_le hk)]
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin L.length => V 3) ℝ
    (fun k => Pi.single (L.get k) 1)
  have hf : Tendsto (fun x => (x, 0)) l (l ×ˢ 𝓝 (0 : V 3)) :=
    tendsto_id.prodMk tendsto_const_nhds
  apply ((A.continuous.tendsto _).comp ((h.tendsto_jet _ hk).comp hf)).congr'
  filter_upwards [hf.eventually (h.eventually_contDiffAt hk (by simp))] with x hx
  exact (pds_eq_iteratedFDeriv hx).symm

/-- Version of the jet prescription on parameter families. -/
theorem impulse_cut [ImpulseDesign] [PotentialTheory] (hJ : 2 ≤ J)
    {s : Set (V 3)} {w : V 3} (hu : rad w = 1) (hs : w ∈ interior s)
    {X : Type*} [TopologicalSpace X] {t : Set X} {f : X → V 3 → ℝ} {x : X}
    (hf : ∀ y ∈ t, TendsCAt J (𝓝[t] y) f (f y) 0)
    (hf0 : ∀ y ∈ t, f y 0 = 0)
    (hx : x ∈ t)
    (hneg : ∑ i : Fin 2, d2 (f x) 0 (tx 0 (Pi.single i 1)) (tx 0 (Pi.single i 1)) < 0) :
    ∃ p : X → Profile, ∃ v ∈ 𝓝[t] x, Family p v ∧
      ∀ y ∈ v, (p y).Support s ∧ Taylor.cut J (p y).slice = Taylor.cut J (f y) := by
  let j y := shape J (f y)
  have hj : screenTrace hJ (j x) < 0 := by
    rwa [screenTrace_shape hJ ((hf x hx).contDiffAt.of_le (by exact_mod_cast hJ))]
  obtain ⟨p, v, hv, hp, hp'⟩ := impulse_jet hJ hu hs hj
  have hc : ContinuousOn j t := fun y hy => tendsto_shape (hf y hy)
  refine ⟨p ∘ j, t ∩ j ⁻¹' v, inter_mem self_mem_nhdsWithin (hc x hx hv),
    hp.comp (hc.mono inter_subset_left) (fun _ h => h.2), ?_⟩
  intro y hy
  obtain ⟨h, h'⟩ := hp' _ hy.2
  exact ⟨h, cut_eq_iff.mpr ⟨by rw [hf0 y hy.1]; exact (hp.good _ hy.2).slice_zero, h'⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile
