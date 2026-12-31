module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Local geometry for smooth futures

We allow also a cosmological term Λ; vacuum means Ric = Λ g.

For the Cauchy experiments around each horizon point, normalize to arbitrarily close to
Minkowski space, the horizon straightened as a piece of the null plane. Extend periodically,
vacuum only required about the center. We will perturb Cauchy data and solve a *reduced*
equation globally; constraint propagation and pre-side agreement are local.

Here `τ` will be fixed sufficiently small positive, related to the size of our box. The
*spacetime* rescaling can then be arbitrarily small to ensure all the closeness we need (the
side of the spatial periodic box is normalized to one).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

open PDE

def window (τ : ℝ) : Set ℝ := Ioo (-τ) (2 * τ)

def wide : Set ℝ := Ioo (-1) 1

/-- Distinguished point on the null sheet. -/
def center (τ : ℝ) : V 4 := tx τ (Pi.single 0 (-τ))

/-- The patch where we will separate tidal readings. -/
def patch (τ : ℝ) : Set (V 4) := Metric.ball (center τ) (τ / 2)

/-- Boxes span the full time window, and are centered *spatially* at zero. -/
def box (r τ : ℝ) : Set (V 4) :=
  slab (window τ) ∩ {p | ‖sp p‖ < r * τ}

/-- Signed depth relative to the null sheet. -/
def depth (p : V 4) : ℝ := p 0 + p 1

/-- The depth covector. -/
def ν : V 4 := Pi.single 0 1 + Pi.single 1 1

/-- The null sheet condition; only nonnegative times. -/
def Sheet (r τ : ℝ) (g : V 4 → Mat 4 4) : Prop :=
  ∀ x ∈ box r τ, 0 ≤ x 0 → depth x = 0 → bil (g x)⁻¹ ν ν = 0

/-- Allowed support for linear packets perturbing the spacetime metric. -/
structure Confined (τ : ℝ) (K : Set (V 4)) : Prop where
  closed : IsClosed K
  per : IsPeriodicSet4 K
  sub : K ∩ slab (window τ) ⊆ copies4 (box 50 τ)
  seam : K ∩ {p | p 0 = 0} ⊆ copies4 {p ∈ box 50 τ | 0 < depth p}

/-- The constant Minkowski metric. -/
def mink : V 4 → Mat 4 4 := fun _ => eta 4

/-- A smooth periodic symmetric two-tensor on the larger slab. -/
structure Wide (g : V 4 → Mat 4 4) : Prop where
  cd : ContDiffOn ℝ ∞ g (slab wide)
  per : PerOn wide g
  symm : ∀ p ∈ slab wide, (g p).IsSymm

/-- A property holding for all smooth periodic symmetric metrics close to Minkowski. -/
def NearFlat (P : (V 4 → Mat 4 4) → Prop) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {g : ι → V 4 → Mat 4 4},
    (∀ᶠ i in l, Wide (g i)) →
    TendsCOn ∞ l g mink (slab wide) →
    ∀ᶠ i in l, P (g i)

variable {r s τ : ℝ} {p : V 4}

lemma window_subset_wide (h : τ ≤ 1 / 2) : window τ ⊆ wide :=
  Ioo_subset_Ioo (by linarith) (by linarith)

lemma zero_mem_window (h : 0 < τ) : (0 : ℝ) ∈ window τ :=
  ⟨neg_lt_zero.mpr h, mul_pos (by norm_num) h⟩

lemma isOpen_window : IsOpen (window τ) := isOpen_Ioo

lemma isOpen_wide : IsOpen wide := isOpen_Ioo

lemma isOpen_patch : IsOpen (patch τ) := Metric.isOpen_ball

lemma isOpen_box : IsOpen (box r τ) :=
  (isOpen_slab isOpen_window).inter (isOpen_lt continuous_sp.norm continuous_const)

lemma continuous_depth : Continuous depth :=
  (continuous_apply 0).add (continuous_apply 1)

lemma ν_dotProduct (p : V 4) : ν ⬝ᵥ p = depth p := by
  rw [ν, add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
  rfl

lemma depth_center (τ : ℝ) : depth (center τ) = 0 := by
  unfold depth center
  rw [tx_zero]
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, tx_succ, Pi.single_eq_same]
  exact add_neg_cancel τ

lemma center_mem_patch (h : 0 < τ) : center τ ∈ patch τ :=
  Metric.mem_ball_self (half_pos h)

lemma norm_le_of_coord (h : ‖p 0‖ ≤ r) (hs : ‖sp p‖ ≤ r) : ‖p‖ ≤ r := by
  rw [← tx_sp p, norm_tx]
  exact max_le h hs

lemma center_norm_le (h : 0 ≤ τ) : ‖center τ‖ ≤ τ := by
  rw [center, norm_tx, Pi.norm_single, norm_neg, max_self, Real.norm_of_nonneg h]

lemma pos_of_mem_patch (hp : p ∈ patch τ) : 0 < τ := by
  linarith only [show 0 < τ / 2 from dist_nonneg.trans_lt hp]

lemma time_pos_of_mem_patch (hp : p ∈ patch τ) : 0 < p 0 := by
  have h : dist (p 0) ((center τ) 0) < τ / 2 := (dist_le_pi_dist ..).trans_lt hp
  rw [center, tx_zero, Real.dist_eq] at h
  linarith only [(abs_lt.mp h).1, pos_of_mem_patch hp]

lemma norm_lt_of_mem_patch (hp : p ∈ patch τ) : ‖p‖ < 2 * τ := by
  have h := pos_of_mem_patch hp
  rw [patch, Metric.mem_ball, dist_eq_norm] at hp
  linarith only [norm_sub_norm_le p (center τ), center_norm_le h.le, hp, h]

lemma patch_subset_slab : patch τ ⊆ slab (window τ) := by
  intro p hp
  exact ⟨(neg_lt_zero.mpr (pos_of_mem_patch hp)).trans (time_pos_of_mem_patch hp),
    lt_of_abs_lt ((norm_le_pi_norm p 0).trans_lt (norm_lt_of_mem_patch hp))⟩

lemma patch_subset_box (hr : 2 ≤ r) : patch τ ⊆ box r τ := by
  intro p hp
  exact ⟨patch_subset_slab hp, ((norm_sp_le p).trans_lt (norm_lt_of_mem_patch hp)).trans_le
    (mul_le_mul_of_nonneg_right hr (pos_of_mem_patch hp).le)⟩

lemma pos_of_mem_window {t : ℝ} (ht : t ∈ window τ) : 0 < τ := by
  linarith only [ht.1, ht.2]

lemma box_mono (h : r ≤ s) : box r τ ⊆ box s τ := by
  intro p hp
  exact ⟨hp.1, hp.2.trans_le (mul_le_mul_of_nonneg_right h (pos_of_mem_window hp.1).le)⟩

/-- A separation test: every global optical function distinguishes q and z.
In particular satisfied at distinct times on one timelike curve in the slab. -/
def Apart (τ : ℝ) (g : V 4 → Mat 4 4) (q z : V 4) : Prop :=
  ∀ u : V 4 → ℝ, (∀ x ∈ slab (window τ), ContDiffAt ℝ ∞ u x ∧
    bil (g x)⁻¹ (grad u x) (grad u x) = 0 ∧ grad u x ≠ 0) → u q ≠ u z

/-- Sufficiently many null tubes from positive-depth Cauchy data to post-side patch events. -/
def HasTubes (τ : ℝ) (g : V 4 → Mat 4 4) : Prop :=
  ∀ q ∈ patch τ, 0 < depth q → ∀ v e, bil (g q) v v < 0 → 0 < bil (g q) e e →
    ∀ B ⊆ patch τ, B.Finite → (∀ z ∈ B, Apart τ g q z) →
    ∃ K φ, Confined τ K ∧ Tube (window τ) K g q φ ∧ TT g q φ v e ∧ Disjoint B K

class TubeAPI : Prop where
  tubes : ∀ᶠ τ in 𝓝[>] (0 : ℝ), NearFlat (fun g => Sheet 100 τ g → HasTubes τ g)

/-- A mother metric is a smooth periodic symmetric tensor, vacuum in our box.
(Nondegeneracy there will be separately guaranteed by closeness to Minkowski.) -/
structure Mother (τ Λ : ℝ) (g : V 4 → Mat 4 4) : Prop where
  cd : ContDiff ℝ ∞ g
  per : PerOn univ g
  symm : ∀ p, (g p).IsSymm
  vac : ∀ p ∈ box 300 τ, Coord.ricci g p = Λ • g p

lemma Mother.wide {Λ : ℝ} {g : V 4 → Mat 4 4} (h : Mother τ Λ g) : Wide g :=
  ⟨h.cd.contDiffOn, h.per.mono (subset_univ _), fun p _ => h.symm p⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone
