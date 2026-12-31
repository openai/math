module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Evolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Renewal estimates (He)

Interface for powers of high-pass monodromy with a mask, on the full torus.
The reference medium is accessible to finite-dimensional analysis; the actual
medium may depend on large-frequency or perturbation parameters. We use the
ultrapower throughout (of course constant sequences are allowed).

* `Cold`: growth rate for reference transport on all trapped rays. We estimate
  powers with no loss.
* `Renew`: strict red entry, rates there, and network of bridges and windows as
  in the renewal argument. Actual charts near bridges align (`Aligned`).
  We estimate powers with .01 loss.
* `Prepared`: actual medium, including compatibility of the equation to
  the budget. Can be used in the ordinary and detuning regimes with budget
  `Budget.base`. Also used in the large-K regime with polynomial budget.
* `RenewalAPI.cold`, `.renew`: the power estimates (`Growth`).
* `RenewalAPI.credit`: well-posedness bound, upgrading from one level if needed.
* `RenewalAPI.cold_chain`: variant with varying media from step to step.

Specialized versions for rougher true waves and other masks/equations are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open Ultra.Extensions
open scoped Extensions.Matrix

open Set Filter Micro Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "Fields " ι:arg => ℝ → WC 3 ι

variable {I : Type}

/-! ## Geometry and transport rates -/

def Regular [Fintype I] (P : ℝ) (w : Fields I) : Prop :=
  ∃ T, Icc 0 P ⊆ T ∧ WC.Region T 200000 w

def ham (w : Fields I) (t : ℝ) := (w t).p false

def rate [Fintype I] [DecidableEq I] (w : Fields I) (j t : ℝ) :=
  (w t).rate (Ground.dt w t) j false

/-- Extra attenuation rate of amplitudes, at very high frequencies. -/
def Damp.eta (d : Damp) (w : Fields I) (t : ℝ) (z : PS 3) : ℝ :=
  d.pulse t * d.mass * d.pad z.1 ^ 2 *
    ((-ham w t z + d.vel z.1 ⬝ᵥ z.2) / (2 * (w t).H z))

def Damp.full [Fintype I] [DecidableEq I] (d : Damp) (w : Fields I)
    (j t : ℝ) (z : PS 3) :=
  rate w j t z - d.eta w t z • (1 : Matrix I I ℂ)

/-- If enabled, damping obeys a sign condition at reference. -/
def Law (P : ℝ) (w : Fields I) (d : Damp) (k : Hy ℝ) : Prop :=
  d.Good P ∧ (Ev (k = 0) ∨ (Ev (1 ≤ k) ∧
    ∀ t ∈ Icc 0 P, ∀ z : PS 3, z.2 ≠ 0 → 0 ≤ d.eta w t z))

section
variable [Fintype I] [DecidableEq I]

abbrev Cold (P : ℝ) (w : Fields I) (j : ℝ) (E : Set Sky) (r : ℝ) :=
  Decays P (ham w) (rate w j) E r

/-- Geometry and transport hypotheses for renewal.
Reference `w` is standard. Actual `v` comes with aligned chart laws at
bridges. If there can be detuning, the wall error is limited depending on the
damping frequency `k`, and the full attenuation achieves a very strong rate. -/
def Renew (P : ℝ) (w : Fields I) (j : ℝ) (E : Set Sky) (r : ℝ) (d : Damp)
    (k : Hy ℝ) (v : Hy (Fields I)) : Prop :=
  ∃ (R : Set Sky) (B : Set (PS 3)) (c : Vanes) (L : ℝ) (D : Hy ℝ) (a : Hy Vanes),
    Channel P (ham w) (rate w j) E R B c r ∧
    Aligned P (ham w) B c L D (ham v) a ∧
    (Ev (D = 0) ∨
     (Ev (1 ≤ k ∧ D * Real.log (max k 2) ≤ L * P / 10^5) ∧
      ∀ z ∈ B, Rate P (ham w) (d.full w j) (-2 * L) z))

end

/-! ## Actual media -/

section
variable [Fintype I]

def delta (w v : Fields I) (t : ℝ) (x : V 3) : ℝ :=
  ‖(v t).a x - (w t).a x‖ +
  ‖fderiv ℝ (Ground.uncurry fun s => (v s).a) (tx t x) -
    fderiv ℝ (Ground.uncurry fun s => (w s).a) (tx t x)‖ +
  ‖(v t).b x - (w t).b x‖

def Close (P : ℝ) (w : Fields I) (v : Hy (Fields I)) : Prop :=
  ∀ (t : Hy ℝ), Ev (t ∈ Icc 0 P) → ∀ x : Hy (V 3), delta w v t x ≺ 1

/-- A tiny escape potential with negative derivative along rays.
To absorb the effect of even very large first derivatives near an axis. -/
structure Minorant (b : Budget) (P : ℝ) (w : Fields I) (v : Hy (Fields I))
    (g : Hy (ℝ → PS 3 → ℝ)) : Prop where
  closeA {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P)) (x : Hy (V 3)) :
    ‖(v t).a x - (w t).a x‖ ≺ 1
  path : Ev (∃ T, Icc 0 P ⊆ T ∧ IsOpen T ∧ HPath T 50000 0 g)
  jet {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P)) {z : Hy (PS 3)} (hz : Ev (rad z.2 = 1)) :
    JetAt b 50000 1 (Function.uncurry g) (t, z)
  small {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P)) {z : Hy (PS 3)} (hz : Ev (z.2 ≠ 0)) :
    g t z ≺ 1
  slope : Ev (∀ t ∈ Icc 0 P, ∀ z : PS 3, z.2 ≠ 0 →
    delta w v t z.1 ≤ -(hTime g t z + hamApply (ham v t) (g t) z))

/-- Heavy regularity inputs; not dependent on the level where
power estimates are used. -/
structure Medium (b : Budget) (P : ℝ) (w : Fields I) (v : Hy (Fields I)) : Prop where
  reg : Ev (Regular P v)
  limited : WC.Limited b (Icc 0 P) 200000 v
  drift : Close P w v ∨ ∃ g : Hy (ℝ → PS 3 → ℝ), Minorant b P w v g

end

def Scaled (b : Budget) (c : Hy (ParaCfg 3)) : Prop :=
  (∃ st : Stencil 3, Ev (c.stencil = st)) ∧ c.scale ≲[b] 1

section
variable [Fintype I]

def Clean (b : Budget) (P : ℝ) (v : Hy (Fields I)) : Prop :=
  ∀ n : ℕ, WC.Limited b (Icc 0 P) n v ∧
    Ev (∃ T, Icc 0 P ⊆ T ∧ WC.Region T n v)

/-- Which wave equations are allowed. For the paradifferential
one, full coarse block required at least in principal terms.
For the true wave equation we require extra smoothness. -/
def Allowed (b : Budget) (P : ℝ) (v : Hy (Fields I)) (c : Hy (WaveChoice 3)) : Prop :=
  (∃ s t : Hy (ParaCfg 3), Scaled b s ∧ Scaled b t ∧ Ev (s.coarse = true ∧ c = .para s t)) ∨
  (Clean b P v ∧ Ev (c = .actual))

def Credit (b : Budget) (P : ℝ) (v : Hy (Fields I)) (d : Damp) (k : Hy ℝ)
    (c : Hy (WaveChoice 3)) (j : ℝ) : Prop :=
  ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (∀ s t, s ≤ t → Icc s t ⊆ Icc 0 P →
    WP (fun _ => wg (waveWt j)) s t (wave c d k v) C)

/-- Includes availability of WP at level one for the large-budget case. -/
structure Prepared (b : Budget) (P : ℝ) (w : Fields I) (v : Hy (Fields I))
    (d : Damp) (k : Hy ℝ) (c : Hy (WaveChoice 3)) : Prop where
  medium : Medium b P w v
  allowed : Allowed b P v c
  base : b = .base ∨ Credit b P v d k c 1

end

/-! ## Mask and pass -/

/-- Spatial cutoff. -/
structure Fence (V : Set Sky) (χ : SmoothBranching.V 3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  per : TPer χ
  nonneg (x) : 0 ≤ χ x
  le (x) : χ x ≤ 1
  mem {z : PS 3} (hz : z.2 ≠ 0) (hx : χ z.1 ≠ 0) : sky z ∈ V

/-- Allowed high pass: averaged inward smoothing subtracted from identity
(or a Fourier cutoff). This threshold leaving every bounded region in the
budget is used to select a sufficiently large but budget-bounded threshold. -/
def Pass (b : Budget) (μ : ℝ) (H : Hy (FOp 3 I I)) : Prop :=
  (∃ (st : Stencil 3) (len : ℕ) (n : Hy ℕ), Design st len μ ∧
    1 ≺[b] dyad n ∧ Ev (H = HP st n len)) ∨
  (1 ≤ μ ∧ ∃ K : Hy ℝ, 1 ≺[b] K ∧ Ev (0 < K ∧ H = FHP K))

/-! ## Power bounds -/

def Grows (P r : ℝ) (u v : Wt I) (T : Op I I) (C : ℝ) : Prop :=
  ∀ n : ℕ, Bd u v (T ^ n) (C * Real.exp (r * (n * P)))

def Growth (b : Budget) (P r : ℝ) (u v : Wt I) (T : Hy (Op I I)) : Prop :=
  ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (Grows P r u v T C)

def Match (P : ℝ) (v v' : Fields I) : Prop := (v P).a = (v' 0).a

def Matches (P : ℝ) (m : ℕ) (v : ℕ → Fields I) : Prop :=
  ∀ i, i + 1 < m → Match P (v i) (v (i + 1))

local notation "WeOp " ι:arg => FOp 3 (Bool × ι) (Bool × ι)

/-- Renewal contract for heavy waves. Input rates are offset by
`ε` since the high pass is allowed symbol amplitude `exp (ε*P)`.
Indicated neighborhoods are standard even in renewal (where they may be
selected after specifying actual wave).

Assumptions `b = .base ∨ s ≤ j`:
in the ordinary/detuning cases use base budget, so levels unrestricted.
To work with variable, expensive coefficients (large-K) a larger budget
can be used if the level is high enough and level-one WP is available.
-/
class RenewalAPI : Prop where
  captured {I : Type} [Fintype I] [DecidableEq I]
      {P r : ℝ} {T : Set ℝ} {p : ℝ → PS 3 → ℝ} {l : ℝ → PS 3 → Matrix I I ℂ} {E : Set Sky}
      (hP : 1 ≤ P) (hT : Icc 0 P ⊆ T)
      (hp : Hamilton T 100000 p) (hl : HPath T 100000 0 l)
      (h : Captured P p l E r) :
    Decays P p l E r

  cold_of_captured {I : Type} [Fintype I] [DecidableEq I]
      {P j r : ℝ} {w : Fields I} {E : Set Sky}
      (hP : 1 ≤ P) (hw : Regular P w)
      (h : Captured P (ham w) (rate w j) E r) :
    Cold P w j E r

  stationary {I : Type} [Fintype I] {P : ℝ} {w : Fields I}
      (hw : Regular P w) (b : Budget) :
    Medium b P w w

  persist {I : Type} [Fintype I] [DecidableEq I]
      {P j r : ℝ} {w : Fields I} {E : Set Sky}
      (hP : 1 ≤ P) (hw : Regular P w) (hc : Cold P w j E r) :
    ∃ r' < r, ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ v : Hy (Fields I), Close P w v → Ev (Regular P v) →
        Ev (Cold P v j (closure V) r')

  design (st : Stencil 3) {μ : ℝ} (hμ : 1 < μ) :
    ∀ᶠ len in atTop, Design st len μ

  credit {I : Type} [Fintype I] {P : ℝ} {w : Fields I} {d : Damp} {k : Hy ℝ}
      {b : Budget} {v : Hy (Fields I)} {c : Hy (WaveChoice 3)} {j : ℝ}
      (hP : 1 ≤ P) (hw : Regular P w) (hd : Law P w d k)
      (ha : Prepared b P w v d k c) (hj : b = .base ∨ 1 ≤ j) :
    Credit b P v d k c j

  cold_chain {I : Type} [Fintype I] [DecidableEq I]
      {P j r ε : ℝ} {w : Fields I} {E : Set Sky}
      (hP : 1 ≤ P) (hw : Regular P w)
      (hc : Cold P w j E (r - ε)) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {b : Budget} {d : Damp} {k : Hy ℝ} {c : Hy (WaveChoice 3)}
        {m : Hy ℕ} {v : Hy (ℕ → Fields I)} {χ : SmoothBranching.V 3 → ℝ} {H : Hy (WeOp I)},
      (b = .base ∨ 2 ≤ j) → Law P w d k →
      (∀ i : Hy ℕ, Ev (i < m) → Prepared b P w (v i) d k c) →
      Ev (Matches P m v) → Fence V χ → Pass b (Real.exp (ε * P)) H →
      OBd b (waveWt j) (waveWt j)
        (chain (fun i => wall χ ∘ₗ period P j (wave c d k (v i)) ∘ₗ H) 0 m)
        (Real.exp (r * (m * P)))

  renew {I : Type} [Fintype I] [DecidableEq I]
      {P j r ε : ℝ} {w : Fields I} {E : Set Sky}
      {d : Damp} {k : Hy ℝ} {v : Hy (Fields I)}
      (hP : 1 ≤ P) (hw : Regular P w) (hr : -2 ≤ r)
      (hε : ε ∈ Icc 0 0.1) (hd : Law P w d k)
      (hc : Renew P w j E (r - ε) d k v) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {b : Budget} {c : Hy (WaveChoice 3)}
        {χ : SmoothBranching.V 3 → ℝ} {H : Hy (WeOp I)},
      (b = .base ∨ 4 ≤ j) → Prepared b P w v d k c → Ev (Match P v v) →
      Fence V χ → Pass b (Real.exp (ε * P)) H →
      Growth b P r (waveWt j) (waveWt (j - 0.01))
        (wall χ ∘ₗ period P j (wave c d k v) ∘ₗ H)

section

variable {P r : ℝ} {b : Budget} {u v : Wt I} {T : Hy (Op I I)}

lemma Growth.pow (h : Growth b P r u v T) (m : Hy ℕ) :
    OBd b u v (T ^ m) (Real.exp (r * (m * P))) := by
  obtain ⟨C, hc, h⟩ := h
  refine ⟨C * Real.exp (r * (m * P)), h.mono fun hv => hv _, ?_⟩
  simpa only [one_mul] using hc.mul (.refl (Real.exp (r * (m * P))))

lemma Growth.of_pow
    (h : ∀ m : Hy ℕ, OBd b u v (T ^ m) (Real.exp (r * (m * P)))) :
    Growth b P r u v T := by
  obtain ⟨C, hc, -, he⟩ := (opGauge_evValid u v).uniform (fun _ : ℕ => True)
    (fun m => T ^ m) (fun m => Real.exp (r * (m * P))) (fun m _ => h m)
  refine ⟨C, hc, he.mono fun he m => ?_⟩
  simpa only [Real.abs_exp] using! he m trivial

end

lemma RenewalAPI.cold [RenewalAPI]
    [Fintype I] [DecidableEq I] {P j r ε : ℝ} {w : Fields I} {E : Set Sky}
    (hP : 1 ≤ P) (hw : Regular P w)
    (hc : Cold P w j E (r - ε)) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {b : Budget} {d : Damp} {k : Hy ℝ} {v : Hy (Fields I)}
        {c : Hy (WaveChoice 3)} {χ : SmoothBranching.V 3 → ℝ} {H : Hy (WeOp I)},
      (b = .base ∨ 2 ≤ j) → Law P w d k →
      Prepared b P w v d k c → Ev (Match P v v) →
      Fence V χ → Pass b (Real.exp (ε * P)) H →
      Growth b P r (waveWt j) (waveWt j)
        (wall χ ∘ₗ period P j (wave c d k v) ∘ₗ H) := by
  obtain ⟨V, ho, he, hg⟩ := RenewalAPI.cold_chain hP hw hc
  refine ⟨V, ho, he, fun {_ _ _ v _ _ _} hj hd ha hm hχ hH => Growth.of_pow fun m => ?_⟩
  have hm' : Ev (Matches P m (fun _ => v)) := hm.mono fun h _ _ => h
  simpa only [chain_const, Nat.sub_zero] using hg hj hd (fun _ _ => ha) hm' hχ hH

/-! ## Helpers -/

variable {P : ℝ} {b : Budget}

lemma Regular.of_region [Fintype I] {T : Set ℝ} {w : Fields I}
    (h : WC.Region T 200000 w) (hs : Icc 0 P ⊆ T) :
    Regular P w := ⟨_, hs, h⟩

lemma Law.off {w : Fields I} {d : Damp} (hd : d.Good P) : Law P w d 0 :=
  ⟨hd, .inl (.of_forall rfl)⟩

lemma Law.no_damp (w : Fields I) : Law P w 0 0 :=
  .off (Damp.zero_good _)

lemma Close.self [Fintype I] (w : Fields I) : Close P w w := by
  intro t _ x
  simp only [delta, sub_self, norm_zero, add_zero]
  exact Little.zero.strict (.of_forall one_ne_zero)

lemma RenewalAPI.strict [RenewalAPI] [Fintype I] [DecidableEq I]
    {j r : ℝ} {w : Fields I} {E : Set Sky}
    (hP : 1 ≤ P) (hw : Regular P w) (hc : Cold P w j E r) :
    ∃ r' < r, Cold P w j E r' := by
  obtain ⟨r', hr', V, -, he, hc'⟩ := RenewalAPI.persist hP hw hc
  obtain ⟨_, hv⟩ := (hc' w (.self _) (.of_forall hw)).exists
  exact ⟨_, hr', hv.subset hc.compact.isClosed (he.trans subset_closure)⟩

lemma Scaled.const (c : ParaCfg 3) : Scaled b c :=
  ⟨⟨_, .of_forall (show c.stencil = c.stencil from rfl)⟩, b.of_bound (.const _)⟩

section
variable [Fintype I] {v : Hy (Fields I)}

lemma Allowed.para {s t : Hy (ParaCfg 3)}
    (hs : Scaled b s) (ht : Scaled b t) (hc : Ev (s.coarse = true)) :
    Allowed b P v (.para s t) :=
  .inl ⟨s, t, hs, ht, hc.and (.of_forall rfl)⟩

lemma Allowed.para_const (s t : ParaCfg 3) (hc : s.coarse = true) :
    Allowed b P v (.para s t) :=
  .para (.const s) (.const t) (.of_forall hc)

lemma Allowed.actual (h : Clean b P v) :
    Allowed b P v .actual :=
  .inr ⟨h, .of_forall rfl⟩

end

lemma Pass.hp {st : Stencil 3} {len : ℕ} {μ : ℝ} {n : Hy ℕ}
    (h : Design st len μ) (hn : 1 ≺[b] dyad n) :
    Pass (I := I) b μ (HP st n len) :=
  .inl ⟨st, len, n, h, hn, .of_forall rfl⟩

lemma Pass.fhp {μ : ℝ} {K : Hy ℝ}
    (h : 1 ≤ μ) (hk : 1 ≺[b] K) (hk' : Ev (0 < K)) :
    Pass (I := I) b μ (FHP K) :=
  .inr ⟨h, K, hk, hk'.and (.of_forall rfl)⟩

lemma Fence.subset {U U' : Set Sky} {χ : V 3 → ℝ} (h : Fence U χ) (hu : U ⊆ U') :
    Fence U' χ :=
  { h with mem := fun hz hx => hu (h.mem hz hx) }

lemma Fence.mul {U : Set Sky} {χ g : V 3 → ℝ} (h : Fence U χ) (hg : Fence univ g) :
    Fence U (fun x => χ x * g x) where
  smooth := h.smooth.mul hg.smooth
  per x k := congrArg₂ (· * ·) (h.per x k) (hg.per x k)
  nonneg x := mul_nonneg (h.nonneg x) (hg.nonneg x)
  le x := (mul_le_of_le_one_left (hg.nonneg x) (h.le x)).trans (hg.le x)
  mem hz hx := h.mem hz (left_ne_zero_of_mul hx)

/-- Bases where the entire fiber lies in a set. -/
def floorSet (E : Set Sky) : Set (V 3) :=
  {x | ∀ ξ : V 3, ξ ≠ 0 → sky (x, ξ) ∈ E}

lemma floorSet_deck (E : Set Sky) (x : V 3) (k : Λ 3) :
    x + grid k ∈ floorSet E ↔ x ∈ floorSet E :=
  forall_congr' fun ξ => forall_congr' fun _ =>
    (congrArg (· ∈ E) (sky_deck (x, ξ) k)).to_iff

variable {E U : Set Sky}

lemma floorSet_mono (h : E ⊆ U) : floorSet E ⊆ floorSet U :=
  fun _ hx ξ hξ => h (hx ξ hξ)

lemma closed_floorSet (h : IsClosed E) : IsClosed (floorSet E) := by
  unfold floorSet
  rw [ofPred_forall]
  refine isClosed_iInter fun ξ => ?_
  rw [ofPred_forall]
  refine isClosed_iInter fun hξ => h.preimage (show Continuous (fun x => sky (x, ξ)) from ?_)
  exact continuous_iff_continuousAt.mpr fun _ =>
    (continuousAt_sky hξ).comp (continuousAt_id.prodMk_nhds continuousAt_const)

lemma open_floorSet (h : IsOpen E) : IsOpen (floorSet E) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hs : {x} ×ˢ {ξ | rad ξ = 1} ⊆ interior (sky ⁻¹' E) := by
    rintro ⟨_, ξ⟩ ⟨rfl, hξ : rad ξ = _⟩
    have hn := rad_pos_iff.mp (hξ.symm ▸ zero_lt_one)
    exact mem_interior_iff_mem_nhds.mpr (continuousAt_sky hn (h.mem_nhds (hx ξ hn)))
  obtain ⟨_, _, ho, -, hl, hr, hf⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_rad_eq _) isOpen_interior hs
  refine mem_of_superset (ho.mem_nhds (hl rfl)) (fun y hy ξ hξ => ?_)
  rw [← sky_dil _ (inv_pos.mpr (rad_pos_iff.mpr hξ))]
  change (y, dir ξ) ∈ sky ⁻¹' E
  exact interior_subset (hf ⟨hy, hr (rad_dir hξ)⟩)

/-- Cutoff available in any open collar. -/
lemma exists_fence (he : IsClosed E) (hu : IsOpen U) (hs : E ⊆ U) :
    ∃ χ, Fence U χ ∧ ∀ᶠ x in 𝓝ˢ (floorSet E), χ x = 1 := by
  obtain ⟨χ, hp, hc, hb, h1, h0⟩ := PDE.exists_contDiff_cutoff _ _
    (floorSet_deck E) (closed_floorSet he)
    (fun x k => not_congr (floorSet_deck U x k)) (open_floorSet hu).isClosed_compl
    (disjoint_compl_right.mono_left (floorSet_mono hs))
  refine ⟨χ, ⟨hc, hp, fun x => (hb x).1, fun x => (hb x).2, fun {z} hz hx => ?_⟩, h1⟩
  have hu : z.1 ∈ floorSet U := by
    by_contra hn
    exact hx (subset_of_mem_nhdsSet h0 hn)
  exact hu _ hz

lemma exists_fence_inflate {K : Set (V 3)} (hk : IsClosed (inflate K))
    (hu : IsOpen U) (hs : inflate K ⊆ U) :
    ∃ χ, Fence U χ ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨χ, h, he⟩ := exists_fence hk hu hs
  have hsub : K ⊆ floorSet (inflate K) :=
    fun _ hx _ hξ => sky_mem_inflate hξ hx
  exact ⟨χ, h, he.filter_mono (nhdsSet_mono hsub)⟩

/-! ## Selecting a threshold

Often we need to meet many conditions with a single high-pass threshold.
We put all conditions, possibly universally quantified over solution
paths, ranges of data, etc., into a single internal predicate. Allow costs
up to a variable threshold M and require the high-pass frequency ≥ M.
Similarly local conditions near a given setting can use tolerance 1/M.
-/

lemma threshold (b : Budget) (p : Hy (ℝ → Prop))
    (h : ∀ M : Hy ℝ, Ev (0 < M) → 1 ≺[b] M → Ev (p M)) :
    ∃ M₀ : Hy ℝ, M₀ ≲[b] 1 ∧ Ev (1 ≤ M₀ ∧ ∀ M ≥ M₀, p M) := by
  obtain ⟨C, hC, hc, he⟩ := b.uniform (fun M => 0 < M ∧ ¬p M) id (fun _ => 1)
    (fun M hM => by_contra fun hn =>
      ev_not.mp (hM.mono And.right) (h M (hM.mono And.left) hn))
  refine ⟨max 1 (2 * C), b.bound_one.mpr
    (b.max_ok (b.const _) (b.mul (b.const _) hC)), ?_⟩
  filter_upwards [hc, he] with i hc he
  refine ⟨le_max_left _ _, fun M hM => ?_⟩
  have ht : 2 * C ≤ M := (le_max_right _ _).trans hM
  have hp : 0 < M := lt_of_lt_of_le (by positivity) ht
  by_contra hn
  have := he M ⟨hp, hn⟩
  rw [id_eq, abs_of_pos hp, abs_one, mul_one] at this
  exact (not_le_of_gt (by linarith only [hc, ht])) this

lemma threshold_std (p : Hy (ℝ → Prop))
    (h : ∀ M : Hy ℝ, Ev (0 < M) → 1 ≺ M → Ev (p M)) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ Ev (∀ M ≥ M₀, p M) := by
  obtain ⟨M, hM, he⟩ := threshold .base p (fun M hm h' => h M hm h'.strict)
  obtain ⟨C, -, hC⟩ := Budget.bound_base.mp hM
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  filter_upwards [he, hC] with i he hC
  rw [abs_one, mul_one] at hC
  exact fun x hx => he.2 x ((le_abs_self _).trans (hC.trans ((le_max_right _ _).trans hx)))

lemma dyad_above {M : ℝ} (hM : 1 ≤ M) : ∃ n, M < dyad n ∧ dyad n ≤ 2 * M := by
  obtain ⟨n, hn, hm⟩ := exists_nat_pow_near hM one_lt_two
  exact ⟨_, hm, by rw [dyad, pow_succ']; exact mul_le_mul_of_nonneg_left hn zero_le_two⟩

lemma pick_dyad (b : Budget) (p : Hy (ℕ → ℝ → Prop))
    (h : ∀ n : Hy ℕ, 1 ≺[b] dyad n →
      ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (p n C)) :
    ∃ n₀ : Hy ℕ, dyad n₀ ≲[b] 1 ∧
      Ev (∀ n ≥ n₀, ∃ C, |C| ≤ dyad n₀ ∧ p n C) := by
  obtain ⟨M₀, hc, he⟩ := threshold b
    (fun M => ∀ n, M ≤ dyad n → ∃ C, |C| ≤ M ∧ p n C) (by
      intro M hm hM
      refine ev_forall.mpr fun n => ?_
      refine ev_imp.mpr fun hn => ?_
      have hmn : M ≲[b] dyad n := b.of_bound (.of_le (hm.mono le_of_lt) hn)
      obtain ⟨C, hc, he⟩ := h n (fun he => hM (hmn.trans he))
      have hcm : C ≺[b] M := fun h => hM (h.trans hc)
      filter_upwards [hm, he, hcm.strict.lt] with i hm he hlt
      exact ⟨C, hlt.le.trans_eq (abs_of_pos hm), he⟩)
  obtain ⟨n, hn⟩ := ev_exists.mp (he.mono fun h => dyad_above h.1)
  have h2 : 2 * M₀ ≲[b] 1 := b.bound_one.mpr (b.mul (b.const _) (b.bound_one.mp hc))
  refine ⟨n, (b.of_bound (.of_le (.of_forall (dyad_pos _).le) (hn.mono And.right))).trans h2, ?_⟩
  filter_upwards [he, hn] with i he hn
  exact fun n' h => he.2 _ hn.1.le _ (pow_le_pow_right₀ one_le_two h)

lemma growth_dyad {r : ℝ} {u v : Wt I} (T : Hy (ℕ → Op I I))
    (h : ∀ n : Hy ℕ, 1 ≺[b] dyad n → Growth b P r u v (T n)) :
    ∃ n₀ : Hy ℕ, dyad n₀ ≲[b] 1 ∧
      Ev (∀ n ≥ n₀, Grows P r u v (T n) (dyad n₀)) := by
  obtain ⟨n₀, hn, he⟩ := pick_dyad b (fun n => Grows P r u v (T n)) h
  refine ⟨_, hn, ?_⟩
  filter_upwards [he] with i he
  intro n hn m
  obtain ⟨_, hc, hg⟩ := he n hn
  exact (hg m).mono (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc) (Real.exp_pos _).le)

lemma fixed_of_dyad_le {n : Hy ℕ} (h : dyad n ≲[.base] 1) :
    ∃ m : ℕ, Ev (n = m) := by
  obtain ⟨C, -, hc⟩ := Budget.bound_base.mp h
  obtain ⟨N, hN, -⟩ := dyad_above (le_max_left 1 C)
  have he : Ev (n ∈ Iic N) := by
    filter_upwards [hc] with i hc
    rw [abs_one, mul_one] at hc
    by_contra hn
    have hle : dyad N ≤ dyad n := pow_le_pow_right₀ one_le_two (le_of_not_ge hn)
    exact hN.not_ge (hle.trans (((le_abs_self _).trans hc).trans (le_max_right _ _)))
  obtain ⟨m, _, hm⟩ := (Set.finite_Iic N).isCompact.exists_near he
  exact ⟨m, hm.ev (show ∀ᶠ n in 𝓝 m, n = m by simp)⟩

lemma growth_dyad_std {r : ℝ} {u v : Wt I} (T : Hy (ℕ → Op I I))
    (h : ∀ n : Hy ℕ, 1 ≺[.base] dyad n → Growth .base P r u v (T n)) :
    ∃ n₀ : ℕ, Ev (∀ n ≥ n₀, Grows P r u v (T n) (dyad n₀)) := by
  obtain ⟨n₀, hn, he⟩ := growth_dyad T h
  obtain ⟨n, h⟩ := fixed_of_dyad_le hn
  refine ⟨n, ?_⟩
  filter_upwards [h, he] with i hi he
  rwa [hi] at he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He
