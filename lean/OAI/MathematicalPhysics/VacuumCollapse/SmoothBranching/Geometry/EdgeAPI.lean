module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Roots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison

/-!
# Edge persistence API

Ac1–2. We need continuation results through calibration *without* losses
when changing or repeating the base geometry.

* `EdgeFacts`: intrinsic uniqueness (by finite past) and period, strict bunching
  in a split regime, extension across radial collars.
* `EdgeTransfer`:
  * Strong: stability of strict and crossing regimes, allowing transfer
    in `C^(J+5)` with *no loss of requirements for next transfer*,
    under fixed-period comparison.
  * Weak: repetition (possibly nonperiodic-in-the-short-period changes),
    transfer at tangency through any outcome and strict edge transfer.
    Uses absolute (ordinary-reference) weak convergence after correction
    at every translated window. Output no loss of regularity.

`EGood` adds simple margin requirements needed later (witness and probe placements).

The other major use of the persistence proofs (not via this API) is in the
raw sphere cycles. There the reference geometry can itself vary from window
to window.

In contrast to local persistence in phase space (Horizon theory), there is
no hypothesis locating the horizon; the result is stated with the intrinsic
edge. A key step in getting this is the global `FinitePast` argument for
the transferred horizon, including when the tangent station itself is
transferred near other tangent stations.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

open Bichar Set Filter Topology Ultra
open scoped ContDiff Matrix.Norms.Elementwise

/-! ## Setup -/

structure EdgeSetup (g : Met) (P a b : ℝ) (J : ℕ) : Prop where
  pos : 0 < P
  period : shift P g = g
  inner : 0 < a
  setup : Setup g a b
  large : 24 ≤ J
  high : ∀ x ∈ shell a b, ContDiffAt ℝ (J+5 : ℕ) g x

structure PinZone (a b : ℝ) (K : Set (V 3)) : Prop where
  compact : IsCompact K
  sub : Pin.cage K ⊆ shell a b

lemma EdgeSetup.pin {g : Met} {P a b : ℝ} {J : ℕ} {K : Set (V 3)}
    (hs : EdgeSetup g P a b J) (hK : PinZone a b K) :
    Pin.Setup g P K :=
  ⟨hs.pos, hs.period, hK.compact, fun x hx => hs.setup.regular x (hK.sub hx)⟩

structure EGood (g : Met) (P a b : ℝ) (creased : Bool) (J : ℕ) (K locus : Set (V 3)) :
    Prop extends Healthy g P a b creased J K where
  localized : ∀ e, Pin.Up g P K e → Pin.Trapped g (interior locus) e
  bounds : ∀ e, Pin.Up g P K e → creased = false →
    ∀ s x, (edge g a b).r s x ∈ Ioo 0.14 0.18

/-! ## Facts used independently of persistence -/

class EdgeFacts : Prop where
  eq_edge {h : Sheet} {g : Met} {a b : ℝ} (he : h.Edge g a b) :
    h = edge g a b

  periodic {h : Sheet} {g : Met} {P a b : ℝ} (he : h.Edge g a b)
    (hP : 0 < P) (hper : shift P g = g) :
    h.Periodic g P

  strictEdge {g : Met} {P a b : ℝ} {J : ℕ} {e : Phase}
    (h : NorthEdge g a b J e)
    (hP : 0 < P) (hper : shift P g = g)
    (hlt : mult g 0 e P < 1) :
    StrictEdge g a b J

  enlarge {h : Sheet} {g : Met} {P a b c d : ℝ}
    (he : h.Edge g a b) (hs : Setup g c d) (hc : 0 < c)
    (hP : 0 < P) (hper : shift P g = g)
    (hca : c ≤ a) (hbd : b ≤ d)
    (hrad : ∀ r ∈ Icc c a ∪ Icc b d, Radial g r) :
    h.Edge g c d

namespace Sheet.Edge
export EdgeFacts (eq_edge periodic enlarge)
end Sheet.Edge

namespace NorthEdge
export EdgeFacts (strictEdge)
end NorthEdge

section

variable {g : Met} {P a b : ℝ} {J : ℕ} {K loc : Set (V 3)} {e : Phase}

lemma Healthy.strictEdge_of_split [EdgeFacts] (h : Healthy g P a b false J K)
    (hP : 0 < P) (hper : shift P g = g) (hs : Pin.Split g P K e) :
    StrictEdge g a b J :=
  (h.north _ hs.toUp rfl).strictEdge hP hper hs.lt

variable [Pin.RootsAPI] {creased : Bool} {n : ℕ}

lemma Healthy.repeated (h : Healthy g P a b creased J K) (ht : Pin.Tangency g P K e)
    (hper : shift P g = g) (hn : 0 < n) :
    Healthy g (n * P) a b creased J K := by
  have ht' := ht.repeated hper hn
  exact ⟨.inr (.inr ⟨_, ht'⟩),
    fun e' hu => ht'.uniq e' hu.toTrapped ▸ h.north e ht.toUp⟩

lemma EGood.repeated (h : EGood g P a b creased J K loc) (ht : Pin.Tangency g P K e)
    (hper : shift P g = g) (hn : 0 < n) :
    EGood g (n * P) a b creased J K loc := by
  have ht' := ht.repeated hper hn
  exact ⟨h.toHealthy.repeated ht hper hn,
    fun e' hu => ht'.uniq e' hu.toTrapped ▸ h.localized e ht.toUp,
    fun _ _ => h.bounds e ht.toUp⟩

end

/-! ## Strong comparison -/

/-- Strong convergence through order J+5 on an open set a bit larger than
the shell; all with sliced condition there too (in particular, symmetry). -/
structure EdgeLimit {ι : Type*} (l : Filter ι) (g : ι → Met) (g₀ : Met) (P a b : ℝ)
    (J : ℕ) : Prop where
  seed : EdgeSetup g₀ P a b J
  setup : ∀ᶠ i in l, EdgeSetup (g i) P a b J
  strong : ∃ U, IsOpen U ∧ shell a b ⊆ U ∧ TendsCOn (J+5 : ℕ) l g g₀ U ∧
    (∀ x ∈ U, Sliced (g₀ x)) ∧ ∀ᶠ i in l, ∀ x ∈ U, Sliced (g i x)

def EdgeConvergence {ι : Type*} (l : Filter ι) (g : ι → Met) (g₀ : Met) (a b : ℝ) (J : ℕ) :
    Prop :=
  TendsCOn J l (fun i => (edge (g i) a b).state) (edge g₀ a b).state {v | rad v.2 = 1}

structure EdgeStability {ι : Type*} (l : Filter ι) (g : ι → Met) (g₀ : Met) (P a b : ℝ)
    (J : ℕ) : Prop where
  strict : StrictEdge g₀ a b J → (∀ᶠ i in l, StrictEdge (g i) a b J) ∧
    EdgeConvergence l g g₀ a b J
  healthy {creased K} : PinZone a b K → Healthy g₀ P a b creased J K →
    ∀ᶠ i in l, Healthy (g i) P a b creased J K
  good {creased K loc} : PinZone a b K → EGood g₀ P a b creased J K loc →
    ∀ᶠ i in l, EGood (g i) P a b creased J K loc
  converges {K e₀} : PinZone a b K → Healthy g₀ P a b false J K →
    Pin.Up g₀ P K e₀ → (∀ᶠ i in l, ∃ e, Pin.Up (g i) P K e) →
    EdgeConvergence l g g₀ a b J
  upper {K} {e : ι → Phase} {e₀} : PinZone a b K → Pin.Crossing g₀ P K →
    Pin.Up g₀ P K e₀ → (∀ᶠ i in l, Pin.Up (g i) P K (e i)) →
    Tendsto e l (𝓝 e₀)
  split {K e} : PinZone a b K → Pin.Split g₀ P K e →
    ∀ᶠ i in l, ∃ e', Pin.Split (g i) P K e'
  clear {K} : PinZone a b K → Pin.Clear g₀ P K →
    ∀ᶠ i in l, Pin.Clear (g i) P K

/-! ## Weak repetitions -/

/-- Comparison through all windows to a seed of period P₀.
The period of the actual geometry can be any (even unlimited) multiple of P₀.
Windows are centered at all integer multiples of P₀ (the seams). -/
structure EdgeRepeat (g : Hy Met) (P : Hy ℝ) (c : Hy Corr) (g₀ : Met) (P₀ a b : ℝ)
    (J : ℕ) : Prop where
  seed : EdgeSetup g₀ P₀ a b J
  setup : Ev (EdgeSetup g P a b J)
  periods : Ev (∃ n : ℕ, n * P₀ = P)
  corr_period : Ev (c.shift P = c)
  corr_high : Ev (∀ x ∈ shell a b, c.Regular (J+4 : ℕ) x)
  weak (i : Hy ℤ) : ∃ U, shell a b ⊆ U ∧
    Weak uf (fun _ => shift (i * P₀) g) (fun _ => c.shift (i * P₀)) g₀ U

/-- Plus needed near the tangency. -/
def PinPlus (g : Hy Met) (c : Hy Corr) (g₀ : Met) (P₀ : ℝ) (e : Phase) : Prop :=
  ∀ i : Hy ℤ, ∃ U, (∀ t, Through g₀ U 0 e t) ∧
    Plus uf (fun _ => shift (i * P₀) g) (fun _ => c.shift (i * P₀)) g₀ U

structure EdgeTracking (g : Hy Met) (c : Hy Corr) (g₀ : Met) (P₀ a b : ℝ) : Prop where
  tracks (i : Hy ℤ) : Sheet.Tracks 1 ((edge g a b).corrected c) (i * P₀) (edge g₀ a b)
  ordinary (i : Hy ℤ) : Sheet.Tracks 0 (edge g a b) (i * P₀) (edge g₀ a b)

structure EdgeRepeatStability (g : Hy Met) (P : Hy ℝ) (c : Hy Corr) (g₀ : Met)
    (P₀ a b : ℝ) (J : ℕ) : Prop where
  strict : StrictEdge g₀ a b J → Ev (StrictEdge g a b J) ∧
    EdgeTracking g c g₀ P₀ a b
  healthy {creased K e₀} : PinZone a b K → Healthy g₀ P₀ a b creased J K →
    Pin.Tangency g₀ P₀ K e₀ → PinPlus g c g₀ P₀ e₀ →
    Ev (Healthy g P a b creased J K)
  good {creased K loc e₀} : PinZone a b K → EGood g₀ P₀ a b creased J K loc →
    Pin.Tangency g₀ P₀ K e₀ → PinPlus g c g₀ P₀ e₀ →
    Ev (EGood g P a b creased J K loc)
  tracking {K e₀} : PinZone a b K → Healthy g₀ P₀ a b false J K →
    Pin.Tangency g₀ P₀ K e₀ → PinPlus g c g₀ P₀ e₀ →
    Ev (∃ e, Pin.Up g P K e) →
    EdgeTracking g c g₀ P₀ a b

  follows {K e₀} {e : Hy Phase} : PinZone a b K → Pin.Tangency g₀ P₀ K e₀ →
    Ev (Pin.Trapped g K e) → ∀ i : Hy ℤ,
      Sheet.Follows (pRay g 0 e) (i * P₀) (pRay g₀ 0 e₀)

/-! ## Transfer API -/

class EdgeTransfer : Prop where
  stability {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → Met} {g₀ : Met} {P a b : ℝ} {J : ℕ}
    (h : EdgeLimit l g g₀ P a b J) :
    EdgeStability l g g₀ P a b J
  repeating {g : Hy Met} {P : Hy ℝ} {c : Hy Corr}
    {g₀ : Met} {P₀ a b : ℝ} {J : ℕ}
    (h : EdgeRepeat g P c g₀ P₀ a b J) :
    EdgeRepeatStability g P c g₀ P₀ a b J

namespace EdgeRepeat
export EdgeTransfer (repeating)
end EdgeRepeat

namespace EdgeLimit
export EdgeTransfer (stability)
end EdgeLimit

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
