module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM.Expansion
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic

/-!
# Handoff for smooth solutions

Before taking the closure in the Kerr-slab norm, we work only with smooth
solutions. We also defer the vacuum check, recording local AP representations
instead. The local chart maps are not assumed non-degenerate here: this will
follow from a posteriori estimates.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open Set Filter Kerr AP SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

abbrev Tensor := V 4 → Mat 4 4

/-- Pullback accounting for change of defining function. -/
def repull (Y : V 4 → V 4) (g : Tensor) : Tensor :=
  fun z => (x z / x (Y z)) ^ 2 • Coord.pullback Y g z

/-- Around the given point the AP state solves the equations
(better: on an open set containing the whole sphere). -/
structure Valid (k : ℕ∞ω) (s : Pt → State) (z : V 4) : Prop where
  depth : x z ∈ Ioo 0 2
  equiv : IsEquiv s
  ok : ∀ᶠ y in 𝓝 (z 0, x z), ∀ u : Q, u ≠ 0 →
    ContDiffAt ℝ k s (y, u) ∧ FullAt 1 1 s (y, u)

/-- A local AP solution giving the metric by (conformal) pullback. -/
def Presented (g : Tensor) (z : V 4) : Prop :=
  ∃ (Y : V 4 → V 4) (s : Pt → State),
    ContDiffAt ℝ ∞ Y z ∧ Valid ∞ s (Y z) ∧
    g =ᶠ[𝓝 z] repull Y (cg 1 s)

def PastBound (k : ℕ) (A : ℝ) (a : V 3) (g : Tensor) : Prop :=
  ∀ z ∈ pastZone A 0.02, ∀ r, z 0 - 4 * A ∈ Ioo (0.99 * r) (1.01 * r) →
    skyErr k (-1) r (back a g) z ≤ r ^ (-0.125 : ℝ)

def FutureBound (k : ℕ) (A : ℝ) (g : Tensor) : Prop :=
  ∀ z ∈ skyZone (4 * A) 0.02, ∀ r, 4 * A - z 0 ∈ Ioo (0.99 * r) (1.01 * r) →
    skyErr k 1 r g z ≤ r ^ (-0.125 : ℝ)

/-- Guarantees for a single smooth solution, excluding Kerr comparison. -/
structure Candidate (k : ℕ) (A : ℝ) (a : V 3) (c : Chest) (g : Tensor) : Prop where
  presented (z) : z ∈ zone 0.02 → Presented g z
  matchAP : Matches A 0.02 a g c
  affine (z) : z ∈ pastZone A 0.02 → ∀ U, bil (back a g z) (depthVec z) U = -U 0
  past : PastBound k A a g
  future : FutureBound k A g

/-- Agreement near past null infinity if the incoming states
coincide in some collar. The collar widens towards the spatial end. -/
def Lock (A : ℝ) (a : V 3) (c c' : Chest) (g g' : Tensor) : Prop :=
  c.S = c'.S → ∀ b : ℝ, 0 < b →
    (∀ p ∈ (Chest.late (7 * A)).set, p.w ≤ b → c.u p = c'.u p) →
    ∀ z ∈ pastZone A 0.02, (z 0 - 4 * A) * x z ≤ b * Real.exp (Real.log (z 0 - 4 * A) / 8) →
      back a g z = back a g' z

def skyDist (k : ℕ) (r : ℝ) (g g' : Tensor) (z : V 4) : ℝ :=
  bnorm2 k 0.5 (Coord.pullback (zoom r) g - Coord.pullback (zoom r) g') (zoom r⁻¹ z)

/-- Smooth samples for taking limits at parameter `α`. -/
def Sample (n : ℕ) (A : ℝ) (a : V 3) (α : ℝ) (c : Chest) : Prop :=
  c.Late ∞ (7 * A) ∧ Chest.Near n (7 * A) c (Chest.target a) (2 * α)

/-- The estimates we use in passing to limits. -/
structure RawPair (k : ℕ) (A : ℝ) (a : V 3) (c d : Chest) (g h : Tensor)
    (α β : ℝ) : Prop where
  candidate : Candidate k A a c g
  near : InClose k g (Model.g (tx 0 a)) α
  lock : Lock A a c d g h
  slab : InClose k g h β
  past (z) : z ∈ pastZone A 0.02 → ∀ r, z 0 - 4 * A ∈ Ioo (0.99 * r) (1.01 * r) →
    skyDist k r (back a g) (back a h) z ≤ β
  future (z) : z ∈ skyZone (4 * A) 0.02 → ∀ r, 4 * A - z 0 ∈ Ioo (0.99 * r) (1.01 * r) →
    skyDist k r g h z ≤ β

/-- Intermediate goal: the continuation operator on smooth samples. -/
structure Seed (k n : ℕ) (A : ℝ) (a : V 3) (α C : ℝ)
    (F : ADM.Expansion) (f : Chest → Tensor) : Prop where
  order : k + 2 ≤ n
  pair (c d β) : Sample n A a α c → Sample n A a α d → 0 < β →
    Chest.Near n (7 * A) c d β →
    RawPair k A a c d (f c) (f d) (C * α) (C * β)
  fits (c) : Sample n A a α c →
    (c.finalCharge A).Smooth ∧ ∀ j, F.Fits j (c.finalCharge A) (back a (f c))
  calm {θ : Quad} {c : Hy (Four → Chest)} :
    Ev (∀ i, Sample n A a α (c i)) → Ready θ n A c → θ.Calm InSlab (fun i => f (c i))

def SmoothGoal : Prop :=
  ∃ F : ADM.Expansion, ∀ k : ℕ, ∀ᶠ A : ℝ in atTop,
    ∃ (n : ℕ) (C δ : ℝ), k ≤ n ∧ 0 < C ∧ 0 < δ ∧
      ∀ a α, 0 < α → α ≤ δ → ‖a‖ ^ 2 ≤ α →
        ∃ f, Seed k n A a α C F f

/-! ## Elementary inclusions -/

variable {A : ℝ} {z : V 4}

lemma depth_std : Ioo (0 : ℝ) 0.62 ⊆ Ioo 0 2 :=
  Ioo_subset_Ioo le_rfl (by norm_num)

lemma zone_depth (hz : z ∈ zone 0.02) : x z ∈ Ioo 0 2 :=
  depth_std hz.2.1

lemma past_depth (h : GoodSize A) (hz : z ∈ pastZone A 0.02) : x z ∈ Ioo 0 2 :=
  ⟨hz.2.1, (h.past_small hz).trans (by norm_num)⟩

lemma compact_mem (h : GoodSize A) {p : Pt}
    (ht : p.v ∈ Ioo 0.02 (5.5 * A)) (hx : p.w ∈ Ioo 0 0.62) (hu : p.u ≠ 0) :
    p ∈ (Chest.late (7 * A)).set :=
  ⟨⟨le_trans (by norm_num [Chest.late]) ht.1.le, ht.2.le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) h.pos.le)⟩,
    ⟨hx.1.le, hx.2.le.trans (by norm_num [Chest.late])⟩, hu⟩

lemma radial_depth (a : V 3) (hz : z ∈ zone 0.02) : x (radial a z) ∈ Ioo 0 0.62 :=
  (x_radial a (zone_depth hz).2).symm ▸ hz.2.1

lemma early_valid {k : ℕ∞ω} (h : GoodSize A) (a : V 3)
    {c : Chest} (hc : c.Late k (7 * A))
    (hz : z ∈ zone 0.02) (ht : advanced z < 5.5 * A) :
    Valid k c.u (radial a z) := by
  refine ⟨depth_std (radial_depth a hz), hc.equiv, ?_⟩
  filter_upwards [
    continuous_fst.continuousAt (x := (radial a z 0, _)) (Ioo_mem_nhds hz.2.2 ht),
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds (radial_depth a hz))] with y hy hx u hu
  have hp : (y, u) ∈ (Chest.late (7 * A)).set := compact_mem h hy hx hu
  have e : Scri.lapse Scri.level = 1 := funext Scri.lapse_level
  exact ⟨hc.cd _ hp, e ▸ hc.full _ hp⟩

lemma Valid.ap {k : ℕ∞ω} {s : Pt → State} (h : Valid k s z)
    {p : Pt} (ht : p.v = z 0) (hx : p.w = x z) (hu : p.u ≠ 0) :
    ∀ᶠ q in 𝓝 p, q.u ≠ 0 ∧ ContDiffAt ℝ k s q ∧ FullAt 1 1 s q := by
  have ho := h.ok
  rw [← ht, ← hx] at ho
  filter_upwards [continuous_fst.continuousAt.eventually ho,
    continuous_snd.continuousAt.eventually_ne hu] with _ h hu using ⟨hu, h _ hu⟩

lemma repull_pb {Y : V 4 → V 4} (g : Tensor) (hd : x z ≠ 0) (hx : x (Y z) = x z) :
    repull Y g z = Coord.pullback Y g z := by
  rw [repull, hx, div_self hd, one_pow, one_smul]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
