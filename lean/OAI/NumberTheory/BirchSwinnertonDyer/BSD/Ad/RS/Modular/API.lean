module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.HeatCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Heat.Proof

/-! # Proximal iteration, API

For bounded, finite-period Lipschitz fields, the discounted W disk construction
gives the minimizer of transport energy plus a squared-distance penalty.
The variational characterization gives the evolution variational inequality (EVI).

* For Cool fields: universal W naturality, Lipschitz control.
* `cool_finite`, `prox_reg`, `prox_evi`: Cool and EVI on Lipschitz regular fields.
* `cool_limit`: passage to possibly unbounded, non-periodic limits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular
open scoped UpperHalfPlane MatrixGroups

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
  {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
  {f g : ℍ → X} {L : ℝ≥0}

namespace Cool

lemma prox_lip (hf : Cool f) (hl : LipschitzWith L f) (T : ℕ) :
    LipschitzWith (2^T * L) (prox T f) := by
  exact Heat.Proof.prox_lip hf hl T

lemma prox_move (hf : Cool f) (hl : LipschitzWith L f) (T : ℕ) (z : ℍ) :
    dist (prox T f z) (f z) ≤ 2 * 2^T * L := by
  exact Heat.Proof.prox_move hf hl T z

lemma prox_cool (hf : Cool f) (T : ℕ) : Cool (prox T f) := by
  constructor
  · obtain ⟨_,hl⟩ := hf.lipschitz
    exact ⟨_,hf.prox_lip hl T⟩
  · intro S p
    simpa only [← prox_add, Nat.add_right_comm S 1 T] using hf.converges (S+T) p

lemma prox_dist_le (hf : Cool f) (hg : Cool g) {D : ℝ} (h : ∀ z, dist (f z) (g z) ≤ D)
    (T : ℕ) (z : ℍ) :
    dist (prox T f z) (prox T g z) ≤ D := by
  exact Heat.Proof.prox_dist_le hf hg h T z

lemma prox_mem (hf : Cool f) {s : Set X} (hs : W.Stable s) (h : ∀ z, f z ∈ s)
    (T : ℕ) (z : ℍ) : prox T f z ∈ s := by
  exact Heat.Proof.prox_mem hf hs h T z

lemma prox_pre_smul (hf : Cool f) (g : SL(2,ℝ)) :
    Cool (f ∘ (g • ·)) ∧
      ∀ T, prox T (f ∘ (g • ·)) = prox T f ∘ (g • ·) := by
  exact Heat.Proof.prox_pre_smul hf g

lemma comp_iff {p : X → Y} (hp : W.Preserves p) (hd : Isometry p) :
    Cool (p ∘ f) ↔ Cool f := by
  exact Heat.Proof.comp_iff hp hd

lemma prox_comp (hf : Cool f) {p : X → Y} (hp : W.Preserves p) (hd : Isometry p)
    (T : ℕ) :
    prox T (p ∘ f) = p ∘ prox T f := by
  exact Heat.Proof.prox_comp hf hp hd T

lemma prox_tensor (hf : Cool f) {g : ℍ → Y} (hg : Cool g)
    {p : X → Y → Z} (hp : W.Preserves₂ p)
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2) :
    Cool (fun z ↦ p (f z) (g z)) ∧
      ∀ T, prox T (fun z ↦ p (f z) (g z)) = (fun z ↦ p (prox T f z) (prox T g z)) := by
  exact Heat.Proof.prox_tensor hf hg hp hd

lemma prox_equivariant (hf : Cool f) (g : SL(2,ℝ))
    {p : X → X} (hp : W.Preserves p) (hd : Isometry p)
    (h : ∀ z, f (g • z) = p (f z)) (T : ℕ) (z : ℍ) :
    prox T f (g • z) = p (prox T f z) := by
  change (prox T f ∘ _) z = _
  rw [← (hf.prox_pre_smul g).2, show f ∘ _ = p ∘ f from funext h, hf.prox_comp hp hd]
  rfl

end Cool

lemma cool_finite (hl : LipschitzWith L f) (hf : arena.Reg f) : Cool f := by
  exact Heat.Proof.cool_finite hl hf

lemma prox_reg (hl : LipschitzWith L f) (hf : arena.Reg f) (T : ℕ) :
    arena.Reg (prox T f) := by
  exact Heat.Proof.prox_reg hl hf T

/-- Iterated evolution variational inequality on bounded finite-period fields. -/
lemma prox_evi (hl : LipschitzWith L f) (hf : arena.Reg f) (hg : arena.Reg g) (T : ℕ) :
    d2sq (prox T f) g + coeff * T * arena.J (prox T f) ≤
      d2sq f g + coeff * T * arena.J g := by
  exact Heat.Proof.prox_evi hl hf hg T

/-- Passage to a possibly unbounded, non-periodic limit.
Use also with isometric W embeddings into a common ambient space
(`Cool.comp_iff`, `Cool.prox_comp`). -/
lemma cool_limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℍ → X}
    (h : ∀ᶠ i in l, LipschitzWith L (F i) ∧ arena.Reg (F i))
    (ht : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) :
    Cool f ∧ ∀ T z, Tendsto (fun i ↦ prox T (F i) z) l (𝓝 (prox T f z)) := by
  exact Heat.Proof.cool_limit h ht

end Modular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
