module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Listen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Extension
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Motions in a wide market

Clusters varied in letter scores and intercepts remain regular in
a neighborhood of a valid cluster, and move with blends everywhere.
Here we vary the supporting data; measurements can vary separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open Filter
open scoped Topology

variable {N L : Type} [Nontrivial N] [Finite L] [VerticalSystem]
variable (B : Samples N)

namespace Cluster

variable (r : Cluster N L)

omit [VerticalSystem] [Nontrivial N] [Finite L] in
/-- Change scores and raise profile intercepts. -/
def raise (z : r.Param) : Cluster N L :=
  { r with s := r.s + z.1, m := r.m.raise z.2 }

omit [VerticalSystem] [Nontrivial N] [Finite L] in
lemma raise_valid (hr : r.Valid) {z : r.Param} (h : ∀ i, r.m.h i + z.2 i < 0) :
    (r.raise z).Valid := ⟨hr.model.raise h, hr.integral⟩

lemma grow_raise (z : r.Param) (t : ℝ) :
    (r.raise z).grow B t = r.shiftAt B t (t • z) := by
  simp only [grow,shiftAt,readAt,raise,Prod.smul_fst,Prod.smul_snd]
  erw [smul_add t r.s z.1]
  have e : listen B r.apt (includeY r.F r.y) (r.m.raise z.2) t 0 =
      listen B r.apt (includeY r.F r.y) r.m t (t • z.2) := by
    unfold listen
    simp only [Model.raise_f, Pi.zero_apply,mul_add,add_zero]
    rfl
  erw [e]; rfl

lemma blend_shiftAt [TestAPI] {I : Type} [Finite I] (t : ℝ) (w : Weight I)
    (z : I → r.Param) :
    B.Blend w (r.shiftAt B t (w.bary z)) (fun i => r.shiftAt B t (z i)) := by
  apply r.blend_paint B w (w.bary_const _).symm _
    (fun _ => (w.bary_const _).symm)
    (fun i k => r.m.isDepth t ((z i).2 k) k)
    (fun k => r.m.isDepth t ((w.bary z).2 k) k)
  · intro k q
    rw [w.bary_add, w.bary_const, w.bary_snd, w.bary_apply]
  rw [w.bary_add, w.bary_const, w.bary_fst]

variable {B} {M : Market B} [M.Law]

lemma regular_shiftAt (wm : M.Widen) (hr : r.Valid) {t : ℝ} (ht : 0 < t) (z : r.Param) :
    ∀ᶠ δ : ℝ in 𝓝 0, M.Regular (r.shiftAt B t (δ • z)) := by
  have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i, r.m.h i + (t⁻¹ • δ • z).2 i < 0 :=
    eventually_all.mpr fun i => (continuousAt_const.add
      (continuousAt_const.mul (continuousAt_id.mul continuousAt_const))).eventually
      (gt_mem_nhds (by simpa using hr.model.h_neg i))
  filter_upwards [h] with δ hd
  have hh := (wm.dil (r.raise_valid hr hd)).regular ht.le
  rwa [grow_raise, smul_inv_smul₀ ht.ne'] at hh

end Cluster

namespace Batch

variable (b : Batch N L)

lemma blend_shiftAt [TestAPI] {I : Type} [Finite I] (bg : B.Pack L)
    (t : ℝ) (w : Weight I) (z : I → b.Param) :
    B.Blend w (b.shiftAt B bg t (w.bary z)) (fun i => b.shiftAt B bg t (z i)) := by
  refine (B.blend_const w bg).mul (Samples.Blend.finprod fun g _ => ?_)
  have e : (w.bary z) g = w.bary (fun i => z i g) := by
    let := Fintype.ofFinite I
    simp [Weight.bary,finsum_eq_sum_of_fintype]
  rw [e]; exact (b.r g).blend_shiftAt B t w (fun i => z i g)

variable {B b} {M : Market B} [M.Law]

lemma Valid.regular (h : b.Valid) (wm : M.Widen) {t : ℝ} (ht : 0 < t)
    {bg : B.Pack L} (hg : M.Regular bg) (z : b.Param) :
    ∀ᶠ δ : ℝ in 𝓝 0, M.Regular (b.shiftAt B bg t (δ • z)) := by
  filter_upwards [eventually_all.mpr fun g => (b.r g).regular_shiftAt wm (h g) ht (z g)] with δ hd
  exact hg.mul (Market.Regular.prod _ fun g _ => hd g)

lemma Valid.dil (h : b.Valid) (wm : M.Widen)
    {bg : ℝ → B.Pack L} (hg : M.Dil bg) :
    M.Dil (b.grow B bg) :=
  hg.mul (Market.Dil.prod _ fun g _ => wm.dil (h g))

/-- Dilation with a pure letter-score increment. -/
lemma Valid.dil_scores (h : b.Valid) (wm : M.Widen)
    {bg : ℝ → B.Pack L} (hg : M.Dil bg)
    {z : b.Param} (hz : ∀ g, (z g).2 = 0) :
    M.Dil (fun t => b.shiftAt B (bg t) t (t • z)) := by
  refine hg.mul (Market.Dil.prod _ fun g _ => ?_)
  have hs := wm.dil ((b.r g).raise_valid (h g) (z := z g)
    (fun i => by rw [hz]; simpa using (h g).model.h_neg i))
  exact hs.congr fun t _ => Cluster.grow_raise ..

/-- Compare batch and static background jointly. -/
lemma Valid.compare (h : b.Valid) (wm : M.Widen) {t : ℝ} (ht : 0 < t)
    {E bg meas e} (hbg : M.Compare E (fun _ => bg) meas e)
    {v : b.Moves} (hv : b.BalancedAt t E v)
    {d : b.Param} (hd : b.Weights d) {fee} (hp : b.Pays E v d fee)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : b.Param, M.Compare E (fun δ => b.shiftAt B bg t (δ • z))
      (b.measure B meas v) (e + (∑ g, fee g) + b.pair d z + ε) := by
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ (Fintype.card b.G : ℝ) * δ ≤ ε :=
    ⟨_,div_pos hε (show (0:ℝ) < Fintype.card b.G + 1 by positivity), by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith⟩
  choose z hz using fun g => wm.compare (h g) ht (hv g) (hd g) (hp g) δ hδ
  refine ⟨z, (hbg.mul (Market.Compare.prod _ fun g _ => hz g)).cost ?_⟩
  simp [Finset.sum_add_distrib,pair]; linarith

end Batch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
