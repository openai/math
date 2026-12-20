module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Brace
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.UltraLace
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Relation
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.BoundOps
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls

/-!
# Collar bounds from the braces

Recover a regular cut along the ultrafilter. Apply the braced
inequality to its representatives at arbitrary high strike `t = aK`.
The bonus length converges to the full (co)rank if the limit cut lies in
the (co)kernel. Thus on dividing by K the t terms cancel in the limit;
the raw fee error is O(1/a) by the flag growth bound. Take a → ∞.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
open Filter
open scoped Topology

namespace Brace

private theorem sqrt_bound (C : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    C * √r - a * r ≤ C ^ 2 / a := by
  rw [le_div_iff₀ ha]
  nlinarith [sq_nonneg (C - 2 * a * √r), congrArg (fun x => a^2 * x) (Real.sq_sqrt hr)]

private theorem raw_bound {L : Type*} [RankLat L] {d : Deg L ℝ} {M t : ℝ}
    (h : d.EBound M) (ht : 0 < t) : d.H t ≤ M ^ 2 / t ∧ d.put (-t) ≤ M ^ 2 / t := by
  have hf := h.eFin.feasible
  rw [Deg.put, sub_le_iff_le_add, hf.H_le_iff, hf.H_le_iff]
  constructor <;> intro x hx <;> rw [Deg.score]
  · have hb := h.deg_le hx
    rw [smul_eq_mul, mul_one] at hb
    exact (sub_le_sub hb le_rfl).trans (sqrt_bound _ ht (len_nonneg x))
  · have hb := h.sub_deg_top_le hx
    rw [smul_eq_mul, mul_one] at hb
    have le := (sub_le_sub hb le_rfl).trans (sqrt_bound _ ht dist_nonneg)
    rw [dist_top, total] at le
    rw [Deg.score]
    linarith only [le]

variable {ι : Type*} {u : Ultrafilter ι}

private theorem asymptotic {K δ x l r : ι → ℝ} {c y z : ℝ}
    (hc : Tendsto (fun i => (K i)⁻¹) u (𝓝 c)) (hδ : Tendsto δ u (𝓝 0))
    (hy : Tendsto x u (𝓝 y)) (hl : Tendsto l u (𝓝 z)) (hr : Tendsto r u (𝓝 z))
    (D : ℝ)
    (h : ∀ᶠ i in u, 0 < K i ∧ ∀ t, K i ≤ t →
      x i - t * l i + (t + K i - δ i) * r i ≤ D / t) :
    c * y + z ≤ 0 := by
  apply ge_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id (a := D * c^2))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rw [show c * y + z = c * y - a * z + (a + 1 - 0 * c) * z by ring]
  apply le_of_tendsto_of_tendsto
    (((hc.mul hy).sub (hl.const_mul _)).add (((hδ.mul hc).const_sub _).mul hr))
    (((hc.pow 2).const_mul D).div_const a)
  filter_upwards [h] with i hi
  have hK := hi.1
  have hi' := hi.2 (a * K i) (le_mul_of_one_le_left hK.le ha)
  convert mul_le_mul_of_nonneg_left hi' (inv_pos.mpr hK).le using 1 <;>
    field_simp

theorem collar [Small.{1} ι] [UPTheory]
    {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet} [D.Length]
    {F : (UP u C).Map D} [F.PP] [F.LengthPreserving] {l m : F.UPLink}
    {L : ι → Type*} [∀ i, RankLat (L i)]
    {p x : ∀ i, (C i).Ob} {P X : D.Ob} (hp : l.Endpoints p P) (hx : m.Endpoints x X)
    {w : ∀ i, (C i).Cut} {U} (hw : (l.plus m).Cut w U)
    {K δ : ι → ℝ} {c : ℝ} (hK : ∀ i, 0 < K i)
    (hc : Tendsto (fun i => (K i)⁻¹) u (𝓝 c)) (hδ : Tendsto δ u (𝓝 0))
    {d : ∀ i, Deg (C i).Cut ℝ} {e : Deg D.Cut ℝ} (hl : Deg.Relax u m.Cut d e)
    {raw : ∀ i, Deg (L i) ℝ} (hn : Deg.ENet u raw)
    (hb : ∀ i, Brace (K i) (δ i) (p i) (x i) (w i) (d i) (raw i)) :
    Collar P X U c e := by
  obtain ⟨M,hM⟩ := hn
  constructor
  · intro y hy hyU
    obtain ⟨_,hr⟩ := hl.upper hy
    have hbnd := hr.rep.inf (Lace.ker_UL hp hx hw)
    rw [inf_eq_left.mpr hyU] at hbnd
    refine asymptotic hc hδ hr.lim hr.rep.len hbnd.len (M^2) ?_
    filter_upwards [hr.ev, hM] with i hri hMi
    exact ⟨hK i, fun t ht =>
      ((hb i).sub t ht hri).trans (raw_bound hMi ((hK i).trans_le ht)).1⟩
  · intro y hy hyU
    obtain ⟨_,hr⟩ := hl.upper hy
    have hbnd := hr.rep.sup (Lace.ran_UL hp hx hw)
    rw [sup_eq_left.mpr hyU] at hbnd
    refine asymptotic hc hδ hr.lim (hx.full.len.sub hr.rep.len)
      (hx.full.len.sub hbnd.len) (M^2) ?_
    filter_upwards [hr.ev, hM] with i hri hMi
    exact ⟨hK i, fun t ht =>
      ((hb i).quot t ht hri).trans (raw_bound hMi ((hK i).trans_le ht)).2⟩

end Brace
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
