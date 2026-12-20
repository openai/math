module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Below
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# Early translates and cells for section comparisons
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open MeasureTheory Filter
open scoped Topology Classical

variable {G : QGroup}

namespace CellTools

def early (G : QGroup) : Filter (Z G) := comap Z.t atBot

instance : (early G).NeBot :=
  NeBot.comap_of_surj inferInstance (fun t => ⟨⟨t,1⟩,rfl⟩)

lemma tendsto_early_const_mul (x : Z G) :
    Tendsto (fun y => x*y) (early G) (early G) := by
  refine tendsto_comap_iff.mpr (tendsto_atBot.mpr fun b => ?_)
  filter_upwards [tendsto_comap (eventually_le_atBot (b-x.t))] with y hy
  change y.t ≤ _ at hy
  change x.t + y.t ≤ b
  linarith

lemma eventually_disjoint (P Q : Profile G) :
    ∀ᶠ z in early G, Disjoint P.support (Q.rt z).support := by
  obtain ⟨a,ha⟩ := (P.isCompact_closure_support.image Z.continuous_t).bddBelow
  obtain ⟨b,hb⟩ := (Q.isCompact_closure_support.image Z.continuous_t).bddAbove
  filter_upwards [tendsto_comap (eventually_lt_atBot (a-b))] with z hz
  change z.t < _ at hz
  refine Set.disjoint_left.mpr fun y hp hq => ?_
  change y * z⁻¹ ∈ Q.support at hq
  have l : a ≤ y.t := ha ⟨_,subset_closure hp,rfl⟩
  have u : (y*z⁻¹).t ≤ b := hb ⟨_,subset_closure hq,rfl⟩
  rw [Z.t_mul, Z.t_inv] at u
  linarith

lemma sup_eq_add {P Q : Profile G} (h : Disjoint P.support Q.support) :
    P ⊔ Q = P + Q := by
  ext x
  rw [Profile.sup_apply, Profile.add_apply]
  by_cases hx : x ∈ P.support
  · rw [Q.eq_zero_of_notMem_support (Set.disjoint_left.mp h hx),
      sup_eq_left.mpr (P.nonneg _), add_zero]
  · rw [P.eq_zero_of_notMem_support hx, sup_eq_right.mpr (Q.nonneg _), zero_add]

lemma eventually_mass_sup (P Q : Profile G) :
    ∀ᶠ z in early G, (P ⊔ Q.rt z).mass = P.mass + Q.mass := by
  filter_upwards [eventually_disjoint P Q] with z hz
  rw [sup_eq_add hz, Profile.mass_add, Profile.mass_rt]

lemma exists_cell (G : QGroup) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ m ∈ Set.Icc 0 b, ∃ F : Profile G,
      F.mass = m ∧ F.Lsc ∧ F.ThinAt 1 ε := by
  let P : Profile G := Profile.step (Metric.ball 1 ε) ε
  have thin : P.ThinAt 1 ε :=
    ⟨Profile.step_apply_le hε.le _, fun hx => le_of_lt
      (Metric.mem_ball.mp (Profile.support_step_subset ((P.mem_support).mpr hx)))⟩
  have hp : P.Lsc := Profile.lsc_step Metric.isOpen_ball _
  have ne : P ≠ 0 := by
    have he : P 1 = ε := Profile.step_apply_of_mem measurableSet_ball
      Metric.isBounded_ball hε.le (Metric.mem_ball_self hε)
    intro hz
    rw [hz, Profile.zero_apply] at he
    exact hε.ne he
  have pos := hp.mass_pos ne
  refine ⟨P.mass,pos, fun m hm => ⟨P.scale (m/P.mass), ?_, hp.scale _, thin.of_le ?_⟩⟩
  · rw [Profile.mass_scale_of_nonneg _ (div_nonneg hm.1 pos.le), div_mul_cancel₀ _ pos.ne']
  · exact (P.scale_mono_right ((div_le_one pos).mpr hm.2)).trans_eq P.scale_one

private lemma stack (F : Profile G) (n : ℕ) :
    ∃ z : ℕ → Z G, ((Finset.range n).sup (fun i => F.rt (z i))).mass = n * F.mass := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    rw [Finset.range_zero, Finset.sup_empty]
    change (0 : Profile G).mass = _
    simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    let P := (Finset.range n).sup (fun i => F.rt (z i))
    obtain ⟨x,hx⟩ := (eventually_mass_sup P F).exists
    let z' := Function.update z n x
    have same : (Finset.range n).sup (fun i => F.rt (z' i)) = P := by
      refine Finset.sup_congr rfl fun i hi => ?_
      unfold z'
      rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]
    refine ⟨z',?_⟩
    rw [Finset.range_add_one, Finset.sup_insert, same, sup_comm,
      show z' n = x by simp [z'], hx, Nat.cast_succ, add_mul, one_mul]
    exact congrArg (· + F.mass) hz

end CellTools

/-- Finite scheme of slots with additive colength budget.
Constructed below to satisfy specified rectangle tests. -/
structure Cells (G : QGroup) where
  s : Finset ℕ
  nonempty : s.Nonempty
  cell : ℕ → Profile G
  z : ℕ → Z G
  lsc : ∀ i, (cell i).Lsc
  sum_eq : ∑ i ∈ s, (cell i).mass = (s.sup cell).mass

namespace Cells

open CellTools Profile

def total (c : Cells G) : Profile G := c.s.sup c.cell

lemma exists_thin (G : QGroup) {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    ∃ c : Cells G, c.total.mass = m ∧ ∀ i, (c.cell i).ThinAt (c.z i) ε := by
  obtain ⟨b,hb,h⟩ := exists_cell G hε
  obtain ⟨n,hn⟩ := exists_nat_gt (m/b)
  have pos : 0 < (n:ℝ) := (div_nonneg hm hb.le).trans_lt hn
  have small : m / n ≤ b :=
    (div_le_iff₀ pos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hb).mp hn.le)
  obtain ⟨F,hf,lsc,thin⟩ := h _ ⟨div_nonneg hm pos.le,small⟩
  obtain ⟨z,hz⟩ := stack F n
  have ne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (by exact_mod_cast pos)⟩
  let c : Cells G := {
    s := Finset.range n
    nonempty := ne
    cell := fun i => F.rt (z i)
    z := z
    lsc := fun i => lsc.rt _
    sum_eq := by rw [hz]; simp
  }
  refine ⟨c, hz.trans ?_, fun i => ?_⟩
  · rw [hf, mul_div_cancel₀ _ pos.ne']
  · change (F.rt (z i)).ThinAt (z i) ε
    simpa using thin.rt (z i)

lemma exists_rect {ι : Type*} [Finite ι] (P Q : ι → Profile G)
    (hp : ∀ i, (P i).Lsc) (hq : ∀ i, (Q i).CompactlyBelow (P i))
    {m : ℝ} (hm : 0 ≤ m) :
    ∃ c : Cells G, c.total.mass = m ∧
      ∀ i j, (P i).Rect (c.cell j) ((Q i).rt (c.z j)) := by
  choose δ hδ good using fun i => (hq i).thin_rect (hp i)
  have event : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ε < δ i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hδ i))
  obtain ⟨ε,hε,small⟩ := ((eventually_mem_nhdsWithin).and event).exists
  obtain ⟨c,mass,thin⟩ := exists_thin G hm hε
  exact ⟨c,mass,fun i j => good i ((thin j).mono (small i).le)⟩

lemma exists_mass (G : QGroup) {m : ℝ} (hm : 0 ≤ m) : ∃ F : Profile G, F.mass = m := by
  obtain ⟨c,h,-⟩ := exists_thin G hm zero_lt_one
  exact ⟨_,h⟩

end Cells
end OAI.NumberTheory.BSD.RADCOM.C09
