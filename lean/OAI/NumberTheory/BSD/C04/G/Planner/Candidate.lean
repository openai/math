module
public import OAI.NumberTheory.BSD.C04.G.Planner.Cost

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b}

open PlanAux

variable (r) in
/-- Further geometry, to produce candidate plans. -/
structure Spark : Prop extends Regions r where
  core_band (j bin g) : r.core j bin 0 ⊆ r.band j bin g 0
  zone_band (j bin g) : r.zone j 0 ⊆ r.band j bin g 0
  bright (j bin i) (m : r.Cells) (c : r.Cell i) : c ∈ r.initial j i →
    (2 / r.v j i * ∑ d ∈ r.core j bin i, r.raw j (update m i d) * r.mass i d) ≤
      r.raw j (update m i c) ^ 2
  col_unique {i} : i ≠ 0 → ∀ x y : r.Cell i, x.col = y.col

namespace Spark

variable (h : r.Spark)

include h

lemma vol_nonneg (m) : 0 ≤ r.vol m := prod_nonneg fun _ _ ↦ h.mass ..

variable (j : r.J) (bin : Fin r.n) (i : Fin b.D)

lemma bright_vol (m : r.Cells) (c) (hc : c ∈ r.initial j i) :
    r.mass i c * (2 / r.v j i * ∑ d ∈ r.core j bin i,
        r.raw j (update m i d) * r.vol (update m i d)) ≤
      r.raw j (update m i c) ^ 2 * r.vol (update m i c) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.bright j bin i m c hc) (h.vol_nonneg _))
  apply le_of_eq
  simp only [vol, PlanAux.prod_update, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma block_bright [r.Room] (m : r.Cells)
    (s : r.Script i) (hs : s.seq.Fits (r.initial j i)) (v : Fin r.k) :
    1 / (r.k + 2 : ℝ) * (2 / r.v j i * ∑ d ∈ r.core j bin i,
        r.raw j (update m i d) * r.vol (update m i d)) ≤
      ∑ t, ∑ c ∈ s.probe (toLex (v,t)),
        r.raw j (update m i c) ^ 2 * r.vol (update m i c) := by
  have h0 : 0 ≤ 2 / r.v j i := by money
  have hpm : 1 / (r.k + 2 : ℝ) ≤ ∑ t, r.weigh i (s.probe (toLex (v,t))) :=
    (hs.packet_mass v.castSucc).1
  refine (mul_le_mul_of_nonneg_right hpm (mul_nonneg h0
    (sum_nonneg fun _ _ ↦ mul_nonneg (h.raw ..).1 (h.vol_nonneg _)))).trans ?_
  simp only [weigh, sum_mul]
  exact sum_le_sum fun t _ ↦ sum_le_sum fun _ hc ↦
    h.bright_vol _ _ _ _ _ (hs.packet_subset v.castSucc t hc)

end Spark

namespace Credit

variable [r.Room] (w : r.Credit) (j : r.J) (bin : Fin r.n) (i : Fin b.D)

lemma mask_mem (p m) : m ∈ (w.policy j).mask bin i p ↔
    (∀ a < i, m a ∈ r.core j bin a) ∧ m i ∈ (w.policy j i bin m).probe p := by
  simp only [Course.mem_mask, Course.Live, policy_center]

lemma mask_zero (bin') : (w.policy j).mask bin 0 = (w.policy j).mask bin' 0 := by
  ext p m
  simp only [Course.mem_mask, Course.live_zero, Script.probe, w.policy_seq_zero j bin m bin']

private lemma mask_sum (p) (c : r.Cell i) (f : r.Cells → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ m ∈ piBase (r.core j bin) i c, ∑ d ∈ (w.policy j i bin m).probe p, f (update m i d) ≤
    ∑ m ∈ (w.policy j).mask bin i p, f m := by
  let s := (piBase (r.core j bin) i c).sigma (fun m ↦ (w.policy j i bin m).probe p)
  let g (x : Σ _ : r.Cells, r.Cell i) := update x.1 i x.2
  have gm (x) (hx : x ∈ s) : (⟨update (g x) i c, g x i⟩ : Σ _ : r.Cells, r.Cell i) = x := by
    rcases x with ⟨m,d⟩
    have hm : m i = c := (mem_piBase.mp (mem_sigma.mp hx).1).1
    simp [g, ← hm]
  have inj : Set.InjOn g s := by
    intro x hx y hy e
    rw [← gm x hx, ← gm y hy, e]

  rw [sum_sigma']
  change ∑ x ∈ s, f (g x) ≤ _
  rw [← sum_image inj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ hf m)
  intro y hy
  obtain ⟨⟨m,d⟩, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨hm, hd⟩ := mem_sigma.mp hx
  change update m i d ∈ _
  have e : ∀ a < i, update m i d a = m a := fun _ ha ↦ update_of_ne ha.ne _ _
  rw [mask_mem, update_self, w.policy_history _ _ e]
  refine ⟨fun a ha ↦ ?_,hd⟩
  rw [e a ha]
  exact (mem_piBase.mp hm).2 _ ha.ne

/-- Slot budgets in one block. -/
def blockInfo (v : Fin r.k) (t : r.Offset) : ℝ :=
  r.info j ((w.policy j).mask bin i (toLex (v,t)))

variable (h : r.Spark) (mom : r.Moments j)

include h mom

lemma blockInfo_lower (v) :
    r.K j i / (r.k + 3:ℝ) ≤ ∑ t, w.blockInfo j bin i v t := by
  obtain ⟨c⟩ := h.cell i
  simp only [blockInfo, info, ← mul_sum]
  refine (r.budget_of_mean j i mom).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.total j bin)
    (by money)) (by positivity)).trans ?_
  rw [hub, sum_pi_fiber _ i c, mul_sum (a := 2 / r.v j i), mul_sum]

  have fit m : (w.policy j i bin m).seq.Fits (r.initial j i) :=
    (w.policy_fits j bin i h.toRegions m).mono (h.zone_initial ..)
  refine (sum_le_sum (fun m _ ↦ h.block_bright j bin i m _ (fit m) v)).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun t _ ↦ w.mask_sum j bin i (toLex (v,t)) c
    (fun m ↦ r.raw j m ^ 2 * r.vol m)
    (fun m ↦ mul_nonneg (sq_nonneg _) (h.vol_nonneg m))

omit h mom

/-- Candidate count. -/
def seats (p : r.Pos) : ℕ :=
  r.grants j i (w.blockInfo j bin i (blockOf p)) (offOf p)

lemma seats_zero (bin') : w.seats j bin 0 = w.seats j bin' 0 := by
  unfold seats blockInfo
  rw [w.mask_zero j bin bin']

include h mom

lemma seats_sum (v) : ∑ t, w.seats j bin i (toLex (v,t)) = r.quota j i :=
  (r.grants_spec j i _ (w.blockInfo_lower j bin i h mom v)).1

lemma seats_limit {p} (hp : 0 < w.seats j bin i p) :
    r.N ≤ r.info j ((w.policy j).mask bin i p) ∧
    w.seats j bin i p * r.eps ≤ (1-r.eps) * r.info j ((w.policy j).mask bin i p) :=
  (r.grants_spec j i _ (w.blockInfo_lower j bin i h mom (blockOf p))).2 (offOf p) hp

omit mom

lemma mask_zone {p m} (hm : m ∈ (w.policy j).mask bin i p) :
    m i ∈ r.zone j i :=
  (w.policy_fits j bin i h.toRegions m).packet_subset _ _ (Course.mem_mask.mp hm).2

include mom

lemma exists_plan : ∃ P : r.Plan j, (w.policy j).Covers P := by
  let P : r.Plan j := {
    mask := (w.policy j).mask
    cap := w.seats j
    mask_zero := w.mask_zero j
    cap_zero := w.seats_zero j
    band := by
      intro bin i p m hm g
      obtain rfl|hi := eq_or_ne i 0
      · exact h.zone_band _ _ _ (w.mask_zone _ _ _ h hm)
      · exact h.core_band _ _ _ (((w.mask_mem ..).mp hm).1 _ (Fin.pos_of_ne_zero hi))
    initial := fun hm ↦ h.zone_initial _ _ (w.mask_zone _ _ _ h hm)
    earlier := fun hm _ ha ↦ disjoint_right.mp (h.disjoint ..) (((w.mask_mem ..).mp hm).1 _ ha)
    limit := fun hp ↦ w.seats_limit _ _ _ h mom hp }
  exact ⟨P, {
    good := fun _ _ _ ↦ w.policy_good _ _ _ h.toRegions _
    history := fun he ↦ w.policy_history _ _ he
    start := fun _ _ _ ↦ w.policy_start ..
    seq_zero := fun _ _ _ ↦ w.policy_seq_zero ..
    balanced := fun _ _ _ ↦ w.seats_sum _ _ _ h mom _
    mask := rfl
    col_unique := h.col_unique }⟩

end Credit

variable (r)

/-- The planner, assuming the adaptive plan result and grid estimates. -/
theorem planner_aux [r.Room] [Adaptive]
    (mom : ∀ j, r.Moments j)
    (stats : ∀ j, Course.Stats r j)
    (h : r.Spark)
    (w : r.Credit) (z : ℝ) (hz : Real.exp |z| ≤ r.k)
    (hpz : r.pz 0 * Real.exp (-z) * (1-1/r.k) ≤ r.pz z) :
    ∃ err : r.J → ℝ, (𝔼 j, err j) ≤ (r.k : ℝ) ^ (-0.1 : ℝ) ∧
      ∀ j, ∃ c : r.Cert j z, c.Good w (err j) := by
  have hw := w.symmetric_averaged
  refine ⟨_,w.averaged.planErr_avg h.toRegions hw,fun j ↦ ?_⟩
  obtain ⟨P,hc⟩ := w.averaged.exists_plan j h (mom j)
  obtain ⟨R⟩ := Adaptive.result P (mom j) hz
  obtain ⟨_,hc⟩ := Course.realize (stats j) hc hw
    (w.averaged.budget j h.toRegions (mom j)) R hpz
  exact hc.unsym

end OAI.NumberTheory.BSD.C04.G.Round
