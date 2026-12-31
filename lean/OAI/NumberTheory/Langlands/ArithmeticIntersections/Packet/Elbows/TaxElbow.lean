module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripRight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Elbow geometry with tax
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Fresh tiles for two-way peeling.
In each direction the broad strip fits in the minimal limit width and,
even after paying tax on first mass, the tile still earns at least k times
the desired marginal rate. -/
structure Elbows (t : Strip G) (q tax k : ℝ) where
  needle : Strip G
  front : Strip G
  back : Strip G
  needle_le : needle.mass ≤ t.mass
  first : Test t.profile needle front
  second : Test t.profile back needle
  front_le : front.mass ≤ t.mass
  back_le : back.mass ≤ q * t.mass
  front_earns : needle.mass * tax + (k * t.mass) * needle.mass ≤ needle.mass * front.mass
  back_earns : back.mass * tax + (k * (q * t.mass)) * needle.mass ≤ back.mass * needle.mass

namespace Elbows

variable {t : Strip G} {A B q : ℝ}

private def sized (t : Strip G) (d : Cell G) {A : ℝ} (ha : 0 < A) : Strip G where
  cell := d
  age := (A * t.cell.area / d.area) * t.age
  pos := mul_pos (div_pos (mul_pos ha t.cell.area_pos) d.area_pos) t.pos

private theorem mass (d : Cell G) (ha : 0 < A) :
    (sized t d ha).mass = A * t.mass := by
  rw [Strip.mass_eq, Strip.mass_eq]
  change d.area * ((A * t.cell.area / d.area) * t.age) = _
  rw [← mul_assoc, mul_div_cancel₀ _ d.area_pos.ne', mul_assoc]

private theorem test (d e : Cell G) (ha : 0 < A) (hb : 0 < B)
    (hq : 0 < q) (lower : ∀ z ∈ t.cell.set, q ≤ scale z)
    (enter : ∀ x ∈ closure d.set, ∀ y ∈ closure e.set, y * x⁻¹ ∈ t.cell.set)
    (cost : B * t.cell.area / e.area + (A * t.cell.area / d.area) / q < 1) :
    Test t.profile (sized t d ha) (sized t e hb) := by
  intro x hx y hy
  have h := enter x hx y hy
  refine ⟨t.age, ?_, ?_⟩
  · refine lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_left
      (sized t d ha).pos.le hq (lower _ h))) ?_
    dsimp only [sized]
    rw [mul_div_right_comm _ t.age, ← add_mul]
    exact mul_lt_of_lt_one_left t.pos cost
  · filter_upwards [t.cell.isOpen.mem_nhds h] with z hz
    rw [Strip.profile_apply, indicator_of_mem hz]


variable [T2Space G]

private theorem patch {c e : Cell G} (sub : closure e.set ⊆ c.set) :
    ∃ d : Cell G, ∀ x ∈ closure d.set, ∀ y ∈ closure e.set,
      y * x⁻¹ ∈ c.set ∧ x * y ∈ c.set := by
  let R : Set (TimeGroup G × TimeGroup G) :=
    {p | p.2 * p.1⁻¹ ∈ c.set} ∩ {p | p.1 * p.2 ∈ c.set}
  have o : IsOpen R :=
    (c.isOpen.preimage (continuous_snd.mul continuous_fst.inv)).inter
      (c.isOpen.preimage (continuous_fst.mul continuous_snd))
  have i : {1} ×ˢ closure e.set ⊆ R := by
    rintro ⟨x, y⟩ ⟨(rfl : x = 1), hy⟩
    simp [R, sub hy]
  obtain ⟨U, V, ou, _, a, b, k⟩ := generalized_tube_lemma isCompact_singleton e.isCompact o i
  obtain ⟨d, hd⟩ := (Cell.eventually_closure_subset (ou.mem_nhds
    (a (mem_singleton (1 : TimeGroup G))))).exists
  exact ⟨d, fun x hx y hy => @k (x, y) ⟨hd hx, b hy⟩⟩

variable [SecondCountableTopology G]

private theorem per_cell (c : Cell G) {r k}
    (ha : 0 < A) (ha' : A < 1) (hk : k < A)
    (hq : 0 < q) (hr : A * q < r) (lower : ∀ z ∈ c.set, r ≤ scale z) :
    ∃ δ > (0 : ℝ), ∀ (t : Strip G), t.cell = c → ∀ (tax : ℝ), tax ≤ δ * t.mass →
      Nonempty (Elbows t q tax k) := by
  have rp := (mul_pos ha hq).trans hr
  have x := mul_lt_of_lt_one_left c.area_pos ha'
  have y : A * q * c.area / r < c.area :=
    (div_lt_iff₀' rp).mpr (mul_lt_mul_of_pos_right hr c.area_pos)
  obtain ⟨e, vol, sub⟩ := c.exists_trim (max_lt x y)
  obtain ⟨d, en⟩ := patch sub
  have f : A * c.area / e.area < 1 := (div_lt_one e.area_pos).mpr ((max_lt_iff.mp vol).1)
  have b : A * q * c.area / e.area / r < 1 := by
    rw [div_right_comm]
    exact (div_lt_one e.area_pos).mpr ((max_lt_iff.mp vol).2)
  have id : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have lim := (id.mul_const c.area).div_const d.area
  obtain ⟨n, hp, one, nc₁, nc₂⟩ := (pos.and ((show ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 from id (ge_mem_nhds zero_lt_one)).and
    ((((lim.div_const r).const_add (A * c.area / e.area)).eventually
      (eventually_lt_nhds (show _ < 1 by simpa using f))).and
    ((lim.add_const (A * q * c.area / e.area / r)).eventually
      (eventually_lt_nhds (show _ < 1 by simpa using b)))))).exists
  refine ⟨(A - k) * n, mul_pos (sub_pos.mpr hk) hp, ?_⟩
  rintro t rfl tax h
  have mq := mul_pos hq t.mass_pos
  have np := mul_pos hp t.mass_pos
  have box := mul_le_of_le_one_left t.mass_pos.le one
  rw [mul_assoc] at h
  exact ⟨{
    needle := sized t d hp
    front := sized t e ha
    back := sized t e.check (mul_pos ha hq)
    needle_le := by rw [mass]; exact box
    first := test d e hp ha rp lower (fun x hx y hy => (en x hx y hy).1) nc₁
    second := test e.check d _ _ rp lower
      (by rw [Cell.closure_check]; exact fun x hx y hy => (en y hy _ hx).2)
      (by rw [Cell.area_check]; exact nc₂)
    front_le := by rw [mass]; exact mul_le_of_le_one_left t.mass_pos.le ha'.le
    back_le := by rw [mass, mul_assoc]; exact mul_le_of_le_one_left mq.le ha'.le
    front_earns := by
      rw [mass, mass]
      have le := h.trans (mul_le_mul_of_nonneg_left box (sub_nonneg.mpr hk.le))
      linear_combination (n * t.mass) * le
    back_earns := by
      rw [mass, mass]
      have le := (mul_le_mul_of_nonneg_left h ha.le).trans (mul_le_of_le_one_left
        (mul_nonneg (sub_nonneg.mpr hk.le) np.le) ha'.le)
      linear_combination (q * t.mass) * le
  }⟩

theorem eventually_sharp (z : TimeGroup G) (tax : Strip G → ℝ)
    (small : ∀ᶠ c in Cell.near z, Tendsto (fun t => tax t / t.mass) c.tiny (𝓝 0))
    {k} (hk : k < 1) :
    ∀ᶠ t in thin z, Nonempty (Elbows t (scale z) (tax t) k) := by
  obtain ⟨a, l, u⟩ := exists_between (max_lt hk zero_lt_one)
  obtain ⟨r, rl, ru⟩ := exists_between (mul_lt_of_lt_one_left (scale_pos z) u)
  have v := continuous_scale.continuousAt (le_mem_nhds ru)
  apply eventually_thin.mpr
  filter_upwards [small, Cell.eventually_closure_subset v] with c sc vc
  obtain ⟨δ, pos, found⟩ := per_cell c (max_lt_iff.mp l).2 u (max_lt_iff.mp l).1 (scale_pos z) rl
    (fun _ h => vc (subset_closure h))
  filter_upwards [c.eventually_tiny_cell, sc (ge_mem_nhds pos)] with t e h
  exact found t e _ ((div_le_iff₀ t.mass_pos).mp h)

end Elbows
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
