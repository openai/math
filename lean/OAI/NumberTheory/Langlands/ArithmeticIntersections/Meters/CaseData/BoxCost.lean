module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CaseData
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Drum

/-!
# Asymptotics of a box story
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Filter First Story

open scoped Topology

namespace CaseData

variable {o : OrdFrame} (c : Case o)

@[instance_reducible]
def trip (m h : ℝ) (n : ℕ) : Trip where
  x := cube c n
  J := n.factorial
  m := m
  h := h

lemma depth :
    Tendsto (fun n => (c.b.q n : ℝ) / n.factorial) o.U.f (𝓝 c.b.h) := by
  have hp (n : ℕ) : (0:ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have k : Tendsto (fun n : ℕ => c.b.h + 1/n.factorial) o.U.f (𝓝 c.b.h) := by
    simpa using tendsto_const_nhds (x := c.b.h) |>.add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop o.tends)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k
  · intro n
    rw [le_div_iff₀ (hp n),mul_comm]
    exact Nat.le_ceil _
  · intro n
    rw [div_le_iff₀ (hp n),add_mul,div_mul_cancel₀ _ (hp n).ne',mul_comm c.b.h]
    exact (Nat.ceil_lt_add_one (mul_nonneg (hp n).le c.b.h_pos.le)).le

lemma tall : Tendsto c.b.q o.U.f atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  exact ((depth c).pos_mul_atTop c.b.h_pos o.tends).congr fun n =>
    div_mul_cancel₀ _ (by exact_mod_cast n.factorial_pos.ne')

lemma enough {E} (hc : Boxable E c) {m h : ℝ} (hm : 0 ≤ m) (hh : 0 < h)
    (sch : Schedule) :
    ∃ K, ∀ᶠ n in o.U.f, (trip c m h n).Enough sch E K := by
  obtain ⟨K,hK,hK'⟩ : ∃ K : ℝ, 1 ≤ K ∧ max (m+4*h) (max 1 c.W.w) < K * c.b.h := by
    simp only [← div_lt_iff₀ c.b.h_pos]
    exact ⟨max 1 (_ + 1), le_max_left .., lt_max_of_lt_right (lt_add_one _)⟩
  simp only [max_lt_iff] at hK'
  let B := sch.floor E c.F K (cube c 0).a (cube c 0).b
  have k := (depth c).const_mul K
  refine ⟨K, ?_⟩
  filter_upwards [k.eventually (le_mem_nhds hK'.1), k.eventually (le_mem_nhds hK'.2.1),
    c.W.tends.eventually_lt k hK'.2.2, o.tends.eventually (eventually_ge_atTop (B:ℝ)),
    (tall c).eventually (eventually_ge_atTop B)] with n hm' hj hd hf hq
  have hp : (0:ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  rw [← mul_div_assoc, le_div_iff₀ hp] at hm' hj
  rw [one_mul] at hj
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hp] at hd
  exact ⟨valid c hc n, hm, hh, n.factorial_pos, hK, hm',hj,hd.le,
    le_min (show B ≤ _ by exact_mod_cast hf) hq⟩

lemma mass (d : Drum o) :
    Tendsto (fun n => d.weight n * (Nat.card (c.m.ι n) * (c.b.q n:ℝ)))
      o.U.f (𝓝 (d.rate * (c.m.ρ * c.b.h))) :=
  d.spread ((c.m.tends.mul (depth c)).congr fun n => by
    rw [div_mul_div_comm, OrdFrame.R, mul_comm (o.M n : ℝ)])

lemma cost (d : Drum o) (m h K) (sch : Schedule) :
    Tendsto (fun n =>
        ((trip c m h n).stamp (d.I n) (c.m.ι n) (d.w n) K).story.bill sch)
      o.U.f (𝓝 (d.rate * c.cost sch.C * h)) := by
  have fee := c.W.tends.add (((depth c).const_mul (sch.C c.F)).div_const (c.b.ℓ^2))
  have key := (((mass c d).mul_const c.b.ν).mul fee).mul_const h
  rw [show d.rate * c.cost sch.C =
    (d.rate * (c.m.ρ * c.b.h) * c.b.ν) * (c.W.w + sch.C c.F * c.b.h / c.b.ℓ^2)
    by unfold Case.cost Bin.ω Bin.fee; ring]
  refine key.congr fun n => ?_
  rw [Trip.bill]
  simp only [trip,width,nu]
  simp only [cube,Drum.weight]
  have hp : (0:ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  field_simp

end CaseData

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
