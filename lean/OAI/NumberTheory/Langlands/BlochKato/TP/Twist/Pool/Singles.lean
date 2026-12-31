module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Advance

/-!
# The single-dye tasks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script ArithmeticGeometry.Langlands.Script

variable [Serre.Available.{0}] {A : Anch} (P : Pool A)
  {μ J : Type}

open Extra MPoly Filter Topology

namespace Pool
variable [Finite μ] (a : J → Aim μ)

/-- A token uses a cheap dial with v=1, requiring no new seed. -/
lemma add_token (x : Factor μ)
    (h : P.Solved a 0)
    (h' : P.Solved (fun j => (a j).map above) 0) :
    P.Solved (addOne a (Task.token x).aim) 0 := by
  apply Seeded.exact_single
  change P.Seeded a (dye x.f x.r)
  rcases x.nonneg.eq_or_lt with e|e
  · rw [← e, dye_zero x.good]
    exact h.empty_seed
  by_cases k : x.f = 1
  · rw [k, dye_one x.nonneg]
    exact h.empty_seed
  let s : SplitSpec μ :=
    ⟨x.f - 1, 1, x.r, 0, ⟨x.good.1.sub integral_one, sub_ne_zero.mpr k⟩,
      ⟨integral_one, one_ne_zero⟩, by rw [sub_add_cancel]; exact x.good.2, e⟩
  rw [show x.f = s.x from (sub_add_cancel ..).symm]
  apply Solved.seed (.dial s 0)
  apply P.add_dial
  intro D
  rw [SplitSpec.seed, press_above, show s.v = 1 from rfl, map_one]
  change P.Seeded _ (dye 1 (s.run D))
  rw [dye_one (s.run_nonneg D)]
  exact h'.empty_seed

lemma add_translate (i : μ) (r) (hr : 0 ≤ r)
    (h : ∀ x, P.Solved (addOne a (Task.token x).aim) 0) :
    P.Solved (addOne a (Task.translate i r hr).aim) 0 := by
  classical
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he n : 0 < ε n := by unfold ε; positivity
  let q (n : ℕ) : Base μ := fee 0 (fun _ => ε n)
  have hq n : 0 ≤ q n := fee_nonneg le_rfl (fun _ => (he n).le)
  have v : Vanishes atTop q :=
    ⟨.of_forall hq, ⟨fun _ => 0, tendsto_const_nhds, fun _ => rfl⟩,
      fun _ => tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds⟩
  apply P.limit _ v
  intro n
  obtain ⟨t, ht, kt⟩ := exists_rat_btwn (lt_add_of_pos_right r (he n))
  have u : 0 ≤ t := Rat.cast_nonneg.mp (hr.trans ht.le)
  let x : Factor μ := ⟨MvPolynomial.X i, t, ⟨integral_X _, MvPolynomial.X_ne_zero _⟩, u⟩
  apply ((h x).seed (.token x)).approx _ (hq n)
  change dye (MvPolynomial.X i) t ≤ tag (q n) + tag (point i r)
  rw [dye_marker i u, ← map_add]
  apply tag_mono
  constructor
  · exact le_add_of_nonneg_left (hq n).1
  · intro j
    rw [Prod.snd_add, Pi.add_apply]
    by_cases e : j = i
    · rw [e, point_same, point_same]
      exact ⟨kt.le.trans (add_comm ..).le, by simpa [q, fee] using ht.le⟩
    · rw [point_ne e, point_ne e, add_zero]
      exact (hq n).2 j

end Pool
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
