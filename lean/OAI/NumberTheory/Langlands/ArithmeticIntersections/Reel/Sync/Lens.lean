module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Stretch

/-!
# Sampling literal matrices in ordinary coordinates

A `Lens` chooses matrix sizes ℓ at each parameter a; only asymptotics ℓ/K → a matter.
Here we form the grade-one ordinary-coordinate matrices and spaces this gives.
Cf. `Stretch` (the special choice ℓ = ⌊a K⌋; with a passive replication
factor included in the grade there).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open OC Filter
open scoped Ac Topology

structure Lens (s : OC.Scale) where
  index (a : PosReal) : s.ι → ℕ
  grows (a) : Tendsto (index a) s.U atTop
  ratio (a) : Tendsto (fun i => (index a i : ℝ) / s.K i) s.U (𝓝 (a : ℝ))

namespace Lens

def floor (s : OC.Scale) : Lens s :=
  ⟨Reel.index s, index_grows s, index_ratio s⟩

variable {s : OC.Scale} (l : Lens s) (a : PosReal) (X : Block)

private theorem density :
    Tendsto (fun i => (Fintype.card (X.idx (l.index a i)) : ℝ) / (s.K i : ℝ)^1)
      s.U (𝓝 (X.rank * a)) := by
  apply ((X.tends.comp (l.grows a)).mul (l.ratio a)).congr'
  filter_upwards [(l.grows a).eventually (eventually_gt_atTop 0)] with i hi
  rw [Function.comp_apply, pow_one, ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]

/-- Grade-one block for size ℓ. -/
abbrev space : Space s where
  grade := 1
  basis i := X.idx (l.index a i)
  bound := by
    obtain ⟨n, h⟩ := exists_nat_gt (X.rank * a)
    use n
    filter_upwards [(density l a X).eventually (gt_mem_nhds h)] with i hi
    have := s.K_pos i
    rw [div_lt_iff₀ (by positivity)] at hi
    exact_mod_cast hi.le

theorem rank_space : (l.space a X).rank = X.rank * a :=
  (density l a X).limUnder_eq

variable {X} {Y : Block} {S : Type}

/-- Resample at ℓ. -/
def sample (M : Ink X Y S) : Mat (l.space a X) (l.space a Y) S :=
  fun i => M (l.index a i)

variable [SeminormedAddCommGroup S] {M : Ink X Y S}

theorem sample_atMost {c} (h : M.Bound c) : (l.sample a M).AtMost (a * c) := by
  intro r hr
  rw [mul_comm, ← lt_div_iff₀ a.prop] at hr
  obtain ⟨d, hd, hd'⟩ := exists_between hr
  rw [lt_div_iff₀ a.prop] at hd'
  filter_upwards [((l.ratio a).const_mul d).eventually (gt_mem_nhds hd'),
    (l.grows a).eventually (h d hd)] with i hi vi y x
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr (s.K_pos _))] at hi
  exact (vi y x).trans (Real.exp_le_exp.mpr hi.le)

theorem sample_tame {c} (h : M.Bound c) : (l.sample a M).Tame :=
  ⟨rfl, _, l.sample_atMost a h⟩

theorem sample_atMost_zero (h : M.Bound 0) : (l.sample a M).AtMost 0 := by
  simpa only [mul_zero] using l.sample_atMost a h

end Lens
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
