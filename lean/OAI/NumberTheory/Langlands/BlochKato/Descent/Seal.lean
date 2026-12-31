module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Wedge

/-!
# A sealed comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Analysis.Langlands

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def Seal (M : Age.Score G) (x y : Age G) (a b : ℝ) (K : TimeGroup G → ℝ) : Prop :=
  x.Compact ∧ y.Compact ∧
    let f := fun g => M.Q (mergeAge x y g) - K g
    Tested M (M.Q x - a) (M.Q y - b) f ∧ LowerSemicontinuousAt f 1

namespace Seal

variable {M : Age.Score G} {x y : Age G} {a b : ℝ} {K : TimeGroup G → ℝ}

theorem strike (s : Seal M x y a b K) (v : M.Valid) (C : ℝ)
    (h : ∀ g, K g ≤ a + Age.u g * C) :
    a + b ≤ K 1 := by
  obtain ⟨r,t,m,l⟩ := s
  simpa using m.merge v r t ⟨C,fun g => sub_le_sub_left (h g) _⟩ l
theorem lock {A ε : ℕ → ℝ} {f : ℕ → TimeGroup G → ℝ}
    (l : Tendsto A atTop (𝓝 a)) (t : Tendsto ε atTop (𝓝 0))
    (s : ∀ n, Seal M x y (A n) b (f n))
    (d : ∀ n g, dist (f n g) (K g) ≤ ε n) :
    Seal M x y a b K := by
  refine ⟨(s 0).1,(s 0).2.1,?_,?_⟩
  · have h := (l.const_sub (M.Q x)).add t
    rw [add_zero] at h
    refine tested_limit h tendsto_const_nhds (Eventually.of_forall fun n => ?_)
    have k := (s n).2.2.1.less (r:=fun g => M.Q (mergeAge x y g) - K g) (ε n) 0
      (fun g => by
        have h := (le_abs_self _).trans ((Real.dist_eq .. ▸ d n g))
        linarith)
    simpa using k
  · intro u hu
    change u < M.Q (mergeAge x y 1) - K 1 at hu
    obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hu)))).exists
    filter_upwards [(s n).2.2.2 (u + ε n) (by
      change u + ε n < M.Q _ - f n 1
      have h := d n 1
      rw [Real.dist_eq,abs_le] at h
      linarith)] with g hg
    change u + ε n < M.Q (mergeAge x y g) - f n g at hg
    change u < M.Q (mergeAge x y g) - K g
    have h := d n g
    rw [Real.dist_eq,abs_le] at h
    linarith

end Seal
end Descent
end OAI.NumberTheory.Langlands.BlochKato
