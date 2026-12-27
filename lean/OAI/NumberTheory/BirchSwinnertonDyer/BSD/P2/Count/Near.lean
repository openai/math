module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps

/-!
# Precision modulo negligible range
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

namespace Count

variable {σ : Scale} {I J : ℕ → Type} [∀ n, Finite (I n)]

section

variable {G : ℕ → Type} [∀ n, AddGroup (G n)] {x y : ∀ n, I n → G n}

theorem cost_add_zero (hx : cost σ x = 0) (hy : cost σ y = 0) : cost σ (x+y) = 0 :=
  le_antisymm ((cost_add_le σ _ _).trans (by rw [hx,hy,add_zero])) zero_le

theorem cost_sub_zero (hx : cost σ x = 0) (hy : cost σ y = 0) : cost σ (x-y) = 0 := by
  rw [sub_eq_add_neg]
  exact cost_add_zero hx (by rw [cost_neg, hy])

end

namespace Near

variable {K : Type} [SeminormedRing K] {A B : ℕ → Type}
variable {x y : Lists I A K} {r s : ℝ}

section

omit [∀ n, Finite (I n)]

theorem of_cost (hx : cost σ x = 0) : Near σ r x :=
  ⟨0, LocalBB.zero, by simpa⟩

theorem zero : Near σ r (0 : Lists I A K) := of_cost (cost_zero _)

theorem of_bound (hx : LocalBB σ r x) : Near σ r x :=
  ⟨x, hx, by simp⟩

theorem mono (hx : Near σ r x) (h : r ≤ s) : Near σ s x := by
  obtain ⟨z,hz,e⟩ := hx
  exact ⟨z,hz.mono h,e⟩

theorem congr (hx : Near σ r x) (hy : ∀ᶠ n in σ.f, x n = y n) : Near σ r y := by
  obtain ⟨z,hz,e⟩ := hx
  exact ⟨z,hz, (cost_congr (hy.mono fun _ h => by simp [h])).trans e⟩

end

theorem add (hx : Near σ r x) (hy : Near σ r y) : Near σ r (x+y) := by
  obtain ⟨z,hz,e⟩ := hx
  obtain ⟨w,hw,e'⟩ := hy
  exact ⟨z+w,hz.add hw,by rw [add_sub_add_comm]; exact cost_add_zero e e'⟩

theorem sub (hx : Near σ r x) (hy : Near σ r y) : Near σ r (x-y) := by
  obtain ⟨z,hz,e⟩ := hx
  obtain ⟨w,hw,e'⟩ := hy
  exact ⟨z-w,hz.sub hw,by rw [sub_sub_sub_comm]; exact cost_sub_zero e e'⟩

theorem neg (hx : Near σ r x) : Near σ r (-x) := by simpa using zero.sub hx

theorem reindex (hx : Near σ r x) (f : ∀ n, J n → I n) :
    Near σ r (fun n j => x n (f n j)) := by
  obtain ⟨z,hz,e⟩ := hx
  exact ⟨_, hz.reindex f,
    le_antisymm ((cost_reindex_le σ (x-z) f).trans e.le) zero_le⟩

theorem run [∀ n, Fintype (A n)] {M : ∀ n, Matrix (B n) (A n) K}
    (hx : Near σ r x) (hM : LocalMatBound σ s M)
    (hA : Slow σ (fun n => Fintype.card (A n))) :
    Near σ (s+r) (run M x) := by
  obtain ⟨z,hz,e⟩ := hx
  refine ⟨_, hM.act hz hA, ?_⟩
  rw [← run_sub]
  exact le_antisymm ((cost_map_le σ (x-z) (fun n => (M n).mulVec)).trans e.le) zero_le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Near
