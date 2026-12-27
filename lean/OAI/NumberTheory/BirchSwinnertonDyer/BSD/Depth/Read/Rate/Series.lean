module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Series and limits at a linear decay rate

This file gives the weight-based summation and limit estimates used in
passing from approximations through finite depth to operators on
infinite depth. They apply to an arbitrary weight system (`WSys`).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound CategoryTheory Filter Topology

namespace BSD.Depth.Read.Rate

universe w v u₀

variable {C : Type u₀} [Category.{v} C] [Preadditive C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    {S : WSys.{w} C R} [S.Law]

variable {A : Type w} {u r K : A → ℝ} {X Y : A → C}
    {t : A → R} {z : A → ℝ}

/-- Sum with loss given by a linear decay rate at the grading depth.
Proof: regrade, using (negative) decay itself as the new degree.
The old degree is moderate in this degree by `Rate.moderate_floor`. -/
theorem graded {J : A → Type} {f : ∀ i, J i → (X i ⟶ Y i)}
    (h : Rate u r K) (G : Grading u J)
    (hf : S.Good G.param (fun x => t x.1)
      (fun x => z x.1 + decay (r x.1) (K x.1) (G.deg x.1 x.2))
      (fun x => f x.1 x.2)) :
    (∀ i, Summable (f i)) ∧ S.Good u t z (fun i => ∑' j, f i j) := by
  let d i j := ⌊-decay (r i) (K i) (G.deg i j)⌋₊
  let p (x : Sigma J) := |u x.1| + ell (d x.1 x.2)
  have hb : Poly p (fun x => u x.1) := by unfold p; growth_bound
  have hd : Moderate p (fun x => G.deg x.1 x.2) :=
    (h.reindex Sigma.fst hb).moderate_floor (Moderate.const p 0)
      (fun _ => Nat.cast_nonneg _) (by
        change Moderate p (fun x => d x.1 x.2)
        unfold p; growth_bound)
  let G' := G.regrade d hd
  apply WSys.Good.series G'.deg G'.finite G'.moderate
  apply (hf.mono (hb.abs.add hd.ell)).of_le
  intro x
  rw [sub_eq_add_neg]
  apply add_le_add le_rfl
  rw [← neg_le_neg_iff, neg_neg]
  exact Nat.floor_le (neg_nonneg.mpr (decay_nonpos (h.pos _).le))

variable {f : ∀ i, ℕ → (X i ⟶ Y i)}

/-- Series with linear decay. The sequence index costs only
`ell n` in the weight parameter. -/
theorem series (h : Rate u r K)
    (hf : S.Good (fun x : A × ℕ => |u x.1| + ell x.2) (fun x => t x.1)
      (fun x => z x.1 + decay (r x.1) (K x.1) x.2)
      (fun x => f x.1 x.2)) :
    (∀ i, Summable (f i)) ∧ S.Good u t z (fun i => ∑' n, f i n) :=
  h.graded (Grading.nat u) (hf.reindex fun x : Σ _ : A, ℕ => (x.1, x.2))

theorem tendsto_zero [IsTopCat C] (h : Rate u r K)
    (hf : S.Good (fun x : A × ℕ => |u x.1| + ell x.2) (fun x => t x.1)
      (fun x => decay (r x.1) (K x.1) x.2)
      (fun x => f x.1 x.2)) (i : A) :
    Tendsto (f i) atTop (𝓝 0) :=
  (h.series (f := f) (t := t) (z := fun _ => 0) (S := S)
    (by simpa only [zero_add])).1 i |>.tendsto_atTop_zero

/-- Estimate on every tail; the weight is given by the decay at
the start of the tail, costing only `ell` of this starting point. -/
theorem tails (h : Rate u r K)
    (hf : S.Good (fun x : A × ℕ => |u x.1| + ell x.2) (fun x => t x.1)
      (fun x => z x.1 + decay (r x.1) (K x.1) x.2)
      (fun x => f x.1 x.2)) :
    S.Good (fun x : A × ℕ => |u x.1| + ell x.2) (fun x => t x.1)
      (fun x => z x.1 + decay (r x.1) (K x.1) x.2)
      (fun x => ∑' n, f x.1 (n + x.2)) := by
  let v (x : A × ℕ) := |u x.1| + ell x.2
  have h' := h.reindex Prod.fst (v := v) (by unfold v; growth_bound)
  have hm : Moderate v (fun x => x.2) := by unfold v; growth_bound
  refine (((h'.shift_max hm).shift_sub hm).series ?_).2
  apply ((hf.reindex fun p : (A × ℕ) × ℕ => (p.1.1, p.2 + p.1.2)).mono ?_).of_le
  · rintro ⟨⟨i,m⟩,n⟩
    rw [Nat.cast_add, decay_step _ _ (le_add_of_nonneg_left (Nat.cast_nonneg n)),
      decay_add_right, add_assoc]
  · push_cast; unfold v; growth_bound

variable [IsTopCat C]

/-- A sequence of arrows with decaying successive differences
has a limit; the deviations from the limit still enjoy the same
decay. -/
theorem limit_add (h : Rate u r K)
    (hf : S.Good (fun x : A × ℕ => |u x.1| + ell x.2) (fun x => t x.1)
      (fun x => z x.1 + decay (r x.1) (K x.1) x.2)
      (fun x => f x.1 (x.2 + 1) - f x.1 x.2)) :
    ∃ g : ∀ i, X i ⟶ Y i, (∀ i, Tendsto (f i) atTop (𝓝 (g i))) ∧
      S.Good (fun x : A × ℕ => |u x.1| + ell x.2) (fun x => t x.1)
        (fun x => z x.1 + decay (r x.1) (K x.1) x.2)
        (fun x => g x.1 - f x.1 x.2) := by
  let d i n := f i (n + 1) - f i n
  have hs := (h.series (f := d) hf).1
  refine ⟨fun i => (∑' n, d i n) + f i 0, fun i => ?_, ?_⟩
  · simpa only [d, Finset.sum_range_sub, sub_add_cancel] using
      (hs i).hasSum.tendsto_sum_nat.add_const (f i 0)
  · suffices (fun x : A × ℕ => (∑' n, d x.1 n) + f x.1 0 - f x.1 x.2) =
        (fun x => ∑' n, d x.1 (n + x.2)) by
      rw [this]
      exact h.tails hf
    funext x
    rw [← (hs _).sum_add_tsum_nat_add x.2]
    simp only [d, Finset.sum_range_sub]
    abel

theorem limit (h : Rate u r K)
    (hf : S.Good (fun x : A × ℕ => |u x.1| + ell x.2) (fun x => t x.1)
      (fun x => decay (r x.1) (K x.1) x.2)
      (fun x => f x.1 (x.2 + 1) - f x.1 x.2)) :
    ∃ g : ∀ i, X i ⟶ Y i, (∀ i, Tendsto (f i) atTop (𝓝 (g i))) ∧
      S.Good (fun x : A × ℕ => |u x.1| + ell x.2) (fun x => t x.1)
        (fun x => decay (r x.1) (K x.1) x.2)
        (fun x => g x.1 - f x.1 x.2) := by
  simpa only [zero_add] using h.limit_add (S := S) (f := f) (t := t)
    (z := fun _ => 0) (by simpa only [zero_add])

end BSD.Depth.Read.Rate

end OAI.NumberTheory.BirchSwinnertonDyer
