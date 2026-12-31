module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Discrete analogue for iterates

Drift estimates for iterates over a (possibly nonstandard) number of steps.
As in continuous time, the source at each positive derivative order is
controlled by lower orders. No Gronwall loss: we ask for a bound on first
derivatives and propagate each source all the way to the endpoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open Set Function Gauge

section

variable {E : Type*}

/-- Compose steps m, ..., n-1 in order. -/
@[expose] def walk (f : ℕ → E → E) (m : ℕ) : ℕ → E → E
  | 0 => id
  | n + 1 => if m ≤ n then f n ∘ walk f m n else id

variable {f : ℕ → E → E} {m i n : ℕ} {x : E}

theorem walk_of_le (h : n ≤ m) : walk f m n = id := by
  cases n with
  | zero => rfl
  | succ n => simp [walk, show ¬ m ≤ n from by omega]

@[simp] theorem walk_self : walk f m m = id :=
  walk_of_le le_rfl

theorem walk_succ_right (h : m ≤ n) : walk f m (n+1) = f n ∘ walk f m n := by
  rw [walk, ite_eq_left h]

theorem walk_succ (h : m ≤ n) : walk f m (n + 1) x = f n (walk f m n x) :=
  congrFun (walk_succ_right h) x

theorem walk_trans (h : i ∈ Icc m n) : walk f i n (walk f m i x) = walk f m n x := by
  obtain ⟨hmi, hin⟩ := h
  induction n, hin using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [walk_succ hn, walk_succ (hmi.trans hn), ih]

theorem walk_succ_left (h : m < n) : walk f m n = walk f (m+1) n ∘ f m := by
  ext x
  rw [← walk_trans (i := m+1) ⟨Nat.le_succ _, h⟩, walk_succ le_rfl, walk_self]
  rfl

end

-- begin internal

section

variable {E : Type} [NormedAddCommGroup E]
  {G : Gauge} {m n j : ℋ ℕ}

private theorem telescope {z : ℋ (ℕ → E)} {s : ℋ ℝ}
    (hlen : G.Dom ((n : ℝ) - m) 1) (hj : Ev (j ∈ Icc m n))
    (hm : G.Dom (z m) s)
    (h : ∀ i : ℋ ℕ, Ev (i ∈ Ico m j) → G.Dom (z (i + 1) - z i) s) :
    G.Dom (z j) s := by
  obtain ⟨c, hc, h⟩ := Dom.uniform (p := fun i => i ∈ Ico m j)
    (x := fun i => z (i + 1) - z i) (a := fun _ => s) h
  have hd : G.Dom (z j - z m) s := by
    apply ((hlen.mul_real hc).congr_right (.all (one_mul _))).apply
    evt [h, hj]
    rw [← Finset.sum_Ico_sub z hj.1, mul_assoc]
    refine (norm_sum_le_of_le _ (fun i hi => h.2 i (Finset.mem_Ico.mp hi))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hj.1]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hj.2) _)
      (mul_nonneg (zero_le_one.trans h.1) (abs_nonneg _))
  exact (hd.add hm).congr (.all (sub_add_cancel ..))

end

private theorem walk_CAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {f : ℕ → E → E} {m i n : ℕ} {x : E}
    (hf : ∀ r ∈ Ico m n, CAt k (f r) (walk f m r x)) (hmi : m ≤ i)
    (j : ℕ) (hij : i ≤ j) :
    j ≤ n → CAt k (walk f i j) (walk f m i x) := by
  induction j, hij using Nat.le_induction with
  | base => intro; rw [walk_self]; exact contDiffAt_id
  | succ j hij ih =>
    intro hjn
    rw [walk_succ_right hij]
    refine ContDiffAt.comp _ ?_ (ih (Nat.le_of_succ_le hjn))
    rw [walk_trans ⟨hmi, hij⟩]
    exact hf j ⟨hmi.trans hij, hjn⟩

-- end internal

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  {f : ℋ (ℕ → E → E)} {m n : ℋ ℕ} {x : ℋ E} {G : Gauge} {k : ℕ∞}

/-- Drift of the iterate, given drift of individual steps and bounded
first derivatives of sub-iterates. Number of steps bounded in gauge. -/
theorem drift_walk {d : ℋ ℝ}
    (hmn : Ev (m ≤ n)) (hlen : G.Dom ((n : ℝ) - m) 1)
    (hd : Ev (d ≠ 0))
    (hf : ∀ i : ℋ ℕ, Ev (i ∈ Ico m n) →
      G.Drift k (f i) (walk f m i x) (fun _ => d) (d⁻¹))
    (h : ∀ j : ℋ ℕ, Ev (j ∈ Icc m n) → ∀ i : ℋ ℕ, Ev (i ∈ Icc m j) →
      G.Dom (fderiv ℝ (walk f i j) (walk f m i x)) 1) :
    G.Drift k (walk f m n) x (fun _ => d) (d⁻¹) := /-impl-/ by
  have hu (j : ℋ ℕ) (hj : Ev (j ∈ Icc m n)) (i : ℋ ℕ) (hi : Ev (i ∈ Icc m j)) :
      UCAt k (walk f i j) (walk f m i x) := by
    intro l hl
    have : Ev (∀ r ∈ Ico m n, CAt l (f r) (walk f m r x)) :=
      Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (hf i hi).uc l hl
    evt [this, hj, hi]
    exact walk_CAt this hi.1 j hi.2 hj.2
  have h0 : G.Drift k (walk f m m) x (fun _ => d) d⁻¹ := by
    simp only [walk_self]
    exact Drift.of_coord fun i => .coord_self i
      (Dom.refl.congr_right (hd.mono fun h => (inv_mul_cancel₀ h).symm))
  have hm (j : ℋ ℕ) (hj : Ev (j ∈ Icc m n)) : Ev (m ∈ Icc m j) :=
    hj.mono fun h => ⟨le_rfl, h.1⟩
  have hx (j : ℋ ℕ) (hj : Ev (j ∈ Icc m n)) : UCAt k (walk f m j) x := by
    simpa using hu j hj m (hm j hj)
  suffices ∀ j : ℋ ℕ, Ev (j ∈ Icc m n) → G.Drift k (walk f m j) x (fun _ => d) d⁻¹ from
    this n (hmn.mono fun h => ⟨h, le_rfl⟩)
  intro j hj
  refine Drift.of_fin fun l hl => ?_
  induction l generalizing j with
  | zero => exact .build0 ((hx j hj).lower hl)
  | succ l ih =>
    have hl' : l ≤ k := (Nat.cast_le.mpr (Nat.le_succ _)).trans hl
    refine ⟨(hx j hj).lower hl, fun w hw hw' hs => ?_⟩
    rcases (Nat.cast_le.mp hw').lt_or_eq with lt | he
    · exact (ih j hj hl').bound w hw (Nat.cast_le.mpr (Nat.le_of_lt_succ lt)) hs
    -- Telescope the order-(l+1) derivative transported linearly to step j.
    have hk : 1 ≤ k := le_trans (Nat.cast_le.mpr (Nat.succ_pos _)) hl
    let z : ℋ (ℕ → E) := fun i =>
      fderiv ℝ (walk f i j) (walk f m i x) (pds w (walk f m i) x)
    refine (telescope (z := z) hlen hj ?_ ?_).congr (Ev.all (by simp [z]))
    · exact ((h j hj m (hm j hj)).eval (h0.bound w hw (hw'.trans hl) hs)).congr_right
        (.all (one_mul _))
    · intro i hi
      have hi' : Ev (i ∈ Ico m n) := by
        evt [hi, hj]; exact ⟨hi.1, hi.2.trans_le hj.2⟩
      have hic := hi'.mono fun h => Ico_subset_Icc_self h
      have hnext : Ev (i+1 ∈ Icc m j) := hi.mono fun h => ⟨h.1.trans (Nat.le_succ _), h.2⟩
      -- The increment is just the transported one-step source, by chain rule.
      have fit := (ih i hic hl').fits (d := fun _ => d)
        (fun _ => Dom.refl.congr (hd.mono fun h => (mul_inv_cancel₀ h).symm))
      have src := ((hf i hi').lower hl).comp_tail ((hx i hic).lower hl) fit w he
      refine (((h j hj _ hnext).eval src).congr_right (.all (one_mul _))).congr ?_
      evt [hi, (hf i hi').uc.diff hk, (hu j hj _ hnext).diff hk] with hi hf hd
      rw [walk_succ hi.1] at hd
      simp only [z, ContinuousLinearMap.map_sub]
      rw [walk_succ_left hi.2, fderiv_comp _ hd hf, walk_succ_right hi.1]
      rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
