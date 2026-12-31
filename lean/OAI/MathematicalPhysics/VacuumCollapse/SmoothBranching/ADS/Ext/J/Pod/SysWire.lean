module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall

/-! # Summing the readings -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] {b : Book} {σ : Type} [Finite σ] {cap : ℕ}
variable {f g : Degree σ → Ink b.Wave → KC}

theorem settle_congr (h : ∀ d, d.size ≤ cap → ∀ m, m.card ≤ cap → f d m = g d m) :
    settle b cap f = settle b cap g :=
  Finset.sum_congr rfl fun d hd => integralZ_congr (h d (MI.mem_cap.mp hd))

section
variable (b cap f g)

theorem settle_zero : settle (σ := σ) b cap (fun _ _ => 0) = 0 := by
  simp only [settle, integralZ_zero, Finset.sum_const_zero]

theorem settle_add :
    settle b cap (fun d m => f d m + g d m) = settle b cap f + settle b cap g := by
  simp only [settle, integralZ_add, Finset.sum_add_distrib]

theorem settle_sub :
    settle b cap (fun d m => f d m - g d m) = settle b cap f - settle b cap g := by
  simp only [settle, integralZ_sub, Finset.sum_sub_distrib]

theorem settle_neg : settle b cap (fun d m => -f d m) = -settle b cap f := by
  simp only [settle, integralZ_neg, Finset.sum_neg_distrib]

theorem settle_smul (c : K) :
    settle b cap (fun d m => c • f d m) = c • settle b cap f := by
  simp only [settle, integralZ_smul, Finset.smul_sum]

theorem settle_map (l : KC →ₗ[K] KC) :
    settle b cap (fun d m => l (f d m)) = l (settle b cap f) := by
  simp only [settle, map_sum, map_integralZ]

theorem settle_mul (c : KC) :
    settle b cap (fun d m => c * f d m) = c * settle b cap f :=
  settle_map _ _ _ (LinearMap.mul K KC c)

theorem settle_conj :
    settle b cap (fun d m => conj (f d m)) = conj (settle b cap f) :=
  settle_map _ _ _
    { toFun := conj
      map_add' := map_add conj
      map_smul' := fun x y => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.id_apply]
        rw [show algebraMap K KC x = (x : KC) from rfl, KC.conj_ofK] }

end

variable [GenericTheory]

theorem settle_single {d m} (hd : d.size ≤ cap) (hm : m.card ≤ cap)
    (h : ∀ i, i.size ≤ cap → ∀ x, x.card ≤ cap → ¬(i = d ∧ x = m) → f i x = 0) :
    settle b cap f = f d m := by
  unfold settle
  rw [Finset.sum_eq_single_of_mem _ (MI.mem_cap.mpr hd)]
  · exact Ink.counts_countZ.single hm fun x hx ne => h _ hd _ hx fun e => ne e.2
  · exact fun i hi ne =>
      (integralZ_congr (μ := Ink.countZ b.Wave cap)
        (fun x hx => h _ (MI.mem_cap.mp hi) x hx fun e => ne e.1)).trans
        (integralZ_zero _)

/-- A condition on cells we often need for summation. -/
@[expose] def Cellwise (b : Book) {σ : Type} [Finite σ] (cap : ℕ)
    (f : Degree σ → Ink b.Wave → KC) : Prop :=
  ∀ d, d.size ≤ cap → LiftsOn (f d) {m | m.card ≤ cap}

theorem settle_flip (hf : Cellwise b cap f) :
    settle b cap (fun d m => f d m.flip) = settle b cap f :=
  Finset.sum_congr rfl fun d hd => Ink.countZ_flip (hf d (MI.mem_cap.mp hd))

theorem price_settle [Request] [Design] [Forecast] {s : Stage} (hb : b.Structural s)
    (hf : Cellwise b cap f)
    {p : ℝ} (hp : ∀ d, d.size ≤ cap → ∀ m, m.card ≤ cap → Price (p + m.card*s.volume) (f d m)) :
    Price p (settle b cap f) :=
  Price.sum fun d hd =>
    Ink.price_countZ (by
      unfold Params.volume Params.ny Params.fy Params.β Params.v
      have := s.weight_pos
      positivity) hb.wave_card (hf d (MI.mem_cap.mp hd)) (hp d (MI.mem_cap.mp hd))

theorem settle_cut {k : ℕ} (hk : k ≤ cap) (hf : Cellwise b k f)
    (hz : ∀ d, d.size ≤ cap → ∀ m, m.card ≤ cap → (k < d.size ∨ k < m.card) → f d m = 0) :
    settle b cap f = settle b k f := by
  have sub : MI.cap k ⊆ MI.cap (σ := Tag σ) cap :=
    fun _ hd => MI.mem_cap.mpr ((MI.mem_cap.mp hd).trans hk)
  unfold settle
  rw [← Finset.sum_subset sub]
  · refine Finset.sum_congr rfl fun d hd =>
      Ink.limit_countZ hk (hf d (MI.mem_cap.mp hd)) fun m hm h =>
        hz d (MI.mem_cap.mp (sub hd)) m hm (.inr h)
  · intro d hd ne
    rw [MI.mem_cap, not_le] at ne
    rw [← integralZ_zero (Ink.countZ b.Wave cap)]
    exact integralZ_congr fun m hm => hz d (MI.mem_cap.mp hd) m hm (.inl ne)

variable {A R : Type} [Reps A R]

theorem liftsOn_settle {u : Set A} {F : A → Degree σ → Ink b.Wave → KC}
    (h : ∀ d, d.size ≤ cap → LiftsOn (fun p => F p.1 d p.2) (u ×ˢ {m | m.card ≤ cap})) :
    LiftsOn (fun x => settle b cap (F x)) u :=
  LiftsOn.sum fun d hd => LiftsOn.integralZ_finite (h d (MI.mem_cap.mp hd))

theorem integralZ_settle {μ : MeasureZ A} [μ.Finite] {F : A → Degree σ → Ink b.Wave → KC}
    (h : ∀ d, d.size ≤ cap → LiftsOn (fun p => F p.1 d p.2) (μ.set ×ˢ {m | m.card ≤ cap})) :
    (∫ᶻ x, settle b cap (F x) ∂μ) = settle b cap (fun d m => ∫ᶻ x, F x d m ∂μ) := by
  unfold settle
  rw [integralZ_sum]
  exact Finset.sum_congr rfl fun d hd => integralZ_swap_finite (h d (MI.mem_cap.mp hd))

namespace Tree

section
omit [GenericTheory]

variable {T S : Tree σ b}

theorem tally_congr
    (h : ∀ d, d.size ≤ cap → ∀ m, m.card ≤ cap → ∀ i k,
      f d m * T.read d m i k = g d m * S.read d m i k) :
    T.tally cap f = S.tally cap g :=
  funext fun _ => funext fun _ => settle_congr fun d hd m hm => h d hd m hm _ _

variable (T cap f g)

theorem tally_zero : T.tally cap (fun _ _ => 0) = 0 := by
  funext i k
  simp only [tally, zero_mul, settle_zero, Pi.zero_apply]

theorem tally_add :
    T.tally cap (fun d m => f d m + g d m) = T.tally cap f + T.tally cap g := by
  funext i k
  simp only [tally, add_mul, settle_add, Pi.add_apply]

theorem tally_sub :
    T.tally cap (fun d m => f d m - g d m) = T.tally cap f - T.tally cap g := by
  funext i k
  simp only [tally, sub_mul, settle_sub, Pi.sub_apply]

theorem tally_mul (c : KC) : T.tally cap (fun d m => c * f d m) = c • T.tally cap f := by
  funext i k
  simp only [tally, mul_assoc, settle_mul, Pi.smul_apply, smul_eq_mul]

end

variable [Request] [Design] [Forecast] {s : Stage} {T : Tree σ b}

omit [GenericTheory] in
theorem cellwise_tally (hb : b.Valid s) (hs : s.Valid)
    (hf : Cellwise b cap f) (i : Beat) {k : Path b}
    (h : ∀ d, d.size ≤ cap →
      LiftsOn (fun p : Ink b.Wave × Beat => T.read d p.1 p.2 k) {p | p.1.card ≤ cap}) :
    Cellwise b cap (fun d m => f d m * T.read d m (i - b.cue m) k) :=
  fun d hd =>
    (hf d hd).mul ((h d hd).comp
      (.pair .id (.sub (.const _) ((hb.lifts_cue hs).mono (Set.subset_univ _)))) (fun _ hm => hm))

theorem price_tally (hb : b.Valid s) (hs : s.Valid)
    (hf : Cellwise b cap f) (i : Beat) {k : Path b}
    (h : ∀ d, d.size ≤ cap →
      LiftsOn (fun p : Ink b.Wave × Beat => T.read d p.1 p.2 k) {p | p.1.card ≤ cap})
    {p : ℝ} (hp : ∀ d, d.size ≤ cap → ∀ m, m.card ≤ cap →
      Price (p + m.card*s.volume) (f d m * T.read d m (i - b.cue m) k)) :
    Price p (T.tally cap f i k) :=
  price_settle hb.toStructural (cellwise_tally hb hs hf i h) hp

end Tree

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
