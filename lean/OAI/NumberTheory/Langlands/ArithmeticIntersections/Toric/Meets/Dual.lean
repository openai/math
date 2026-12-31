module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets.SimultaneousAPI
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Lipschitz dual degree

McShane extension from a sublattice preserves supermodularity:
the rank metric is submodular. We use this on minus a modular degree.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets

variable {L : Type} [CompleteLattice L] [Ranked L]

private lemma extend {U : Set L} (bot : ⊥ ∈ U)
    (inf : ∀ ⦃a b⦄, a ∈ U → b ∈ U → a ⊓ b ∈ U)
    (sup : ∀ ⦃a b⦄, a ∈ U → b ∈ U → a ⊔ b ∈ U)
    {f : L → ℝ} (zero : f ⊥ = 0)
    (sm : ∀ ⦃a b⦄, a ∈ U → b ∈ U → f a + f b ≤ f (a ⊔ b) + f (a ⊓ b))
    {K : ℝ} (lip : ∀ ⦃a b⦄, a ∈ U → b ∈ U → f a ≤ f b + K * rdist a b) :
    ∃ D : Degree L, ∀ a ∈ U, D a = ↑(f a) := by
  let k := max K 0
  have nn : 0 ≤ k := le_max_right ..
  let ψ (x : L) (a : U) := f a - k * rdist x a.val
  let g (x : L) := ⨆ a, ψ x a
  let C := k * (rk (⊤ : L) - rk (⊥ : L))
  have hl {a b} (ha : a ∈ U) (hb : b ∈ U) :
      f a ≤ f b + k * rdist a b :=
    (lip ha hb).trans (by gcongr; exacts [rdist_nonneg .., le_max_left ..])
  have hC (x) (a : U) : ψ x a ≤ C := by
    apply (sub_le_self _ (mul_nonneg nn (rdist_nonneg ..))).trans
    apply (hl a.property bot).trans
    rw [zero, zero_add, rdist_comm, rdist_of_le bot_le]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (rk_mono le_top) le_rfl) nn
  have le (x a) : ψ x a ≤ g x :=
    le_ciSup ⟨C, Set.forall_mem_range.mpr (hC x)⟩ a
  let : Nonempty U := ⟨⟨_, bot⟩⟩
  have eq (a) (ha : a ∈ U) : g a = f a := by
    apply le_antisymm (ciSup_le fun b => ?_)
    · simpa [ψ] using le a ⟨a, ha⟩
    · apply sub_le_iff_le_add.mpr
      rw [rdist_comm]
      exact hl b.property ha
  have gl (x y) : g x - g y ≤ k * rdist x y := by
    refine sub_le_iff_le_add.mpr (ciSup_le fun a => ?_)
    refine le_trans ?_ (add_le_add le_rfl (le y a))
    unfold ψ
    linarith only [mul_le_mul_of_nonneg_left (rdist_triangle y x a.val) nn,
      congrArg (k * ·) (rdist_comm x y)]
  have gsm : Supermodular g := by
    intro x y
    refine le_sub_iff_add_le.mp (ciSup_le fun a => ?_)
    rw [le_sub_iff_add_le, add_comm (ψ x _), ← le_sub_iff_add_le]
    refine ciSup_le fun b => le_sub_iff_add_le.mpr ?_
    refine le_trans ?_ (add_le_add (le _ ⟨_, sup a.2 b.2⟩) (le _ ⟨_, inf a.2 b.2⟩))
    dsimp only [ψ]
    linarith only [mul_le_mul_of_nonneg_left (rdist_sup_add_rdist_inf x y a.val b.val) nn,
      sm a.2 b.2]
  let := Ranked.metricSpace L
  have lips : LipschitzWith ⟨k, nn⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, abs_sub_le_iff, dist_eq_rdist]
    exact ⟨gl x y, by rw [rdist_comm]; exact gl y x⟩
  exact ⟨{
    toFun := fun x => ↑(g x)
    bot := by rw [eq _ bot, zero, EReal.coe_zero]
    top_ne_bot := EReal.coe_ne_bot _
    bounded := ⟨C, fun x => EReal.coe_le_coe_iff.mpr (ciSup_le (hC x))⟩
    supermod := fun x y => by
      simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using gsm x y
    usc := (continuous_coe_real_ereal.comp lips.continuous).upperSemicontinuous },
    fun x hx => congrArg (fun x : ℝ => (x : EReal)) (eq x hx)⟩

lemma Frame.dual [CutOK L] {S : Set (Score L)} {d : Degree L} {U : Set L}
    (h : Frame S d U) {r : ℝ} (hr : 0 ≤ r) :
    ∃ E : Degree L, ∀ a ∈ U, E a = -(r * d a) := by
  let f (a : L) := -(r * (d a).toReal)
  have eq {a} (ha : a ∈ U) : ((d a).toReal : EReal) = d a :=
    EReal.coe_toReal (d.ne_top a) (h.finite ha)
  obtain ⟨k, lip⟩ := h.lip
  suffices ∃ E : Degree L, ∀ a ∈ U, E a = ↑(f a) by
    obtain ⟨E, hE⟩ := this
    refine ⟨E, fun a ha => ?_⟩
    rw [hE a ha]
    simp only [f, EReal.coe_neg, EReal.coe_mul, eq ha]
  refine extend h.bot (fun {_ _} => h.inf) (fun {_ _} => h.sup)
    (by simp [f]) ?_ (K := r * k) ?_
  · intro a b ha hb
    have e : (d a).toReal + (d b).toReal = (d (a ⊔ b)).toReal + (d (a ⊓ b)).toReal := by
      rw [← EReal.coe_eq_coe_iff, EReal.coe_add, EReal.coe_add, eq ha, eq hb,
        eq (h.sup ha hb), eq (h.inf ha hb)]
      exact h.ip ha hb
    unfold f
    rw [← neg_add, ← neg_add, ← mul_add, ← mul_add, e]
  · intro a b ha hb
    unfold f
    rw [rdist_comm]
    linarith only [mul_le_mul_of_nonneg_left (lip _ hb _ ha) hr]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets
