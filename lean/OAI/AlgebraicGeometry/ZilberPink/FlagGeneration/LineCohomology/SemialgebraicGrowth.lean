module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.AdmissibleLoops
public import OAI.NumberTheory.Transcendence.Geo.SA.WedgeGrowth
public import OAI.Analysis.WedgeFilter

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# SA growth

Use the regular singular power-bounds variant (wedge).
-/
open _root_.Topology Filter
open OAI.NumberTheory.Transcendence Geo

lemma polynomialGrowth_eventually (f : ℝ → ℝ) (s : SA Set.univ f) :
    ∃ n : ℕ, ∀ᶠ x in atTop, f x < x^n := by
  have := Cart.semialgebraicQE
  have e := OAI.NumberTheory.Transcendence.Geo.SA.eventually_wedge_growth (y := fun z (_ : Unit) => z)
    (fun _ => MeromorphicAt.id _) (f := fun v => f ‖v ()‖⁻¹)
    (s.comp (by sadef))
  obtain ⟨b,nb,n,g⟩ := (dense_of_mem_residual e).inter_open_nonempty
    (({0}ᶜ : Set ℂ)) isClosed_singleton.isOpen_compl ⟨1,one_ne_zero⟩
  have r := norm_pos_iff.mpr (show b ≠ 0 from nb)
  have t : Tendsto (fun x : ℝ => (x*‖b‖)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.atTop_mul_const r)
  refine ⟨n+1, ?_⟩
  rw [OAI.Analysis.wedgeFilter,eventually_map] at g
  filter_upwards [eventually_gt_atTop (2:ℝ),
    (t.prodMk (tendsto_const_nhds (x := b))).eventually g] with x h m
  have p : 0 < x := by linarith
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_inv, mul_assoc,
    inv_mul_cancel₀ r.ne',mul_one,inv_inv, inv_pow,
    inv_mul_le_iff₀ (pow_pos p n)] at m
  exact lt_of_le_of_lt ((Real.le_norm_self _).trans m)
    (by rw [pow_succ]; exact mul_lt_mul_of_pos_left h (by positivity))

lemma polynomialGrowth (R : ℝ × ℝ → Prop) (s : SA Set.univ R) (existsR : ∀ x, ∃ y, R (x,y))
    (mono : ∀ {x x' y y'}, x' ≤ x → y ≤ y' → R (x,y) → R (x',y')) :
    ∃ n : ℕ, ∀ x, 2 ≤ x → R (x,x^n) := by
  let S x := {y | R (x,y) ∧ 0 ≤ y}
  let f x := sInf (S x)
  have g x : IsGLB (S x) (f x) := by
    obtain ⟨y,h⟩ := existsR x
    exact isGLB_csInf ⟨_,mono le_rfl (le_max_left _ _) h, le_max_right _ _⟩
      ⟨0, fun _ m => m.2⟩
  have sf : SA Set.univ f := by
    have d : SA Set.univ (fun z : ℝ × ℝ =>
        (∀ y, R (z.1,y) ∧ 0 ≤ y → z.2 ≤ y) ∧
        (∀ k, (∀ y, R (z.1,y) ∧ 0 ≤ y → k ≤ y) → k ≤ z.2)) := by sadef
    change SA _ (fun z : ℝ × ℝ => IsGLB (S z.1) z.2) at d
    exact SA.graph_iff.mpr (d.congr' fun ⟨x,y⟩ =>
      ⟨fun h => (g x).unique h, fun e => e ▸ g x⟩)
  obtain ⟨n,h⟩ := polynomialGrowth_eventually _ sf
  obtain ⟨a,k⟩ := eventually_atTop.mp h
  obtain ⟨m,l⟩ := pow_unbounded_of_one_lt a one_lt_two
  refine ⟨(m+1)*n, fun x p => ?_⟩
  have o := (show (1:ℝ) ≤ 2 from one_le_two).trans p
  have q : x ≤ x^(m+1) := by simpa using pow_le_pow_right₀ o (Nat.succ_le_succ (Nat.zero_le m))
  have r : a ≤ x^(m+1) := l.le.trans
    ((pow_le_pow_left₀ (by norm_num) p m).trans (pow_le_pow_right₀ o (Nat.le_succ _)))
  obtain ⟨y,ym,-,ly⟩ := (g _).exists_between (k _ r)
  rw [pow_mul]
  exact mono q ly.le ym.1
