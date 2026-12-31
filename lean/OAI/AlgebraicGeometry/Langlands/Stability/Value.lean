module

public import OAI.AlgebraicGeometry.Langlands.Stability.StabilityAPI
import OAI.AlgebraicGeometry.Langlands.Stability.Induction
import OAI.AlgebraicGeometry.Langlands.Stability.ValueLattice
import OAI.AlgebraicGeometry.Langlands.Stability.Frobenius
import OAI.AlgebraicGeometry.Langlands.Stability.Box

/-! The Frobenius test at a value chart, and stability for value charts. -/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable {K D : Type} [NormedField K] [NormedField D] [NormedAlgebra K D]
  {ι : Type} [Fintype ι] {x : ι → D}

def castE {p : ℕ} (e : ι → Fin p) : ι → ℤ := fun i ↦ (e i).val

lemma zmon_nsmul (e : ι → ℤ) (p : ℕ) :
    zmon x (p • e) = (zmon x e) ^ p := by
  unfold zmon
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

variable [IsUltrametricDist D]

lemma injective_mod (hx : ValueChart K x)
    {p : ℕ} {E : Type} [NormedField E] [NormedAlgebra E D] (hp : Powers p E D) :
    Function.Injective (fun e : ι → Fin p ↦ wt E (zmon x (castE e))) := by
  intro e f h
  let d := castE e - castE f
  have he : wt E (zmon x d) = 0 := by
    unfold d
    rw [sub_eq_add_neg, zmon_add x hx.1.1, zmon_neg, ← div_eq_mul_inv,
      wt_div E (zmon_ne _ hx.1.1 _) (zmon_ne _ hx.1.1 _)]
    exact sub_eq_zero.mpr h
  obtain ⟨c, hc⟩ := (wt_eq_zero E _).mp he
  obtain ⟨y, hy⟩ := hp.root c
  obtain ⟨g, hg⟩ := hx.weight y
  rw [← norm_algebraMap' D c, hy] at hc
  have hd : d = p • g := by
    apply hx.1.inj
    change wt K _ = wt K _
    rw [wt_congr K hc, zmon_nsmul, wt_pow, wt_pow, hg]
  funext i
  apply Fin.ext
  have hd' : ((e i).val : ℤ) - (f i).val = p * g i := by
    simpa [d, castE] using congrFun hd i
  have hi : ((e i).val : ℤ) % p = (f i).val % (p : ℤ) := by
    rw [sub_eq_iff_eq_add'.mp hd', Int.add_mul_emod_self_left]
  rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
    Int.ofNat_inj] at hi

variable {p : ℕ} [Fact p.Prime]

lemma test (h : Independent K x) (gen : adjoin K (Set.range x) = ⊤) :
    FTest p K D := by
  classical
  intro E _ _ _ _ _ _ hp
  have hx := ValueChart.of_dense h (by rw [gen]; exact dense_univ)
  let v (e : ι → Fin p) := zmon x (castE e)
  have ho : Orth E v := orth_weight (injective_mod hx hp) (fun _ ↦ zmon_ne _ h.1 _)
  have hs : ⊤ ≤ Submodule.span E (Set.range v) := by
    have he : Algebra.adjoin E (Set.range x) = ⊤ :=
      adjoin_eq_top_iff.mp (adjoin_eq_top_of_adjoin_eq_top K gen)
    simpa [v, castE, zmon, mon] using mon_span he (Fact.out : p.Prime).pos hp.power
  let b := Basis.mk ho.lin hs
  exact Orth.cartesian (b := b) (by simpa [b])

variable [IsAlgClosed K] [CharP K p]

lemma dense (h : ValueChart K x) : Dense {t : D | Reduces p t} := by
  apply dense_reduces h.dense (fg_adjoin_of_finite (Set.finite_range _))
  let B := adjoin K (Set.range x)
  let y (i) : B := ⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩
  apply test (x := y)
  · exact ⟨fun i e ↦ h.1.1 i (congrArg Subtype.val e), h.1.2⟩
  · apply lift_injective B
    refine (lift_adjoin K B (Set.range y)).trans (Eq.trans ?_ (lift_top K B).symm)
    rw [← Set.range_comp]
    rfl

lemma ValueChart.wild [CompleteSpace D]
    {L : Type} [NormedField L] [IsUltrametricDist L] [NormedAlgebra D L]
    [FiniteDimensional D L] (h : ValueChart K x) (w : Wild p D L) : Cartesian D L := by
  have := charP_of_injective_algebraMap (algebraMap K D).injective p
  exact w.of_reduces (Stability.dense h)

variable (p K ι)

lemma stable [IsUltrametricDist K] :
    Stable p (K := K) (fun F _ _ ↦ ∃ x : ι → F, ValueChart K x) where
  wild := by
    intros F L _ _ _ _ _ _ _ _ _ _ _ h
    obtain ⟨x, hx⟩ := h
    exact hx.wild
  upgrade := by
    classical
    intros F L _ _ _ _ _ _ _ _ _ _ _ h hc
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, _, _, hy, _⟩ := hx.replace hc
    exact ⟨_, hy⟩

public theorem valueThm : ValueThm := by
  intro p _ K _ _ _ _ _ F L _ _ _ _ _ _ _ _ _ _ _ ι _ _ x hx
  let := nontrivially K F
  let := nontrivially K L
  exact hx.replace ((stable K ι p).cartesian F L ⟨x, hx⟩)

end OAI.AlgebraicGeometry.Langlands.Stability
