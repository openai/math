module

public import OAI.AlgebraicGeometry.Langlands.Stability.Value
import OAI.AlgebraicGeometry.Langlands.Stability.RoundStable
import OAI.AlgebraicGeometry.Langlands.Stability.Last
import OAI.AlgebraicGeometry.Langlands.Stability.Laurent

/-! Curve classification. -/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Leading

variable {K F : Type} [NontriviallyNormedField K] [NormedField F]
    [NormedAlgebra K F]

lemma div_dense {x : F} (hd : Dense (K⟮x⟯ : Set F))
    {b : K} (hb : b ≠ 0) :
    Dense (K⟮x / algebraMap K F b⟯ : Set F) := by
  let A := K⟮x / algebraMap K F b⟯
  have h : K⟮x⟯ ≤ A := by
    apply adjoin_simple_le_iff.mpr
    have := A.mul_mem (mem_adjoin_simple_self _ _) (A.algebraMap_mem b)
    rwa [div_mul_cancel₀ _ ((map_ne_zero _).mpr hb)] at this
  exact hd.mono h

lemma scaled {x : F} (hd : Dense (K⟮x⟯ : Set F)) :
    ∃ y : F, ‖y‖ ≤ 1 ∧ Dense (K⟮y⟯ : Set F) := by
  obtain ⟨b,hb⟩ := NormedField.exists_lt_norm K ‖x‖
  have pos := (norm_nonneg _).trans_lt hb
  exact ⟨_, by simpa [div_le_one pos] using hb.le, div_dense hd (norm_pos_iff.mp pos)⟩

variable [IsUltrametricDist F]

lemma Represents.same {k : Type} [Field k] [Algebra k K] [Algebra k F] [IsScalarTower k K F]
    (h : Represents k K) (s : SameRes K F) : Represents k F := by
  constructor
  · intro x hx
    rw [IsScalarTower.algebraMap_apply k K F, norm_algebraMap', h.1 _ hx]
  intro y hy
  obtain ⟨c,hc⟩ := s y hy
  have hb : ‖c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max y (-(y - algebraMap K F c))
    rw [norm_neg, ← sub_eq_add_neg] at this
    simpa using this.trans (max_le hy hc.le)
  obtain ⟨t,ht⟩ := h.2 c hb
  refine ⟨t, ?_⟩
  rw [IsScalarTower.algebraMap_apply k K F, ← sub_add_sub_cancel y (algebraMap K F c)]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  simpa [← map_sub, hc] using ht

variable [IsUltrametricDist K] [IsAlgClosed K]

omit [NormedAlgebra K F] [IsUltrametricDist F] [IsUltrametricDist K] in
lemma ind {x : F} (hne : x ≠ 0) (h : ¬ ∃ c : K, ‖x‖ = ‖c‖) :
    Independent K (fun _ : Unit => x) := by
  refine ⟨fun _ => hne, ?_⟩
  intro c m he
  funext ⟨⟩
  rw [Fintype.prod_unique] at he
  change m default = 0
  cases hm : m default with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [hm, Int.ofNat_eq_natCast, zpow_natCast] at he
      exact (h (value_root (norm_nonneg _) n.succ_pos he)).elim
  | negSucc n =>
    exfalso
    rw [hm, zpow_negSucc] at he
    apply h
    exact value_root (norm_nonneg _) n.succ_pos (c := c⁻¹) (by rw [norm_inv, ← he, inv_inv])

lemma classify [CompleteSpace K] {x : F} (hd : Dense (K⟮x⟯ : Set F)) :
    Immediate K F ∨
    (∃ y : Unit → F, ValueChart K y) ∨
    ∃ y : F, Round K y ∧ Dense (K⟮y⟯ : Set F) := by
  by_cases hs : Descending K x
  · exact .inl (immediate_of_dense hd hs)
  unfold Descending at hs
  push Not at hs
  obtain ⟨c,hc⟩ := hs
  let z := x - algebraMap K F c
  by_cases he : z = 0
  · exact .inl (bot_immediate hd (mem_bot.mpr ⟨c,(sub_eq_zero.mp he).symm⟩))
  right
  have hz : Dense (K⟮z⟯ : Set F) := by
    suffices K⟮x⟯ ≤ K⟮z⟯ from hd.mono this
    apply adjoin_simple_le_iff.mpr
    simpa [z] using K⟮z⟯.add_mem (mem_adjoin_simple_self _ _) (K⟮z⟯.algebraMap_mem c)
  by_cases hv : ¬ ∃ b : K, ‖z‖ = ‖b‖
  · exact .inl ⟨_, ValueChart.of_dense (ind he hv) (by simpa)⟩
  right
  obtain ⟨b,hb⟩ := not_not.mp hv
  have pos : 0 < ‖b‖ := hb ▸ norm_pos_iff.mpr he
  have hb0 := norm_pos_iff.mp pos
  refine ⟨_, ⟨?_, ?_⟩, div_dense hz hb0⟩
  · rw [norm_div, hb, norm_algebraMap', div_self pos.ne']
  intro d
  dsimp only [z]
  rw [div_sub' ((map_ne_zero (algebraMap K F)).mpr hb0), norm_div, norm_algebraMap', one_le_div pos,
    sub_sub, ← map_mul, ← map_add, ← hb]
  exact hc _

public theorem curveThm : CurveThm := by
  intro p _ K _ _ _ _ _ F L _ _ _ _ _ _ _ _ _ _ _ k _ _ _ _ _ h x hd
  let := nontrivially K F
  let := nontrivially K L
  rcases classify hd with i|⟨z,hz⟩|⟨z,g,hz⟩
  · obtain ⟨j,y,hy⟩ := (immediate_stable K p).extend F L ⟨i,x,hd⟩
    exact .inl ⟨h.same j.sameRes, scaled hy⟩
  · obtain ⟨y,_,_,hy,_⟩ := valueThm p K F L Unit z hz
    have ran : Set.range y = {y ()} := by
      ext
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨⟩,rfl⟩
        rfl
      · exact fun e => ⟨_,e.symm⟩
    exact .inl ⟨h.same hy.sameRes, scaled (by simpa [ran] using hy.dense)⟩
  · exact .inr (round_curve p h g hz L)

end OAI.AlgebraicGeometry.Langlands.Stability
