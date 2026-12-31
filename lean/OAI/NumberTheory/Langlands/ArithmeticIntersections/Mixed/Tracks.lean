module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairAPI
public import OAI.NumberTheory.Langlands.Prism.Prism
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Specializing tracked ramps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed


open Set Filter Topology

variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]

private lemma shift_limit {x y : Y} (H : ℝ)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x ≤ shift y (ε*H)) :
    x ≤ y := by
  rw [← gap_eq_zero]
  have hg : Tendsto (fun ε => gap x (shift y (ε*H))) (𝓝[>] (0 : ℝ)) (𝓝 (gap x y)) := by
    have hc : ContinuousWithinAt (fun ε => gap x (shift y (ε*H))) (Ioi 0) 0 :=
      ((continuous_gap_shift x y).comp (continuous_id'.mul_const H)).continuousWithinAt
    simpa using hc.tendsto
  exact tendsto_nhds_unique hg (tendsto_const_nhds.congr' (h.mono fun ε he =>
    (gap_eq_zero.mpr he).symm))

/-- A tracking certificate exhibits specialization: under an order-reversing
map carrying finite meets to joins, if the bars map to strips,
the tracked object maps to the score specialization.
We use `gt`-cuts. -/
theorem Tracks.sends {X : Type} [Lattice X] {g : Digit.Geometry X} {u : X}
    {S H : ℝ} {bar : ℝ → ℝ → X} (h : Tracks g u S H bar)
    (hS : 0 ≤ S) (hH : 0 ≤ H)
    {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {o : Y} (Q : Prism L o) {F : Score L} (hF : F.InRange 0 (S*H))
    (sig : X → Y) (G : X → Prop)

    (inf : ∀ {x y}, G x → G y → G (x ⊓ y) ∧ sig (x ⊓ y) ≤ sig x ⊔ sig y)
    (rev : ∀ {x y}, G x → G y → g.gap x y = 0 → sig y ≤ sig x)
    (hu : G u) (hu' : o ≤ sig u)
    (bars : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 ((S+1)*H),
      G (bar s t) ∧ sig (bar s t) = Q.strip 0 t (F.gt (s*H))) :
    Q.Sends F (sig u) := by
  have top : F.ge 0 = ⊤ := top_unique (by simpa using hF.1 0)
  refine Q.sends_lower top ⟨?_,?_⟩
  · rintro _ ⟨b,rfl⟩
    dsimp only
    rcases lt_or_ge (S*H) b with hbig|hle
    · have he : F.ge b = ⊥ := bot_unique (by simpa [hbig.not_ge] using hF.2 b)
      rw [he,Q.strip_bot,shift_zero]
      exact hu'
    rcases le_or_gt b 0 with hsmall|hb
    · rw [Q.strip_le_case hsmall,shift_zero]
      exact hu'
    have hpos : 0 < H := pos_of_mul_pos_right (hb.trans_le hle) hS
    apply shift_limit 1
    filter_upwards [Ioo_mem_nhdsGT hb] with ε he
    obtain ⟨z,hz,hz'⟩ := exists_between (sub_lt_self b he.1)
    let s := z/H
    have ht := sub_nonneg.mpr he.2.le
    have hs : s ∈ Ioc 0 S :=
      ⟨div_pos (ht.trans_lt hz) hpos, (div_le_iff₀ hpos).mpr (hz'.le.trans hle)⟩
    have eq : s*H = z := div_mul_cancel₀ _ hpos.ne'
    obtain ⟨hg,hit⟩ := bars s (Ioc_subset_Icc_self hs) (b-ε)
      ⟨ht,by rw [add_mul]; linarith [he.1]⟩
    have hs' := rev hu hg (h.lower hs ⟨ht,hz.trans_eq eq.symm⟩)
    rw [hit,eq] at hs'
    rw [le_shift_iff,Q.shift_strip,mul_one]
    exact (Q.strip_mono_left (by linarith [he.1] : 0 + -ε ≤ 0) _ _).trans
      ((Q.strip_mono 0 _ (F.ge_le_gt hz')).trans hs')
  · intro y hy
    apply shift_limit H
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε he
    obtain ⟨t,ht,hmem,ok⟩ := h.upper he.1 he.2
    suffices aux :
        let v := t.inf' ht fun s => bar s ((s+ε)*H)
        G v ∧ sig v ≤ shift y (ε*H) from (rev aux.1 hu ok).trans aux.2
    dsimp only
    refine Finset.inf'_induction (p := fun v => G v ∧ sig v ≤ shift y (ε*H)) ht _
      (fun _ h _ k => ⟨(inf h.1 k.1).1,(inf h.1 k.1).2.trans (sup_le h.2 k.2)⟩) ?_
    intro s hs
    obtain ⟨hg,hit⟩ := bars s (hmem s hs) ((s+ε)*H)
      ⟨mul_nonneg (add_nonneg (hmem s hs).1 he.1.le) hH,
        mul_le_mul_of_nonneg_right (add_le_add (hmem s hs).2 he.2) hH⟩
    refine ⟨hg,?_⟩
    rw [hit,le_shift_iff,Q.shift_strip,add_mul,add_neg_cancel_right]
    exact (Q.strip_mono_left (by linarith [mul_nonneg he.1.le hH]) _ _).trans
      ((Q.strip_mono 0 _ (F.gt_le_ge _)).trans (hy (mem_range_self _)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
