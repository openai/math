module

public import OAI.NumberTheory.Langlands.BinStep
public import OAI.NumberTheory.Langlands.Score.Crossing
public import OAI.NumberTheory.Langlands.WireSys.Flag

/-! Finite score by monotone relabeling of levels, clipped to a band. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Set Filter _root_.Topology
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

lemma held_note (s : Score L) (h : s.FiniteStep) {a b : ℝ} (hab : a < b) :
    ∃ u, a < u ∧ u < b ∧ s.ge u = s.ge b := by
  have hf : (s.ge '' Ioo a b).Finite := Set.Finite.subset h (image_subset_range _ _)
  obtain ⟨_, ⟨u, ⟨hu, h'⟩, rfl⟩, min⟩ := hf.exists_minimal ((nonempty_Ioo.mpr hab).image _)
  refine ⟨u, hu, h', le_antisymm ?_ (s.ge_antitone h'.le)⟩
  rw [s.ge_eq b]
  refine le_iInf₂ fun v hv => ?_
  rcases le_or_gt v u with hy|hy
  · exact s.ge_antitone hy
  · exact min ⟨v, ⟨lt_trans hu hy, hv⟩, rfl⟩ (s.ge_antitone hy.le)

variable [Ranked L] [CutOK L] [Ranked M] [CutOK M]

omit [CutOK L] in
lemma trim_notes (s : Score2 L) (hs : s.FiniteStep) (lo hi : ℝ) (hl : lo ≤ hi)
    (f : L → M) (hf : Monotone f) :
    ∃ z : Score2 M, z.InRange lo hi ∧
      ∀ t : ℝ, z.ge t = if t ≤ lo then ⊤ else if t ≤ hi then f (s.ge t) else ⊥ := by
  let g (t : ℝ) : M := if t ≤ lo then ⊤ else if t ≤ hi then f (s.ge t) else ⊥
  have hg : Antitone g := by
    intro t v h
    dsimp [g]
    split_ifs <;> try exact le_top
    all_goals try exact bot_le
    all_goals try exact hf (s.ge_antitone h)
    all_goals linarith
  have glue (t : ℝ) : ∃ v < t, g v = g t := by
    rcases le_or_gt t lo with ht|ht
    · obtain ⟨v, hv⟩ := exists_lt t
      exact ⟨v, hv, by simp [g, ht, hv.le.trans ht]⟩
    rcases le_or_gt t hi with ht'|ht'
    · obtain ⟨v, hv, hvt, h⟩ := held_note s.toScore hs ht
      exact ⟨v, hvt, by simp [g, ht.not_ge, hv.not_ge, ht', hvt.le.trans ht', h]⟩
    · obtain ⟨v, hv, hvt⟩ := exists_between ht'
      exact ⟨v, hvt, by simp [g, ht.not_ge, ht'.not_ge, hv.not_ge, (hl.trans_lt hv).not_ge]⟩
  let z : Score M :=
    { ge := g
      ge_eq := fun t => by
        obtain ⟨v,hv,h⟩ := glue t
        exact le_antisymm (le_iInf₂ fun _ hu => hg hu.le)
          (iInf₂_le_of_le v hv h.le)
      iSup_ge_eq_top := top_unique (le_iSup_of_le lo (by simp [g]))
      iInf_ge_eq_bot := by
        obtain ⟨v,hv⟩ := exists_gt hi
        exact bot_unique (iInf_le_of_le v (by simp [g, hv.not_ge, (hl.trans_lt hv).not_ge])) }
  have hz : z.InRange lo hi := by
    constructor <;> intro t
    all_goals simp [z, g]; split_ifs <;> first | exact le_top | exact bot_le | linarith
  exact ⟨⟨z, Score.Bounded.l2 ⟨_, _, hz⟩⟩, hz, fun _ => rfl⟩

lemma finite_notes (x : Score2 L) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Score2 L, s.FiniteStep ∧ dist x s ≤ ε ∧ ∃ H > (0 : ℝ), s.InRange (-H) H := by
  obtain ⟨n, hn⟩ := (x.tendsto_binApprox.eventually (Metric.ball_mem_nhds x he)).exists
  have fin : (x.binApprox n).FiniteStep := x.finiteStep_binStep n
  obtain ⟨a,b,l,h⟩ := fin.bounded
  refine ⟨_, fin, ((dist_comm _ _).trans_le (Metric.mem_ball.mp hn).le), max (max (-a) b) 1,
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_, ?_⟩
  · exact (Score.constant_mono (neg_le.mp ((le_max_left _ _).trans (le_max_left _ _)))).trans l
  · exact h.trans (Score.constant_mono ((le_max_right _ _).trans (le_max_left _ _)))


open scoped Ac
variable {N : Ac} [Tensor N] (S : WireSys N) [S.Complete] {X : N}

lemma sprig_threshold (hx : 0 < S.mass X) (x : S.Flag X) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : S.Flag X), s.FiniteStep ∧ ∃ H > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (Q : N) (g : S.Flag (X ⊗ₒ Q)), g.InRange (-H) H →
      (∀ t, -H < t → t ≤ H →
        rdist (S.ten.cyl Q (s.ge t)) (g.ge t) ≤ δ * S.mass Q) →
      dist ((S.rankCyl Q).mapScore2 x) g ≤ ε * √(S.mass X * S.mass Q) := by
  let c := ε * √(S.mass X) / 2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨s,hs,dx,H,hh,si⟩ := finite_notes x hc
  refine ⟨s, hs, H, hh, c ^ 2 / (8 * H ^ 2), by positivity, ?_⟩
  intro Q g gi gap
  let z := (S.rankCyl Q).mapScore2 s
  have q0 := S.mass_nonneg Q
  have zi : z.InRange (-H) H := by
    have mon := (S.rankCyl Q (X := X)).mapScore_mono
    change ((S.rankCyl Q).mapScore s.toScore).InRange _ _
    constructor
    · simpa only [RankHom.mapScore_constant] using mon si.1
    · simpa only [RankHom.mapScore_constant] using mon si.2
  have near : dist z g ≤ c * √(S.mass Q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt q0]
    refine (Score.d2_sq_le_of_ge_rdist hh.le ?_ zi gi gap).trans ?_
    · positivity
    · exact le_of_eq (by field_simp)

  refine (dist_triangle _ z _).trans ?_
  dsimp [z]
  rw [RankHom.dist_mapScore2, Real.sqrt_mul hx.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left dx (Real.sqrt_nonneg _)) near).trans ?_
  change √(S.mass Q) * c + _ ≤ _
  exact le_of_eq (by dsimp [c]; ring)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
