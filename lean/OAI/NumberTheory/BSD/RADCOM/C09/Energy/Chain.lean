module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

public section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Profile

variable {G : QGroup}

/-- Stability under lattice operations and existence of arbitrarily
localized profiles nearly peaking at a given point at a given height. -/
structure Layerable (test : Profile G → Prop) : Prop where
  sup ⦃P Q⦄ : test P → test Q → test (P ⊔ Q)
  inf ⦃P Q⦄ : test P → test Q → test (P ⊓ Q)
  bump (z : Z G) {U : Set (Z G)} (hU : U ∈ 𝓝 z) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) :
    ∃ P, test P ∧ P.Lsc ∧ P.support ⊆ U ∧ P.height ≤ h + δ ∧ h < P z

namespace Layerable

variable (test : Profile G → Prop) (P Q : Profile G) (ε : ℝ)

private def Small (S : Profile G) : Prop :=
  ∃ z ∈ Q.support, S.ThinAt z ε ∧ ∀ x ∈ S.support, dist x.s z.s ≤ ε

private def Reaches (S : Profile G) : Prop :=
  ∃ n, ∃ g : ℕ → Profile G, g 0 = P ∧ g n = S ∧ Monotone g ∧
    (∀ i, g i ≤ Q) ∧ (∀ i, test (g i)) ∧
    ∀ i < n, Small Q ε (g (i+1) - g i)

variable {test P Q ε}

private lemma Reaches.endpoints {S} (h : Reaches test P Q ε S) : S ≤ Q ∧ test S := by
  obtain ⟨n, _, _, rfl, _, hle, ht, _⟩ := h
  exact ⟨hle n, ht n⟩

private lemma Reaches.step {S T} (h : Reaches test P Q ε S)
    (hle : S ≤ T) (hT : T ≤ Q) (ht : test T) (hs : Small Q ε (T - S)) :
    Reaches test P Q ε T := by
  obtain ⟨n,g,h0,rfl,hm,hg,hg',hsmall⟩ := h
  refine ⟨n+1, fun i => if i ≤ n then g i else T, by simpa, by simp, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp
    by_cases hj : j ≤ n
    · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]
      exact hm hij
    rw [ite_eq_right hj]
    split
    · exact (hm ‹_›).trans hle
    · exact le_rfl
  · intro i; dsimp; split <;> [exact hg i; exact hT]
  · intro i; dsimp; split <;> [exact hg' i; exact ht]
  · intro i hi; dsimp
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi
    · simpa
    · rw [ite_eq_left hi.le, ite_eq_left (Nat.succ_le_of_lt hi)]
      exact hsmall i hi

private lemma layer (ht : Layerable test) (hQ : test Q) (hε : 0 < ε)
    {h : ℝ} (hh : 0 ≤ h) :
    ∀ S : Profile G, Reaches test P Q ε S → (∀ x, min (Q x) h ≤ S x) →
      ∃ T : Profile G, Reaches test P Q ε T ∧ S ≤ T ∧
        ∀ x ∈ closure Q.support, min (Q x) (h + ε/2) ≤ T x := by
  have e := half_pos hε
  refine Q.isCompact_closure_support.induction_on
    (p := fun X => ∀ S, Reaches test P Q ε S → (∀ x, min (Q x) h ≤ S x) →
      ∃ T : Profile G, Reaches test P Q ε T ∧ S ≤ T ∧ ∀ x ∈ X, min (Q x) (h + ε/2) ≤ T x)
    ?_ ?_ ?_ ?_
  · exact fun S hS _ => ⟨S,hS,le_rfl,by simp⟩
  · intro X Y hXY hY S hS hl
    obtain ⟨T,hT,hST,hTY⟩ := hY S hS hl
    exact ⟨T,hT,hST, fun x hx => hTY x (hXY hx)⟩
  · intro X Y hX hY S hS hl
    obtain ⟨T,hT,hST,hTX⟩ := hX S hS hl
    obtain ⟨V,hV,hTV,hVY⟩ := hY T hT fun x => (hl x).trans (hST x)
    exact ⟨V,hV,hST.trans hTV, fun x hx => hx.elim
      (fun hx => (hTX x hx).trans (hTV x)) (hVY x)⟩
  intro z hz
  have hnh : {x | dist x z < ε/2 ∧ dist x.s z.s < ε/2} ∈ 𝓝 z :=
    inter_mem (Metric.ball_mem_nhds _ e)
      (Z.continuous_s.continuousAt (Metric.ball_mem_nhds _ e))
  obtain ⟨y, ⟨hy,hy'⟩, hyQ⟩ := mem_closure_iff_nhds.mp hz _ hnh
  obtain ⟨B,hB,hBl,hBU,hBh,hBz⟩ :=
    ht.bump z hnh (add_pos_of_nonneg_of_pos hh e) e
  refine ⟨{x | h+ε/2 < B x}, mem_nhdsWithin_of_mem_nhds (hBl z _ hBz), ?_⟩
  intro S hS hl
  let T := S ⊔ (Q ⊓ B)
  have hST : S ≤ T := le_sup_left
  obtain ⟨hSQ,hSt⟩ := hS.endpoints
  refine ⟨T,hS.step hST (sup_le hSQ inf_le_left) (ht.sup hSt (ht.inf hQ hB)) ?_, hST, ?_⟩
  · have hs {x} (hx : x ∈ (T - S).support) : x ∈ B.support := by
      rw [support_sub] at hx
      change S x < max (S x) (min (Q x) (B x)) at hx
      have := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
      exact B.mem_support.mpr ((S.nonneg x).trans_lt (lt_min_iff.mp this).2)
    refine ⟨y,hyQ, ⟨?_, ?_⟩, ?_⟩
    · intro x
      rw [sub_apply]
      refine max_le ?_ hε.le
      rw [sub_le_iff_le_add]
      refine max_le (le_add_of_nonneg_left hε.le) ?_
      rcases min_le_iff.mp (hl x) with hx | hx
      · exact min_le_of_left_le (hx.trans (le_add_of_nonneg_left hε.le))
      · exact min_le_of_right_le (by linarith [(B.le_height x).trans hBh])
    · intro x hx
      have := (hBU (hs ((T-S).mem_support.mpr hx))).1
      linarith [dist_triangle_right x y z]
    · intro x hx
      have := (hBU (hs hx)).2
      linarith [dist_triangle_right x.s y.s z.s]
  · intro x hx
    exact le_sup_of_le_right (min_le_min_left _ (le_of_lt hx))

/-- The chain assertion with control of both ordinary and angular-rate
variation. The given step centers are in actual support (positivity set). -/
theorem chain (ht : Layerable test) (hP : test P) (hQ : test Q)
    (hle : P ≤ Q) (hε : 0 < ε) :
    ∃ n, ∃ g : ℕ → Profile G, g 0 = P ∧ g n = Q ∧ Monotone g ∧
      (∀ i, g i ≤ Q) ∧ (∀ i, test (g i)) ∧
      ∀ i < n, ∃ z ∈ Q.support, (g (i+1) - g i).ThinAt z ε ∧
        ∀ x ∈ (g (i+1) - g i).support, dist x.s z.s ≤ ε := by
  change Reaches test P Q ε Q
  have h (k : ℕ) :
      ∃ S, Reaches test P Q ε S ∧ ∀ x, min (Q x) (k * (ε/2)) ≤ S x := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact ⟨P, ⟨0, fun _ => P, rfl,rfl, monotone_const,
        fun _ => hle, fun _ => hP, by simp⟩, fun x => min_le_of_right_le (P.nonneg x)⟩
    | succ k ih =>
      obtain ⟨S,hS,hl⟩ := ih
      obtain ⟨T,hT,_,hl⟩ := layer ht hQ hε (by positivity) S hS hl
      rw [Nat.cast_succ, add_mul, one_mul]
      refine ⟨T,hT, fun x => ?_⟩
      by_cases hx : x ∈ Q.support
      · exact hl x (subset_closure hx)
      · rw [Q.eq_zero_of_notMem_support hx]
        exact min_le_of_left_le (T.nonneg x)
  obtain ⟨k,hk⟩ := exists_nat_gt (Q.height / (ε/2))
  rw [div_lt_iff₀ (half_pos hε)] at hk
  obtain ⟨S,hS,hl⟩ := h k
  have hQS : Q ≤ S := fun x =>
    (le_min le_rfl ((Q.le_height x).trans hk.le)).trans (hl x)
  rwa [hS.endpoints.1.antisymm hQS] at hS

end Layerable

lemma layerable_lsc : Layerable (Lsc (G := G)) where
  sup _ _ := Lsc.sup
  inf _ _ := Lsc.inf
  bump z U hU h δ hh hδ := by
    obtain ⟨r,rpos,hr⟩ := Metric.mem_nhds_iff.mp hU
    have hl := lsc_step (G := G) (S := Metric.ball z r) Metric.isOpen_ball (h+δ)
    refine ⟨_,hl,hl,support_step_subset.trans hr,height_le_iff _ |>.mpr ?_, ?_⟩
    · exact step_apply_le (add_pos hh hδ).le _
    · rw [step_apply_of_mem measurableSet_ball Metric.isBounded_ball
        (add_pos hh hδ).le (Metric.mem_ball_self rpos)]
      exact lt_add_of_pos_right h hδ

end OAI.NumberTheory.BSD.RADCOM.Profile
