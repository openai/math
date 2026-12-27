module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Reads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable {p q : Profile}

private lemma apart (p0 : 0 ≤ p) (q0 : 0 ≤ q) (hp : p.Compact) (hq : q.Compact) :
    ∃ y, (q ⊔ p.right y).mu = q.mu + p.mu := by
  obtain ⟨M, hM⟩ := hp
  obtain ⟨N, hN⟩ := hq
  let y : TimeAxis := ⟨M+N+1, 1⟩
  refine ⟨y, ?_⟩
  have e : q ⊔ p.right y = q + p.right y := by
    ext z
    change q z ⊔ p (z*y⁻¹) = q z + p (z*y⁻¹)
    by_cases h : q z = 0
    · rw [h, zero_add]; exact sup_eq_right.mpr (p0 _)
    have : p (z*y⁻¹) = 0 := by
      by_contra k
      have := (abs_le.mp (hM _ k)).1
      change -M ≤ z.t + -(M+N+1) at this
      linarith only [this, (abs_le.mp (hN z h)).2]
    rw [this, add_zero]; exact sup_eq_left.mpr (q0 _)
  rw [e, Profile.mu_add, Profile.mu_right]

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] {a : ℝ} {W : Cut (T.obj a ⊗ X)}

lemma pull_eval_bot (h : T.Echo p) (a) (X : A.C) :
    pullCut (T.eval a p ▷ X) ⊥ = cylL (T.kernel a p) X := by
  simpa [h.pull_eval_bot, cylL] using pullCut_whiskerRight (T.eval a p) ⊥ X

lemma pull_eval_cyl (h : T.Echo p) (a) (B : Cut X) :
    pullCut (T.eval a p ▷ X) (cylR _ B) = cylL (T.kernel a p) X ⊔ cylR _ B := by
  simpa [pull_eval_bot h, cylR] using pullCut_tensor (T.eval a p) (𝟙 X) ⊤ B

variable [Neutral X]

private lemma tiers (c : Clear W) (p0 : 0 ≤ p) (hp : p.Compact) (n : ℕ) :
    ∃ q : Profile, 0 ≤ q ∧ q.Compact ∧ q.mu = n * p.mu ∧
      dirDist W (cylL (T.kernel a q) X) ≤ n * dirDist W (cylL (T.kernel a p) X) := by
  induction n with
  | zero =>
    exact ⟨0, le_rfl, .zero, by simp, by simp [cylL]⟩
  | succ n ih =>
    obtain ⟨q,q0,hq,em,k⟩ := ih
    obtain ⟨y,e⟩ := apart p0 q0 hp hq
    refine ⟨q ⊔ p.right y, q0.trans le_sup_left, hq.sup (hp.right _),
      by rw [e, em, Nat.cast_succ, add_mul, one_mul], ?_⟩
    obtain ⟨G, hG⟩ := p.level
    rw [T.kernel_sup _ q0 ((p.right_nonneg y).mpr p0), cylL, inf_tensorCut, dirDist_inf,
      Nat.cast_succ, add_mul, one_mul]
    refine add_le_add k ((dirDist_mono inf_le_left le_rfl).trans_eq ?_)
    exact (T.orbit_clear G c).dirDist ((T.orbit_kernel a p0 hG).cylL X) y

/-- Amplify the image estimate by packing translates with disjoint supports. -/
lemma audience (c : Clear W) (h : T.Echo p) (hp : p.Compact) (hm : 0 < p.mu) :
    size W ≤ ⌈a / p.mu⌉₊ * size (pushCut (T.eval a p ▷ X) W) := by
  obtain ⟨q,q0,_,e,k⟩ := tiers c h.nonneg hp ⌈a / p.mu⌉₊
  have le : a ≤ q.mu := e.symm ▸ (div_le_iff₀ hm).mp (Nat.le_ceil _)
  rw [(T.kernel_eq_bot_iff _ q0).mpr le, cylL, bot_tensorCut, dirDist_bot] at k
  rw [← dirDist_bot (pushCut ..), dirDist_pushCut, pull_eval_bot h]
  exact k

lemma Concert.audience (J : Concert F) (c : Clear W) (ha : 0 ≤ a) {r : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop,
      size (pushCut (T.eval a (J.beat n) ▷ X) W) ≤ (r+ε) * J.m n) :
    size W ≤ a * r := by
  suffices g : ∀ ε > 0, size W ≤ a * (r+ε) by
    have t : Tendsto (fun ε : ℝ => a * (r+ε)) (𝓝[>] 0) (𝓝 (a*r)) := by
      simpa using (((tendsto_const_nhds (x := r)).add
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
          (show Tendsto id (𝓝 0) (𝓝 0) from tendsto_id))).const_mul a)
    exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono g)
  intro ε hε
  have t := ((J.tendsto.const_add a).mul_const (r+ε))
  rw [add_zero] at t
  refine ge_of_tendsto t ?_
  filter_upwards [h ε hε] with n hn
  refine (Tape.audience c (J.echo T n) (J.regular n).compact (J.pos n)).trans ?_
  have g := Nat.ceil_lt_add_one (div_nonneg ha (J.pos n).le)
  refine (mul_le_mul g.le hn (size_nonneg _) (Nat.cast_nonneg _ |>.trans g.le)).trans_eq ?_
  field_simp [(J.pos n).ne']

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
