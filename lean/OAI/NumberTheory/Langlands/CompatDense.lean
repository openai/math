module

public import OAI.NumberTheory.Langlands.Degree.DegreeRefine
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Degree.ChainRecovery
import OAI.NumberTheory.Langlands.Degree.LovaszUSC
import OAI.NumberTheory.Langlands.FlagReadout
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
Compatibility from step tests on a dense domain, by semicontinuity
and recovery sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] {n : ℕ}

namespace FlagChain

variable {C : FlagChain L n} {ι : Type*} {B : ι → FlagChain L n}
  {l : Filter ι} {s : Fin n → ℝ}

omit [Ranked L] in
theorem tendsto_readout {d : L → ℝ}
    (h : ∀ k, Tendsto (fun i => d ((B i).cut k)) l (𝓝 (d (C.cut k)))) :
    Tendsto (fun i => (B i).readout d s) l (𝓝 (C.readout d s)) :=
  tendsto_finsetSum _ fun _ _ => ((h _).sub (h _)).const_mul _

variable [CutOK L]

theorem point_add_const (b : ℝ) :
    C.point (fun i => s i + b) = (C.point s).addConst b :=
  Score2.toScore_injective (C.map_point s (· + b) (fun _ _ h => add_le_add h le_rfl)).symm

theorem dist_sq_point_zero (hs : Antitone s) :
    dist (C.point s) 0 ^ 2 = C.normSq s := by
  rw [← pairing_self, Score2.pairing_eq, pair_point_self _ hs]

theorem pairing_point_eq (X : Score2 L) (hs : Antitone s) :
    pairing X (C.point s) = C.readout X.degree.rawD s := by
  rw [← EReal.coe_eq_coe_iff, ← Degree.lovasz_pairing]
  refine X.degree.lovasz_point C (fun i => ?_) hs
  rw [Degree.rawP, Score.degree_apply X.l2.l1]
  exact EReal.coe_ne_bot _

variable [MetricSpace L] [RankMetric L]

theorem tendsto_point (hs : Antitone s)
    (h : ∀ k, Tendsto (fun i => (B i).cut k) l (𝓝 (C.cut k))) :
    Tendsto (fun i => (B i).point s) l (𝓝 (C.point s)) := by
  let X := C.point s
  have hr k := (continuous_rk.tendsto _).comp (h k)
  have hn : Tendsto (fun i => dist ((B i).point s) 0 ^ 2) l (𝓝 (dist (C.point s) 0 ^ 2)) := by
    simp_rw [dist_sq_point_zero hs]
    exact tendsto_finsetSum _ fun _ _ => ((hr _).sub (hr _)).const_mul _
  have hp : Tendsto (fun i => pairing X ((B i).point s)) l (𝓝 (pairing X (C.point s))) := by
    simp_rw [pairing_point_eq X hs]
    refine tendsto_readout fun k => ?_
    simp_rw [Degree.rawD, Score.degree_apply X.l2.l1, EReal.toReal_coe]
    exact ((Score.uniformContinuous_pair_ind X.l2.l1).continuous.tendsto _).comp (h k)
  have lim := ((hn.const_add (dist X 0 ^ 2)).sub (hp.const_mul 2)).sqrt
  simp_rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg] at lim
  simpa [tendsto_iff_dist_tendsto_zero, X, dist_comm] using lim

end FlagChain

namespace Degree

variable [CutOK L]

theorem degree_addConst (X : Score2 L) (a : ℝ) :
    (X.addConst a).degree = X.degree + flat a := by
  ext x
  let Y := Score2.ind x
  have e (Z : Score2 L) : Y.degree.lovasz Z = Z.degree x := by
    rw [lovasz_pairing, pairing_comm, Score2.pairing_eq, Score.degree_apply Z.l2.l1]; rfl
  rw [add_apply, ← e, ← e, Score2.toScore_addConst,
    lovasz_addConst _ (Y.degree.admissible_of_l2 (pairing_degree_l2 Y) X.l2),
    Score.degree_total Y.l2.l1, flat_apply, show Y.mean = rk x from Score.mean_ind x]

theorem prox_addConst (D : Degree L) (hd : D.hn.L2) (X : Score2 L) (a : ℝ) :
    D.prox (X.addConst a) = (D.prox X).addConst a := by
  apply Score2.toScore_injective
  rw [prox, prox, hn2_eq _ (D.tilt_l2 hd _), degree_addConst, ← add_assoc,
    hn_add_flat, Score2.toScore_addConst, hn2_eq _ (D.tilt_l2 hd _)]

variable {p : L → Prop} {D E : Degree L} {c : ℝ} (hd : D.hn.L2) (he : E.hn.L2)
include hd he

private theorem shift_point (C : FlagChain L n)
    (h : ∀ s, Antitone s → (∀ i, 0 ≤ s i) →
      E.lovasz (C.point s) + ↑c ≤ E.lovasz (D.prox (C.point s)))
    (s) (hs : Antitone s) :
    E.lovasz (C.point s) + ↑c ≤ E.lovasz (D.prox (C.point s)) := by
  obtain ⟨b, hb⟩ := (Set.finite_range s).bddBelow
  specialize h (fun i => s i + -b) (fun _ _ h => add_le_add (hs h) le_rfl)
    (fun i => by simpa using sub_nonneg.mpr (hb (Set.mem_range_self i)))
  rw [FlagChain.point_add_const, D.prox_addConst hd, Score2.toScore_addConst,
    Score2.toScore_addConst, E.lovasz_addConst (E.admissible_of_l2 he (C.point s).l2),
    E.lovasz_addConst (E.admissible_of_l2 he (D.prox _).l2), add_right_comm] at h
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h

theorem compat_of_chain (hb : p ⊥) (ht : p ⊤)
    (hclose : ∀ {x y}, p x → p y → p (x ⊔ y))
    (hdense : ∀ x, E x ≠ ⊥ → ∀ ε : ℝ, 0 < ε →
      ∃ y, p y ∧ rdist y x < ε ∧ E x ≤ E y + ↑ε)
    (h : ∀ {n} (C : FlagChain L n), (∀ k, p (C.cut k)) → (∀ k, E (C.cut k) ≠ ⊥) →
      ∀ s, Antitone s → (∀ i, 0 ≤ s i) →
        E.lovasz (C.point s) + ↑c ≤ E.lovasz (D.prox (C.point s))) :
    D.Compat E c := by
  let := Ranked.metricSpace L
  refine compat_of_step hd he fun C hc s hs => ?_
  obtain ⟨B, hb, hreg, hlim, hval⟩ := E.chain_recovery hdense hb ht hclose C hc
  have htest (i) := shift_point hd he _ (h (B i) (hb i) (hreg i)) s hs.antitone
  have lim : Tendsto (fun i => E.lovasz ((B i).point s) + ↑c) atTop
      (𝓝 (E.lovasz (C.point s) + ↑c)) := by
    simp_rw [E.lovasz_point C hc hs.antitone,
      fun i => E.lovasz_point (B i) (hreg i) hs.antitone, ← EReal.coe_add]
    exact EReal.tendsto_coe.mpr ((FlagChain.tendsto_readout hval).add_const _)
  refine lim.limsup_eq.ge.trans ((limsup_le_limsup (.of_forall htest)).trans ?_)
  exact E.limsup_lovasz_le he (((D.continuous_prox hd).tendsto _).comp
    (FlagChain.tendsto_point hs.antitone hlim))

end OAI.NumberTheory.Langlands.Degree
