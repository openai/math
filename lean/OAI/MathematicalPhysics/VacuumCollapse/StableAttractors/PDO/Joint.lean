module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Time
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Rectangular symbol estimates from joint estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

public section

open Filter Topology Torus
open scoped Accelerate FastAdditive

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Gauge} {a : ℋ (ℝ → Symb d E)} {z : ℋ (X d × X d)} {t s r : ℋ ℝ}
  {c : ℋ (Letter d → ℝ)} {k n : ℕ∞}

lemma sym_dts_joint
    (ha : G.Sym n (Function.uncurry a) (t, z) (Sum.elim (fun _ => r) c) s)
    (j : ℕ) (h : j + k ≤ n) :
    G.Sym k (Function.uncurry (dts j a)) (t, z) (Sum.elim (fun _ => r) c) (s * r ^ j) := /-impl-/ by
  induction j generalizing k with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at h
    simpa [dts] using ha.lower h
  | succ j ih =>
    rw [Nat.cast_succ, add_assoc, add_comm _ k] at h
    have g := ih h
    simp only [pow_succ, ← mul_assoc, dts]
    refine (g.pd (.inl ()) le_rfl).congr ?_
    evt [g.uc 1 (by simp)] with h
    filter_upwards [h.ev_nat] with ⟨t, z⟩ h
    exact (pd_real _ _).symm.trans (pds_left [()] h)

lemma sym_dts
    (ha : G.Sym n (Function.uncurry a) (t, z) (Sum.elim (fun _ => r) c) s)
    (j : ℕ) (h : j + k ≤ n) :
    G.Sym k (dts j a t) z c (s * r ^ j) := /-impl-/
  (sym_dts_joint ha j h).curryRight (fun _ _ => trivial)

-- begin internal

private lemma per_dts {I : Set ℝ} (ho : IsOpen I) {a : ℝ → Symb d E}
    (ha : ∀ t ∈ I, ∀ ξ, Per (fun x => a t (x, ξ))) (j : ℕ) :
    ∀ t ∈ I, ∀ ξ, Per (fun x => dts j a t (x, ξ)) := /-impl-/ by
  induction j with
  | zero => exact ha
  | succ j ih =>
    intro t ht ξ x l
    apply EventuallyEq.deriv_eq
    exact (ho.eventually_mem ht).mono fun t ht => ih t ht ξ x l

-- end internal

/-- To estimate through `n` time derivatives and `k` phase derivatives,
suffices to estimate joint jets through order `n + k`. -/
lemma Plan.TS.of_sym {P : Plan d} {T : Clock} {m : ℝ}
    (hper : Ev (∀ t ∈ T.dom, ∀ ξ, Per fun x => a t (x, ξ)))
    (ha : ∀ t : ℋ ℝ, Ev (t ∈ T.dom) → ∀ z : ℋ (X d × X d),
      P.g.Sym (n + k) (Function.uncurry a) (t, z)
        (Sum.elim (fun _ => T.scale * P.L z.2 ^ T.cost) (P.cap z.2))
        (s * P.L z.2 ^ m)) :
    P.TS T n m s a k := /-impl-/ by
  constructor
  · intro j hj
    refine Ev.forall_iff.mpr fun z => Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    evt [(ha t ht z).uc j (hj.trans le_self_add)] with h
    exact h.comp t (contDiffAt_id.prodMk contDiffAt_const)
  · intro j hj w hw
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => Ev.forall_iff.mpr fun z => ?_
    evt [(sym_dts_joint (ha t ht z) j (add_le_add_left hj _)).uc _ hw] with h
    refine ((h.pds (w.map Sum.inr) (l := 0) (by simp)).continuousAt).congr_of_eventuallyEq ?_
    filter_upwards [h.ev_nat] with ⟨t, z⟩ h
    exact pds_right w h
  · intro j hj t ht
    refine ⟨?_, fun z => (sym_dts (ha t ht z) j (add_le_add_left hj _)).mono
      (Gauge.Dom.refl.congr_right ?_)⟩
    · evt [hper, T.isOpen, ht] with hp ho ht
      exact per_dts ho hp j t ht
    · evt [P.L_pos z.2] with hp
      rw [mul_pow, mul_comm _ T.cost, Real.rpow_add hp,
        Real.rpow_mul_natCast hp.le, mul_mul_mul_comm]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
