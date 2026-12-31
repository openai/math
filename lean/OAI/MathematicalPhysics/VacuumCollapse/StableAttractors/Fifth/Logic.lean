module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.Pocket -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

-- internal

/-!
# Helpers for static gate checks

Shared by relay and computing gates.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Logic

set_option autoImplicit false

open scoped Price

open Ep (K)
open Torus

/-! ## Pump targets -/

-- begin internal

private theorem quadratic (x : ℋ (X 3)) :
    ordinary.Drift ⊤ (fun y => -Real.pi * (y ⬝ᵥ y)) x (fun _ => br x ^ 2) 1 := by
  have hc (i : Fin 3) :
      ordinary.Sym ⊤ (fun y => y i) x (fun _ => 1) (br x) := by
    refine (Gauge.Drift.coord_self (E := X 3) i ?_).sym ?_
    · refine Gauge.Dom.of_le ?_
      evt []
      simpa only [norm_one, mul_one, abs_of_pos (br_pos x)] using one_le_br x
    · refine Gauge.Dom.of_le ?_
      evt []
      exact (norm_le_pi_norm x i).trans ((norm_le_br x).trans (le_abs_self _))
  have h : ordinary.Sym ⊤ (fun y => y ⬝ᵥ y) x (fun _ => 1) (br x * br x) :=
    Gauge.Sym.sum (f := fun i (y : X 3) => y i * y i) Finset.univ
      (fun i _ => (hc i).mul (hc i))
  have h' := (Gauge.Sym.fixed (-Real.pi)).mul h
  refine ⟨h'.uc, fun w hw hle _ => ?_⟩
  refine (h'.bound w hle).trans (Gauge.Dom.of_le ?_)
  evt []
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  simpa [List.map_const', ← pow_two] using
    le_self_pow₀ (one_le_pow₀ (one_le_br x) (n := 2)) hlen.ne'

private theorem exp_bound (x : ℋ (X 3)) (n m : ℕ) :
    ordinary.Dom (Real.exp (-Real.pi * (x ⬝ᵥ x)) * (br x ^ 2) ^ m)
      (br x ^ n)⁻¹ := by
  refine ⟨Real.exp Real.pi * (n + 2 * m).factorial, ?_⟩
  evt []
  rw [abs_of_pos (inv_pos.mpr (pow_pos (br_pos x) _)),
    ← div_eq_mul_inv, Real.norm_of_nonneg (by positivity),
    neg_mul, Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos (br_pos x) _)]
  rw [mul_comm _ (br x ^ n), ← pow_mul, ← pow_add,
    mul_right_comm, ← Real.exp_add]
  have he : br x ≤ Real.pi + Real.pi * (x ⬝ᵥ x) := by
    price only [one_le_br x, sq_br x, Real.two_le_pi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (Nat.cast_nonneg _))
  exact (div_le_iff₀ (by positivity)).mp
    (Real.pow_div_factorial_le_exp _ (br_pos x).le _)

-- end internal

theorem gaussian_rapid (target : ℋ (X 3 → ℂ)) (z : ℂ)
    (he : Ev (target = fun x => z * Relay.gaussian x)) : ordinary.Rapid target 1 := /-impl-/ by
  intro x n
  have h : ordinary.Sym ⊤ Relay.gaussian x (fun _ => 1) (br x ^ n)⁻¹ := by
    apply Gauge.Sym.clm _ Complex.ofRealCLM
    have h := (quadratic x).exp Gauge.Dom.refl
    refine ⟨h.uc, fun w hw _ => (h.bound w hw).trans ?_⟩
    simpa only [List.map_const', List.prod_replicate, one_pow, mul_one] using exp_bound x n w.length
  refine ((Gauge.Sym.fixed z).mul h).congr ?_
  evt [he]; rw [he]

/-! ## Placement room for fixed star geometry -/

variable [Epoch]

/-- Completing a static gate check in fixed star geometry.
Requires physical label field to match the fixed one eventually
(on all Addr, for convenience). -/
theorem fixed_star (s : Far.StarGate 3) (L : Addr → Label)
    (phase : ℋ (Addr → Quad4)) (t : ℋ Tx) (g : ℋ Gate)
    (hg : Ev (
      g.recipe = s.recipe ∧ g.ins = s.ins ∧ g.outs = s.outs ∧ g.label = L ∧
      g.chirp = s.chirps L phase ∧ (∀ a, g.tx a = t)))
    (clear : Far.Clear K s.recipe s.ins s.outs L)
    (tx : TxValid t)
    (hq : ∀ k : ℋ Addr, Ev (k ∈ s.keys) → K.Bd Ep.χ (phase k))
    (hn : Ev (g.zone ≠ .bank))
    (np : Ev (∀ a, ¬ g.Printing a))
    (hd : Ev g.Discipline) :
    GateValid g ∧ Ev (∀ k ∈ s.keys, g.mismatch k = (phase k).eval) := /-impl-/ by
  simp only [Ev.and_iff] at hg
  obtain ⟨r, i, o, l, p, T⟩ := hg
  refine ⟨⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact clear.congr (r.mono Eq.symm) (i.mono Eq.symm) (o.mono Eq.symm) (l.mono Eq.symm)
  · obtain ⟨C, hC, d, hd, h⟩ := Gate.Pocket.around _ _ (Ev.const_iff.mp clear.ok)
    refine ⟨C, hC, ?_⟩
    evt [np, l, i, o]
    refine ⟨d, Gate.Pocket.room hd np ?_⟩
    rw [l, Gate.ports, i, o]
    exact fun a ha => (h a ha).self_of_nhds
  · refine (Small.const (s.ins ∪ s.outs).card).congr ?_
    evt [i, o]; rw [Gate.ports, i, o]
  · exact (Small.const s.recipe.keys.card).congr (by evt [r]; rw [r])
  · intro a _
    have hr (k : ℋ Addr) (hk : Ev (k ∈ s.keys)) :
        Collision.Reg K (s.collision L k) :=
      clear.collision hk (Ev.all rfl)
    have hc : K.Bd Ep.χ (g.chirp a) :=
      (Far.StarGate.chirps_bd s L phase hr hq a).congr (by evt [p]; rw [p])
    obtain ⟨x, y, z⟩ := (Chirp.bd_iff _ _).mp hc
    exact ⟨x, y, z⟩
  · exact fun hg => False.elim ((Ev.not_iff.mp hn) hg)
  · exact fun a _ => tx.congr (T.mono (fun h => (h a).symm))
  · evt [clear.collisions_ok, r, l, p] with hc r l p
    intro k hk
    rw [Gate.mismatch, r, l, p]
    exact s.mismatch_chirps L phase hk hc

theorem screen_bd {τ b : ℋ (X 4)} (ht : K.Bd 0 τ) (hb : K.Bd Ep.χ b) :
    K.Bd Ep.χ (Quad4.screen τ (K.val ^ Ep.χ) 0 b) := /-impl-/ by
  refine (Quad4.bd_iff _ _).mpr ⟨Scale.Bd.zero, hb, Scale.Bd.pi fun i => Scale.Bd.pi fun j => ?_⟩
  simpa only [zero_add, add_zero] using!
    ((K.const_bd Real.pi).mul (K.pow_mag Ep.χ).bd).mul ((ht.coord i).mul (ht.coord j))

/-! ## Composition -/

omit [Epoch] in
theorem sum_singletons {ι α : Type*} (s : Finset ι) (f : ι → α) :
    (∑ i ∈ s, ({f i} : Multiset α)) = s.val.map f := /-impl-/
  Multiset.bind_singleton s.val f

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Logic
