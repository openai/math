module
public import OAI.NumberTheory.BSD.C05.Sep.Sparse
public import OAI.NumberTheory.BSD.C05.Sep.Layout
public import OAI.NumberTheory.BSD.C05.Sep.Bank
import OAI.NumberTheory.BSD.C05.Sep.Payload
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect

/-!
# Controls from the three tests

Unpack admissibility with the two sparse gates of a layout (the
remaining gate, on the row space alone, still free here). This
controls permutation and average sign costs.

Also lemmas for passing cost and projector bounds to the exchange.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.Sep

open ShaFiniteness HeckeWeil.AR ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open Fintype (card)
open scoped Classical BigOperators

variable {C : Stage} [C.Full]

namespace Layout

variable {n h : ℕ} (ℓ : Layout n h)

@[expose] def rightGate : Gate ℓ.D :=
  .bits (Bank.right ℓ.route.σ) ℓ.register_fits

@[expose] def maskGate : Gate ℓ.D :=
  .signs (fun p : ℓ.Pane => ℓ.mask p.1 p.2) ℓ.pane_fits

lemma rightGate_err : ℓ.rightGate.err ^ 2 ≤ 16384 / n := by
  have ht : card ℓ.rightGate.k ≤ 2 ^ (2 * card ℓ.P) := ℓ.register_size.le
  refine (Gate.err_sq_le _ ℓ.rows_pos ht ℓ.card_D.ge).trans ?_
  push_cast
  cash only [ℓ.n_pos, ℓ.scale_le, ℓ.m_min]

lemma maskGate_err : ℓ.maskGate.err ^ 2 ≤ 9 / h := by
  have ht : card ℓ.maskGate.k ≤ 2 ^ (9 * ℓ.m * card ℓ.G) := ℓ.pane_size
  refine (Gate.err_sq_le _ ℓ.rows_pos ht ℓ.card_D.ge).trans ?_
  rw [ℓ.card_P]
  push_cast
  cash

variable {s : Schedule} [C.Rational] {X : C.Obj} (x : (C.copies ℓ.D X).Flt)

private lemma delta_sq (g : Gate ℓ.D)
    (hg : g.δ x ≤ s.K * (2 * (1 / n) + g.err)) :
    g.δ x ^ 2 ≤ s.K ^ 2 * (8 / n + 2 * g.err ^ 2) := by
  refine (sq_le_sq₀ (g.δ_nonneg x) ((g.δ_nonneg x).trans hg) |>.mpr hg).trans ?_
  rw [mul_pow]
  gcongr
  cash only [show 1 ≤ n from ℓ.n_pos, (2 / n - g.err)^2]

lemma permCost_right_le
    (hr : ℓ.rightGate.δ x ≤ s.K * (2 * (1 / n) + ℓ.rightGate.err)) :
    permCost (Bank.right ℓ.route.σ) x ≤
      (40000 * s.K ^ 2 / n) * card ℓ.D := by
  rw [Gate.permCost_bits _ ℓ.register_fits]
  gcongr
  exact (ℓ.delta_sq x ℓ.rightGate hr).trans (by cash only [ℓ.rightGate_err])

lemma mask_cost_le
    (hm : ℓ.maskGate.δ x ≤ s.K * (2 * (1 / n) + ℓ.maskGate.err)) :
    (𝔼 ω, 𝔼 a,
      dist x ((mirrorIso (fun _ => X) (ℓ.mask ω a)).mapF x) ^ 2) ≤
      (26 * s.K ^ 2 / h) * card ℓ.D := by
  let f := fun p : ℓ.Pane => ℓ.mask p.1 p.2
  rw [← EllipticRank.Inv.Palette.expect_prod
    (fun p : ℓ.Pane => dist x ((mirrorIso (fun _ => X) (f p)).mapF x)^2),
    Gate.mean_dist_signs _ ℓ.pane_fits]
  have hn : h ≤ n := ℓ.hle.trans (ℓ.meq ▸ Nat.div_le_self ..)
  gcongr
  have hn' : (8:ℝ)/n ≤ 8/h := by cash only [ℓ.hmin, hn]
  exact (ℓ.delta_sq x ℓ.maskGate hm).trans (by cash only [ℓ.maskGate_err, hn'])

/-- The three controls. -/
theorem obtain_flag (hs : Good C s)
    (large : s.minCard (1 / n) ≤ card ℓ.D) (g : Gate ℓ.D) (hg : card g.k = 1) :
    ∃ (X : C.Obj) (x : (C.copies ℓ.D X).Flt),
      X.vol = 1 ∧ Simple x ∧ InCap (-s.K) s.K x ∧
      (1 / (2 * s.K) ≤ (Gate.swap ℓ.D).δ x) ∧
      (g.δ x ≤ 2 * s.K / n) ∧
      (permCost (Bank.right ℓ.route.σ) x ≤ (40000 * s.K ^ 2 / n) * card ℓ.D) ∧
      (𝔼 ω, 𝔼 a,
        dist x ((mirrorIso (fun _ => X) (ℓ.mask ω a)).mapF x) ^ 2) ≤
        (26 * s.K ^ 2 / h) * card ℓ.D := by
  let gates : Fin 3 → Gate ℓ.D :=
    fun i => if i = 0 then g else if i = 1 then ℓ.rightGate else ℓ.maskGate
  let r : Request := ⟨1 / n, by cash only [ℓ.n_pos], ℓ.D, ℓ.large, ℓ.power, gates⟩
  obtain ⟨X, x, hv, sim, cap, sw, up⟩ := hs.payload r large
  refine ⟨X, x, hv, sim, cap, sw, ?_, ℓ.permCost_right_le x (up 1), ℓ.mask_cost_le x (up 2)⟩
  have hi : g.δ x ≤ s.K * (2 * (1 / n) + g.err) := up 0
  exact hi.trans (le_of_eq (by rw [g.err_zero hg]; ring))

end Layout

namespace Bank

variable {S P : Type} [Finite S] (σ : S → Equiv.Perm P) (t : Finset P)
variable {X : S → C.Obj}

section
omit [C.Full]

private theorem mask_rr (j : P) (x : C.pi X) :
    maskHom X {s | exchange σ t s (.inr j) = .inr j} x =
      x - ∑ i ∈ t, maskHom X {s | σ s i = j} x := by
  funext s
  change _ = x s - eval X s (∑ i ∈ t, _)
  rw [maskHom_apply, map_sum]
  simp only [eval_apply, maskHom_apply, Set.mem_ofPred_eq, exchange_inr,
    ← (σ s).eq_symm_apply, Finset.sum_ite_eq']
  split <;> simp

/-- All exchange event projectors are controlled by the event
projectors at sampled positions. -/
theorem exchange_proj {U V : (C.pi X).Cut} (hu : U ≤ V)
    (h : ∀ i ∈ t, ∀ j, (maskHom X {s | σ s i = j}).map U ≤ V)
    (a b : P ⊕ P) :
    (maskHom X {s | exchange σ t s a = b}).map U ≤ V := by
  rw [Hom.map_le]
  intro x hx
  have cross (i j : P) : maskHom X {s | i ∈ t ∧ σ s i = j} x ∈ V := by
    by_cases hi : i ∈ t
    · simp only [hi, true_and]
      exact Hom.map_le.mp (h i hi j) hx
    · simp [hi]
  rcases a with i | j <;> rcases b with k | l
  · by_cases hi : i ∈ t
    · simp [exchange_inl, hi]
    · by_cases e : i = k
      · subst k
        simpa [exchange_inl, hi] using hu hx
      · simp [exchange_inl, hi, e]
  · simp only [to_right]
    exact cross i l
  · simp only [to_left]
    exact cross k j
  · by_cases e : j = l
    · subst l
      rw [mask_rr]
      exact V.sub_mem (hu hx) (sum_mem fun i hi => Hom.map_le.mp (h i hi j) hx)
    · have hn (s) : exchange σ t s (.inr j) ≠ .inr l := by
        rw [exchange_inr]
        split <;> simp [e]
      simp [hn]

end

variable [Finite P] (x : (C.pi X).Flt)

private lemma fixed_cost (p : Equiv.Perm P) :
    permCost (fun _ => p) x = 0 := by
  let f := bitPerm X (fun _ => p)
  let y := Flt.copies (Bits P) x
  have e : f.mapF y = y := by
    apply cut_ext
    intro a
    simp only [Iso.cut_mapF, y, Flt.cut_copies]
    apply le_antisymm
    · exact Hom.map_le.mpr fun v hv b => hv (b ∘ p)
    · intro v hv
      apply Hom.mem_map.mpr
      refine ⟨f.symm v, ?_, f.apply_symm_apply v⟩
      unfold f
      rw [← bitPerm_inv]
      exact fun b => hv (b ∘ p.symm)
  change dist y (f.mapF y) ^ 2 / _ = 0
  simp [e]

lemma exchange_cost :
    permCost (exchange σ t) x ≤ 4 * permCost (right σ) x := by
  have step := sqrt_permCost_mul_le (right σ) (fun _ => toggle t) x
  rw [fixed_cost, Real.sqrt_zero, add_zero] at step
  have both := sqrt_permCost_mul_le (right σ * (fun _ => toggle t)) (right σ)⁻¹ x
  rw [permCost_inv] at both
  unfold exchange
  cash only [step, both, permCost_nonneg (right σ) x]

end Bank
end OAI.NumberTheory.BSD.Sep
