module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Lag
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Lift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Sticks
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Alphabet

/-!
# Capacity lower bound on locked masks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open DuoLight _root_.NumberField

variable {p : ℕ} [Fact p.Prime] {K : GField}

variable {A : Type} [Zero A] [One A] {E : Point}
    {V : Type} [AddCommGroup V] [Module E.R V]
    {ρ : DuoLight p →+* Module.End E.R V} {T : Tile}
    (S : Sticks A ρ T (𝓞 K))

/-- Hypothesis on calibrated probes: tested on the y tag s, local
Galois match g (x-tag translated accordingly). On mask m, jump yields
both raising actions with cost P, allowing k repetitions. -/
def Probe (α : ClosureHom ℚ ℚ_[p]) (s : K.G) (g : Gp p) (m : DuoLight p) (P k : ℕ) : Prop :=
  ∀ {I : Type} (b : I → TiltO p) (a : I → 𝓞 K),
    (∀ t, dist (b t).val.sharp (K.localCp α (s⁻¹ (a t))) ≤ (p:ℝ)⁻¹) →
    S.x.Raises m (S.ax ∘ a) (fun t => X (castBy g (b t)) ^ P) k ∧
    S.y.Raises m (S.ay ∘ a) (fun t => Y (b t) ^ P) k

variable {S} {α : ClosureHom ℚ ℚ_[p]} {s : K.G} {g : Gp p} {m : DuoLight p} {i : ℤ}
    {f j k N : ℕ} {c : TiltO p}

/-- Joint reading must pay, for a globally lifted test c,
the rank of its powered discrepancy, replicated quadratically
in N, up to the cost of tiling both frequency axes. -/
lemma lower (hV : E.length V ≠ ⊤) (hq : 4 ≤ p^f) (hK : GField.cyclo (p^f-1) ≤ K)
    (hm : m*m = m) (lock : Locked ρ m g i f)
    (probe : Probe S α s g m (p^j) k)
    (hk : p^i.natAbs * N ≤ k) (hN : N ≤ p^f) (hc : Lift α K c) :
    ((N/2 + 1)^2 : ℕ) * E.rk (ρ (diff g i c ^ (p^j * N) * m)) ≤
      (T.count : ℝ)^2 * E.rk (S.column ∘ₗ ρ m) := by
  classical
  -- Affine probes over the alphabet.
  obtain ⟨L⟩ := Alphabet.exists_alphabet hq
  let I := L.Fˣ × L.Fˣ
  let b (t : I) := L.emb t.1 * c + L.emb t.2
  have const (u : L.F) : Lift α K (L.emb u) :=
    Lift.constant _ (by omega : 1 < p^f) hK (L.fixed _)
  choose a ha using fun t : I => Lift.probe s hc (const t.1) (const t.2)
  obtain ⟨rx, ry⟩ := probe b a ha

  -- Raise on x and y to powers ex and ey. Thus the values are
  -- applications of ring homomorphisms agreeing on alphabet, on mask.
  let u := (X.comp (castBy g)).comp (iterateFrobenius _ p (j + (-i).toNat))
  let v := Y.comp (iterateFrobenius (TiltO p) p (j + i.toNat))
  let w := v.comp L.emb
  have ue (z) : u z = X (castBy g z) ^ (p ^ j * ex p i) := by
    simp only [u, RingHom.comp_apply, iterateFrobenius_def, map_pow, pow_add, ex]
  have ve (z) : v z = Y z ^ (p ^ j * ey p i) := by
    simp only [v, RingHom.comp_apply, iterateFrobenius_def, map_pow, pow_add, ey]
  have agree (z : L.F) : ρ (u (L.emb z) * m) = ρ (w z * m) := by
    have fixed : (L.emb z ^ p^j) ^ p^f = L.emb z ^ p^j := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, L.fixed]
    have h := lock _ fixed
    rw [diff, sub_mul, map_sub, sub_eq_zero, map_pow (castBy g),
        map_pow X, map_pow Y, ← pow_mul, ← pow_mul, ← ue, ← ve] at h
    exact h
  have xeval (t : I) :
      ρ ((X (castBy g (b t)) ^ p ^ j) ^ ex p i * m) =
        ρ ((u c * w t.1 + w t.2)*m) := by
    rw [← pow_mul, ← ue]
    dsimp only [b]
    rw [map_add, mul_comm _ c, map_mul u, add_mul, mul_assoc,
      map_add, map_mul, agree, agree, ← map_mul, ← map_add, ← mul_assoc, ← add_mul]
  have yeval (t : I) :
      ρ ((Y (b t) ^ p ^ j) ^ ey p i * m) =
        ρ ((v c * w t.1 + w t.2)*m) := by
    rw [← pow_mul, ← ve]
    dsimp only [b]
    rw [map_add, mul_comm _ c, map_mul v]; rfl

  -- Apply near code.
  have kx : ex p i * N ≤ k := (Nat.mul_le_mul_right N (ex_le i)).trans hk
  have ky : ey p i * N ≤ k := (Nat.mul_le_mul_right N (ey_le i)).trans hk
  rw [pow_mul, diff_pow, ← ue, ← ve]
  refine S.bound hm a ?_ ?_ (near w L.four (hN.trans_eq L.card.symm) ..) hV
  · exact rx.pow _ kx xeval
  · exact ry.pow _ ky yeval

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
