module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Reach
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Path
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Approx

/-!
# Free extensions of Bose worlds

A future extension of a Bose world adds masks at zero cost (path budget).
We work over all Bose systems as worlds; the connection to cost will
only be needed at the end, for finite-row worlds. To realize splits
and products of reaches we may need to pass to such extensions.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

variable {R E I J K : Type} [CommRing R]
variable {W : Bose R E I} {V : Bose R E J} {U : Bose R E K}

/-- `V` is a zero-budget path extension of `W` via `e`. -/
public abbrev Future (W : Bose R E I) (V : Bose R E J) (e : I → J) : Prop :=
  W.Path V e 0

namespace Future

public theorem refl (W : Bose R E I) : Future W W id := Bose.Path.refl W le_rfl

public theorem trans {e : I → J} {d : J → K}
    (h : Future W V e) (g : Future V U d) : Future W U (d ∘ e) := by
  simpa only [add_zero] using Bose.Path.trans h g

/-- A mask with strictly subordinate profile is free. -/
private theorem mask {x : Signal R E I} {v : PL} (hr : W.Read x v) (m : Mask)
    (hm : ∀ P, m.profile P < v P) : Future W (W.mask m x) Sum.inl := by
  have hz (P) : (m.profile P - v P)⁺ = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (hm P).le)
  exact Bose.Path.mask m hr (hm 0) fun t _ ↦ by simp [hz]

end Future

namespace Reach

variable {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}

/-- Decompose into a finite sum of tap-reachable signals. Each piece also
gets the bonus of *one* of the given penalties. The family of penalties may
be chosen arbitrarily as long as one penalty at each point is nonpositive. -/
private theorem decompose (hx : Reach W x f ε) (h : ε < δ)
    {α : Type} [Finite α] [Nonempty α] (p : α → PL) (hp : ∀ P, ∃ i, p i P ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ β : Type, ∃ _ : Fintype β, ∃ z : β → Signal R E J,
        (∑ b, z b) = Signal.rename e x ∧
        ∀ b, ∃ i, TapReach V (z b) (fun P ↦ f P + p i P) δ := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact ⟨_, W, id, .refl W, Empty, inferInstance, Empty.elim, by simp, by simp⟩
  -- Mask with one group of clauses per penalty.
  obtain ⟨m, group, hlo, hhi⟩ := Mask.exists_approx (fun i ↦ v + (p i ⊔ 0)) (sub_pos.mpr h)
  have hm (P) : m.profile P < v P := by
    obtain ⟨i, hi⟩ := hp P
    simpa [hi] using hhi i P
  refine ⟨_, W.mask m x, _, .mask hr m hm, _, inferInstance, m.share Sum.inr _,
    m.sum_share .., fun b ↦ ⟨group b, m.clause b, ?_, fun P ↦ ?_⟩⟩
  · exact (W.applied_mask m x).tappedShare b
  · calc
      _ ≤ max (f P) 0 + max (p (group b) P) 0 :=
        max_le (add_le_add (le_max_left ..) (le_max_left ..))
          (add_nonneg (le_max_right ..) (le_max_right ..))
      _ ≤ _ := by
        have hb := hlo b P
        rw [PL.add_apply, PL.sup_apply, PL.zero_apply] at hb
        linarith only [hv P, hb]

/-- Split a signal along two penalties. -/
public theorem split (hx : Reach W x f ε) (h : ε < δ)
    (p q : PL) (hp : ∀ P, min (p P) (q P) ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ y, Reach V y (fun P ↦ f P + p P) δ ∧
        Reach V (Signal.rename e x - y) (fun P ↦ f P + q P) δ := by
  let r : Bool → PL := fun b ↦ if b then p else q
  have hr (P) : ∃ i, r i P ≤ 0 := (min_le_iff.mp (hp P)).elim
    (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  obtain ⟨J, V, e, he, β, _, z, hsum, hz⟩ := hx.decompose h r hr
  choose i hi using hz
  refine ⟨_, V, e, he, ∑ b, if i b then z b else 0, sum fun b ↦ ?_, ?_⟩
  · cases hb : i b
    · exact zero
    · exact (hb ▸ hi b).reach
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine sum fun b ↦ ?_
  cases hb : i b
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact (hb ▸ hi b).reach
  · simpa only [↓reduceIte, sub_self] using zero

/-- Multiplication of reaches. Decompose each factor to multiply
pairs of taps instead of multiplying reads directly. -/
public theorem mul (hx : Reach W x f ε) (hy : Reach W y g ε)
    (h : ε < δ / 2) {k : Plane → ℝ}
    (hk : ∀ P Q, k (P + Q) ≤ f P + g Q) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      Reach V (Signal.rename e (x * y)) k δ := by
  have hp : ∀ P, ∃ _ : Unit, (0 : PL) P ≤ 0 := fun _ ↦ ⟨(), le_rfl⟩
  obtain ⟨J, V, e, he, β, _, a, ea, ha⟩ := hx.decompose h (fun _ ↦ 0) hp
  obtain ⟨K, U, d, hd, γ, _, b, eb, hb⟩ :=
    (hy.rename he.embeds).decompose h (fun _ ↦ 0) hp
  simp only [exists_const, PL.zero_apply, add_zero] at ha hb
  refine ⟨_, U, _, he.trans hd, ?_⟩
  rw [map_mul, ← Signal.rename_rename, ← ea, map_sum,
      ← Signal.rename_rename, ← eb, Finset.sum_mul]
  apply sum
  intro i
  rw [Finset.mul_sum]
  refine sum fun j ↦ ?_
  simpa only [add_halves] using (((ha i).rename hd.embeds).mul (hb j) hk).reach

end Reach
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
