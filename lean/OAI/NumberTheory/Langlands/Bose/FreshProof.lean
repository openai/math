module

public import OAI.NumberTheory.Langlands.Bose.Fresh
public import OAI.NumberTheory.Langlands.Tensor.ReductionAPI
import OAI.NumberTheory.Langlands.Tensor.Tariff.Vec

/-!
# Freshness criteria

To reduce, need only a residue embedding on a common coefficient ring and a
finite subfield of the residue field contained in the image. The existence of
lifts of all the labels at even one fresh coordinate ensures this containment.
For the generic-price variant, compose coefficient correspondences likewise.
-/

namespace OAI.NumberTheory.Langlands.Bose

open Tensor

private theorem joinRing {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* T) (g : S →+* T) :
    ∃ (U : Type) (_ : CommRing U) (j : U →+* R) (k : U →+* S),
      (∀ u, f (j u) = g (k u)) ∧
      ∀ a b, f a = g b → ∃ u, j u = a ∧ k u = b := by
  let p := RingHom.fst R S
  let q := RingHom.snd R S
  let D := RingHom.eqLocus (f.comp p) (g.comp q)
  exact ⟨D, inferInstance, p.comp D.subtype, q.comp D.subtype, fun u => u.property,
    fun a b e => ⟨⟨(a, b), e⟩, rfl, rfl⟩⟩

variable {K ι L : Type} [Field K] {p : Price Space K}

private theorem radial {τ} (hp : p.MetricLaw τ) : p.GapRadial τ where
  one_smul _ := one_smul ..
  zero_smul _ := zero_smul ..
  mul_smul _ _ _ := mul_smul ..
  homog ha x y := by rw [hp.gap_eq, hp.gap_eq, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ha]
  radial _ _ x := by
    rw [hp.gap_eq, hp.gap_eq, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs, dist_zero_left]

private theorem residue [ReductionAPI] {τ} (hp : p.MetricLaw τ) (hτ : τ.side = 0)
    {R k κ : Type} [CommRing R] [Field k] [Finite k] [Field κ]
    (f : R →+* K) (g : R →+* κ) (j : k →+* κ)
    (hi : ∀ a, τ.abs (f a) ≤ 1)
    (hz : ∀ a, g a = 0 ↔ τ.abs (f a) < 1)
    {C : Type} [Nonempty L] {y : ι → L → K} (e : L ≃ C × (ι → k))
    (lift : ∀ i l, ∃ a, f a = y i l ∧ g a = j ((e l).2 i)) :
    Fresh p τ (Nat.card k) y := by
  cases isEmpty_or_nonempty ι
  · exact .empty
  obtain ⟨U, hU, r, s, commute, pair⟩ := joinRing g j
  have int : ∀ u, τ.abs ((f.comp r) u) ≤ 1 := fun u => hi (r u)
  have spec : ∀ i l, ∃ u, (f.comp r) u = y i l ∧ s u = (e l).2 i := by
    intro i l
    obtain ⟨a, ha, h⟩ := lift i l
    obtain ⟨u, rfl, hu⟩ := pair _ _ h
    exact ⟨u, ha, hu⟩
  have surj : Function.Surjective s := by
    intro t
    obtain ⟨l, hl⟩ := e.surjective ((e Classical.ofNonempty).1, fun _ => t)
    obtain ⟨u, _, hu⟩ := spec Classical.ofNonempty l
    rw [hl] at hu
    exact ⟨u, hu⟩
  have res : τ.Residue (f.comp r) s := by
    refine ⟨surj, int, fun u => ?_⟩
    rw [RingHom.comp_apply, ← hz, commute]
    exact (map_eq_zero j).symm
  obtain ⟨p', hp'⟩ := hp.toLaw.exists_reduction hτ (radial hp) res
  have law : p'.MetricLaw .trivial :=
    ⟨hp'.law, fun x y => (hp'.gap_eq x y).trans (hp.gap_eq x y)⟩
  exact .slot (f.comp r) s p' law rfl int hp'.eval_le e spec

private theorem abs_triv (x : K) : Tariff.trivial.abs x ≤ 1 := by
  classical
  change AbsoluteValue.trivial x ≤ 1
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [AbsoluteValue.trivial_apply hx]

private theorem generic_step {k E} [Field k] [Field E] {r : Price Space k} {τ : Tariff k}
    (hτ : τ.side = 0) (f : E →+* K) (g : E →+* k)
    (hd : r.DominatedBy (p.over f) g τ) {q} (y : ι → L → E)
    (h : Fresh r τ q (fun i l => g (y i l))) :
    Fresh p .trivial q (fun i l => f (y i l)) := by
  cases h with
  | empty => exact .empty
  | slot j s p' hp hq hi hle e lift =>
    obtain ⟨U, hU, u, v, commute, pair⟩ := joinRing g j
    refine .slot (f.comp u) (s.comp v) p' hp hq (fun _ => abs_triv _) ?_ e ?_
    · intro α _ A t
      have he : g ∘ (u ∘ t) = j ∘ (v ∘ t) := funext fun i => commute (t i)
      have hv : τ.vec (j ∘ (v ∘ t)) ≤ 0 := by
        rw [τ.vec_le_nonarch hτ]
        intro i
        rw [τ.charge_le_iff, τ.size_zero]
        exact hi _
      have bound := hd.bound A (u ∘ t)
      rw [he, Price.over_eval] at bound
      exact (hle A (v ∘ t)).trans (bound.trans (add_le_of_nonpos_right hv))
    · intro i l
      obtain ⟨a, ha, sa⟩ := lift i l
      obtain ⟨w, hwu, rfl⟩ := pair _ _ ha.symm
      exact ⟨w, congrArg f hwu, sa⟩

public theorem fresh_of_reduction [ReductionAPI] : FreshAPI where
  residue hp hτ _ _ _ _ _ _ _ f g j hi hz _ _ _ _ _ e lift := residue hp hτ f g j hi hz e lift
  generic hτ f g hd _ _ _ y h := generic_step hτ f g hd y h

end OAI.NumberTheory.Langlands.Bose
