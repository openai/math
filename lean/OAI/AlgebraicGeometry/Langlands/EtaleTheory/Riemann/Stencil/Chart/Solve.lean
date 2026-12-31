module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Stencil.Chart.Motion

/-! # Simultaneous implicit function solver -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
namespace Stencil.Chart
open Flow PowerSeries Grid

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {x : Ω} {S : Stencil K x}
  {J : Type} {first : J} (G : S.Chart first)
  [Algebra.FormallyEtale (Algebra.adjoin K {x}) Ω]
  (hx : Transcendental K x)
  {A : Type} [CommRing A] [Algebra K A] (v : Ω →ₐ[K] A)
  (a : J × Fin S.d)

private def recur {D : Type} [Inhabited D] (f : ℕ → (ℕ → D) → D) (n : ℕ) : D :=
  f n (fun i => if _ : i < n then recur f i else default)

private lemma fixed {D : Type} [Inhabited D] (f : ℕ → (ℕ → D) → D)
    (h : ∀ n x y, (∀ i < n, x i = y i) → f n x = f n y) :
    ∃ x, ∀ n, x n = f n x :=
  ⟨recur f, fun n => by
    rw [recur]
    exact h n _ _ fun _ g => dite_eq_left g⟩

variable [Fintype J] [DecidableEq J] {n : ℕ} {I : Type}

lemma solve
    (P : ℕ → (I → J × Fin S.d → A) → (I → Fin n × Fin S.d → A) → Prop)
    (sur : ∀ m (y : I → J × Fin S.d → A), ∃ d q, P m d q ∧
      ∀ i a, G.model v a (d i a) (q i) = y i a) :
    ∃ (d : I → J × Fin S.d → PowerSeries A) (q : I → Fin n × Fin S.d → PowerSeries A),
      (∀ m, P m (fun i a => coeff m (d i a)) (fun i k => coeff m (q i k))) ∧
      (∀ i a, G.error hx v a (d i a) (q i) = 0) := by
  let D := (I → J × Fin S.d → A) × (I → Fin n × Fin S.d → A)
  let d (u : ℕ → D) i a := PowerSeries.mk (fun m => (u m).1 i a)
  let q (u : ℕ → D) i k := PowerSeries.mk (fun m => (u m).2 i k)
  let y m u i a := -G.rest hx v a m (d u i a) (q u i)
  choose r t p e using sur

  let f m u : D := (r m (y m u), t m (y m u))
  let : Inhabited D := ⟨0⟩
  have tri m u u' (h : ∀ j < m, u j = u' j) : f m u = f m u' := by
    have z : y m u = y m u' := by
      funext i a
      refine congrArg Neg.neg (G.triangular hx v a
        (cut_iff.mpr fun j l => by simp [d,h j l]) (fun k =>
          cut_iff.mpr fun j l => by simp [q,h j l]))
    simp [f,z]
  obtain ⟨u,h⟩ := fixed f tri
  refine ⟨d u,q u,fun m => ?_,fun i a => ?_⟩
  · simpa only [d,q,coeff_mk,h m] using p m (y m u)
  · ext m
    rw [map_zero]
    have z : G.model v a (coeff m (d u i a)) (fun k => coeff m (q u i k)) = y m u i a := by
      simpa only [d,q,coeff_mk,h m] using e m (y m u) i a
    unfold y rest at z
    linear_combination z

omit [Algebra.FormallyEtale (Algebra.adjoin K {x}) Ω] in
lemma free (q : Fin n × Fin S.d → A) (y) : ∃ d, G.model v a d q = y := by
  let s := G.slope a
  refine ⟨(y-G.model v a 0 q) * v s⁻¹, ?_⟩
  unfold model
  rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (G.slope_ne a),map_one,mul_one,
    zero_mul, zero_add, sub_add_cancel]

lemma single (q : Fin n × Fin S.d → PowerSeries A) : ∃ d, G.error hx v a d q = 0 := by
  obtain ⟨d,t,h,e⟩ := G.solve (I := Unit) (n := n) hx v
    (fun m _ t => ∀ i k, t i k = coeff m (q k)) (by
      intro m y
      let w k := coeff m (q k)
      choose d e using fun i a => G.free v a w (y i a)
      exact ⟨d,fun _ => w,fun _ _ => rfl,e⟩)
  have g : t () = q := funext fun k => PowerSeries.ext fun m => h m () k
  exact ⟨_, g ▸ e () a⟩

end Stencil.Chart
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
