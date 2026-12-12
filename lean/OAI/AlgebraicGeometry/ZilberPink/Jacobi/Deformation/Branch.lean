module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Thickening
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Restriction

/-!
# Clustering two branches: adjoining a leg
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} (W : AffineChart E) (z : ι → W.A) (b : Finset ι) (rate : ι → ℕ)

open Transport

variable {W z b rate} {S : AffineChart E} {κ : Type}
  (D : Delta W z b rate) (σ : Hom S.H D.R.H)

structure Leg (Q : DeltaPool S κ) (n : ℕ) where
  s : D.R.A →ₐ[E] Q.A
  time : s D.t = Q.t ^ n
  center {T : Type} [CommRing T] [Algebra E T] (f : Q.A →ₐ[E] T)
    (ht : f Q.t = 0) (y) : f (s y) = f (Q.x (σ.ψ y))

namespace Leg

variable {D σ} {P Q : DeltaPool S κ} {n : ℕ}

def v (l : Leg D σ Q n) := l.s.comp D.core.v

def map (l : Leg D σ P n) (a : P.A →ₐ[E] Q.A)
    (x : ∀ y, a (P.x y) = Q.x y) (t : a P.t = Q.t) : Leg D σ Q n where
  s := a.comp l.s
  time := by simp [l.time,t]
  center f h y := by simpa [x] using l.center (f.comp a) (by simp [t,h]) y

end Leg

structure Stem (P : DeltaPool S κ) (r : ι → P.A) (n : ℕ) where
  Q : DeltaPool S κ
  l : Leg D σ Q n
  a : P.A →ₐ[E] Q.A
  base (y) : a (P.x y) = Q.x y
  time : a P.t = Q.t
  coord (i) : l.s (D.w i) = Q.x (σ.ψ (D.w i)) + Q.t * a (r i)
  uniq (p q : Q.Pt) : p.comp a = q.comp a →
    p.comp l.s = q.comp l.s → p = q

lemma stem (h : σ.ψ D.t = 0)
    (P : DeltaPool S κ) (r : ι → P.A) {n : ℕ} (hn : n ≠ 0) :
    Nonempty (Stem D σ P r n) := by
  obtain ⟨c,cl⟩ := D.core.chart.close
    (splice (fun i => P.x (σ.ψ (D.w i)) + P.t * r i) (P.t ^ n))
    (P.x.comp (AffineChart.algHom σ)) P.t (fun f hf => by
      rintro (_|i)
      · change f (P.x (σ.ψ D.t)) = f (P.t ^ n)
        simp [h,hf,hn]
      · change f (P.x (σ.ψ (D.w i))) = f (_ + P.t * r i)
        simp [hf])
  refine ⟨⟨⟨c.C,c.a.comp P.x,c.a P.t,c.a ∘ P.ξ,?_,?_⟩,
    ⟨c.s,(c.eqn none).trans (map_pow _ _ _),cl.atZero⟩, c.a,fun _ => rfl,rfl,
    fun i => (c.eqn (some i)).trans ?_,
    fun p q ea es => c.uniq p q (DFunLike.congr_fun ea) (DFunLike.congr_fun es)⟩⟩
  · rw [show splice (c.a ∘ P.ξ) (c.a P.t) = c.a ∘ splice P.ξ P.t by
      funext i; cases i <;> rfl]
    exact P.chart.map _ c.et
  · intro f ne
    obtain ⟨j,x,t,a⟩ := P.reach f ne
    obtain ⟨g,e⟩ := cl.lift j t
    refine ⟨g,fun y => (e _).trans (x y),(e _).trans t,?_⟩
    rw [Function.comp_def, ← MvPolynomial.comp_aeval_apply,e]
    exact a
  · simp [splice]

variable {D σ}

lemma Stem.ext {P : DeltaPool S κ} {r : ι → P.A} {n : ℕ}
    (s : Stem D σ P r n) (p q : s.Q.Pt) (k : s.Q.Same p q)
    (ev : ∀ y, p (s.l.v y) = q (s.l.v y))
    (ih : P.Same (p.comp s.a) (q.comp s.a) →
      (∀ i, p (s.a (r i)) = q (s.a (r i))) → p.comp s.a = q.comp s.a) : p = q := by
  have e : p.comp s.l.s = q.comp s.l.s := by
    refine D.core.exterior _ _ ev ?_ ?_
    · change p (s.l.s D.t) = q (s.l.s D.t)
      rw [s.l.time,map_pow,map_pow,k.time]
    · change IsUnit (p (s.l.s D.t))
      rw [s.l.time,map_pow]
      exact (isUnit_iff_ne_zero.mpr k.ne).pow n
  refine s.uniq p q (ih ⟨fun y => by simp [s.base,k.base],
    by simp [s.time,k.time],by simpa [s.time] using k.ne⟩ ?_) e
  intro i
  have w : p (s.l.s (D.w i)) = q (s.l.s (D.w i)) := DFunLike.congr_fun e _
  rw [s.coord,map_add,map_add,k.base,add_right_inj,map_mul,map_mul,← k.time] at w
  exact mul_left_cancel₀ k.ne w

lemma two_legs {y : κ → S.A} (c : Charted E y) (h : σ.ψ D.t = 0) :
    ∃ (P : DeltaPool S (κ ⊕ (ι ⊕ ι))) (l : Leg D σ P 1) (m : Leg D σ P 2),
    ∀ p q, P.Same p q → (∀ u, p (l.v u) = q (l.v u)) → (∀ u, p (m.v u) = q (m.v u)) →
    p = q := by
  obtain ⟨P,k⟩ := c.pool (ι ⊕ ι)
  obtain ⟨s⟩ := stem D σ h P (fun i => P.ξ (.inr (.inl i))) one_ne_zero
  obtain ⟨t⟩ := stem D σ h s.Q (fun i => s.a (P.ξ (.inr (.inr i)))) two_ne_zero
  refine ⟨t.Q,s.l.map t.a t.base t.time,t.l,
    fun p q m e e' => t.ext p q m e' (fun m' r =>
      s.ext _ _ m' e (fun m'' l => k _ _ m'' ?_))⟩
  rintro (i|i)
  · exact l i
  · exact r i

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
