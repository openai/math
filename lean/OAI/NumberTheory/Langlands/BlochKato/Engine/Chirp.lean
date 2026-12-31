module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Riser
public import OAI.NumberTheory.Langlands.BlochKato.Sonar
public import OAI.NumberTheory.Langlands.BlochKato.Engine.BackDark
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic

/-!
# Background estimate for spectral and dark readings

The stage clone-increment bound passes through risers.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Boiler EN Lab Filter _root_.MeasureTheory Topology TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {E : Engine B} {d : PosReal}
  {A U C : Lab finiteKit}
  {x : State (replica d E.X) A} {y : State (replica d E.X) U}
  {a b : ℝ} {u : RepSeq E.X A} {v : RepSeq E.X U}
  {σ τ : ℕ → ℝ}

@[expose]
def Chirp (E : Engine B) (d : PosReal)
    (f : {A : Lab finiteKit} → State E.X A → ℝ)
    (g : {A : Lab finiteKit} → State (replica d E.X) A → ℝ) : Prop :=
  ∀ ⦃A : Lab finiteKit⦄ {x : State (replica d E.X) A} {u},
    x ∈ ((E.repl d).free A).dom → E.Covers x u →
      Tendsto (fun n => repScale d n ^ 2 * f (u n)) UFrame.omega.f (𝓝 (g x))

section

variable {f : {A : Lab finiteKit} → State E.X A → ℝ}
  {g : {A : Lab finiteKit} → State (replica d E.X) A → ℝ}
  [ReplicaAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI]

private lemma pair_chirp (p : E.Chirp d f g) (H : E.CoreLaw) (D : Sharp E.free) (r : Echo E.free f)
    (h : E.Riser x a u σ) (k : E.Riser y b v τ) (e : Gate (A.prod U) C) :
    Tendsto (fun n => repScale d n ^ 2 * f (u n ⊗ₑ v n)) UFrame.omega.f
      (𝓝 (g (push e (x ⊗ₑ y)))) := by
  obtain ⟨m,c⟩ := ((h.tens k D).push D.law e).covers H
  refine (p m c).congr' ?_
  filter_upwards [h.still,k.still] with n hx hy
  have s := D.pair hx hy
  rw [repTens, r.push (still_push D.law s _), r.push s]

lemma Chirp.increment (p : E.Chirp d f g) (H : E.CoreLaw) (D : Sharp E.free)
    {c : ℝ} (r : Rings E.free f c)
    (hx : (((E.repl d).free A).mix 1 1).SlopeLe x a)
    (hy : (((E.repl d).free U).mix 1 1).SlopeLe y b)
    (e : Gate (A.prod U) C) :
    |g (push e (x ⊗ₑ y)) - g (push e (x ⊗ₑ 0))| ≤ c * b * dist y 0 := by
  have := H.cone
  obtain ⟨_,_,_,_,h⟩ := H.exists_riser hx
  obtain ⟨_,hb,_,_,k⟩ := H.exists_riser hy
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb r.nonneg) dist_nonneg)
  refine le_of_tendsto_of_tendsto
    ((pair_chirp p H D r.toEcho h k e).sub
      (pair_chirp p H D r.toEcho h (riser_zero D.law _ _) e)).abs
    ((k.scale.const_mul c).mul (k.to_rep.dist (repTo_zero ..))) ?_
  filter_upwards [h.still,k.still] with n hu hv
  rw [r.pad hu, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (r.increment D hu hv) (sq_nonneg _)).trans_eq (by ring)

end

namespace Backed

variable
  [ReplicaAPI] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [HS.TraceAPI]

lemma chirp_spectral (h : E.Backed d) (S : E.Source) (z) :
    E.Chirp d (E.spectralPing z) ((E.repl d).spectralPing z) :=
  fun _ _ _ m c => h.plays_zero S m c z

lemma chirp_dark (h : E.Backed d) (S : E.Source)
    {p} (hp : p ∈ B.good) {s} (hs : 0 < s) {t} (ht : MeasurableSet t) :
    E.Chirp d (E.darkPing p s t) ((E.repl d).darkPing p s t) := by
  intro A x u m c
  have l : MemLp (t.indicator fun _ => (1 : ℝ)) 2 (legMeasure G p) :=
    (memLp_const _).indicator ht
  simpa only [← Set.indicator_mul_right, mul_one, integral_indicator ht] using!
    (h.shades S hp hs m).weak u c l

end Backed
end OAI.NumberTheory.Langlands.BlochKato.Engine
