module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Echo

/-!
# Matching film blocks along embeddings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [MeasurableSpace K] [BorelSpace K]
variable {E : Point}

variable {G G' : Type} [AddCommGroup G] [Module E.R G] [AddCommGroup G'] [Module E.R G']
variable {D D' : Type} [AddCommGroup D] [AddCommGroup D']

/-- Relating narrower and larger film settings. -/
structure ZoomLens (p : Film K E G D) (q : Film K E G' D')
    (g : G →ₗ[E.R] G') (f : D →+ D') : Prop where
  inj : Function.Injective g
  x (a) : f (p.x a) = q.x a
  y (a) : f (p.y a) = q.y a
  span (d) : (p.w d).map g = q.w (f d)

namespace ZoomLens

variable {p : Film K E G D} {q : Film K E G' D'}
variable {g : G →ₗ[E.R] G'} {f : D →+ D'} (h : ZoomLens p q g f)
variable (v : Place ℚ)

include h

lemma cut (c) : f (p.cut c) = q.cut c := by rw [Film.cut, Film.cut, map_add, h.x, h.y]

lemma wAway (d) : (p.wAway v d).map g = q.wAway v (f d) := by
  simp only [Film.wAway, Submodule.map_iSup, h.span, map_add, h.cut]

lemma duo (a b d) : (p.duo v a b d).map g = q.duo v a b (f d) := by
  simp only [Film.duo, Submodule.map_sup, h.wAway, map_sub, h.x, h.y]

def Reader (p : Film K E G D) : Prop :=
  ∀ {F}, Gentle F → ∀ d N,
    N ≤ p.z F d ↔ N ≤ p.w d ∧ ∀ a b, Reads F a b →
      N ≤ p.w (d - p.x a) ⊔ p.w (d - p.y b)

variable (rp : Reader p) (rq : Reader q)
include rp rq

lemma seam {F} (s : Gentle F) (d) : (p.z F d).map g = q.z F (f d) := by
  have rel (N) : N ≤ p.z F d ↔ N.map g ≤ q.z F (f d) := by
    rw [rp s, rq s]
    simp_rw [← h.x, ← h.y, ← map_sub, ← h.span, ← Submodule.map_sup,
      Submodule.map_le_map_iff_of_injective h.inj]
  apply le_antisymm ((rel _).mp le_rfl)
  rw [← Submodule.map_comap_eq_self (q := q.z F (f d)) (f := g)]
  · apply Submodule.map_mono
    exact (rel _).mpr (Submodule.map_comap_le _ _)
  · refine ((rq s _ _).mp le_rfl).1.trans ?_
    rw [← h.span]
    rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩

lemma zAway {F} (s : Gentle F) (d) : (p.zAway v F d).map g = q.zAway v F (f d) := by
  simp only [Film.zAway, Submodule.map_iSup, h.seam rp rq s, map_add, h.cut]

lemma block (a b d) {σ : Type} (e : σ → Echo K) (i)
    (s : ∀ j n, Gentle ((e j).deep (i j) n)) :
    (p.block v a b d e i).map g = q.block v a b (f d) e i := by
  simp only [Film.block, Submodule.map_iInf g h.inj, Submodule.map_sup, h.duo,
    Submodule.map_iSup, fun j n => h.zAway v rp rq (s j n)]

end ZoomLens

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
