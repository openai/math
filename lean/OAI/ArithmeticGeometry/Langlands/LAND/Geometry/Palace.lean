module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Room
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Filler
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Threshold

/-!
# Reservoir plans for a finite alphabet
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open Equiv (Perm)

variable {I α E : Type} [NormedAddCommGroup E]

structure Palace (I : Type) (v : α → E) (δ : ℝ) where
  K : Finset ℕ
  J : Type
  [fin : Fintype J]
  d : I ⊕ J ≃ K
  y : K → E
  tracks : (I → α) → Perm K → Prop
  hit (f) : ∃ σ, tracks f σ
  front {f σ} : tracks f σ → ∀ i, y (σ (d (.inl i))) = v (f i)
  tail {f g σ τ} : tracks f σ → tracks g τ →
    energy (hist (fun j => (y (σ (d (.inr j))), y (τ (d (.inr j)))))) ≤ δ
  stable {f σ} (p : Perm I) (q : Perm K) :
    tracks f σ → (∀ i, q (d (.inl i)) = d (.inl (p i))) →
    (∀ j, q (d (.inr j)) = d (.inr j)) →
    tracks (fun i => f (p i)) (σ * q)

attribute [instance] Palace.fin

variable [Fintype I]

def script (v : α → E) (f g : I → α) := hist (fun i => (v (f i),v (g i)))

theorem Palace.profile {v : α → E} {δ : ℝ} (P : Palace I v δ)
    {f g σ τ} (hx : P.tracks f σ) (hy : P.tracks g τ) :
    ∃ t : Profile E, energy t ≤ δ ∧ profileOf P.y σ τ = script v f g + t := by
  refine ⟨_, P.tail hx hy, ?_⟩
  rw [profileOf, ← hist_equiv P.d, hist_sum]
  simp [P.front hx,P.front hy,script]

variable [NormedSpace ℝ E] [Finite α] [Nonempty α]

open Filter in
theorem stock (v : α → E) (p : Multiset E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Palace I v δ, p ≤ hist P.y := by
  classical
  let c (i : I) (f : I → α) := v (f i)
  obtain ⟨q,hq,t,ht,he⟩ := ((eventually_ge_atTop p).and (filler (hist c) hδ)).exists
  obtain ⟨J,_,r,rfl⟩ := histogram t
  let K := Finset.range q.card
  obtain ⟨y,hy⟩ := histogram_size (I := K) q (by simp [K])
  have rows (f : I → α) :
      hist (Sum.elim (fun i => v (f i)) (fun j => r j f)) = hist y := by
    rw [hy, ← ht f, hist_sum, readRow]
    simp [c]
  obtain ⟨d,_⟩ := align (rows Classical.ofNonempty)
  let tracks (f : I → α) (σ : Perm (↥K)) : Prop :=
    (∀ i, y (σ (d (.inl i))) = v (f i)) ∧ ∃ g, ∀ j, y (σ (d (.inr j))) = r j g
  refine ⟨{
    K := K
    J := J
    d := d
    y := y
    tracks := tracks
    hit := ?_
    front := fun h => h.1
    tail := ?_
    stable := ?_
  }, hy.symm ▸ hq⟩
  · intro f
    obtain ⟨a,ha⟩ := align (rows f)
    refine ⟨d.symm.trans a, fun i => ?_, f, fun j => ?_⟩ <;> simp [ha]
  · rintro _ _ _ _ ⟨_,a,ha⟩ ⟨_,b,hb⟩
    simpa [ha,hb,readPair] using he a b
  · rintro _ _ _ _ ⟨hf,a,ha⟩ hl hr
    refine ⟨fun i => ?_, a, fun j => ?_⟩
    · simp [hl,hf]
    · simp [hr,ha]

/-- Prepared spacing for any room using the palette. -/
def Palace.Ready (b : Bar E) (L : E ≃ₗ[ℝ] E) (v : α → E)
    {δ : ℝ} (P : Palace I (L ∘ v) δ) (ε : ℝ) : Prop :=
  ∀ R : Room b, R.pal = hist P.y → R.e ≤ δ → ∀ (f g : I → α), ∀ σ τ,
    R.Shows (script (L ∘ v) f g) σ τ δ →
    |R.d σ τ ^ 2 - ∑ i, ‖v (f i) - v (g i)‖ ^ 2| ≤ ε

theorem prepare (b : Bar E) (L : E ≃ₗ[ℝ] E) (hL : ∀ x, b.f (L x) = ‖x‖ ^ 2)
    (v : α → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ P : Palace I (L ∘ v) δ, P.Ready b L v ε := by
  obtain ⟨p,δ,hδ,h⟩ := thresholds b
    (fun fg : (I → α) × (I → α) => script (L ∘ v) fg.1 fg.2) hε
  obtain ⟨P,hP⟩ := stock (I := I) (L ∘ v) p hδ
  refine ⟨δ,hδ,P, fun R hr he f g σ τ hm => ?_⟩
  have eq : mass b.f (script (L ∘ v) f g) = ∑ i, ‖v (f i) - v (g i)‖ ^ 2 := by
    rw [mass, script,map_hist]
    change (∑ i, b.f (L (v (g i)) - L (v (f i)))) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_sub,hL,norm_sub_rev]
  rw [← eq]
  exact (h R (hr.symm ▸ hP) he (f,g) σ τ hm).le

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
