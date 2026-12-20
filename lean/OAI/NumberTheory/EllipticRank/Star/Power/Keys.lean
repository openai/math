module

public import OAI.NumberTheory.EllipticRank.Star.Power.Punch

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Pump
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
variable {u : Y → ℤ} {w : X → ℚ}

private theorem spike {R : Type} [CommSemiring R] [Finite X] [Finite Y]
    {t : Y → R} (y : Y) (r : R) (h : t y * r = 1)
    {z : X → R} (x : X) (hz : ∀ x' ≠ x, z x' = 0) :
    M.Res t L z := by
  classical
  have pure : L.Pure (fun x' => if x' = x then (1:R) else 0) :=
    Layout.pure_eq L.local_id (fun _ _ _ _ => L.refl ..)
  have e : z = fun x' => t y * (r * z x * if x' = x then 1 else 0) := by
    funext x'
    split
    · subst x'; rw [mul_one, ← mul_assoc, h, one_mul]
    · rw [hz _ (by assumption), mul_zero, mul_zero]
  rw [e]
  exact Layout.res_pull_mul t (f := fun _ => y) (fun _ _ _ _ => M.refl ..)
    ((L.pure_const _).mul pure)

theorem Letter.res [Finite X] [Finite Y]
    (p : Letter M u L w) (h : (fun y => (u y : ℚ)) ≠ 0) :
    M.Res (fun y => (u y : ℚ)) L w := by
  obtain ⟨d,z,e,g⟩ := p
  rw [funext e]
  simp only [div_eq_mul_inv]
  refine Layout.Res.trans (U := fun x => (z x : ℚ)) ?_ (Layout.res_mul _ (L.pure_const _))
  rcases g with g | ⟨x,hx⟩
  · exact g.hom (Int.castRingHom ℚ)
  · obtain ⟨y,hy⟩ := Function.ne_iff.mp h
    exact spike y _ (mul_inv_cancel₀ hy) x fun i hi => by simp [hx _ hi]

variable [Fintype S] [Nonempty S] [Finite X]

theorem pure_int {f : X → ℤ} (hf : L.Pure f) :
    ∃ k, OAI.NumberTheory.RankCircuits.Modular.Pure k L (fun x => (f x : ℚ)) := by
  obtain ⟨g,hg,e⟩ := hf.factor_all
  obtain ⟨k,hk⟩ := Small.exists_forall (f := fun p : S × X => (g p.1 p.2 : ℚ))
    (fun _ => ⟨_,rfl⟩)
  exact ⟨k, OAI.NumberTheory.RankCircuits.Modular.Pure.iff.mpr ⟨fun s x => g s x,
    fun s _ _ h => congrArg _ (hg s _ _ h), fun s x => hk (s,x),
    fun x => by rw [e, Int.cast_prod]⟩⟩

private theorem inv_small (d : ℕ) : Small d ((2^d)⁻¹) := by
  refine ⟨?_,?_⟩
  · rw [abs_of_pos (by positivity)]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans (one_le_pow₀ one_le_two)
  · exact ⟨1, by rw [inv_mul_cancel₀ (by positivity), Int.cast_one]⟩

variable [Fintype Y]

theorem Letter.kernel (p : Letter M u L w) (hu : ∃ y, u y = 1) :
    ∃ k, ∃ f : X × Y → ℚ, OAI.NumberTheory.RankCircuits.Modular.Pure k (L.prod M) f ∧
      ∀ x, w x = ∑ y, f (x,y) * u y := by
  obtain ⟨d,z,e,hz⟩ := p
  have h : M.Res u L z := by
    rcases hz with g | ⟨x,hx⟩
    · exact g
    · obtain ⟨y,hy⟩ := hu
      exact spike y 1 (by rw [mul_one, hy]) x hx
  obtain ⟨f,hf,g⟩ := (Layout.res_iff ..).mp h
  have hh : (L.prod M).Pure (fun p => f (p.2,p.1)) := hf.pull (f := Prod.swap)
    (fun _ _ _ h => ⟨h.2,h.1⟩)
  obtain ⟨k,hk⟩ := pure_int hh
  refine ⟨_, _, hk.mul (OAI.NumberTheory.RankCircuits.Modular.Pure.const _ (inv_small d)), fun x => ?_⟩
  rw [e,g,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Int.cast_mul]
  ring

end Pump
end OAI.NumberTheory.EllipticRank.Star
