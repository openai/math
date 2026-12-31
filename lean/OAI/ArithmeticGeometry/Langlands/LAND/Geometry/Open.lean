module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Palace
public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Board
public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Ticket
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Open the palace board
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Equiv (Perm)
open scoped Classical

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C}
variable {α I : Type} [Fintype I] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : Ruler E} {L : E ≃ₗ[ℝ] E} {v : α → E} {δ ε : ℝ}
variable (P : Palace I (L ∘ v) δ) {n : ℕ}

def request (G : Finset (Lock n I)) : Finset (Lock n P.K) :=
  (Finset.univ ×ˢ G).image (fun z : Perm P.K × Lock n I => primary (P.d.trans z.1) z.2)

theorem count (G : Finset (Lock n I)) :
    (request P G).card ≤ Fintype.card (Perm P.K) * G.card :=
  Finset.card_image_le.trans (by simp)

private theorem color {f : I → α} {σ} (h : P.tracks f σ) {a : E} {g : Lock n I}
    (hg : Local (fun i => v (f i) = a) g) :
    Local (fun k => P.y k = L a) (primary (P.d.trans σ) g) := by
  apply local_double _ _ _ (lock_id _)
  simpa [P.front h] using hg


omit [Fintype I] in
private theorem route_inv (p : Perm I) :
    (route P.d P.d p⁻¹)⁻¹ = route P.d P.d p := by
  apply inv_eq_of_mul_eq_one_right
  apply Equiv.ext
  intro k
  obtain ⟨i|j,rfl⟩ := P.d.surjective k <;> simp

def reveal (hp : P.Ready (bar r) L v ε) (G : Finset (Lock n I))
    {A : Row C} {x : S (A.reps (Word n P.K))}
    (hc : Cert S r P.y (min δ ε) (request P G) 1 A x) :
    Board S n I v ε G where
  row := A.reps (Word n P.J)
  plays f z := ∃ σ, P.tracks f σ ∧ S.act (hatch A (weave P.d)) z = imagePt S x σ
  stable := by
    rintro f z ⟨σ,h,hz⟩ p
    refine ⟨σ * route P.d P.d p⁻¹, P.stable p⁻¹ _ h (route_inl _ _ _) (route_inr _ _ _), ?_⟩
    rw [← gate_hatch, hz, image_mul, route_inv, ← primary_move]
  space := by
    rintro f g z w ⟨σ,h,hz⟩ ⟨τ,h',hw⟩
    rw [← S.dist_act (hatch A (weave P.d)),hz,hw]
    exact hp (chamber hc) rfl (min_le_left ..) f g σ τ (P.profile h h')
  gaussian := by
    rintro f z ⟨σ,_,hz⟩ p hinv t ht
    rw [enter] at hz
    let e := hatch A (weave (V := Letter n) (P.d.trans σ))
    rw [← S.gap_act e, ← S.dist_act e, S.act_shift, ← gate_hatch,hz]
    have H := hc.gaussian _ (route_twice (P.d.trans σ) hinv) t ht
    rw [← primary_move, mul_one, div_one, div_one] at H
    exact H.trans (min_le_right ..)
  available := by
    intro f
    obtain ⟨σ,h⟩ := P.hit f
    let e := hatch A (weave (V := Letter n) (P.d.trans σ))
    obtain ⟨z,hz⟩ := S.act_surjective e x
    refine ⟨z,⟨σ,h,(enter ..).mpr hz⟩,?_,?_⟩
    · intro g hg
      rw [← S.act_inj e, ← gate_hatch,hz]
      exact hc.blank _ (by simpa using color P h hg)
    · intro g hg a ha
      rw [← S.dist_act e, ← gate_hatch,hz]
      have hm : primary (P.d.trans σ) g ∈ request P G :=
        Finset.mem_image.mpr ⟨(σ,g), by simpa, rfl⟩
      have H := hc.gate _ hm ⟨L a,color P h ha⟩
      rw [mul_one] at H
      exact H.trans (min_le_right ..)

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
