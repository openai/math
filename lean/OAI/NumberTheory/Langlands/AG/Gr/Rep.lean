module

public import OAI.NumberTheory.Langlands.AG.Gr.Linear

/-! # Simple operations on representations -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [CommRing k] {G H : Space k} [Gr G] [Gr H] {ι κ : Type}
  {A : CommAlgCat.{0} k}

namespace Rep

def restrict (r : Rep H ι) {q : G ⟶ H} (h : IsHom q) : Rep G ι where
  act g := r.act (q.app g)
  one x := by rw [h.one,r.one]
  mul g g' x := by rw [h.mul,r.mul]
  map φ g x := by rw [Hom.naturality,r.map]

def triv (G : Space k) [Gr G] (ι : Type) : Rep G ι where
  act _ := LinearMap.id
  one _ := rfl
  mul _ _ _ := rfl
  map _ _ _ := rfl

def sum (r : Rep G ι) (s : Rep G κ) : Rep G (ι ⊕ κ) where
  act g := {
    toFun x := Sum.elim (r.act g (x ∘ Sum.inl)) (s.act g (x ∘ Sum.inr))
    map_add' x y := by
      funext i; cases i with
      | inl i => exact congrFun (map_add (r.act g) (x ∘ Sum.inl) (y ∘ Sum.inl)) i
      | inr i => exact congrFun (map_add (s.act g) (x ∘ Sum.inr) (y ∘ Sum.inr)) i
    map_smul' a x := by
      funext i; cases i with
      | inl i => exact congrFun (map_smul (r.act g) a (x ∘ Sum.inl)) i
      | inr i => exact congrFun (map_smul (s.act g) a (x ∘ Sum.inr)) i }

  one x := funext <| Sum.rec
    (fun i => congrFun (r.one (x ∘ Sum.inl)) i)
    (fun i => congrFun (s.one (x ∘ Sum.inr)) i)
  mul g h x := funext <| Sum.rec
    (fun i => congrFun (r.mul g h (x ∘ Sum.inl)) i)
    (fun i => congrFun (s.mul g h (x ∘ Sum.inr)) i)
  map φ g x := funext <| Sum.rec
    (fun i => congrFun (r.map φ g (x ∘ Sum.inl)) i)
    (fun i => congrFun (s.map φ g (x ∘ Sum.inr)) i)

lemma inv_mul (r : Rep G ι) (g : G A) (x) : r.act g⁻¹ (r.act g x) = x := by
  rw [← r.mul, inv_mul_cancel, r.one]

lemma mul_inv (r : Rep G ι) (g : G A) (x) : r.act g (r.act g⁻¹ x) = x := by
  rw [← r.mul, mul_inv_cancel, r.one]

end Rep

namespace Pilot

variable (D : Pilot G)

lemma map_unit {B} (φ : A ⟶ B) {x : D.ι → A} (hx : IsUnit (D.P x)) :
    IsUnit (D.P (φ ∘ x)) := by rw [D.map_P]; exact hx.map _

lemma act_unit (g : G A) {x} (hx : IsUnit (D.P x)) :
    IsUnit (D.P (D.rep.act g x)) := by rw [D.semi]; exact (D.χ_unit _).mul hx

end Pilot
end OAI.NumberTheory.Langlands.AG.Gr
