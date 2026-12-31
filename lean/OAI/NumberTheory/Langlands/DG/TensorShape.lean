module

public import OAI.NumberTheory.Langlands.DG.TensorConil
public import OAI.NumberTheory.Langlands.DG.Restrict

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace PreShape

variable (K : PreShape)

def rawProj {i j} : K.edge i j →ₗ[ℚ] K.edge i j := by
  classical
  exact if h : i = j then
    LinearMap.id - (K.eps.smulRight (h ▸ K.point i : K.edge i j))
  else LinearMap.id

theorem rawProj_point (i) (h : K.eps (K.point i) = 1) :
    K.rawProj (K.point i) = 0 := by simp [rawProj,h]
theorem rawProj_ker {i j} (x : K.edge i j) (h : K.eps x = 0) : K.rawProj x = x := by
  unfold rawProj
  split <;> simp [h]

end PreShape

namespace Shape.Box
variable (K L : Shape)

theorem eps_point (i) : (pre K L).eps ((pre K L).point i) = 1 :=
  (eps_pair (K.point _) (L.point _)).trans (by rw [K.eps_point,L.eps_point,mul_one])

theorem conil : (pre K L).Conil := by
  intro S h
  have ind : (pre K L).Inductive S := h _ _ _ _
  rintro ⟨i,r⟩ ⟨k,t⟩ z ez
  rw [← (pre K L).rawProj_ker z ez]
  clear ez
  induction z using Gr.tensor_induction with
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | pair _ a ha _ x hx =>
    clear ha hx
    change K.edge i k at a
    change L.edge r t at x
    induction a using K.edge_induction with
    | add _ _ _ _ b c => rw [map_add,LinearMap.add_apply,map_add]; exact add_mem b c
    | ker _ _ _ _ _ ea =>
      rw [PreShape.rawProj_ker _ _ ((eps_pair _ _).trans (mul_eq_zero.mpr (.inl ea)))]
      exact outer_mem ind ea x

    | point i q =>
      rw [map_smul,LinearMap.smul_apply,map_smul]
      apply Submodule.smul_mem
      induction x using L.edge_induction with
      | add _ _ _ _ b c => rw [map_add,map_add]; exact add_mem b c
      | ker _ _ _ _ _ ex =>
        rw [PreShape.rawProj_ker _ _ ((eps_pair _ _).trans (mul_eq_zero.mpr (.inr ex)))]
        exact inr_mem ex i ind
      | point r _ =>
        rw [map_smul,map_smul]
        apply Submodule.smul_mem
        rw [show Gr.pair (K.point i) (L.point r) = (pre K L).point (i,r) from rfl,
            PreShape.rawProj_point _ _ (eps_point K L _)]
        exact zero_mem _

inductive Mark : ∀ {i k}, edge K L i k → Prop
  | left {i k} {a : K.edge i k} (r : L.Obj) (h : K.marked a) :
      Mark (pair K L a (L.point r))
  | right {r t} {x : L.edge r t} (i : K.Obj) (h : L.marked x) :
      Mark (pair K L (K.point i) x)

theorem arrow {i k} {z : edge K L i k} (h : Mark K L z) : (pre K L).Arrow z := by
  cases h with
  | left r h => exact (left K L r).arrow (K.arrow h)
  | right i h => exact (right K L i).arrow (L.arrow h)

end Shape.Box

namespace Shape

open Box

/-- Tensor product, with markings inherited from both slices. -/
@[reducible] def tensor (K L : Shape) : Shape where
  toPreShape := pre K L
  deg_point i := by
    change Deg 0 (Gr.pair (K.point i.1) (L.point i.2))
    have h := (K.deg_point i.1).pair (L.deg_point i.2)
    rw [add_zero] at h
    exact h
  d_point i := by
    obtain ⟨i,r⟩ := i
    change (edge K L (i,r) (i,r)).d (pair K L (K.point i) (L.point r)) = 0
    rw [d_pair _ (K.deg_point i),K.d_point,L.d_point,map_zero,
      LinearMap.zero_apply,map_zero,smul_zero,add_zero]
  eps_point := Box.eps_point K L
  delta_point := Box.delta_point K L
  eps_off := Box.eps_off
  eps_deg := Box.eps_deg
  eps_d := Box.eps_d
  coassoc := Box.coassoc K L
  conil := Box.conil K L
  marked := Mark K L
  arrow := Box.arrow K L

/-- Include the left-hand factor at a right vertex. -/
@[instance_reducible]
def inl (K : Shape) {L : Shape} (r : L.Obj) : K.Hom (K.tensor L) :=
  .ofMarked (left K L r) fun _ h => Mark.left r h

/-- Include the right-hand factor at a left vertex. -/
@[instance_reducible]
def inr (L : Shape) {K : Shape} (i : K.Obj) : L.Hom (K.tensor L) :=
  .ofMarked (right K L i) fun _ h => Mark.right i h

variable {K L : Shape}

theorem inl_map {i k} (a : K.edge i k) (r : L.Obj) :
    (K.inl r).map a = pair K L a (L.point r) := rfl

theorem inr_map {r t} (x : L.edge r t) (i : K.Obj) :
    (L.inr i).map x = pair K L (K.point i) x := rfl

end Shape
end OAI.NumberTheory.Langlands.DG
