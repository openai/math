module

public import OAI.NumberTheory.Langlands.DG.Restrict
public import OAI.NumberTheory.Langlands.DG.DGCat.DGShift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Cochains concentrated at vertices, strict vertical transformations.
-/

variable {K : Shape} {D : DGCat}

namespace Shape

variable {f g h : K.Obj → D.Obj}

def Vertical (x : K.Co D f g) : Prop :=
  ∀ ⦃i j⦄ ⦃a : K.edge i j⦄, K.eps a = 0 → val x a = 0

theorem Vertical.ext {x y : K.Co D f g} (hx : Vertical x) (hy : Vertical y)
    (eq : ∀ i, val x (K.point i) = val y (K.point i)) : x = y := by
  apply ext_co
  intro i j a
  induction a using K.edge_induction with
  | point => rw [map_smul,map_smul,eq]
  | add _ _ _ _ p q => rw [map_add,map_add,p,q]
  | ker _ _ _ _ _ h => rw [hx h,hy h]

theorem Vertical.zero : Vertical (0 : K.Co D f g) :=
  fun _ _ _ _ => by simp

theorem vertical_vertexCo {x n} (hx : ∀ i, Deg n (x i)) :
    Vertical (K.vertexCo D f g x n hx) :=
  fun _ _ _ h => K.vertexCo_ker _ _ _ hx h

theorem vertical_unit : Vertical (K.unitCo D f) :=
  vertical_vertexCo _

theorem Vertical.add {x y : K.Co D f g} (hx : Vertical x) (hy : Vertical y) :
    Vertical (x+y) :=
  fun _ _ _ h => by rw [map_add,LinearMap.add_apply,hx h,hy h,zero_add]

theorem Vertical.smul {x : K.Co D f g} (hx : Vertical x) (r : ℚ) : Vertical (r • x) :=
  fun _ _ _ h => by rw [map_smul,LinearMap.smul_apply,hx h,smul_zero]

theorem pt_deg {x : K.Co D f g} {n} (dx : Deg n x) (i) : Deg n (val x (K.point i)) := by
  simpa using (deg_co.mp dx) (K.deg_point i)

theorem Vertical.eq_vertexCo {x : K.Co D f g} {n} (hx : Vertical x) (dx : Deg n x) :
    x = K.vertexCo D f g _ n (pt_deg dx) :=
  hx.ext (vertical_vertexCo _) (fun i => by rw [vertexCo_pt])

theorem Vertical.conv {y : K.Co D g h} {x : K.Co D f g}
    (hy : Vertical y) (hx : Vertical x) {n} (dy : Deg n y) :
    Vertical (conv y x) := by
  intro _ _ _ ha
  rw [hy.eq_vertexCo dy,val_vertex_conv,hx ha,map_zero]

theorem Vertical.d {x : K.Co D f g} (hx : Vertical x) {n} (dx : Deg n x) :
    Vertical ((K.Co D _ _).d x) := by
  intro _ _ _ ha
  rw [val_d dx,hx ha,hx (K.eps_d _),map_zero,smul_zero,sub_self]

end Shape

namespace Diag

open Shape

variable (f g : Diag K D) {x : ∀ i, D.hom (f.ob i) (g.ob i)} {n : ℤ}
    (hx : ∀ i, Deg n (x i))

def vertex (x : ∀ i, D.hom (f.ob i) (g.ob i)) (n) (hx : ∀ i, Deg n (x i)) :
    (K ⤇ D).hom f g :=
  co.symm (K.vertexCo D _ _ x n hx)

theorem co_vertex : co (vertex f g x n hx) = K.vertexCo D _ _ x n hx := rfl

theorem deg_vertex : Deg n (vertex f g x n hx) :=
  deg_co_iff.mp (K.vertexCo_deg _ _ _ hx)

theorem vert_vertex (i) : (vert D i).map (vertex f g x n hx) = x i :=
  K.vertexCo_pt _ _ _ hx i

theorem vertex_d_closed
    (closed : ∀ i, (D.hom _ _).d (x i) = 0)
    (nat : ∀ {i j} {k} {a : K.edge i j}, Deg k a →
      D.comp (x j) (f.on a) = sign (n * (1+k)) • D.comp (g.on a) (x i)) :
    ((K ⤇ D).hom f g).d (vertex f g x n hx) = 0 := by
  apply co.injective
  rw [co_d (deg_vertex _ _ hx),co_vertex,map_zero]
  have v : (K.Co D _ _).d (K.vertexCo D f.ob g.ob x n hx) = 0 := by
    apply ((vertical_vertexCo hx).d (K.vertexCo_deg _ _ _ hx)).ext .zero
    intro i
    rw [val_d (K.vertexCo_deg _ _ _ hx),vertexCo_pt,closed]
    simp
  rw [v,zero_add,sub_eq_zero]

  apply ext_co
  intro i j a
  induction a using Gr.induction with
  | add _ _ p q => rw [map_add,map_add,p,q]
  | pure _ a ha =>
    rw [map_smul,LinearMap.smul_apply,val_conv_vertex,val_vertex_conv,
      Gr.signs_apply _ ha,map_smul,map_smul,LinearMap.smul_apply]
    change sign _ • D.comp (g.on a) (x i) = sign n • D.comp (x j) (f.on a)
    rw [nat ha,mul_add,mul_one,sign_add,smul_smul,← mul_assoc,sign_sq,one_mul]

theorem vertex_left_inv {y : ∀ i, D.hom (g.ob i) (f.ob i)}
    {m} (hy : ∀ i, Deg m (y i)) (w : ∀ i, D.comp (y i) (x i) = D.id _) :
    (K ⤇ D).comp (vertex g f y m hy) (vertex f g x n hx) = (K ⤇ D).id f := by
  apply co.injective
  rw [co_comp,co_vertex,co_vertex,co_id]
  apply ((vertical_vertexCo hy).conv (vertical_vertexCo hx)
    (K.vertexCo_deg _ _ _ hy)).ext vertical_unit
  intro i
  rw [conv_point,vertexCo_pt,vertexCo_pt,unit_pt,w]

/-- Strict natural transformation at vertices gives a diagram map. -/
def strict (x : ∀ i, D.Z (f.ob i) (g.ob i))
    (nat : ∀ {i j} (a : K.edge i j), D.comp (x j) (f.on a) = D.comp (g.on a) (x i)) :
    (K ⤇ D).Z f g :=
  ⟨vertex f g (fun i => (x i).1) 0 (fun i => (x i).2.1),
    deg_vertex .., vertex_d_closed _ _ _ (fun i => (x i).2.2) (fun _ => by simpa using nat _)⟩

theorem vert_strict (x : ∀ i, D.Z (f.ob i) (g.ob i)) (nat) (i) :
    (vert D i).zmap (strict f g x nat) = x i :=
  Subtype.ext (vert_vertex f g (x := fun i => (x i).1) (fun i => (x i).2.1) i)

end Diag

namespace DGCat

open Diag

theorem shiftF_to (D : DGCat) [Stable D] (n : ℤ)
    {X Y} {x : D.hom X Y} {k} (hx : Deg k x) :
    D.comp (D.shift Y n).to_ x =
      sign (-n*k) • D.comp ((D.shiftF n).map x) (D.shift X n).to_ := by
  let s := D.shift X n
  let t := D.shift Y n
  change D.comp t.to_ x = sign _ • D.comp (s.moveLin t x) s.to_
  rw [Shift.moveLin_formula _ _ hx,map_smul,LinearMap.smul_apply,D.assoc,D.assoc,
    s.left_inv,D.comp_id,smul_smul,neg_mul,sign_neg,sign_sq,one_smul]

/-- Levelwise shift is a strict shift in the diagram category. -/
@[instance_reducible]
def shiftPost (D : DGCat) [Stable D] (f : Diag K D) (n : ℤ) :
    (K ⤇ D).Shift f n :=
  let g := ((D.shiftF n).post K).obj f
  let s i := D.shift (f.ob i) n
  let x : ∀ i, D.hom (f.ob i) (g.ob i) := fun i => (s i).to_
  let y : ∀ i, D.hom (g.ob i) (f.ob i) := fun i => (s i).from_
  have hx : ∀ i, Deg (-n) (x i) := fun i => (s i).to_deg
  have hy : ∀ i, Deg n (y i) := fun i => (s i).from_deg
  { obj := g
    to_ := vertex f g x _ hx
    from_ := vertex g f y _ hy
    to_deg := deg_vertex _ _ _
    from_deg := deg_vertex _ _ _

    d_to := vertex_d_closed _ _ _ (fun i => (s i).d_to) (by
      intro i j k a ha
      dsimp only [g]
      rw [Strict.post_on]
      exact D.shiftF_to n (f.deg_on ha))
    left_inv := vertex_left_inv _ _ _ _ (fun i => (s i).left_inv)
    right_inv := vertex_left_inv _ _ _ _ (fun i => (s i).right_inv) }

end DGCat
end OAI.NumberTheory.Langlands.DG
