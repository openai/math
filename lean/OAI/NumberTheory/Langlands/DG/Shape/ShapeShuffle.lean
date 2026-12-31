module

public import OAI.NumberTheory.Langlands.DG.Shape.ShapeSG
import OAI.NumberTheory.Langlands.GA.SGShuffle

/-!
# Interchange for shapes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Shape

variable {K L M N K' L' M' N' K'' L'' : Shape}

/-- A commutative square (verticals first). -/
def Slide (v : K.Hom K') (w : L.Hom L') (f : K.Hom L) (g : K'.Hom L') : Prop :=
  v ≫ₖ g = f ≫ₖ w

namespace Slide

variable {v : K.Hom K'} {w : L.Hom L'} {x : M.Hom M'}
  {f : K.Hom L} {g : K'.Hom L'}

theorem eq (p : Slide v w f g) : v ≫ₖ g = f ≫ₖ w := p

theorem flip (p : Slide v w f g) : Slide f g v w := p.eq.symm

theorem seq {h : L.Hom M} {i : L'.Hom M'} (p : Slide v w f g) (q : Slide w x h i) :
    Slide v x (f ≫ₖ h) (g ≫ₖ i) := by
  rw [Slide, ← seq_assoc, p.eq, seq_assoc, q.eq]
  rfl

theorem vert {v' : K'.Hom K''} {w' : L'.Hom L''} {h : K''.Hom L''}
    (p : Slide v w f g) (q : Slide v' w' g h) :
    Slide (v ≫ₖ v') (w ≫ₖ w') f h :=
  (p.flip.seq q.flip).flip

theorem tensor {y : N.Hom N'} {h : M.Hom N} {i : M'.Hom N'}
    (p : Slide v w f g) (q : Slide x y h i) :
    Slide (v ⊗ₖ x) (w ⊗ₖ y) (f ⊗ₖ h) (g ⊗ₖ i) := by
  rw [Slide, ← t_seq, p.eq, q.eq, t_seq]

theorem h_id (v : K.Hom K') : Slide v v (𝟙ₖ _) (𝟙ₖ _) := rfl
theorem v_id (f : K.Hom L) : Slide (𝟙ₖ _) (𝟙ₖ _) f f := rfl

theorem snoc (p : Slide v w f g) (t : L'.Hom M) :
    Slide v (w ≫ₖ t) f (g ≫ₖ t) := by
  rw [Slide, ← seq_assoc, p.eq]; rfl

theorem cons (p : Slide v w f g) (t : M.Hom K) :
    Slide (t ≫ₖ v) w (t ≫ₖ f) g := by
  rw [Slide, seq_assoc, p.eq]; rfl

variable (v w x)

theorem a : Slide ((v ⊗ₖ w) ⊗ₖ x) (v ⊗ₖ w ⊗ₖ x) (assoc ..) (assoc ..) :=
  assoc_nat ..

theorem u : Slide (v ⊗ₖ w ⊗ₖ x) ((v ⊗ₖ w) ⊗ₖ x) (unassoc ..) (unassoc ..) :=
  unassoc_nat ..

theorem b : Slide (v ⊗ₖ w) (w ⊗ₖ v) (swap ..) (swap ..) :=
  swap_tensor ..

end Slide

/-- Middle-four shuffle. -/
@[instance_reducible]
def zipK (K L M N : Shape) :
    ((K ⋄ₖ L) ⋄ₖ M ⋄ₖ N).Hom ((K ⋄ₖ M) ⋄ₖ L ⋄ₖ N) :=
  assoc .. ≫ₖ 𝟙ₖ K ⊗ₖ (unassoc L M N ≫ₖ swap L M ⊗ₖ 𝟙ₖ N ≫ₖ assoc ..) ≫ₖ unassoc ..

theorem Slide.zip (v : K.Hom K') (w : L.Hom L') (x : M.Hom M') (y : N.Hom N') :
    Slide ((v ⊗ₖ w) ⊗ₖ x ⊗ₖ y) ((v ⊗ₖ x) ⊗ₖ w ⊗ₖ y) (zipK ..) (zipK ..) :=
  (Slide.a ..).seq (((Slide.h_id v).tensor
    ((Slide.u w x y).seq (((Slide.b ..).tensor (.h_id _)).seq (.a ..)))).seq (.u ..))

section
variable (K L M N)

theorem zip_swap : zipK K L M N ≫ₖ swap .. =
    swap K L ⊗ₖ swap M N ≫ₖ zipK L K N M :=
  of_sg (GA.shuffle_braid (sgK K) L M N)

theorem zip_assoc (X Y Z U V W : Shape) :
    zipK (X ⋄ₖ Y) Z (U ⋄ₖ V) W ≫ₖ zipK X Y U V ⊗ₖ 𝟙ₖ _ ≫ₖ assoc .. =
    assoc X Y Z ⊗ₖ assoc U V W ≫ₖ zipK .. ≫ₖ 𝟙ₖ _ ⊗ₖ zipK Y Z V W :=
  of_sg (GA.shuffle_assoc (sgK X) Y Z U V W)

theorem zip_zip : zipK K L M N ≫ₖ zipK K M L N = 𝟙ₖ _ :=
  of_sg (GA.shuffle_shuffle (sgK K) L M N)

theorem zip_lunit :
    zipK one K one L ≫ₖ lunit one ⊗ₖ 𝟙ₖ _ ≫ₖ lunit _ = lunit K ⊗ₖ lunit L :=
  of_sg (GA.shuffle_lUnit (sgK K) L)

theorem zip_runit :
    zipK K one L one ≫ₖ 𝟙ₖ _ ⊗ₖ runit one ≫ₖ runit _ = runit K ⊗ₖ runit L :=
  of_sg (GA.shuffle_rUnit (sgK K) L)

end

open Box (pair)

private theorem zip_commute {i i' j j' k k' l l'} (x : K.edge i i')
    (y : L.edge j j') (z : M.edge k k') (w : N.edge l l') {b c}
    (hy : Deg b y) (hz : Deg c z) (h : b*c = 0) :
    (zipK K L M N).map (pair (K ⋄ₖ L) (M ⋄ₖ N) (pair K L x y) (pair M N z w)) =
      pair (K ⋄ₖ M) (L ⋄ₖ N) (pair K M x z) (pair L N y w) := by
  change (unassoc K M (L ⋄ₖ N)).map (pair K (M ⋄ₖ L ⋄ₖ N) x
    ((assoc M L N).map (pair (M ⋄ₖ L) N ((swap L M).map (pair L M y z)) w))) = _
  rw [swap_pair hy hz, h, sign_zero, one_smul]
  rfl

theorem inr_zip (i : K.Obj) (j : L.Obj) (M N : Shape) :
    (M ⋄ₖ N).inr (K := K ⋄ₖ L) (i, j) ≫ₖ zipK K L M N = M.inr i ⊗ₖ N.inr j := by
  refine Hom.ext (fun _ => rfl) ?_
  intro _ _ t
  apply heq_of_eq
  induction t using Gr.tensor_induction with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | pair _ z hz _ w _ =>
    exact zip_commute (K.point i) (L.point j) z w (L.deg_point j) hz (zero_mul _)

theorem inl_zip (K L : Shape) (i : M.Obj) (j : N.Obj) :
    (K ⋄ₖ L).inl (L := M ⋄ₖ N) (i, j) ≫ₖ zipK K L M N = K.inl i ⊗ₖ L.inl j := by
  refine Hom.ext (fun _ => rfl) ?_
  intro _ _ t
  apply heq_of_eq
  induction t using Gr.tensor_induction with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | pair _ x _ _ y hy =>
    exact zip_commute x y (M.point i) (N.point j) hy (M.deg_point i) (mul_zero _)

end OAI.NumberTheory.Langlands.DG.Shape
