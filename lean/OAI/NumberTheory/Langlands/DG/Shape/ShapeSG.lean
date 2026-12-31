module

public import OAI.NumberTheory.Langlands.DG.Swap
public import OAI.NumberTheory.Langlands.DG.Shape.AssocShape
public import OAI.NumberTheory.Langlands.DG.Shape.TensorUnit
public import OAI.NumberTheory.Langlands.SG
import OAI.NumberTheory.Langlands.DG.MoritaTensor

/-!
# Symmetric monoidal category laws for shapes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Shape

scoped infixr:85 " ⋄ₖ " => DG.Shape.tensor
scoped infixr:85 " ⊗ₖ " => DG.Shape.Hom.tensor
scoped notation:80 f:81 " ≫ₖ " g:80 => DG.Shape.Hom.comp g f

variable {K L M K' L' M' K'' L'' N : Shape}

scoped notation "𝟙ₖ" => DG.Shape.Hom.id

theorem t_seq (f : K.Hom K') (f' : K'.Hom K'')
    (g : L.Hom L') (g' : L'.Hom L'') :
    (f ≫ₖ f') ⊗ₖ (g ≫ₖ g') = f ⊗ₖ g ≫ₖ f' ⊗ₖ g' :=
  (Hom.comp_tensor ..).symm

theorem t_id (K L : Shape) : 𝟙ₖ K ⊗ₖ 𝟙ₖ L = 𝟙ₖ _ := Hom.id_tensor K L

theorem seq_assoc (f : K.Hom L) (g : L.Hom M) (h : M.Hom N) :
    (f ≫ₖ g) ≫ₖ h = f ≫ₖ g ≫ₖ h := rfl

theorem seq_id (f : K.Hom L) : f ≫ₖ 𝟙ₖ L = f := rfl

theorem id_seq (f : K.Hom L) : 𝟙ₖ K ≫ₖ f = f := rfl

theorem assoc_nat (f : K.Hom K') (g : L.Hom L') (h : M.Hom M') :
    (f ⊗ₖ g) ⊗ₖ h ≫ₖ assoc _ _ _ = assoc _ _ _ ≫ₖ f ⊗ₖ g ⊗ₖ h := by
  refine Hom.ext (fun _ => rfl) ?_
  intro i j x
  apply heq_of_eq
  induction x using Gr.left3 with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | triple => rfl

theorem pentagon (K L M N : Shape) :
    assoc K L M ⊗ₖ 𝟙ₖ N ≫ₖ assoc K (L ⋄ₖ M) N ≫ₖ 𝟙ₖ K ⊗ₖ assoc L M N =
      assoc (K ⋄ₖ L) M N ≫ₖ assoc K L (M ⋄ₖ N) := by
  refine Hom.ext (fun _ => rfl) ?_
  intro i j x
  apply heq_of_eq
  induction x using Gr.tensor_induction with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | pair _ x hx _ y hy =>
    clear hx
    induction x using Gr.left3 with
    | add _ _ h k => rw [map_add, LinearMap.add_apply, map_add, map_add, h, k]
    | triple => rfl

open Box (pair)

private theorem hex_aux {i i' j j' k k'} {x : K.edge i i'} {y : L.edge j j'}
    {z : M.edge k k'} {a b c} (hx : Deg a x) (hy : Deg b y) (hz : Deg c z) :
    (assoc L M K).map ((swap K (L ⋄ₖ M)).map (pair K (L ⋄ₖ M) x (pair L M y z))) =
      (𝟙ₖ L ⊗ₖ swap K M).map ((assoc L K M).map (pair (L ⋄ₖ K) M
        ((swap K L).map (pair K L x y)) z)) := by
  rw [swap_pair hx (Associator.pair_deg hy hz), map_smul, assoc_pair,
    swap_pair hx hy, map_smul, LinearMap.smul_apply, map_smul, map_smul,
    assoc_pair, Hom.tensor_pair, swap_pair hx hz, map_smul,
    smul_smul, ← sign_add, ← mul_add]
  rfl

theorem hexagon (K L M : Shape) :
    assoc K L M ≫ₖ swap K (L ⋄ₖ M) ≫ₖ assoc L M K =
      swap K L ⊗ₖ 𝟙ₖ M ≫ₖ assoc L K M ≫ₖ 𝟙ₖ L ⊗ₖ swap K M := by
  refine Hom.ext (fun _ => rfl) ?_
  intro i j t
  apply heq_of_eq
  induction t using Gr.left3 with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | triple _ _ hx _ _ hy _ _ hz => exact hex_aux hx hy hz

@[instance_reducible]
def runit (K : Shape) : (K ⋄ₖ one).Hom K := swap K one ≫ₖ lunit K

open one (v)

theorem inl_runit (K : Shape) : K.inl v ≫ₖ runit K = 𝟙ₖ _ := by
  rw [runit, ← seq_assoc, swap_inl]
  exact lunit_inc _

theorem runit_inl (K : Shape) : runit K ≫ₖ K.inl v = 𝟙ₖ _ := by
  have e : one.inc K ≫ₖ swap one K = K.inl v := swap_inr K v
  rw [runit, ← e, seq_assoc, ← seq_assoc (lunit _), inc_lunit, id_seq, swap_swap]

theorem runit_nat (f : K.Hom L) : f ⊗ₖ 𝟙ₖ one ≫ₖ runit L = runit K ≫ₖ f := by
  rw [runit, runit, ← seq_assoc, swap_tensor, seq_assoc, lunit_nat]
  rfl

theorem inject_mid (K : Shape) (i : L.Obj) (M : Shape) :
    K.inl i ⊗ₖ 𝟙ₖ M ≫ₖ assoc K L M = 𝟙ₖ K ⊗ₖ M.inr i := by
  refine Hom.ext (fun _ => rfl) ?_
  intro i j t
  apply heq_of_eq
  induction t using Gr.tensor_induction with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | pair => rfl

theorem inject_left (i : K.Obj) (L M : Shape) :
    L.inr i ⊗ₖ 𝟙ₖ M ≫ₖ assoc K L M = (L ⋄ₖ M).inr i := by
  refine Hom.ext (fun _ => rfl) ?_
  intro i j t
  apply heq_of_eq
  induction t using Gr.tensor_induction with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | pair => rfl

theorem inject_right (K L : Shape) (i : M.Obj) :
    (K ⋄ₖ L).inl i ≫ₖ assoc K L M = 𝟙ₖ K ⊗ₖ L.inl i := by
  refine Hom.ext (fun _ => rfl) ?_
  intro i j t
  apply heq_of_eq
  induction t using Gr.tensor_induction with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | pair => rfl

theorem triangle (K M : Shape) :
    assoc K one M ≫ₖ 𝟙ₖ K ⊗ₖ lunit M = runit K ⊗ₖ 𝟙ₖ M := by
  calc
    _ = runit K ⊗ₖ 𝟙ₖ M ≫ₖ
          (K.inl v ⊗ₖ 𝟙ₖ M ≫ₖ assoc K one M) ≫ₖ 𝟙ₖ K ⊗ₖ lunit M := by
      rw [seq_assoc, ← seq_assoc, ← t_seq, runit_inl, seq_id, t_id, id_seq]
    _ = _ := by
      rw [inject_mid, ← t_seq, show M.inr v = one.inc M from rfl,
        lunit_inc, seq_id, t_id, seq_id]

structure IsoK (K L : Shape) where
  hom : K.Hom L
  inv : L.Hom K
  hom_inv : hom ≫ₖ inv = 𝟙ₖ _
  inv_hom : inv ≫ₖ hom = 𝟙ₖ _

namespace IsoK

theorem cancel (f : IsoK K L) {x y : L.Hom M} (h : f.hom ≫ₖ x = f.hom ≫ₖ y) : x = y := by
  have e : (f.inv ≫ₖ f.hom) ≫ₖ x = (f.inv ≫ₖ f.hom) ≫ₖ y := by
    rw [seq_assoc, h]; rfl
  rw [f.inv_hom] at e
  exact e

theorem ext {f g : IsoK K L} (h : f.hom = g.hom) : f = g := by
  have k : f.inv = g.inv := f.cancel (by rw [f.hom_inv, h, g.hom_inv])
  cases f
  cases g
  cases h
  cases k
  rfl

@[instance_reducible]
def refl (K : Shape) : IsoK K K := ⟨𝟙ₖ K, 𝟙ₖ K, rfl, rfl⟩

@[instance_reducible]
def symm (f : IsoK K L) : IsoK L K := ⟨f.inv, f.hom, f.inv_hom, f.hom_inv⟩

@[instance_reducible]
def trans (f : IsoK K L) (g : IsoK L M) : IsoK K M where
  hom := f.hom ≫ₖ g.hom
  inv := g.inv ≫ₖ f.inv
  hom_inv := by rw [seq_assoc, ← seq_assoc g.hom, g.hom_inv, id_seq, f.hom_inv]
  inv_hom := by rw [seq_assoc, ← seq_assoc f.inv, f.inv_hom, id_seq, g.inv_hom]

@[instance_reducible]
def tensorK (f : IsoK K K') (g : IsoK L L') : IsoK (K ⋄ₖ L) (K' ⋄ₖ L') where
  hom := f.hom ⊗ₖ g.hom
  inv := f.inv ⊗ₖ g.inv
  hom_inv := by rw [← t_seq, f.hom_inv, g.hom_inv, t_id]
  inv_hom := by rw [← t_seq, f.inv_hom, g.inv_hom, t_id]

@[instance_reducible]
def assocK (K L M : Shape) : IsoK ((K ⋄ₖ L) ⋄ₖ M) (K ⋄ₖ L ⋄ₖ M) :=
  ⟨assoc .., unassoc .., unassoc_assoc .., assoc_unassoc ..⟩

@[instance_reducible]
def swapK (K L : Shape) : IsoK (K ⋄ₖ L) (L ⋄ₖ K) :=
  ⟨swap .., swap .., swap_swap .., swap_swap ..⟩

@[instance_reducible]
def lunitK (K : Shape) : IsoK (one ⋄ₖ K) K :=
  ⟨lunit K, one.inc K, inc_lunit K, lunit_inc K⟩

@[instance_reducible]
def runitK (K : Shape) : IsoK (K ⋄ₖ one) K :=
  ⟨runit K, K.inl v, runit_inl K, inl_runit K⟩

end IsoK

@[instance_reducible]
def sg : SG where
  Carrier := Shape
  Hom := IsoK
  id := IsoK.refl
  seq := IsoK.trans
  inv := IsoK.symm
  id_seq _ := rfl
  seq_id _ := rfl
  seq_assoc _ _ _ := rfl
  seq_inv f := IsoK.ext f.hom_inv
  inv_seq f := IsoK.ext f.inv_hom
  unit := one
  mul := tensor
  tensor := IsoK.tensorK
  tensor_id K L := IsoK.ext (t_id K L)
  tensor_seq f g h i := IsoK.ext (t_seq f.hom g.hom h.hom i.hom)
  assoc := IsoK.assocK
  braid := IsoK.swapK
  lUnit := IsoK.lunitK
  rUnit := IsoK.runitK
  assoc_nat f g h := IsoK.ext (assoc_nat f.hom g.hom h.hom)
  braid_nat f g := IsoK.ext (swap_tensor f.hom g.hom)
  lUnit_nat f := IsoK.ext (lunit_nat f.hom)
  rUnit_nat f := IsoK.ext (runit_nat f.hom)
  pentagon K L M N := IsoK.ext (pentagon K L M N)
  symmetry K L := IsoK.ext (swap_swap K L)
  hexagon K L M := IsoK.ext (hexagon K L M)
  triangle K M := IsoK.ext (triangle K M)

abbrev sgK (K : Shape) : sg := K

@[instance_reducible] def unK (K : sg) : Shape := K

theorem of_sg {K L : sg} {f g : GA K L} (h : f = g) :
    IsoK.hom (K := unK K) (L := unK L) f = IsoK.hom g :=
  congrArg IsoK.hom h

theorem unassoc_nat (f : K.Hom K') (g : L.Hom L') (h : M.Hom M') :
    f ⊗ₖ g ⊗ₖ h ≫ₖ unassoc _ _ _ = unassoc _ _ _ ≫ₖ (f ⊗ₖ g) ⊗ₖ h := by
  apply (IsoK.assocK K L M).cancel
  change assoc K L M ≫ₖ _ = assoc K L M ≫ₖ _
  rw [← seq_assoc, ← assoc_nat, seq_assoc, unassoc_assoc, ← seq_assoc (assoc ..),
    unassoc_assoc]
  rfl

end OAI.NumberTheory.Langlands.DG.Shape
