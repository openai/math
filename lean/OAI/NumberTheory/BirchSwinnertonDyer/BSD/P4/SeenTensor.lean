module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SeenPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.TensorChange

/-!
# Tensor of visible objects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open P2 Log SharedCat

namespace Rig

variable {P Q R C D E : Type*}
    [Category* P] [Category* Q] [Category* R] [Category* C] [Category* D] [Category* E]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    [Preadditive C] [Preadditive D] [Preadditive E]
variable {m : BiAdd P Q R} {n : BiAdd C D E}
    {F : P ⥤ C} {G : Q ⥤ D} {H : R ⥤ E}
    (s : m.Compare n F G H)
variable {a a' : C} {b b' : D} {u : Rig F a} {u' : Rig F a'} {v : Rig G b} {v' : Rig G b'}

def tensor (u : Rig F a) (v : Rig G b) : Rig H (n.obj a b) where
  rep := m.obj u.rep v.rep
  iso := (s.app _ _).symm ≪≫ n.iso u.iso v.iso

lemma ap_tensor (x : u.rep ⟶ u'.rep) (y : v.rep ⟶ v'.rep) :
    (u.tensor s v).ap (u'.tensor s v') (m.map x y) = n.map (u.ap u' x) (v.ap v' y) := by
  unfold ap
  simp only [tensor, Iso.trans_inv, BiAdd.iso_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    BiAdd.iso_hom, Category.assoc]
  rw [← s.naturality_assoc]
  simp [BiAdd.comp_map]

variable {f : a ⟶ a'} {g : b ⟶ b'}

lemma Lift.tensor (h : u.Lift u' f) (k : v.Lift v' g) :
    (u.tensor s v).Lift (u'.tensor s v') (n.map f g) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := k
  exact ⟨_, ap_tensor s x y⟩

lemma LIso.tensor {p} {q} (h : u.LIso u' p) (k : v.LIso v' q) :
    (u.tensor s v).LIso (u'.tensor s v') (n.iso p q) :=
  ⟨h.hom.tensor s k.hom, h.inv.tensor s k.inv⟩

lemma LSM.tensor (h : u.LSM u' f) (k : v.LSM v' g) :
    (u.tensor s v).LSM (u'.tensor s v') (n.map f g) := by
  obtain ⟨_,hx,ex⟩ := h.exists_ret
  obtain ⟨_,hy,ey⟩ := k.exists_ret
  exact ⟨h.lift.tensor s k.lift, _, hx.tensor s hy, by rw [n.comp_map, ex, ey, BiAdd.map_id]⟩

lemma LSE.tensor (h : u.LSE u' f) (k : v.LSE v' g) :
    (u.tensor s v).LSE (u'.tensor s v') (n.map f g) := by
  obtain ⟨_,hx,ex⟩ := h.exists_sec
  obtain ⟨_,hy,ey⟩ := k.exists_sec
  exact ⟨h.lift.tensor s k.lift, _, hx.tensor s hy, by rw [n.comp_map, ex, ey, BiAdd.map_id]⟩

end Rig

universe h
lemma Rig.Represented.tensor
    {P Q R C D E : Type*}
    [Category.{h} P] [Category.{h} Q] [Category.{h} R]
    [Category* C] [Category* D] [Category* E]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    [Preadditive C] [Preadditive D] [Preadditive E]
    {m : BiAdd P Q R} {n : BiAdd C D E}
    {F : Obj P ⥤ C} {G : Obj Q ⥤ D} {H : Obj R ⥤ E}
    (s : m.day.Compare n F G H)
    {a : C} {b : D} {u : Rig F a} {v : Rig G b}
    (hu : u.Represented) (hv : v.Represented) :
    (u.tensor s v).Represented := by
  obtain ⟨x, ⟨e⟩⟩ := hu
  obtain ⟨y, ⟨f⟩⟩ := hv
  exact ⟨m.obj x y, ⟨m.day.iso e f⟩⟩

variable {α β I J K : Type}

section matrix

variable {A D : Type*} [Ring A] [Ring D] {L : Plot A} {b : Budget α}
variable {S T U : α → Subring A} {S' T' U' : Subring D}
variable (h : ∀ i, Cross (S i) (T i) (U i)) (k : Cross S' T' U')
    (i : α) (f : A →+* D)
    (hs : ∀ x ∈ S i, f x ∈ S') (ht : ∀ x ∈ T i, f x ∈ T')
    (hu : ∀ x ∈ U i, f x ∈ U')

attribute [local instance] Vec.pushComp

def tensorMatrixPanel :
    VecPanel (VP.tensor (L := L) (b := b) h) k.kron.biAdd
      (VP.evalOver i ⋙ RawOver.baseChange f hs)
      (VP.evalOver i ⋙ RawOver.baseChange f ht)
      (VP.evalOver i ⋙ RawOver.baseChange f hu) where
  cmp := {
    app X Y := (RawOver.compareKron f (h i).kron k.kron hs ht hu).app
      ((VP.evalOver i).obj X) ((VP.evalOver i).obj Y)
    naturality x y := (RawOver.compareKron f (h i).kron k.kron hs ht hu).naturality
      ((VP.evalOver i).map x) ((VP.evalOver i).map y)
  }
  unit := RawOver.compareKron_vec f (h i).kron k.kron hs ht hu
    (Vec.push (VP.evalOver (L := L) (b := b) (S := S) i) Vec.one)
    (Vec.push (VP.evalOver (L := L) (b := b) (S := T) i) Vec.one)

end matrix

variable {R : Realization} [R.World] {b : Budget α}
variable {B : α → AxBlock ℝ I} {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable (h : ∀ i, Forked (B i).s (C i).s (D i).s)

namespace Sonde

variable (s : Sonde R b D)

/-- The corresponding sensor on B. -/
abbrev withBlock (s : Sonde R b D) (B : α → AxBlock ℝ I) : Sonde R b B := s.over b B id

include h in
omit [R.World] in
lemma forked :
    Forked (s.withBlock B).sense.B.s (s.withBlock C).sense.B.s s.sense.B.s :=
  ⟨Set.image_mono (h s.i).left, Set.image_mono (h s.i).right,
    Set.disjoint_image_of_injective phy.injective (h s.i).disjoint⟩

/-- Projective-category tensor at a sensor. -/
abbrev tensor :
    BiAdd (s.withBlock B).sense.P (s.withBlock C).sense.P s.sense.P :=
  (((R.refine s.p).palettePlus s.n).kron (s.forked h)).biAdd

def tensorPanel :
    VecPanel (House.tensor h) (s.tensor h)
      (s.withBlock B).change (s.withBlock C).change s.change :=
  tensorMatrixPanel (fun i => R.live.cross (h i))
    (((R.refine s.p).palettePlus s.n).cross (s.forked h)) s.i _
    ((R.refine s.p).reduce_mem ((B s.i).map phy) s.n)
    ((R.refine s.p).reduce_mem ((C s.i).map phy) s.n)
    ((R.refine s.p).reduce_mem ((D s.i).map phy) s.n)

end Sonde

/-- Tensor on visible categories, pointwise Day product. -/
@[instance_reducible]
def Seen.tensor : BiAdd (Seen R b B) (Seen R b C) (Seen R b D) where
  obj x y s := (s.tensor h).day.obj (x (s.withBlock B)) (y (s.withBlock C))
  map f g s := (s.tensor h).day.map (f (s.withBlock B)) (g (s.withBlock C))
  map_id _ _ := funext fun s => (s.tensor h).day.map_id ..
  map_comp f f' g g' := funext fun s =>
    (s.tensor h).day.map_comp (f _) (f' _) (g _) (g' _)
  map_add₁ f f' g := funext fun s => (s.tensor h).day.map_add₁ (f _) (f' _) (g _)
  map_add₂ f g g' := funext fun s => (s.tensor h).day.map_add₂ (f _) (g _) (g' _)

/-- Use via `Rig.tensor (tensorSquare h)`. -/
def tensorSquare :
    (House.tensor h).day.Compare (Seen.tensor h)
      (saw R b B) (saw R b C) (saw R b D) where
  app X Y := Pi.isoMk fun s => (s.tensorPanel h).day.cmp.app X Y
  naturality f g := funext fun s => (s.tensorPanel h).day.cmp.naturality f g

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
