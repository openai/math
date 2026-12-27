module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tensor

/-!
# External product and support growth for galleries
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short.Net
open Log P2 SharedCat

variable {α I J K : Type} {b : Budget α} {N : Net b}
variable {R : Realization} [R.World]

abbrev Walls (α I : Type) := α × ℕ → AxBlock ℝ I

abbrev Under (A : Walls α I) (C : Walls α K) : Prop :=
  ∀ i, (A i).s ⊆ (C i).s

abbrev Fork (A : Walls α I) (B : Walls α J) (C : Walls α K) : Prop :=
  ∀ i, Forked (A i).s (B i).s (C i).s

variable {A : Walls α I} {B : Walls α J} {C : Walls α K}

abbrev Fork.here (f : Fork A B C) (i : N.Pt) : Fork (i.pre A) (i.pre B) (i.pre C) :=
  fun _ => f _

abbrev Under.here (h : Under A C) (i : N.Pt) : Under (i.pre A) (i.pre C) :=
  fun _ => h _

variable (f : Fork A B C)

abbrev Pt.hall (i : N.Pt) (R : Realization) [R.World] (A : Walls α I) :=
  Seen R i.full (i.pre A)

abbrev Link.gate (e : N.Link) : e.src.hall R A ⥤ e.tgt.hall R A :=
  Seen.pull _ e.ss

abbrev Pt.tensor (i : N.Pt) :
    BiAdd (i.hall R A) (i.hall R B) (i.hall R C) :=
  Seen.tensor (f.here i)


lemma tensor_square (e : N.Link)
    {a a' : e.src.hall R A} {b b' : e.src.hall R B}
    {x x' : e.tgt.hall R A} {y y' : e.tgt.hall R B}
    (s : a ⟶ a') (t : b ⟶ b') (u : x ⟶ x') (v : y ⟶ y')
    (l : e.gate.obj a ⟶ x) (l' : e.gate.obj a' ⟶ x')
    (r : e.gate.obj b ⟶ y) (r' : e.gate.obj b' ⟶ y')
    (h : e.gate.map s ≫ l' = l ≫ u) (k : e.gate.map t ≫ r' = r ≫ v) :
    e.gate.map ((e.src.tensor f).map s t) ≫ (e.tgt.tensor f).map l' r' =
      (e.tgt.tensor f).map l r ≫ (e.tgt.tensor f).map u v := by
  refine ((e.tgt.tensor f).comp_map (e.gate.map s) (e.gate.map t) l' r').trans ?_
  rw [h,k,BiAdd.map_comp]

abbrev Pt.there (i : N.Pt) : N.Gallery R A ⥤ i.hall R A :=
  visit i

lemma natural {x y : N.Gallery R A} (u : x ⟶ y) (e : N.Link) :
    e.gate.map (e.src.there.map u) ≫ unpack y e =
      unpack x e ≫ e.tgt.there.map u :=
  u.naturality e


@[instance_reducible]
def tensor : BiAdd (N.Gallery R A) (N.Gallery R B) (N.Gallery R C) where
  obj x y := pack (fun i => (i.tensor f).obj (i.there.obj x) (i.there.obj y))
    (fun e => (e.tgt.tensor f).map (unpack x e) (unpack y e))
  map u v := wrap (fun i => (i.tensor f).map (i.there.map u) (i.there.map v))
    (fun e => tensor_square f e _ _ _ _ _ _ _ _ (natural u e) (natural v e))
  map_id x y := Graph.Rep.hom_ext fun i =>
    (i.tensor f).map_id (i.there.obj x) (i.there.obj y)
  map_comp u v s t := Graph.Rep.hom_ext fun i =>
    (i.tensor f).map_comp (i.there.map u) (i.there.map v) (i.there.map s) (i.there.map t)
  map_add₁ u v s := Graph.Rep.hom_ext fun i =>
    (i.tensor f).map_add₁ (i.there.map u) (i.there.map v) (i.there.map s)
  map_add₂ u v s := Graph.Rep.hom_ext fun i =>
    (i.tensor f).map_add₂ (i.there.map u) (i.there.map v) (i.there.map s)

def column (x : N.Gallery R A) :
    Beam (N.grid R B) (N.grid R C) where
  vertex i := (i.tensor f).left (i.there.obj x)
  edge e _ _ k := (e.tgt.tensor f).map (unpack x e) k
  square e _ _ _ _ _ _ _ _ h :=
    tensor_square f e _ _ _ _ _ _ _ _ (natural (𝟙 x) e) h

lemma column_send (x : N.Gallery R A) :
    (column f x).send = (tensor f).left x := rfl


abbrev Pt.grow (h : Under A C) (i : N.Pt) : i.hall R A ⥤ i.hall R C :=
  Seen.grow id (h.here i)

def growBeam (h : Under A C) :
    Beam (N.grid R A) (N.grid R C) where
  vertex i := i.grow h
  edge e _ _ k := (e.tgt.grow h).map k
  square e _ _ _ _ v w k l hk :=
    ((e.tgt.grow h).map_comp (e.gate.map v) l).symm.trans
      ((congrArg (e.tgt.grow h).map hk).trans ((e.tgt.grow h).map_comp k w))

abbrev grow (h : Under A C) : N.Gallery R A ⥤ N.Gallery R C :=
  (growBeam h).send

lemma iso_cancel {C : Type*} [Category* C] {a b x y : C}
    (s : a ≅ b) (t : x ≅ y) (u : a ⟶ x) (v : b ⟶ y)
    (h : s.hom ≫ v = u ≫ t.hom) :
    s.inv ≫ u = v ≫ t.inv := by
  rw [← cancel_epi s.hom, s.hom_inv_id_assoc,
    ← Category.assoc,h,Category.assoc,t.hom_inv_id, Category.comp_id]

def wrapIso {x y : N.Gallery R A}
    (s : ∀ i : N.Pt, i.there.obj x ≅ i.there.obj y)
    (h : ∀ e : N.Link,
      e.gate.map (s e.src).hom ≫ unpack y e = unpack x e ≫ (s e.tgt).hom) :
    x ≅ y where
  hom := wrap (fun i => (s i).hom) h
  inv := wrap (fun i => (s i).inv) fun e =>
    iso_cancel (e.gate.mapIso (s e.src)) (s e.tgt) _ _ (h e)
  hom_inv_id := Graph.Rep.hom_ext fun i => (s i).hom_inv_id
  inv_hom_id := Graph.Rep.hom_ext fun i => (s i).inv_hom_id


variable {I' J' K' : Type} {D : Walls α I'} {E : Walls α J'} {G : Walls α K'}
variable (ab : Fork A B D) (bc : Fork B C E)
  (dc : Fork D C G) (ae : Fork A E G)

abbrev Pt.assoc (i : N.Pt) :=
  Seen.assoc (R:=R) (b:=i.full) (ab.here i) (bc.here i) (dc.here i) (ae.here i)

def assoc :
    (tensor (N:=N) (R:=R) ab).Assoc (tensor bc) (tensor dc) (tensor ae) where
  app x y z := wrapIso (fun i => (i.assoc ab bc dc ae).app
    (i.there.obj x) (i.there.obj y) (i.there.obj z))
    fun e => ((e.tgt.assoc ab bc dc ae).naturality
      (unpack x e) (unpack y e) (unpack z e)).symm
  naturality u v w := Graph.Rep.hom_ext fun i =>
    (i.assoc ab bc dc ae).naturality (i.there.map u) (i.there.map v) (i.there.map w)

abbrev unit (N : Net b) (R : Realization) [R.World] (A : Walls α I) :
    N.Gallery R A :=
  steady.obj (Seen.unit R b.bump A)

include f in
theorem Fork.under : Under B C :=
  fun i => (f i).right

abbrev Pt.lunit (i : N.Pt) :=
  Seen.lunit (R:=R) (b:=i.full) (f.here i)

def lunit :
    (tensor f).left (unit N R A) ≅ grow f.under :=
  NatIso.ofComponents
    (fun y => wrapIso (fun i => (i.lunit f).app (i.there.obj y)) fun e =>
      ((e.tgt.lunit f).hom.naturality (unpack y e)).symm)
    (fun v => Graph.Rep.hom_ext fun i => (i.lunit f).hom.naturality (i.there.map v))

end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
