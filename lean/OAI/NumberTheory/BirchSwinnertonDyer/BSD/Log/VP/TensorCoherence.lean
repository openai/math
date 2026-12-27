module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Coherence maps for virtual projectives

External associators, braidings, and left and right unitors. These all
lift the maps for raw Kronecker products. Their behavior on vectors
suffices for coherence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log.VP
variable {I : Type} {R : Type*} [Ring R] {L : Plot R} {b : Budget I}
  {S T U : I → Subring R}

theorem exists_iso_isConcrete (X : VP L b S) :
    ∃ Y, Nonempty (Y ≅ X) ∧ Y.IsConcrete := by
  let t := L.trivialization b S
  exact ⟨_,⟨t.forget.objObjPreimageIso X⟩,t.isConcrete _⟩

section Relabel

variable {X Y X' Y' : VP L b S}

/-- A family of supported raw relabelings. -/
abbrev Watches (X Y : VP L b S) :=
  ∀ i, Proj.Relabel (X.overObj i) (Y.overObj i)

/-- Good in both directions. -/
structure Tidy (s : Watches X Y) : Prop where
  hom : Good X Y (fun i => (s i).hom.raw)
  inv : Good Y X (fun i => (s i).iso.inv.raw)

theorem tidy_concrete (hx : X.IsConcrete) (hy : Y.IsConcrete)
    (s : Watches X Y) : Tidy s where
  hom := (good_iff_concrete hx hy _).mpr <|
    Plot.Good.test hy.good.row hx.good.row fun r y x =>
      hy.good.entry_reindex r .rfl y (fun j => (s (r j)).e () (x j))
  inv := (good_iff_concrete hy hx _).mpr <|
    Plot.Good.test hx.good.row hy.good.row fun r x y =>
      hx.good.entry_reindex r .rfl x (fun j => ((s (r j)).e ()).symm (y j))

variable {s : Watches X Y}

def Tidy.iso (h : Tidy s) : X ≅ Y where
  hom := ⟨_,fun i => (s i).hom.raw_over,h.hom⟩
  inv := ⟨_,fun i => (s i).iso.inv.raw_over,h.inv⟩
  hom_inv_id := Hom.ext fun i => congrArg Proj.Hom.raw (s i).iso.hom_inv_id
  inv_hom_id := Hom.ext fun i => congrArg Proj.Hom.raw (s i).iso.inv_hom_id

theorem tidy_of_iso (f : X ≅ Y)
    (eq : ∀ i, (evalOver i).mapIso f = (s i).iso) : Tidy s := by
  have p : (fun i => (s i).hom.raw) = f.hom.raw :=
    funext fun i => congrArg (fun e => e.hom.raw) (eq i).symm
  have q : (fun i => (s i).iso.inv.raw) = f.inv.raw :=
    funext fun i => congrArg (fun e => e.inv.raw) (eq i).symm
  exact ⟨p.symm ▸ f.hom.good,q.symm ▸ f.inv.good⟩

theorem Tidy.eval_iso (h : Tidy s) (i) : (evalOver i).mapIso h.iso = (s i).iso := rfl

theorem Tidy.transport (h : Tidy s) (f : X ≅ X') (g : Y ≅ Y')
    {s' : Watches X' Y'} (eq : ∀ i,
      (evalOver i).map f.hom ≫ (s' i).hom = (s i).hom ≫ (evalOver i).map g.hom) :
    Tidy s' := by
  refine tidy_of_iso (f.symm ≪≫ h.iso ≪≫ g) fun i => Iso.ext ?_
  rw [Functor.mapIso_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.map_comp, Functor.map_comp, ← cancel_epi ((evalOver i).map f.hom),
    ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact (eq i).symm

end Relabel

theorem IsConcrete.enlarge {X : VP L b S} (hx : X.IsConcrete) (le : ∀ i, S i ≤ T i) :
    ((VP.enlarge le).obj X).IsConcrete := hx

attribute [local instance_reducible] SharedCat.BiAdd.flip

section Unit
variable (h : ∀ i, Cross (S i) (T i) (U i))

def runitW (X : VP L b S) :
    Watches ((tensor h).obj X (vunit _)) ((enlarge (fun i => (h i).left)).obj X) :=
  fun i => (h i).kron.runit (RawOver.enlargeReindex (h i).left) (X.overObj i)

theorem tidy_runit (X : VP L b S) : Tidy (runitW h X) := by
  obtain ⟨Y,⟨f⟩,hy⟩ := X.exists_iso_isConcrete
  have t := tidy_concrete (hy.tensor h unit_isConcrete) (hy.enlarge _) (runitW h Y)
  exact t.transport (((tensor h).right (vunit _)).mapIso f) ((enlarge _).mapIso f)
    (fun i => (h i).kron.runit_natural (RawOver.enlargeReindex (h i).left)
      ((evalOver i).map f.hom))

def runit :
    ((tensor (L := L) (b := b) h).right (vunit _)) ≅ enlarge (fun i => (h i).left) :=
  NatIso.ofComponents (fun X => (tidy_runit h X).iso)
    (fun f => Hom.ext fun i => congrArg Proj.Hom.raw
      ((h i).kron.runit_natural (RawOver.enlargeReindex (h i).left) ((evalOver i).map f)))

theorem runit_eval (X : VP L b S) (i) :
    (evalOver i).mapIso ((runit h).app X) =
      ((h i).kron.runit (RawOver.enlargeReindex (h i).left) (X.overObj i)).iso := rfl

theorem vec_runit {X : VP L b S} (v : Vec X) :
    (Vec.prod (tensor h) v Vec.one).ap ((runit h).app X).hom =
      Vec.push (enlarge (fun i => (h i).left)) v :=
  Vec.ext (Hom.ext fun i => congrArg (fun w => w.hom.raw)
    ((h i).kron.vec_runit (RawOver.enlargeReindex (h i).left) (Vec.push (evalOver i) v)))

def lunitW (X : VP L b T) :
    Watches ((tensor h).obj (vunit _) X) ((enlarge (fun i => (h i).right)).obj X) :=
  fun i => (h i).kron.lunit (RawOver.enlargeReindex (h i).right) (X.overObj i)

theorem tidy_lunit (X : VP L b T) : Tidy (lunitW h X) := by
  obtain ⟨Y,⟨f⟩,hy⟩ := X.exists_iso_isConcrete
  have t := tidy_concrete (unit_isConcrete.tensor h hy) (hy.enlarge _) (lunitW h Y)
  exact t.transport (((tensor h).left (vunit _)).mapIso f) ((enlarge _).mapIso f)
    (fun i => (h i).kron.lunit_natural (RawOver.enlargeReindex (h i).right)
      ((evalOver i).map f.hom))

def lunit :
    ((tensor (L := L) (b := b) h).left (vunit _)) ≅ enlarge (fun i => (h i).right) :=
  NatIso.ofComponents (fun X => (tidy_lunit h X).iso)
    (fun f => Hom.ext fun i => congrArg Proj.Hom.raw
      ((h i).kron.lunit_natural (RawOver.enlargeReindex (h i).right) ((evalOver i).map f)))

theorem lunit_eval (X : VP L b T) (i) :
    (evalOver i).mapIso ((lunit h).app X) =
      ((h i).kron.lunit (RawOver.enlargeReindex (h i).right) (X.overObj i)).iso := rfl

theorem vec_lunit {X : VP L b T} (v : Vec X) :
    (Vec.prod (tensor h) Vec.one v).ap ((lunit h).app X).hom =
      Vec.push (enlarge (fun i => (h i).right)) v :=
  Vec.ext (Hom.ext fun i => congrArg (fun w => w.hom.raw)
    ((h i).kron.vec_lunit (RawOver.enlargeReindex (h i).right) (Vec.push (evalOver i) v)))

end Unit

section Braid
variable (h : ∀ i, Cross (S i) (T i) (U i)) (k : ∀ i, Cross (T i) (S i) (U i))
  (X X' : VP L b S) (Y Y' : VP L b T)

def braidW : Watches ((tensor h).obj X Y) ((tensor k).obj Y X) :=
  fun i => (h i).kron.braid (k i).kron (X.overObj i) (Y.overObj i)

theorem tidy_braid : Tidy (braidW h k X Y) := by
  obtain ⟨A,⟨f⟩,ha⟩ := X.exists_iso_isConcrete
  obtain ⟨B,⟨g⟩,hb⟩ := Y.exists_iso_isConcrete
  have t := tidy_concrete (ha.tensor h hb) (hb.tensor k ha) (braidW h k A B)
  exact t.transport ((tensor h).iso f g) ((tensor k).iso g f)
    (fun i => (h i).kron.braid_natural (k i).kron ((evalOver i).map f.hom) ((evalOver i).map g.hom))

def braid : (tensor h).obj X Y ≅ (tensor k).obj Y X :=
  (tidy_braid h k X Y).iso

theorem braid_eval (i) :
    (evalOver i).mapIso (braid h k X Y) =
      ((h i).kron.braid (k i).kron (X.overObj i) (Y.overObj i)).iso := rfl

variable {X X' Y Y'}

@[reassoc]
theorem braid_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensor h).map f g ≫ (braid h k X' Y').hom =
    (braid h k X Y).hom ≫ (tensor k).map g f :=
  Hom.ext fun i => congrArg Proj.Hom.raw
    ((h i).kron.braid_natural (k i).kron ((evalOver i).map f) ((evalOver i).map g))

theorem vec_braid (v : Vec X) (w : Vec Y) :
    (Vec.prod (tensor h) v w).ap (braid h k X Y).hom =
      Vec.prod (tensor k) w v :=
  Vec.ext (Hom.ext fun i => congrArg (fun z => z.hom.raw)
    ((h i).kron.vec_braid (k i).kron (Vec.push (evalOver i) v) (Vec.push (evalOver i) w)))

def swap : (tensor (L := L) (b := b) h).Compare (tensor k).flip (𝟭 _) (𝟭 _) (𝟭 _) where
  app X Y := braid k h Y X
  naturality f g := braid_naturality k h g f

end Braid

section Assoc
variable {P Q V : I → Subring R}
  (h : ∀ i, Cross (S i) (T i) (P i))
  (k : ∀ i, Cross (T i) (U i) (Q i))
  (m : ∀ i, Cross (P i) (U i) (V i))
  (n : ∀ i, Cross (S i) (Q i) (V i))
  (X : VP L b S) (Y : VP L b T) (Z : VP L b U)

def assocW :
    Watches ((tensor m).obj ((tensor h).obj X Y) Z)
      ((tensor n).obj X ((tensor k).obj Y Z)) :=
  fun i => (h i).kron.assoc (m i).kron (k i).kron (n i).kron
    (X.overObj i) (Y.overObj i) (Z.overObj i)

theorem tidy_assoc : Tidy (assocW h k m n X Y Z) := by
  obtain ⟨A,⟨f⟩,ha⟩ := X.exists_iso_isConcrete
  obtain ⟨B,⟨g⟩,hb⟩ := Y.exists_iso_isConcrete
  obtain ⟨C,⟨r⟩,hc⟩ := Z.exists_iso_isConcrete
  have t := tidy_concrete ((ha.tensor h hb).tensor m hc)
    (ha.tensor n (hb.tensor k hc)) (assocW h k m n A B C)
  exact t.transport ((tensor m).iso ((tensor h).iso f g) r)
    ((tensor n).iso f ((tensor k).iso g r))
    (fun i => (h i).kron.assoc_natural (m i).kron (k i).kron (n i).kron
      ((evalOver i).map f.hom) ((evalOver i).map g.hom) ((evalOver i).map r.hom))

def assoc :
    (tensor (L := L) (b := b) h).Assoc (tensor k) (tensor m) (tensor n) where
  app X Y Z := (tidy_assoc h k m n X Y Z).iso
  naturality f g r := Hom.ext fun i => congrArg Proj.Hom.raw
    ((h i).kron.assoc_natural (m i).kron (k i).kron (n i).kron
      ((evalOver i).map f) ((evalOver i).map g) ((evalOver i).map r))

theorem assoc_eval (i) :
    (evalOver i).mapIso ((assoc h k m n).app X Y Z) =
      ((h i).kron.assoc (m i).kron (k i).kron (n i).kron
        (X.overObj i) (Y.overObj i) (Z.overObj i)).iso := rfl

variable {X Y Z} in
theorem vec_assoc (u : Vec X) (v : Vec Y) (w : Vec Z) :
    (Vec.prod (tensor m) (Vec.prod (tensor h) u v) w).ap ((assoc h k m n).app X Y Z).hom =
      Vec.prod (tensor n) u (Vec.prod (tensor k) v w) :=
  Vec.ext (Hom.ext fun i => congrArg (fun z => z.hom.raw)
    ((h i).kron.vec_assoc (m i).kron (k i).kron (n i).kron
      (Vec.push (evalOver i) u) (Vec.push (evalOver i) v) (Vec.push (evalOver i) w)))

end Assoc
end BSD.Log.VP

end OAI.NumberTheory.BirchSwinnertonDyer
