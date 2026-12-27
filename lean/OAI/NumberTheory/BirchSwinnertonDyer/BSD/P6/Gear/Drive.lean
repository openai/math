module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Going
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.GearBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixStatic

/-!
# Forward frames

Assume a short positive sample diagram has forward arrows.
Then a gear with forward legs has a forward differential.
Consequently we have frames after cutting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Preadditive
open BSD.SharedCat BSD.P3.Vol BSD.P3.Stars

namespace BSD.P6.Gear

variable {C D : Type*} [Category* C] [Preadditive C]
  [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
  {W : C} {I : Type*} {b : PBase W I}

section

variable {J : Type*} [Category* J]

def Drive (X : J ⥤ PCat b) : Prop :=
  ∀ ⦃i j⦄ (f : i ⟶ j), Forward (X.map f)

namespace Drive

variable {X Y : J ⥤ PCat b} (x : Drive X)

@[instance_reducible]
def lift : J ⥤ FCat b where
  obj i := .of (X.obj i)
  map f := ⟨_, x f⟩
  map_id _ := FCat.Hom.ext (X.map_id _)
  map_comp _ _ := FCat.Hom.ext (X.map_comp ..)

include x

lemma change (e : X ≅ Y) (p : ∀ i, Forward (e.hom.app i)) (q : ∀ i, Forward (e.inv.app i)) :
    Drive Y := by
  intro _ _ f
  erw [← Iso.inv_hom_id_assoc (e.app _) (Y.map f), ← e.hom.naturality]
  exact (q _).comp ((x f).comp (p _))

lemma map {I' : Type*} {b' : PBase W I'} (F : PCat b ⥤ PCat b') [PreservesForward F] :
    Drive (X ⋙ F) := fun _ _ f => (x f).map F

end Drive
end


section

variable {J : Type} [Finite J] [Preorder J] {c : Cell J}
  {X Y : J ⥤ PCat b} {K : CochainComplex (PCat b) ℤ}

/-- Driven: forward legs and faces. -/
structure Driven (a : c.Frame X K) : Prop where
  drive : Drive X
  π (n i) : Forward (a.π n i)
  ι (n i) : Forward (a.ι n i)

/-- Static legs (only needed for selecting hard actions). -/
structure FixedLegs (a : c.Frame X K) : Prop where
  π (n i) : (a.π n i).Static
  ι (n i) : (a.ι n i).Static

namespace Driven

variable {a : c.Frame X K} (x : Driven a)

include x

lemma change (e : X ≅ Y) (p : ∀ i, Forward (e.hom.app i)) (q : ∀ i, Forward (e.inv.app i)) :
    Driven (a.change e) :=
  ⟨x.drive.change e p q,fun n i => (x.π n i).comp (p _),fun _ _ => (q _).comp (x.ι ..)⟩

lemma map {I' : Type*} {b' : PBase W I'} (F : PCat b ⥤ PCat b') [PreservesForward F] [F.Additive] :
    Driven (a.map F) :=
  ⟨x.drive.map F,fun _ _ => (x.π ..).map F,fun _ _ => (x.ι ..).map F⟩


lemma into {n A} {f : A ⟶ K.X n} (h : ∀ i, Forward (f ≫ a.π n i)) :
    Forward f := by
  let := Fintype.ofFinite J
  rw [← Category.comp_id f, ← a.total, comp_sum]
  exact Forward.sum (fun i _ => by rw [← Category.assoc]; exact (h i).comp (x.ι ..))

lemma out {n A} {f : K.X n ⟶ A} (h : ∀ i, c.deg i = n → Forward (a.ι n i ≫ f)) :
    Forward f := by
  let := Fintype.ofFinite J
  rw [← Category.id_comp f, ← a.total, sum_comp]
  refine Forward.sum (fun i _ => ?_)
  rw [Category.assoc]
  by_cases hi : c.deg i = n
  · exact (x.π ..).comp (h i hi)
  · rw [a.π_zero hi,zero_comp]; exact Forward.zero

lemma going : Going K := by
  intro n n'
  by_cases r : (ComplexShape.up ℤ).Rel n n'
  · obtain rfl : n + 1 = n' := r
    refine x.out (fun i hi => x.into (fun j => ?_))
    rw [Category.assoc,a.matrix _ _ _ hi,Cell.edge]
    split
    · rw [← Int.cast_smul_eq_zsmul ℝ]
      exact (x.drive _).smul _
    · exact Forward.zero
  · rw [K.shape n n' r]
    exact Forward.zero

lemma quick : a.Quick :=
  ⟨fun _ _ => (x.π ..).del,fun _ _ => (x.ι ..).del⟩


def lift : c.Frame x.drive.lift x.going.lift where
  π n i := ⟨_, x.π n i⟩
  ι n i := ⟨_, x.ι n i⟩
  π_zero h := FCat.Hom.ext (a.π_zero h)
  ι_zero h := FCat.Hom.ext (a.ι_zero h)
  ι_π h := FCat.Hom.ext (a.ι_π h)
  ι_π_ne n _ _ ne := FCat.Hom.ext (a.ι_π_ne n ne)
  total n := by
    apply FCat.Hom.ext; rw [FCat.hom_sum]; exact a.total n
  matrix n i j hi := by
    apply FCat.Hom.ext
    change a.ι n i ≫ K.d n (n+1) ≫ a.π (n+1) j = (FCat.forget b).map _
    erw [a.matrix n i j hi,Cell.edge,Cell.edge]
    split_ifs
    · erw [(FCat.forget b).map_zsmul]; rfl
    · rfl

variable [Category* D] [Preadditive D] (F : FCat b ⥤ D) [F.Additive]

def cut : c.Frame (x.drive.lift ⋙ F) (x.going.cut F) :=
  x.lift.map F

lemma cut_π (n i) : (x.cut F).π n i = F.map ((x.lift).π n i) := rfl
lemma cut_ι (n i) : (x.cut F).ι n i = F.map ((x.lift).ι n i) := rfl

end Driven


def hubSums (c : Cell J) (X : J ⥤ PCat b) : c.Sums X where
  app _ := PCat.sum _

abbrev hub (c : Cell J) (X : J ⥤ PCat b) := (hubSums c X).complex

def hubFrame (c : Cell J) (X : J ⥤ PCat b) : c.Frame X (hub c X) :=
  (hubSums c X).frame

lemma Drive.hubDriven (c : Cell J) (x : Drive X) : Driven (hubFrame c X) where
  drive := x
  π n i := by
    unfold hubFrame
    erw [Cell.Sums.frame_π,Cell.Sums.π]; split
    · exact PCat.forward_sum_π ..
    · exact Forward.zero
  ι n i := by
    unfold hubFrame
    erw [Cell.Sums.frame_ι,Cell.Sums.ι]; split
    · exact PCat.forward_sum_ι ..
    · exact Forward.zero

lemma hub_fixed (c : Cell J) (X : J ⥤ PCat b) : FixedLegs (hubFrame c X) where
  π n i := by
    unfold hubFrame
    erw [Cell.Sums.frame_π,Cell.Sums.π]; split
    · rfl
    · exact PCat.static_zero
  ι n i := by
    unfold hubFrame
    erw [Cell.Sums.frame_ι,Cell.Sums.ι]; split
    · rfl
    · exact PCat.static_zero


lemma sigma_thin {T : Type} [Finite T] {U : T → RList} (h : ∀ i, (U i).Thin) :
    (RList.sigma U).Thin := by
  classical
  let := Fintype.ofFinite T
  choose c hc using h
  refine ⟨∑ i, c i,fun n => ?_⟩
  let S (i) : Set (RList.sigma U) := Sigma.mk i '' {j | (U i).d j = n}
  have : ({j | (RList.sigma U).d j = n}) = ⋃ i ∈ Finset.univ, S i := by
    ext ⟨i,j⟩
    simp only [_root_.Set.mem_ofPred_eq,Set.mem_iUnion, Finset.mem_univ]
    exact ⟨fun k => ⟨i,trivial,j,k,rfl⟩, by rintro ⟨i,-,j,k,e⟩; cases e; exact k⟩
  rw [this]
  generalize (Finset.univ : Finset T) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi]
    refine (Set.ncard_union_le ..).trans (Nat.add_le_add ?_ ih)
    exact (Set.ncard_image_of_injective _ sigma_mk_injective).trans_le (hc i _)

lemma hub_thin (c : Cell J) (p : I) (h : ∀ i, ((X.obj i).l p).Thin) (n) :
    (((hub c X).X n).l p).Thin :=
  sigma_thin (fun _ => h _)

end


section

variable {S G : Type} [LinearOrder S] [Group G] {u : Aster S G → Prop}
  {X : Subtype u ⥤ PCat b} {A B : Sample u} {K L : CochainComplex (PCat b) ℤ}
  {a : Gear X A K} {l : Gear X B L}

namespace Move

variable {v : Aster S G → Prop} {h : u ≤ v}
  {I' : Type*} {b' : PBase W I'}
  {Y : Subtype v ⥤ PCat b'} {F : PCat b ⥤ PCat b'}

structure Flows (m : Move h F X Y) : Prop where
  hom (i) : Forward (m.iso.hom.app i)
  inv (i) : Forward (m.iso.inv.app i)

lemma Flows.push {m : Move h F X Y} [F.Additive] [PreservesForward F]
    (z : m.Flows) (x : Driven a) : Driven (m.push a) :=
  (x.map F).change (m.faces A) (fun _ => z.hom _) (fun _ => z.inv _)

end Move

abbrev resEdge (s : A ⟶ B) (i : FaceIx B.block) :=
  homOfLE ((Sample.arrow s.le).le i)

def Rolls (X : Subtype u ⥤ PCat b) (s : A ⟶ B) : Prop :=
  ∀ i, Forward (X.map (resEdge s i))


namespace Rolls

variable {s : A ⟶ B} (r : Rolls X s) (x : Driven a) (y : Driven l)

attribute [local instance] HasFastSums.hasFiniteBiproducts

include r x y in
lemma forward_res (n) : Forward ((a.res l s).f n) :=
  y.into (fun i => by erw [res_π]; exact (x.π ..).comp (r i))

def lift : x.going.lift ⟶ y.going.lift :=
  x.going.liftHom y.going (a.res l s) (r.forward_res x y)

@[reassoc]
lemma lift_π (n i) :
    (r.lift x y).f n ≫ y.lift.π n i =
      x.lift.π n (liftFace (Sample.arrow s.le).sub i) ≫ ⟨X.map (resEdge s i),r i⟩ :=
  FCat.Hom.ext (res_π ..)

variable [Category* D] [Preadditive D] (F : FCat b ⥤ D) [F.Additive]

def cut : x.going.cut F ⟶ y.going.cut F :=
  x.going.cutHom y.going F (a.res l s) (r.forward_res x y)

abbrev leg (i : FaceIx B.block) :
    x.drive.lift.obj (liftFace (Sample.arrow s.le).sub i) ⟶ y.drive.lift.obj i :=
  ⟨_,r i⟩

@[reassoc]
lemma cut_π (n i) :
    (r.cut x y F).f n ≫ (y.cut F).π n i =
      (x.cut F).π n (liftFace (Sample.arrow s.le).sub i) ≫ F.map (r.leg x y i) := by
  change F.map ((r.lift x y).f n) ≫ F.map (y.lift.π n i) = _
  erw [← F.map_comp,lift_π,F.map_comp]
  rfl

end Rolls
end
end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
