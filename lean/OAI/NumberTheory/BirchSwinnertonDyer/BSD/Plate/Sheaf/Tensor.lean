module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Tensor
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Tensor product of sheaves

The stalks are forced; pure tensors locally generate. For separation we define a
map from the proposed stalk to germs of families using the tensor universal
property.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B C : Sheaf X} {f : CMap Y X}
  [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)]
  [A.Linear K] [B.Linear K]

namespace Tensor

variable (K A B)

abbrev T (z : X) := DG.tensor K (A.stalk z) (B.stalk z)

abbrev pureT (s : ∀ x, A.stalk x) (t : ∀ x, B.stalk x) (z : X) : T K A B z :=
  DG.tmul K _ _ (s z) (t z)

inductive GoodTensor (x : X) : (∀ z, T K A B z) → Prop
  | tmul {s t} : A.Good x s → B.Good x t → GoodTensor x (pureT K A B s t)
  | add {u v} : GoodTensor x u → GoodTensor x v → GoodTensor x (u + v)
  | congr {u v} : GoodTensor x u → (∀ᶠ z in 𝓝 x, u z = v z) → GoodTensor x v

variable {K A B} {u : ∀ z, T K A B z}

theorem good_neg (hu : GoodTensor K A B x u) : GoodTensor K A B x (-u) := by
  induction hu with
  | tmul hs ht =>
    have := GoodTensor.tmul (K:=K) hs.neg ht
    exact this.congr (.of_forall fun z => by simp [pureT])
  | add _ _ h h' => rw [neg_add]; exact h.add h'
  | congr _ e h => exact h.congr (e.mono fun _ => congrArg Neg.neg)

theorem good_d (hu : GoodTensor K A B x u) :
    GoodTensor K A B x (fun z => (T K A B z).d (u z)) := by
  induction hu with
  | @tmul s t hs ht =>
    refine ((GoodTensor.tmul hs.d ht).add (.tmul hs.odd ht.d)).congr ?_
    exact .of_forall fun z => ((DG.tmul K _ _).d_apply (s z) (t z)).symm
  | add _ _ h h' =>
    simp only [Pi.add_apply,map_add]
    exact h.add h'
  | congr _ e h => exact h.congr (e.mono fun z => congrArg (T K A B z).d)

theorem good_part (hu : GoodTensor K A B x u) (i) :
    GoodTensor K A B x (fun z => (T K A B z).part i (u z)) := by
  induction hu with
  | @tmul s t hs ht =>
    refine hs.of_deg (fun s => GoodTensor K A B x
      (fun z => (T K A B z).part i (pureT K A B s t z))) ?_ ?_ ?_
    · exact fun _ _ _ e h => h.congr (e.mono fun _ he => by simp only [pureT,he])
    · intro _ _ _ _ h h'
      simp only [pureT,Pi.add_apply,map_add,AddMonoidHom.add_apply]
      exact h.add h'
    · intro j s hs ds
      refine (GoodTensor.tmul hs (ht.part (i-j))).congr ?_
      exact .of_forall fun z => (DG.Pair.part_left _ (ds z) _ _).symm
  | add _ _ h h' =>
    simp only [Pi.add_apply,map_add]
    exact h.add h'
  | congr _ e h => exact h.congr (e.mono fun z => congrArg ((T K A B z).part i))

theorem separated (hu : GoodTensor K A B x u) (e : u x = 0) :
    ∀ᶠ z in 𝓝 x, u z = 0 := by
  let N : AddSubgroup (∀ z, T K A B z) :=
    { carrier := { v | ∀ᶠ z in 𝓝 x, v z = 0 }
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := fun h k => (Eventually.and h k).mono fun _ hh => by
        simp [hh.1, hh.2]
      neg_mem' := fun h => Eventually.mono h fun _ hh => by simp [hh] }
  let q := QuotientAddGroup.mk' N
  have eq (v w) : q v = q w ↔ ∀ᶠ z in 𝓝 x, v z = w z := by
    refine QuotientAddGroup.eq.trans (eventually_congr (.of_forall fun z => ?_))
    exact neg_add_eq_zero
  choose s hs sx using fun (a : A.stalk x) => A.realize a
  choose t ht tx using fun (b : B.stalk x) => B.realize b
  let f (a b) := q (pureT K A B (s a) (t b))
  have rep {v w} (hv : A.Good x v) (hw : B.Good x w) :
      f (v x) (w x) = q (pureT K A B v w) := by
    apply (eq _ _).mpr
    filter_upwards [(hs (v x)).eq hv (sx _), (ht (w x)).eq hw (tx _)]
      with z h k using by simp [pureT,h,k]
  have rep' {a b v w} (hv : A.Good x v) (hw : B.Good x w) (ha : v x = a) (hb : w x = b) :
      f a b = q (pureT K A B v w) := by rw [← ha,← hb]; exact rep hv hw
  let p := biHom f
    (fun a a' b => by
      rw [rep' ((hs a).add (hs a')) (ht b) (a:=a+a') (by simp [sx]) (tx b)]
      unfold f; rw [← map_add]
      congr 1; funext; simp [pureT])
    (fun a b b' => by
      rw [rep' (hs a) ((ht b).add (ht b')) (sx a) (b:=b+b') (by simp [tx])]
      unfold f; rw [← map_add]
      congr 1; funext; simp [pureT])
  let g : T K A B x →+ _ := TensorProduct.liftAddHom p (fun r a b => by
    change f (r • a) b = f a (r • b)
    rw [rep' ((hs a).smul r) (ht b) (a:=r • a) (by simp [sx]) (tx b),
      rep' (hs a) ((ht b).smul r) (sx a) (b:=r • b) (by simp [tx])]
    congr 1
    funext z
    exact (DG.tmul_bilinear ..).balanced r _ _)
  have hg (a b) : g (DG.tmul K _ _ a b) = p a b := TensorProduct.liftAddHom_tmul ..
  have key : g (u x) = q u := by
    clear e
    induction hu with
    | tmul h k =>
      unfold pureT; rw [hg]; exact rep h k
    | add _ _ h h' => rw [Pi.add_apply, map_add, map_add, h, h']
    | congr _ e h => rw [← e.self_of_nhds,h]; exact (eq _ _).mpr e
  apply (eq u 0).mp
  rw [← key,e,map_zero,map_zero]

end Tensor

open Tensor

variable (K A B) in
@[instance_reducible]
def tensor : Sheaf X where
  stalk := T K A B
  Good := GoodTensor K A B
  good_congr := GoodTensor.congr
  good_eventually h := by
    induction h with
    | tmul h k =>
      exact (h.eventually.and k.eventually).mono fun _ hb => .tmul hb.1 hb.2
    | add _ _ h h' =>
      exact (h.and h').mono fun _ hb => .add hb.1 hb.2
    | congr _ e h =>
      exact (h.and (eventually_eventually_nhds.mpr e)).mono fun _ hb => .congr hb.1 hb.2
  good_zero x := (GoodTensor.tmul (A.good_zero x) (B.good_zero x)).congr
    (.of_forall fun _ => by simp [pureT])
  good_add := GoodTensor.add
  good_neg := Tensor.good_neg
  good_d := Tensor.good_d
  good_part := Tensor.good_part
  separated := Tensor.separated
  realize z := by
    induction z using DG.tensor.induction with
    | tmul a b =>
      obtain ⟨s,hs,rfl⟩ := A.realize a
      obtain ⟨t,ht,rfl⟩ := B.realize b
      exact ⟨_,.tmul hs ht,rfl⟩
    | add _ _ h h' =>
      obtain ⟨u,hu,rfl⟩ := h
      obtain ⟨v,hv,rfl⟩ := h'
      exact ⟨_,hu.add hv,rfl⟩
  bdd := by
    obtain ⟨i,hi⟩ := A.exists_ge
    obtain ⟨j,hj⟩ := B.exists_ge
    exact ⟨_, fun x => (hi x).tensor K (hj x)⟩

variable (K A B) in
def tmul : A.Pair B (tensor K A B) where
  at_ _ := DG.tmul K _ _
  good' := GoodTensor.tmul

variable (K A B) in
theorem tmul_apply (z) : tmul K A B z = DG.tmul K (A.stalk z) (B.stalk z) := rfl

variable (K) in
theorem GE.tensor (ha : A.GE i) (hb : B.GE j) : (tensor K A B).GE (i+j) :=
  fun x => (ha x).tensor K (hb x)

variable (K) in
theorem LE.tensor (ha : A.LE i) (hb : B.LE j) : (tensor K A B).LE (i+j) :=
  fun x => (ha x).tensor K (hb x)

namespace tensor

@[elab_as_elim]
theorem induction {P : (tensor K A B).stalk x → Prop} (z)
    (tmul : ∀ a b, P (tmul K A B x a b))
    (add : ∀ z z', P z → P z' → P (z+z')) : P z :=
  DG.tensor.induction z tmul add

theorem good_induction (P : (∀ z, (tensor K A B).stalk z) → Prop)
    (tmul : ∀ s t, A.Good x s → B.Good x t → P (fun z => tmul K A B z (s z) (t z)))
    (add : ∀ u v, P u → P v → P (u+v))
    (congr : ∀ u v, P u → (∀ᶠ z in 𝓝 x, u z = v z) → P v)
    {u} (hu : (tensor K A B).Good x u) : P u := by
  induction hu with
  | tmul h k => exact tmul _ _ h k
  | add _ _ h h' => exact add _ _ h h'
  | congr _ e h => exact congr _ _ h e

variable {D : Sheaf Y}

/-- Test good behavior of a map on pure tensors. -/
theorem goodMap (v : ∀ y, ((tensor K A B).stalk (f y)).Hom (D.stalk y) i) {y}
    (h : ∀ s t, A.Good (f y) s → B.Good (f y) t →
      D.Good y (fun z => v z (tmul K A B (f z) (s (f z)) (t (f z)))))
    {u} (hu : (tensor K A B).Good (f y) u) :
    D.Good y (fun z => v z (u (f z))) := by
  refine good_induction (fun u => D.Good y (fun z => v z (u (f z)))) h ?_ ?_ hu
  · intro _ _ h h'
    simp only [Pi.add_apply,map_add]
    exact h.add h'
  · exact fun _ _ h e => h.congr <| ((f.tendsto y).eventually e).mono fun z => congrArg (v z)

theorem map_ext {u v : (tensor K A B).Map f D i}
    (h : ∀ y a b, u y (tmul K A B (f y) a b) = v y (tmul K A B (f y) a b)) : u = v :=
  Map.ext fun y => DG.tensor.hom_ext (h y)

end tensor

section

variable [∀ x, Module L (A.stalk x)] [∀ x, SMulCommClass K L (A.stalk x)]

instance (priority := 900) : Module L ((tensor K A B).stalk x) :=
  (inferInstance : Module L (DG.tensor K (A.stalk x) (B.stalk x)))

variable (K A B) in
theorem smul_tmul (z) (s : L) (a b) : tmul K A B z (s • a) b = s • tmul K A B z a b :=
  DG.smul_tmul K _ _ _ _ _

instance (priority := 900) [A.Linear L] : (tensor K A B).Linear L where
  stalk x := (inferInstance : (DG.tensor K (A.stalk x) (B.stalk x)).Linear L)
  smul {x} _ h s := by
    refine tensor.good_induction (fun u => (tensor K A B).Good x (s • u)) ?_ ?_ ?_ h
    · exact fun _ _ h h' => ((tmul K A B).good (h.smul s) h').congr
        (.of_forall fun _ => smul_tmul ..)
    · intro _ _ h h'; rw [smul_add]; exact h.add h'
    · exact fun _ _ h e => h.congr (e.mono fun _ => congrArg (s • ·))

end

-- Shortcut instances.
instance : Module K ((tensor K A B).stalk x) := inferInstance
instance : (tensor K A B).Linear K := inferInstance

variable (K A B) in
theorem tmul_bilinear : (tmul K A B).Bilinear K :=
  fun _ => DG.tmul_bilinear ..

namespace Pair

def Balanced (p : A.Pair B C) (K : Type) [CommRing K]
    [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)] : Prop :=
  ∀ x, (p x).Balanced K

variable {p : A.Pair B C}

omit [A.Linear K] [B.Linear K] in
theorem Bilinear.balanced [∀ x, Module K (C.stalk x)] (h : p.Bilinear K) : p.Balanced K :=
  fun x => (h x).balanced

omit [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)] [A.Linear K] [B.Linear K] in
theorem balanced_int (p : A.Pair B C) : p.Balanced ℤ :=
  p.bilinear_int.balanced

def liftTensor (p : A.Pair B C) (h : p.Balanced K) : (tensor K A B).Hom C where
  at_ x := (p x).liftTensor (h x)
  good' := tensor.goodMap _ (by
    intro s t hs ht
    exact (p.good hs ht).congr (.of_forall fun z => ((p z).liftTensor_tmul (h z) _ _).symm))

theorem liftTensor_tmul (p : A.Pair B C) (h : p.Balanced K) (z a b) :
    p.liftTensor h z (tmul K A B z a b) = p z a b :=
  (p z).liftTensor_tmul (h z) a b

theorem Bilinear.linear_liftTensor [∀ x, Module K (C.stalk x)] (h : p.Bilinear K) :
    (p.liftTensor h.balanced).Linear K :=
  fun x => (h x).linear_liftTensor

end Pair

namespace tensor

variable {D E : Sheaf Y} [∀ y, Module L (D.stalk y)] [∀ y, Module L (E.stalk y)]
  [D.Linear L] [E.Linear L] (u : A.Map f D i) (v : B.Map f E j)
  (σ : K →+* L) (hu : u.Semilinear σ) (hv : v.Semilinear σ)

def map : (tensor K A B).Map f (tensor L D E) (i+j) where
  at_ y := DG.tensor.map (u y) (v y) σ (hu y) (hv y)
  good' := goodMap _ (by
    intro s t hs ht
    exact ((tmul L D E).good (u.good (hs.par j)) (v.good ht)).congr
      (.of_forall fun z => (DG.tensor.map_tmul (u z) (v z) σ (hu z) (hv z) _ _).symm))

theorem map_tmul (y a b) :
    map u v σ hu hv y (tmul K A B (f y) a b) =
      tmul L D E y (u y ((A.stalk (f y)).par j a)) (v y b) :=
  DG.tensor.map_tmul _ _ _ (hu y) (hv y) a b

theorem map_semilinear : (map u v σ hu hv).Semilinear σ :=
  fun y => DG.tensor.map_semilinear _ _ _ (hu y) (hv y)

section

variable (u : A.Map f D) (v : B.Map f E)
  (σ : K →+* L) (hu : u.Semilinear σ) (hv : v.Semilinear σ)

def map₀ : (tensor K A B).Map f (tensor L D E) :=
  map u v σ hu hv

theorem map₀_tmul (y a b) :
    map₀ u v σ hu hv y (tmul K A B (f y) a b) = tmul L D E y (u y a) (v y b) :=
  map_tmul u v σ hu hv y a b

theorem map₀_semilinear : (map₀ u v σ hu hv).Semilinear σ :=
  map_semilinear u v σ hu hv

end

end tensor

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
