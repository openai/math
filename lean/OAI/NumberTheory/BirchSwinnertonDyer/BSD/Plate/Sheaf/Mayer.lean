module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Flexible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES

/-!
# Binary Mayer–Vietoris for sections

`Mayer`: short exact sequence condition for a binary cover. For open or closed
pairs, equivalent to surjectivity of `mvOut` (difference of restrictions).
Holds in particular if sections on the intersection extend globally, e.g.
for flabby sheaves on open sets and soft sheaves on closed sets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}
  {U V : Set X}

open Set

def PatchTwo (U V : Set X) : Prop :=
  Patch (fun b => cond b U V)

namespace PatchTwo

theorem opens (o : IsOpen U) (p : IsOpen V) : PatchTwo U V :=
  Patch.of_open (by rintro (_|_) <;> assumption)

theorem closed (c : IsClosed U) (d : IsClosed V) : PatchTwo U V :=
  Patch.of_closed (by rintro (_|_) <;> assumption) (locallyFinite_of_finite _)

theorem glue (h : PatchTwo U V) (a : A.ΓOn U) (b : A.ΓOn V)
    (e : A.resOn inter_subset_left a = A.resOn inter_subset_right b) :
    ∃ w, A.resOn subset_union_left w = a ∧ A.resOn subset_union_right w = b := by
  have eq (x hx kx) : a ⟨x,hx⟩ = b ⟨x,kx⟩ := by
    have := DFunLike.congr_fun e ⟨x,hx,kx⟩; exact this
  have cov : U ∪ V = ⋃ i, cond i U V := by ext; simp [or_comm]
  let s : ∀ i, A.ΓOn (cond i U V) := fun i => Bool.rec b a i
  refine (Patch.glue h cov s (DG.joint_finite s) ?_).imp fun w g => ⟨g true, g false⟩
  rintro (_|_) (_|_) x hx kx
  · rfl
  · exact (eq x kx hx).symm
  · exact eq x hx kx
  · rfl

end PatchTwo

section
variable (A U V)

def mvIn : (A.ΓOn (U ∪ V)).Hom ((A.ΓOn U).prod (A.ΓOn V)) :=
  (A.resOn subset_union_left).prod (A.resOn subset_union_right)

def mvOut : ((A.ΓOn U).prod (A.ΓOn V)).Hom (A.ΓOn (U ∩ V)) :=
  (A.resOn inter_subset_left).coprod (-A.resOn inter_subset_right)

@[simp] theorem mvIn_fst (w) : (A.mvIn U V w).1 = A.resOn subset_union_left w := rfl
@[simp] theorem mvIn_snd (w) : (A.mvIn U V w).2 = A.resOn subset_union_right w := rfl

theorem mvOut_apply (p) :
    A.mvOut U V p = A.resOn inter_subset_left p.1 - A.resOn inter_subset_right p.2 :=
  (sub_eq_add_neg ..).symm

@[simp] theorem mvOut_mvIn (w) : A.mvOut U V (A.mvIn U V w) = 0 := by
  rw [mvOut_apply]; exact sub_self _

theorem injective_mvIn : Function.Injective (A.mvIn U V) := by
  intro s t e
  refine Γ.ext fun z => ?_
  rcases z.property with h|h
  · have := DFunLike.congr_fun (congrArg Prod.fst e) ⟨z,h⟩; exact this
  · have := DFunLike.congr_fun (congrArg Prod.snd e) ⟨z,h⟩; exact this

variable (K) [∀ x, Module K (A.stalk x)] [A.Linear K]

theorem mvIn_linear : (A.mvIn U V).Linear K :=
  (resOn_linear _).prod (resOn_linear _)

theorem mvOut_linear : (A.mvOut U V).Linear K :=
  (resOn_linear _).coprod (resOn_linear _).neg

end

theorem surjective_mvOut_iff :
    Function.Surjective (A.mvOut U V) ↔
      ∀ t : A.ΓOn (U ∩ V), ∃ a b,
        A.resOn inter_subset_left a - A.resOn inter_subset_right b = t :=
  ⟨fun h t => by
    obtain ⟨p,rfl⟩ := h t
    exact ⟨_,_,(A.mvOut_apply ..).symm⟩, fun h t => by
    obtain ⟨a,b,rfl⟩ := h t
    exact ⟨(a,b),A.mvOut_apply ..⟩⟩

abbrev Mayer (A : Sheaf X) (U V : Set X) : Prop :=
  DG.SES (A.mvIn U V) (A.mvOut U V)

theorem PatchTwo.exact (h : PatchTwo U V) :
    Function.Exact (A.mvIn U V) (A.mvOut U V) := by
  refine fun p => ⟨fun e => ?_, by rintro ⟨w,rfl⟩; exact mvOut_mvIn ..⟩
  rw [mvOut_apply] at e
  obtain ⟨w,d,g⟩ := h.glue _ _ (sub_eq_zero.mp e)
  exact ⟨w,Prod.ext d g⟩

theorem PatchTwo.mayer (h : PatchTwo U V) (s : Function.Surjective (A.mvOut U V)) :
    A.Mayer U V :=
  ⟨A.injective_mvIn U V, h.exact,s⟩

theorem PatchTwo.mayer_of_extend (h : PatchTwo U V)
    (s : Function.Surjective (A.res (U ∩ V))) : A.Mayer U V := by
  refine h.mayer (surjective_mvOut_iff.mpr (fun t => ?_))
  obtain ⟨w,rfl⟩ := s t
  exact ⟨A.res U w,0, by rw [resOn_res,map_zero,sub_zero]⟩

theorem Flabby.mayer (h : A.Flabby) (o : IsOpen U) (p : IsOpen V) : A.Mayer U V :=
  (PatchTwo.opens o p).mayer_of_extend (h (o.inter p))

theorem Soft.mayer (h : A.Soft) (c : IsClosed U) (d : IsClosed V) : A.Mayer U V :=
  (PatchTwo.closed c d).mayer_of_extend (h (c.inter d))

namespace Map
variable {U' V' : Set Y} (u : A.Map f B i)
  (h : MapsTo f U' U) (k : MapsTo f V' V)

theorem mvIn_ΓOn (w) :
    B.mvIn U' V' (u.ΓOn (h.union_union k) w) =
      (u.ΓOn h).prodMap (u.ΓOn k) (A.mvIn U V w) := rfl

theorem mvOut_ΓOn (p) :
    B.mvOut U' V' ((u.ΓOn h).prodMap (u.ΓOn k) p) =
      u.ΓOn (h.inter_inter k) (A.mvOut U V p) := by
  rw [mvOut_apply,mvOut_apply,map_sub]
  rfl

theorem mayer_δ (a : A.Mayer U V) (b : B.Mayer U' V') (c) :
    b.δ ((u.ΓOn (h.inter_inter k)).H c) =
      tw i ((u.ΓOn (h.union_union k)).H (a.δ c)) :=
  a.triangle.naturality b.triangle
    (u.ΓOn (h.union_union k)) ((u.ΓOn h).prodMap (u.ΓOn k))
    (u.ΓOn (h.inter_inter k)) (u.mvIn_ΓOn h k) (u.mvOut_ΓOn h k) c

end Map

theorem Mayer.detect (h : A.Mayer U V)
    (v : (A.ΓOn (U ∩ V)).H.Vanishes (i-1))
    {a} (da : (A.ΓOn (U ∪ V)).H.Deg i a)
    (x : (A.resOn subset_union_left).H a = 0)
    (y : (A.resOn subset_union_right).H a = 0) :
    a = 0 := by
  have z : (A.mvIn U V).H a = 0 := by
    apply (DG.bijective_HProd _ _).1
    rw [map_zero,mvIn,DG.HProd_H_prod,x,y]; rfl
  obtain ⟨b,db,rfl⟩ := h.δ.lift_deg da ((h.les.left _).mp z)
  rw [v db,map_zero]

theorem Mayer.vanishes (h : A.Mayer U V)
    (hu : (A.ΓOn U).H.Vanishes i)
    (hv : (A.ΓOn V).H.Vanishes i)
    (v : (A.ΓOn (U ∩ V)).H.Vanishes (i-1)) :
    (A.ΓOn (U ∪ V)).H.Vanishes i :=
  fun _ da => h.detect v da (hu ((A.resOn _).H.deg₀ da)) (hv ((A.resOn _).H.deg₀ da))

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
