module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Toll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

/-!
# Toll inversion on high section models

Although the nonzero toll needn't be regular on arbitrary objects
of the tests category, it cancels on morphisms between represented
sections. Thus section-wise toll inverses stitch together uniquely.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.CatCenter
open _root_.CategoryTheory _root_.CategoryTheory.CatCenter

variable {C : Type*} [Category* C]
variable (z : CatCenter C)

/-- Central element regular on these morphisms. -/
def Regular (A B : C) : Prop :=
  Function.Injective fun f : A ⟶ B => f ≫ z.app B

variable {z} {A B A' B' : C}

lemma Regular.square {f : A ⟶ B} {g : B ⟶ A}
    {f' : A' ⟶ B'} {g' : B' ⟶ A'}
    (h : z.Regular B A')
    (hg : g ≫ f = z.app B) (hg' : f' ≫ g' = z.app A')
    {i : A ⟶ A'} {j : B ⟶ B'} (hs : i ≫ f' = f ≫ j) :
    j ≫ g' = g ≫ i := by
  apply h
  dsimp
  rw [z.naturality, ← hg, Category.assoc, ← hg', Category.assoc, ← Category.assoc i,
    hs, Category.assoc]

end CategoryTheory.CatCenter


namespace BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter

section Rep

variable {P : Type*} [Category* P] [Preadditive P]
variable {X Y : Obj P} {x y : P} (r : RepBy X x) (s : RepBy Y y)
variable (z : CatCenter P)

lemma RepBy.send_center : r.send r (z.onObj.app X) = z.app x :=
  (r.send_eq ..).mpr (z.onObj.naturality r.iso.hom).symm

include r s in
lemma RepBy.regular_center (h : z.Regular x y) : z.onObj.Regular X Y := by
  intro f g e
  apply (r.send_inj s).mp
  apply h
  dsimp
  rw [← s.send_center z, ← r.send_comp, ← r.send_comp]
  exact congrArg (r.send s) e

lemma RepBy.invertible_iff (f : X ⟶ Y) :
    z.Invertible (r.send s f) ↔ z.onObj.Invertible f := by
  constructor
  · rintro ⟨g,l,h⟩
    refine ⟨s.back r g, (r.send_inj r).mp ?_, (s.send_inj s).mp ?_⟩
    · rw [r.send_comp s, s.send_back, l, r.send_center]
    · rw [s.send_comp r, s.send_back, h, s.send_center]
  · rintro ⟨g,l,h⟩
    exact ⟨s.send r g, by rw [← r.send_comp, l, r.send_center],
      by rw [← s.send_comp, h, s.send_center]⟩

end Rep

variable {P : Type*} [Category* P] [Preadditive P]
variable {I W T : Type} [Finite I] [LinearOrder I]
variable [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {r : RayData I W T} {X Y : Sh I T (Obj P)}
variable (hx : IsPMat r X) (hy : IsPMat r Y)

namespace IsPMat
open scoped Cut

variable (z : CatCenter P) (hz : ∀ A B, z.Regular A B)

include hx hy

private lemma stitch {p : T → Prop} (hp : ∀ᶠ d in r.high, p d)
    (a : ∀ d, p d → ((Γ X).obj d ⟶ (Γ Y).obj d))
    (nat : ∀ {d e} (hd : p d) (he : p e) (h : d ⟶ e),
      (Γ X).map h ≫ a e he = a d hd ≫ (Γ Y).map h) :
    ∃ f : X ⟶ Y, ∀ d (hd : p d), (Γmap f).app d = a d hd := by
  obtain ⟨f,hf⟩ := hx.toIsSheaf.sat_lift_high (d := 0) hy.toIsSheaf hp
    (fun d hd => a d hd ≫ (Γ Y).map (homOfLE (by simp))) fun hd he h => by
      rw [← Category.assoc, nat hd he, Category.assoc, Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl
  refine ⟨f.nat, fun d hd => ?_⟩
  change f.Γ.app d d (by simp) = _
  rw [← f.Γ.post le_rfl (homOfLE (show d + 0 ≤ d by simp)), hf d hd,
    Category.assoc, ← Functor.map_comp]
  simp


include hz

omit hx hy in
private lemma reg {A B : Obj P} (ha : (reps P).essImage A) (hb : (reps P).essImage B) :
    z.onObj.Regular A B :=
  let ⟨_,⟨r⟩⟩ := RepBy.exists_repBy ha
  let ⟨_,⟨s⟩⟩ := RepBy.exists_repBy hb
  r.regular_center s z (hz _ _)

lemma regular : z.onObj.onSh.Regular X Y := by
  intro f g h
  apply hx.toIsSheaf.ext_high hy.toIsSheaf
  filter_upwards [hx.repr_high, hy.repr_high] with d hd hd'
  apply reg z hz hd hd'
  simpa using NatTrans.congr_app (congrArg Γmap h) d


lemma invertible_high {f : X ⟶ Y}
    (h : ∀ᶠ d in r.high, z.onObj.Invertible ((Γmap f).app d)) :
    z.onObj.onSh.Invertible f := by
  have e := h.and (hx.repr_high.and hy.repr_high)
  obtain ⟨g,hg⟩ := stitch hy hx e (fun d hd => hd.1.choose) fun hd he i =>
    (reg z hz hd.2.2 he.2.1).square hd.1.choose_spec.2 he.1.choose_spec.1 ((Γmap f).naturality i)
  refine ⟨g,hx.toIsSheaf.ext_high hx.toIsSheaf ?_,hy.toIsSheaf.ext_high hy.toIsSheaf ?_⟩
  · filter_upwards [e] with d hd
    rw [Γmap_comp, NatTrans.comp_app, hg d hd]
    simpa using hd.1.choose_spec.1
  · filter_upwards [e] with d hd
    rw [Γmap_comp, NatTrans.comp_app, hg d hd]
    simpa using hd.1.choose_spec.2

end IsPMat
end BSD.P2

namespace BSD.Log.Toll

open _root_.CategoryTheory CategoryTheory Limits Filter P2 P4

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}

variable (z : Toll b) (hz : ∀ i, z.val i ≠ 0)
include hz

omit [Finite I] [LinearOrder I] in
lemma regular_center (X Y : House R b B) : z.center.Regular X Y := by
  intro f g h
  apply VP.Hom.ext
  intro i
  have eq := congrArg (fun k => k.raw i) h
  have eq' : z.val i • f.raw i = z.val i • g.raw i := by simpa using eq
  ext a k l
  let entry : (X.raw i ⟶ Y.raw i) →+ R.W.Λ :=
    R.W.toΛ.toAddMonoidHom.comp ⟨⟨fun f => f.mat a k l, rfl⟩, fun _ _ => rfl⟩
  apply R.W.toΛ_injective
  have nz : (z.val i : ℚ) ≠ 0 := by exact_mod_cast hz i
  apply smul_right_injective _ nz
  change (z.val i : ℚ) • entry (f.raw i) = (z.val i : ℚ) • entry (g.raw i)
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  rw [← map_zsmul, ← map_zsmul, eq']


variable {X Y : Room R B D} (hx : IsPMat D.rays X) (hy : IsPMat D.rays Y)
include hx hy

lemma regular : z.sh.Regular X Y :=
  hx.regular hy z.center (z.regular_center hz)

lemma invertible_high {f : X ⟶ Y}
    (h : ∀ᶠ d in D.rays.high, z.center.onObj.Invertible ((Γmap f).app d)) :
    z.sh.Invertible f :=
  hx.invertible_high hy z.center (z.regular_center hz) h

end BSD.Log.Toll

end OAI.NumberTheory.BirchSwinnertonDyer
