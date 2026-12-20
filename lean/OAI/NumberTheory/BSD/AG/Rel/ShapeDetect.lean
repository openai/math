module
public import OAI.NumberTheory.BSD.AG.Rel.Section
public import OAI.NumberTheory.BSD.AG.Rel.CurveDetect
public import OAI.NumberTheory.BSD.AG.Space.QCS
import OAI.NumberTheory.BSD.AG.Rel.Product
import OAI.NumberTheory.BSD.AG.Rel.ProductDetect
import OAI.NumberTheory.BSD.AG.Nary.ProductInduction

/-!
# Detection on shapes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


theorem Shape.point_injective (X : Shape) : Function.Injective X.point := by
  intro _ _ h
  exact congrArg Prod.snd (eq_of_heq (Point.mk.inj h).2)

theorem Shape.mem_rational (X : Shape) (x) : X.point x ∈ rational k X.sp := by rfl

theorem Shape.rational_eq (X : Shape) : rational k X.sp = Set.range X.point :=
  Set.Subset.antisymm (fun p hp => by
    obtain ⟨⟨a,x⟩,ha,rfl⟩ := AG.mem_rational.mp hp
    change a = _ at ha
    subst a
    exact ⟨x,rfl⟩)
    (Set.range_subset_iff.mpr X.mem_rational)

def Shape.sample (X : Shape) := Set.range fun t => X.point (X.pt t)

theorem Shape.sample_rational (X : Shape) : X.sample ⊆ rational k X.sp :=
  Set.range_subset_iff.mpr fun _ => X.mem_rational _

theorem Shape.point_sample (X : Shape) (x) :
    X.point x ∈ X.sample ↔ ∃ t, X.pt t = x :=
  ⟨fun ⟨t,h⟩ => ⟨t,X.point_injective h⟩, by rintro ⟨t,rfl⟩; exact ⟨t,rfl⟩⟩

namespace Good

theorem pt_injective [Tors.PtAPI] (h : Good X) : Function.Injective X.pt := by
  induction h with
  | curve => exact Tors.pt_injective
  | pow => exact fun _ _ e => funext fun i => Tors.pt_injective (congrFun e i)
  | prod _ _ hx hy =>
    exact fun _ _ e => Prod.ext (hx (congrArg Prod.fst e)) (hy (congrArg Prod.snd e))

variable [Curve.GeometryAPI]

theorem qcs (h : Good X) : QCS X.sp := by
  have m : QCS M.sp := Curve.GeometryAPI.qcs_spec auxCurve k
  induction h with
  | curve => exact m
  | pow ι =>
    exact (isPi_pow ι).property (fun Z _ => QCS Z)
      (fun h => h.qcs_iff.mpr inferInstance) (fun h _ _ => h.cart.qcs) (fun _ => m)
  | prod _ _ _ _ => exact (isProd ..).cart.qcs

section lft
variable [Curve.ThetaAPI] [Curve.CoordAPI]

theorem lft (h : Good X) : LFT k X.sp := by
  have m : LFT k M.sp := Curve.lft auxCurve k
  induction h with
  | curve => exact m
  | pow ι => exact (isPi_pow ι).lft fun _ => m
  | prod _ _ hx hy => exact (isProd ..).lft hx hy

theorem dense (h : Good X) : DetectClosed (Set.range X.point) := by
  rw [← X.rational_eq]
  exact .of_lft h.lft

end lft

theorem detect_rational (h : Good X) : DetectZero (rational k X.sp) := by
  have m : DetectZero (rational k M.sp) := Curve.detect_rational auxCurve k
  induction h with
  | curve => exact m
  | pow ι =>
    have := Good.curve.qcs
    exact (isPi_pow ι).detect_rational fun _ => m
  | prod hx hy dx dy =>
    have := hx.qcs
    have := hy.qcs
    exact (isProd ..).detect_rational dx dy

theorem irreducibleSpace (h : Good X) : IrreducibleSpace (Point X.sp) := by
  have m : IrreducibleSpace (Point M.sp) := Curve.irreducibleSpace auxCurve k
  induction h with
  | curve => exact m
  | pow ι =>
    have := Good.curve.qcs
    exact (isPi_pow ι).irreducibleSpace fun _ => Good.curve.detect_rational
  | prod hx hy _ _ =>
    have := hx.qcs
    have := hy.qcs
    exact (isProd ..).irreducibleSpace hx.detect_rational hy.detect_rational

variable [Tors.PtAPI]

theorem tors (h : Good X) : DetectZero X.sample := by
  have m : DetectZero M.sample :=
    (Curve.GeometryAPI.detectZero (Set.infinite_range_of_injective Tors.pt_injective)).mono
      (by rintro _ ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨t,rfl⟩)
  induction h with
  | curve => exact m
  | pow ι =>
    have := Good.curve.qcs
    refine ((isPi_pow ι).detectZero (fun _ => M.sample_rational) (fun _ => m)).mono ?_
    rintro p ⟨hp,hs⟩
    rw [Shape.rational_eq] at hp
    obtain ⟨x,rfl⟩ := hp
    choose t ht using fun i => (M.point_sample (x i)).mp (hs i)
    exact ((AuxGeom.pow ι).point_sample _).mpr ⟨t,funext ht⟩
  | @prod Y Z hy hz dy dz =>
    have := hy.qcs
    have := hz.qcs
    have P := isProd Y Z
    refine (P.detectZero Y.sample_rational Z.sample_rational dy dz).mono ?_
    rintro p ⟨h₁,h₂⟩
    have hp := P.left.mem_rational.mp (Y.sample_rational h₁)
    rw [Shape.rational_eq] at hp
    obtain ⟨x,rfl⟩ := hp
    obtain ⟨s,hs⟩ := (Y.point_sample x.1).mp h₁
    obtain ⟨t,ht⟩ := (Z.point_sample x.2).mp h₂
    exact ((Y ×ₛ Z).point_sample _).mpr ⟨(s,t),Prod.ext hs ht⟩

theorem domain (h : Good X) {L N : Line X.sp}
    {f g} (hf : f ∈ Γ L) (hg : g ∈ Γ N) (hfg : f * g = 0) : f = 0 ∨ g = 0 := by
  by_contra! e
  obtain ⟨s,hs,rfl⟩ := hf
  obtain ⟨t,ht,rfl⟩ := hg
  simp only [Function.ne_iff,values_apply,Pi.zero_apply] at e
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := e
  have os := Curve.unit_open hs
  have ot := Curve.unit_open ht
  have := h.irreducibleSpace
  have ne := nonempty_preirreducible_inter os ot
    ⟨X.point (X.pt x),isUnit_iff_ne_zero.mpr hx⟩
    ⟨X.point (X.pt y),isUnit_iff_ne_zero.mpr hy⟩
  obtain ⟨_,⟨hzs,hzt⟩,z,rfl⟩ := h.tors.dense.inter_open_nonempty _ (os.inter ot) ne
  exact (hzs.mul hzt).ne_zero (congrFun hfg z)

variable [Curve.ThetaAPI] [Curve.CoordAPI]

theorem map_ext (hx : Good X) (hy : Good Y) {f g : Map X Y}
    (h : ∀ t, f (X.pt t) = g (X.pt t)) : f = g := by
  have m {u v : Map X M} (e : ∀ t, u (X.pt t) = v (X.pt t)) : u = v :=
    Map.ext_raw (Curve.hom_ext hx.tors (by rintro _ ⟨t,rfl⟩; exact e t))
  induction hy with
  | curve => exact m h
  | pow => exact Map.ext_proj fun i => m fun t => congrFun (h t) i
  | prod _ _ eu ev =>
    change (Map.fst.comp f).pair (Map.snd.comp f) = (Map.fst.comp g).pair (Map.snd.comp g)
    exact congrArg₂ Map.pair (eu (fun t => congrArg Prod.fst (h t)))
      (ev (fun t => congrArg Prod.snd (h t)))

end Good

end OAI.NumberTheory.BSD.C11.AuxGeom
