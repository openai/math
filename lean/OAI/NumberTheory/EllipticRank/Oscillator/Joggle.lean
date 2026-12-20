module
public import OAI.NumberTheory.EllipticRank.Oscillator.Pliable
public import OAI.NumberTheory.EllipticRank.Oscillator.Skip
public import OAI.NumberTheory.RankCircuits.Pool.Flags

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Params Chassis Sheets Plates Trial Factory
set_option synthInstance.maxSize 4096

variable {z : Station} {s : Slot} {p : HPrime} {Z : z.H.Obj}

/-- An equivariant quotient from Y. -/
structure LightPipe (hs : s.Good z.u) (hp : z.Has p) (f : z.Y s p .canon ⟶ₕ Z)
    (q : z.mat → Z.End) : Prop where
  surj : f.Surjective
  comm {A} : z.OK A → (q A).comp f = f.comp (z.verY s p .canon .canon A)

namespace LightPipe

variable {hs : s.Good z.u} {hp : z.Has p} {f : z.Y s p .canon ⟶ₕ Z}
    {q : z.mat → Z.End} (k : z.LightPipe hs hp f q)

abbrev cut : CutMap (z.X s) Z := z.paintCut hp f k.surj

theorem gentle : k.cut.Gentle :=
  ⟨_,fun U V => (f.leak_image_le _ _).trans ((z.home ..).red_leak hp U V)⟩

theorem posts {A} (h : z.OK A) (w : z.Cheap A) : k.cut.Posts (z.ver s A) (q A) := by
  intro U
  change (q A).image (f.image _) ≤ f.image _
  rw [← Hom.image_comp,k.comm h,Hom.image_comp]
  exact f.image_mono ((z.home_spec_ver (z.live hs.1) hp z.valid_canon z.valid_canon w
    (h.flies ..)).red_image U)

include k

theorem act {A} (h : z.OK A) (x : (z.Y s p .canon).El ⊤) : q A (f x) = f (z.verY s p .canon .canon A x) :=
  by rw [← Hom.comp_apply,k.comm h,Hom.comp_apply]

theorem one : q 1 = Hom.id _ := by
  ext x; obtain ⟨y,rfl⟩ := k.surj x
  rw [k.act z.ok_one,z.verY_one (z.live hs.1) hp z.valid_canon,Hom.id_apply,Hom.id_apply]

theorem mul {A B} (h : z.OK A) (j : z.OK B) : q (A*B) = (q A).comp (q B) := by
  ext x; obtain ⟨y,rfl⟩ := k.surj x
  rw [k.act (h.mul j),Hom.comp_apply,k.act j,k.act h,z.verY_mul (z.live hs.1) hp
    z.valid_canon z.valid_canon z.valid_canon (h.flies ..) (j.flies ..),Hom.comp_apply]

theorem add {A B} (h : z.OK A) (j : z.OK B) : q (A+B) = q A + q B := by
  ext x; obtain ⟨y,rfl⟩ := k.surj x
  rw [k.act (h.add j),Hom.add_apply,k.act h,k.act j,z.verY_add (z.live hs.1) hp
    z.valid_canon z.valid_canon (h.flies ..) (j.flies ..),Hom.add_apply,Hom.apply_add]

open Scope
theorem mask_posts (d : IPred z.L) :
    k.cut.Posts ((z.windowScope hs).shade (z.role d)) (q (z.k.panelMask d)) := by
  rw [← z.play_panel]
  apply k.posts (z.k.ok_panelMask _)
  unfold Cheap Params.price
  rw [NF.price_panelMask]
  trop

theorem sync (d : IPred z.L) :
    k.cut.Sync ((z.windowScope hs).shade (z.role d)) (q (z.k.panelMask d)) where
  cold := shade_proj ..
  hot := by
    have a := z.k.ok_panelMask d
    rw [Hom.Projector,← k.mul a a]
    congr 1
    zstd z
    classical
    ext i j; simp [Matrix.diagonal_apply]; by_cases h : d i <;> simp [h]
    grind
  positive := k.mask_posts _
  negative := by
    have e : q (z.k.panelMask (otherSide d)) = Hom.id _ - q (z.k.panelMask d) := by
      rw [eq_sub_iff_add_eq,← k.add (z.k.ok_panelMask _) (z.k.ok_panelMask _), ← k.one]
      congr 1
      zstd z
      classical
      ext i j; by_cases h : d i <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]
    have l : otherSide (z.role d) = z.role (otherSide d) := by standardize; rfl
    rw [← e]
    have t := k.mask_posts (otherSide d)
    rw [← l,shade_other] at t; exact t

theorem perm_posts (σ : HPerm z.L) :
    k.cut.Posts ((z.windowScope hs).tint (pprod σ 1)).hom (q (z.k.pm σ)) := by
  rw [← z.play_pm]
  apply k.posts (z.k.ok_pm _)
  unfold Cheap Params.price
  rw [NF.price_pm]
  trop

theorem perm (σ : HPerm z.L) (U) :
    k.cut (((z.windowScope hs).tint (pprod σ 1)).image U) = (q (z.k.pm σ)).image (k.cut U) := by
  apply le_antisymm _ (k.perm_posts σ U)
  have t := k.perm_posts σ⁻¹ (((z.windowScope hs).tint (pprod σ 1)).image U)
  rw [show (pprod σ⁻¹ 1 : HPerm z.coords) = (pprod σ 1)⁻¹ by standardize; rfl,
    tint_inv,Iso.inv_image_image] at t
  have a := (q (z.k.pm σ)).image_mono t
  rw [← Hom.image_comp,← k.mul (z.k.ok_pm _) (z.k.ok_pm _),
    ← NF.pm_mul,mul_inv_cancel,NF.pm_one,k.one] at a
  exact le_trans (by intro _ x h; exact Hom.mem_image.mpr ⟨x,h,Hom.id_apply _⟩) a

end LightPipe
end OAI.NumberTheory.RankCircuits.Square.Station
