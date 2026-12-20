module
public import OAI.NumberTheory.EllipticRank.Rebase.Toll
public import OAI.NumberTheory.RankCircuits.Rectangle.Gap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Plates
variable (z : Plates true) [Rooted z]

abbrev wind₂ (s p) (e : ℕˢ) := z.ver₂ s p (z.powMat p e)

omit [Rooted z] in
@[legal] theorem legal_wind₂ : Legal z.wind₂ := by unfold wind₂; legal

/-- With the separation bill applied, any local integral matrix flies
at the canonical model. -/
theorem flies_cleared {p} {A : z.localMat p} (a : z.OkLocal A) (s) :
    z.Flies s p .canon .canon (z.vertical p (z.powMat p (z.sepBill s p)) * A) := by
  have f : z.Flies s p .canon .sep A := z.flies_sep a Mode.sep.shape_min le_rfl (by simp) _
  exact z.flies_to_sub (z.sub_sep s p) (z.flies_mul (z.flies_twist ..) f)

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem air_vertical {A} (a : z.OK A) :
    z.air.fly₂ s p (z.vertical p A) = z.ver₂ s p A :=
  z.breeze.fly₂_ver hs hp a

theorem air_power (e : ℕˢ) :
    z.air.fly₂ s p (z.vertical p (z.powMat p e)) = z.wind₂ s p e :=
  z.air_vertical hs hp (z.ok_powMat p e)

theorem wind₂_zero : z.wind₂ s p 0 = Hom.id _ := by
  unfold wind₂
  rw [show ((0:ℕˢ):ℤˢ) = 0 by standardize; rfl,z.powMat_zero,z.double_one hs hp]

theorem wind₂_add (a b) :
    z.wind₂ s p (a+b) = (z.wind₂ s p a).comp (z.wind₂ s p b) := by
  rw [← z.air_power hs hp,show ((a+b:ℕˢ):ℤˢ)=a+b by standardize; simp,
    z.powMat_add,z.vertical_mul,z.breeze.fly₂_mul hs hp (z.flies_pow ..) (z.flies_pow ..),
    z.air_power hs hp,z.air_power hs hp]

theorem wind₂_deep {e}
    (h : z.bar^2 ≤ z.fare p (e:ℕˢ)) : z.wind₂ s p (e+e) = 0 := by
  have kill := z.powY_range_le hs hp z.valid_canon (show z.G.Mod z.bar by trop)
    (e := e) (by
      have k : Mode.canon.flag = 1 := by simp [Mode.flag]; standardize; decide
      trop)
  rw [show z.G.res z.bar = z.B by rfl,(z.free_Y_mass hs hp z.valid_canon).kill] at kill
  have w := z.pour_ver hs hp z.zero_seat z.valid_canon z.valid_canon
    (z.ok_powMat p e) (z.flies_pow ..)
  have f := z.free_Y₂_mass hs hp
  have d := dim_crop w (z.wrap_pour hs hp z.zero_seat _) f f
    (half_pos z.B_pos).le (half_lt_self z.B_pos).le
    (z.tray_base hs hp) (z.tray_base hs hp) f
  rw [bot_unique ((Hom.image_le_range _ _).trans kill), Obj.Sub.dim_bot, Hom.image_top] at d
  have k : (z.wind₂ s p e).range.roll z.B = ⊥ :=
    Obj.Sub.dim_eq_zero.mp d.symm
  have late : (z.wind₂ s p e).range ≤ (z.Y₂ s p).rollIm z.B := by
    rw [f.im,show 2*z.B-z.B=z.B by ring,Obj.rollKer,← Obj.Sub.roll_le]
    exact k.le
  have v : (z.wind₂ s p (e+e)).range ≤ ⊥ := by
    rw [z.wind₂_add hs hp,Hom.range,Hom.image_comp, Hom.image_top]
    apply le_trans (Hom.image_mono _ late)
    rw [Hom.image_rollIm,k]
  ext x
  rw [Hom.zero_apply]
  exact Obj.Sub.mem_bot.mp (v (Hom.apply_mem_range _ x))

theorem exists_stop :
    ∃ k : ℕˢ, z.G.Mod k ∧ z.wind₂ s p (k*z.n) = 0 := by
  obtain ⟨k,l,r⟩ : ∃ k : ℕˢ, z.bar^3 ≤ (k : ℝˢ) ∧ (k : ℝˢ) ≤ z.bar^3+1 := by
    have t : 0 ≤ z.bar^3 := by trop
    standardize with t
    exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one t).le⟩
  refine ⟨k+k,?_,?_⟩
  · rw [show ((k+k:ℕˢ) : ℝˢ)=k+k by standardize; simp]
    trop
  rw [show (k+k)*z.n=k*z.n+k*z.n by standardize; ring]
  apply z.wind₂_deep hs hp
  rw [show z.fare p ((k*z.n:ℕˢ):ℤˢ) = (k:ℝˢ)*p.log by
    have t := z.n_pos
    standardize with t
    push_cast
    rw [div_eq_iff (by positivity)]
    ring]
  trop

end Plates
end OAI.NumberTheory.RankCircuits.Square
