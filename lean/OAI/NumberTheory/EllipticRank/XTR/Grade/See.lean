module
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.EllipticRank.XTR.Sector

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Sector

variable (s : V.Sector)

def downMap : CutMap V s.obj := ⟨s.down,s.down_mono,s.down_bot,s.down_top,by legal⟩

/-- Induced flag on a sector. -/
def see := s.downMap.map

@[legal] theorem legal_downMap : Legal (@downMap G κ C) := by unfold downMap; legal
@[legal] theorem legal_see : Legal (@see G κ C) := by unfold see; legal

theorem see_mono : Monotone s.see := s.downMap.map_mono

variable (X Y : V.Flag)

@[simp] theorem see_const (a ma) : s.see (V.const a ma) = s.obj.const a ma :=
  s.downMap.map_const ..
@[simp] theorem see_zero : s.see 0 = 0 := s.downMap.map_zero
@[simp] theorem cut_see (t) : (s.see X).cut t = s.down (X.cut t) := rfl

@[simp] theorem see_shift (a ma) : s.see (X.shift a ma) = (s.see X).shift a ma :=
  s.downMap.map_shift ..
@[simp] theorem see_scale (a ma) : s.see (X.scale a ma) = (s.see X).scale a ma :=
  s.downMap.map_scale ..

theorem see_sub (t : s.obj.Sector) : (s.sub t).see X = t.see (s.see X) := by
  ext1; exact s.sub_down ..

theorem tr_see : (s.see X).tr = X.moment s.hi - X.moment s.lo := by
  unfold Flag.moment
  layer t
  rw [cut_see,← see_zero s,cut_see,s.dim_down,s.dim_down]
  simp only [inf_comm _ s.hi, inf_comm _ s.lo]
  ring

theorem mid_of_subobject (h : s.lo = ⊥) :
    (s.see X).mid (s.see Y) ≤ s.see (X.mid Y) := by
  unfold Flag.mid; rw [see_scale]; apply Flag.scale_mono
  intro t; rw [Flag.cut_add_le]
  intro x y e
  rw [← s.up_le_up,up_inf,cut_see,cut_see,cut_see]
  simp only [up_down,h,sup_bot_eq]
  exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
    (Flag.le_cut_add e)) (inf_le_left.trans inf_le_right)

theorem mid_of_quotient (h : s.hi = ⊤) :
    s.see (X.mid Y) ≤ (s.see X).mid (s.see Y) := by
  unfold Flag.mid; rw [see_scale]; apply Flag.scale_mono
  intro t
  rw [← s.up_le_up,cut_see,up_down,h,inf_top_eq]
  refine sup_le ?_ (s.lo_le _)
  rw [Flag.cut_add_le]
  intro x y e
  apply le_trans _ ((s.up_le_up).mpr (Flag.le_cut_add e))
  simp only [up_inf,cut_see,up_down,h,inf_top_eq]
  exact inf_le_inf le_sup_left le_sup_left

theorem leak_down (A B : V.Sub) : (s.down A).leak (s.down B) ≤ A.leak B := by
  rw [← s.leak_up,up_down,up_down]
  apply (Sub.leak_sup_le ..).trans
  simp only [Sub.leak_self,add_zero]
  apply (Sub.leak_inf_le ..).trans
  simp

theorem over_see : (s.see X).over (s.see Y) ≤ X.over Y := by
  layer t; exact s.leak_down ..

end Sector

namespace Flag
variable (X Y : V.Flag)

@[simp] theorem tr_mid : (X.mid Y).tr = (X.tr + Y.tr) / 2 := by
  rw [mid,tr_scale,tr_add,show G.res (1/2) = 1/2 by rtrop only,
    max_eq_left (by norm_num)]
  ring

/-- Jensen excess at a cut. -/
def fat (A : V.Sub) := (X.mid Y).moment A - (X.moment A + Y.moment A) / 2

@[legal] theorem legal_fat : Legal (@fat G κ C) := by unfold fat; legal

@[simp] theorem fat_bot : X.fat Y ⊥ = 0 := by simp [fat]
@[simp] theorem fat_top : X.fat Y ⊤ = 0 := by simp [fat]

theorem fat_nonneg (A) : 0 ≤ X.fat Y A := by
  let s : V.Sector := ⟨⊥,A,bot_le⟩
  unfold fat
  rw [sub_nonneg]
  simpa [Sector.tr_see,s] using tr_mono (s.mid_of_subobject X Y rfl)

end Flag

namespace Sector

variable (s : V.Sector) (X Y : V.Flag)

private theorem over_mid : (s.see (X.mid Y)).over ((s.see X).mid (s.see Y)) ≤ X.fat Y s.hi := by
  let d : V.Sector := ⟨⊥,s.hi,bot_le⟩
  let j : d.obj.Sector := ⟨d.down s.lo,⊤,le_top⟩
  conv_lhs =>
    rw [show s = d.sub j from Sector.ext (d.up_down_of_between bot_le s.le).symm rfl,
      see_sub,see_sub,see_sub]
  apply le_trans (Flag.over_anti_right _ (j.mid_of_quotient _ _ rfl))
  apply le_trans (j.over_see ..)
  rw [Flag.over_eq,sup_eq_left.mpr (d.mid_of_subobject X Y rfl)]
  simp [tr_see,d,Flag.fat]

theorem tr_mid_see :
    (s.see (X.mid Y)).tr - ((s.see X).mid (s.see Y)).tr =
      X.fat Y s.hi - X.fat Y s.lo := by
  rw [Flag.tr_mid, tr_see,tr_see,tr_see,Flag.fat,Flag.fat]
  ring

theorem d₁_see_mid : ((s.see X).mid (s.see Y)).d₁ (s.see (X.mid Y)) ≤
    X.fat Y s.hi + X.fat Y s.lo := by
  have h := s.over_mid X Y
  rw [Flag.over_eq] at h
  rw [Flag.d₁,Flag.over_eq,Flag.over_eq,sup_comm]
  linarith only [h,s.tr_mid_see X Y]

end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
