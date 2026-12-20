module
public import OAI.NumberTheory.EllipticRank.Rebase.Ratio

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {κ : Sig G} {C : HX G κ} [C.Rolls]
variable {X Y : C.Obj} {S L U : X.Sub}

theorem crop_gap
    {f : X ⟶ₕ X} {g : Y ⟶ₕ Y} {p : S.obj ⟶ₕ Y}
    (mount : Mounts f g p p)
    {d B k m} (e : S = X.rollIm d) (fx : X.Free B k) (fu : U.Free B m)
    (h : L ≤ U) :
    (drip p U).leak g.range - (drip p L).leak g.range ≤
      U.leak (L ⊔ f.range) := by
  have pre : S.inc.preimage (U.roll d) = S.inc.preimage U := by
    rw [← fu.inf_rollIm fx, ← e]
    ext
    simp
  have post :
      p.image (S.inc.preimage ((L ⊔ f.range).roll d)) ≤ drip p L ⊔ g.range := by
    apply Hom.image_le.mpr
    intro s a ha
    obtain ⟨_,v,av⟩ := Sub.mem_roll.mp (Hom.mem_preimage.mp ha)
    obtain ⟨x,xl,_,fy,rfl⟩ := Sub.mem_sup.mp v
    obtain ⟨y,rfl⟩ := Hom.mem_range.mp fy
    have v (z : X.El s) : z.roll d ∈ₕ S := by rw [e]; exact mem_rollIm.mpr ⟨_,rfl⟩
    obtain ⟨t,i,j⟩ := mount.lift (S.inObj _ (v y))
    have : a = S.inObj _ (v x) + t := S.inc_injective (by simpa [i] using av.symm)

    rw [Hom.mem_preimage,this,Hom.apply_add,j]
    exact Sub.mem_sup.mpr ⟨_,Hom.mem_image.mpr ⟨_,Hom.mem_preimage.mpr
      (by simpa using L.roll_mem d xl),rfl⟩,_,Hom.mem_range.mpr ⟨_,rfl⟩,rfl⟩
  refine le_trans ?_ (Sub.leak_roll_le _ _ d)
  refine le_trans ?_ (S.inc.leak_preimage_le ..)
  rw [pre]
  refine le_trans ?_ (p.leak_image_le ..)
  refine le_trans ?_ (Sub.leak_anti_right _ post)
  change _ ≤ (drip p U).leak _
  rw [Sub.leak_eq,Sub.leak_eq,Sub.leak_eq,← sup_assoc,
    sup_eq_left.mpr (drip_mono p h)]
  linarith

end

namespace Span
variable {z : Plates true} [Rooted z] (b : Span z)

theorem wind_gap {s p} (hs : z.Live s) (hp : z.Has p) {e} (he : z.Seat e) :
    z.G.res (z.fare p e * s.nu) * b.amount ≤
      (z.knot₂ b.U s p).leak (z.knot₂ b.L s p ⊔ (z.wind₂ s p e).range) := by
  have h : Mounts (z.wind₂ s p e) (z.powY s p .canon e) _ _ :=
    z.pour_ver hs hp z.zero_seat z.valid_canon z.valid_canon (z.ok_powMat p e) (z.flies_pow ..)
  unfold amount
  rw [mul_comm,sub_mul, ← b.syncU.pow_cost hs hp z.valid_canon he,
    ← b.syncL.pow_cost hs hp z.valid_canon he]
  exact crop_gap h (z.tray_base hs hp) (z.free_Y₂_mass hs hp)
    (b.syncU.free_knot₂ hs hp) (z.knot₂_mono b.le ..)

end Span

end OAI.NumberTheory.RankCircuits.Square
