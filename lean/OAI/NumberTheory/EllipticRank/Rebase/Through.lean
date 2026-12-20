module
public import OAI.NumberTheory.EllipticRank.Rebase.Bind
public import OAI.NumberTheory.RankCircuits.Rectangle.Fare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

theorem Params.pass_power (z : Params) {x y} (hx : z.Width x) (hy : z.Width y)
    {p} {e : ℕˢ} (h : x + z.fare p e ≤ₐ[z.sharp.v] y) : z.Pass x y (z.powMat p e) :=
  ⟨hx,hy,z.ok_powMat p e,by trop⟩

namespace Plates
variable {plain : Bool} (z : Plates plain) [SectionPage z]
variable {x y : ℝˢ} {p : HPrime} {e : ℕˢ}

theorem vx_power_inj (hx : z.Width x) (hy : z.Width y)
    (h : x + z.fare p e ≤ₐ[z.sharp.v] y) :
    (z.vx x y (z.powMat p e)).Injective := by
  rw [z.powMat_ofNat]
  refine z.vx_nat_inj hx hy ?_ (by rwa [z.logSize_power])
  standardize
  exact pow_pos p.property.pos _

theorem vy_power_inj (hp : z.Has p) (hx : z.Width x) (hy : z.Width y)
    (h : x + z.fare p e ≤ₐ[z.sharp.v] y) :
    (z.vy p x y (z.powMat p e)).Injective :=
  z.vy_inj hp (z.pass_power hx hy h) (z.vx_power_inj hx hy h)

end Plates

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {p : HPrime} (hp : z.Has p)
include u hp

theorem cut_split {x y w} (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (h : x + y =ₐ[z.sharp.v] w) {e : ℕˢ} (he : x =ₐ[z.sharp.v] z.fare p e) :
    (z.cut p w x).image (z.bind U p w) = z.bind U p x ∧
      z.bind U p w ⊓ (z.cut p w x).ker =
        (z.vy p y w (z.powMat p e)).image (z.bind U p y) := by
  have l : x ≤ₐ[z.sharp.v] w := by trop
  have r : y + z.fare p e ≤ₐ[z.sharp.v] w := by trop
  have j := (z.cut p w x).image_mono (u.vy hp (hx.pass hw l))
  rw [← Hom.image_comp,z.cut_vy hp hx hw l,image_identity] at j
  have k : (z.vy p y w (z.powMat p e)).image (z.bind U p y) ≤ z.bind U p w ⊓ (z.cut p w x).ker := by
    apply le_inf (u.vy hp (z.pass_power hy hw r))
    rw [Hom.image_le]
    intro _ b _
    rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,z.cut_shift_zero hp hy hw r hx (by trop),Hom.zero_apply]
  have eq :
      (z.bind U p w ⊓ (z.cut p w x).ker).dim + ((z.cut p w x).image (z.bind U p w)).dim =
        ((z.vy p y w (z.powMat p e)).image (z.bind U p y)).dim + (z.bind U p x).dim := by
    rw [Hom.dim_inf_ker_add_image, (z.vy_power_inj hp hy hw r).dim_image,
      (u.free_bind hp hw).dim,(u.free_bind hp hy).dim,(u.free_bind hp hx).dim,
      show z.G.res w = z.G.res x + z.G.res y by rtrop]
    ring
  exact ⟨(Sub.eq_of_le_of_dim_ge j (by linarith [Sub.dim_mono k])).symm,
    (Sub.eq_of_le_of_dim_ge k (by linarith [Sub.dim_mono j])).symm⟩

theorem cut {x y} (hx : z.Width x) (hy : z.Width y) (h : x ≤ₐ[z.sharp.v] y) :
    (z.cut p y x).image (z.bind U p y) = z.bind U p x :=
  (u.cut_split hp hx (show z.Width (max 0 (y-x)) by trop) hy (by trop)
    (e := z.step p x) (by trop)).1

end Sync

end OAI.NumberTheory.RankCircuits.Square
