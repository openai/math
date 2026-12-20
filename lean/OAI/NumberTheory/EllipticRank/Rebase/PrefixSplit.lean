module
public import OAI.NumberTheory.EllipticRank.Rebase.Knot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

/-- At digit prefix length b, even the *sum*
of the p^e suffix and h-roll images splits on knot. -/
theorem prefix_split {b h} {e : ℕˢ} (hb : z.Width b)
    (he : b =ₐ[z.sharp.v] z.fare p e) (hh : z.G.Mod h)
    (g : b + h * s.b ≤ₐ[z.sharp.v] s.t * p.log) :
    let K := z.knot U s p .canon
    let D := (z.powY s p .canon e).range
    let E := (z.Y s p .canon).rollIm (z.G.res h)
    K ⊓ (D ⊔ E) ≤ K ⊓ D ⊔ K ⊓ E := by
  rcases le_total h 0 with neg|pos
  · have t : (z.Y s p .canon).rollIm (z.G.res h) = ⊤ :=
      top_unique (le_trans (rollIm_zero).ge (rollIm_anti _ (by rtrop)))
    rw [t]
    simp
  let x := s.t * p.log
  have slim : z.Slim x := by unfold x; trop
  have hx := z.slim_width slim
  have bx : b ≤ₐ[z.sharp.v] x := by unfold x; trop
  let y := max 0 (x-b)
  have hy : z.Width y := by unfold y; trop only [hb,hx]
  have add : b+y =ₐ[z.sharp.v] x := by unfold y; trop only [bx]
  obtain ⟨cut,spl⟩ := u.cut_split hp hb hy hx add he

  intro K D E o c inboth
  obtain ⟨k,d⟩ := Sub.mem_inf.mp inboth
  obtain ⟨v,vArc,rfl⟩ := Hom.mem_image.mp ((u.ey_arc hs hp (x := x) rfl).ge k)
  have vu := u.arc hp slim s.a_pos s.b vArc
  have pv : v ∈ₕ (z.ey s p x).preimage (D ⊔ E) := Hom.mem_preimage.mpr d
  unfold D E at pv
  rw [z.ey_prefix_eq hs hp hx hb bx he hh g, Hom.mem_preimage,
    ← z.cut_arc hp hb hx bx s.a_pos,Hom.comp_apply,
    ((z.arc_on hp hx s.a_pos).proj s.b).fixed vArc] at pv
  let w := z.vy p b x 1 (z.cut p x b v)
  have wu := u.vy hp (hb.pass hx bx)
    (Hom.mem_image_of_mem _ (cut.le (Hom.mem_image_of_mem _ vu)))
  have diff := (z.bind U p x).sub_mem vu wu
  refine Sub.mem_sup.mpr ⟨_,Sub.mem_inf.mpr ⟨u.ey hs hp hx (Hom.mem_image_of_mem _ diff), ?_⟩,
    _, Sub.mem_inf.mpr ⟨u.ey hs hp hx (Hom.mem_image_of_mem _ wu),
      Hom.apply_mem_rollIm _ (Hom.apply_mem_rollIm _ pv)⟩, by simp⟩
  have n : v - w ∈ₕ (z.cut p x b).ker := by
    unfold w
    rw [Hom.mem_ker,Hom.apply_sub, ← Hom.comp_apply, z.cut_vy hp hb hx bx]
    simp
  obtain ⟨r,_,eq⟩ := Hom.mem_image.mp (spl.le (Sub.mem_inf.mpr ⟨diff,n⟩))
  rw [← eq, ← Hom.comp_apply,z.ey_vy hs hp (z.pass_power hy hx (by trop)),Hom.comp_apply]
  exact Hom.mem_range.mpr ⟨_,rfl⟩

end Sync
end OAI.NumberTheory.RankCircuits.Square
