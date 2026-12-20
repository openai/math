module
public import OAI.NumberTheory.EllipticRank.Arrow.Session
public import OAI.NumberTheory.EllipticRank.Ambient.Premiere
public import OAI.NumberTheory.RankCircuits.Rectangle.Slice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Showpiece
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable {z : Playhouse} (b : Showpiece z) (v : View)

/-- Section doubling injectivity by arithmetic vx law at 2. -/
theorem double {plain} (a : Plates plain) [SectionPage a] {x} (hx : a.Width x) :
    (Hom.id (a.V x) + Hom.id (a.V x)).Injective := by
  have e : a.natMat 2 = 1 + 1 := by
    standardize
    norm_num; simp [two_smul]
  rw [← a.vx_one hx, ← a.vx_add hx.diag hx.diag, ← e]
  apply a.vx_nat_inj hx hx (by standardize; decide)
  unfold Params.logSize
  rw [show ((2:ℕˢ):ℝˢ) = 2 by standardize; norm_num]
  have : hlog 2 ≤ 1 := by standardize; exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  trop [a.bounds]

open ScaleSeq

namespace Signed
variable {b} {t : Souvenirs z} (s : b.Signed t)

/-- Request action. -/
abbrev opener := s.session .high (x := 1) (by trop)

/-- Request activation at readiness tolerance 1/e₂₀. Even ambient
(unpadded) kernel has this small length. -/
theorem start {a} (h : (z.showing .high).Ready (Ej 20)⁻¹ a) :
    (EjS 8).Tiny (s.opener.gate a).ker.dim.val := by
  have h₁ := s.spark .high (x := 1) (by trop) h (by trop) (by trop)
  rw [(z.showing .high).dim_booth] at h₁
  have w : (z.showing .high).width ≤ StageSize.rolls := z.width
  have c : 1 ≤ (z.showing .high).width := by pstd; exact P.dial.width_ge
  xrtrop +cash [(s.opener.gate a).ker.dim_nonneg]

end Signed
end OAI.NumberTheory.EllipticRank.Casting.Showpiece
