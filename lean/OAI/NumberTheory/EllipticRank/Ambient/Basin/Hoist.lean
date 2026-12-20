module

public import OAI.NumberTheory.EllipticRank.Rebase.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

set_option synthInstance.maxSize 4096

namespace Plates
variable (z : Plates true) (h : Printing z.toSheets)

abbrev stitch : Printing z.toSheets :=
  { h with
    vx := z.vx
    vy := z.vy
    vy₂ := z.vy₂
    ev := z.ev
    br := z.br
    res := z.res
    rad := z.rad
    legal_vx := z.legal_vx
    legal_vy := z.legal_vy
    legal_vy₂ := z.legal_vy₂
    legal_ev := z.legal_ev
    legal_br := z.legal_br
    legal_res := z.legal_res
    legal_rad := z.legal_rad }

abbrev hoist : Plates true := ⟨z.toSheets, z.stitch h⟩

theorem hoist_sections [s : SectionPage z] : SectionPage (z.hoist h) := by
  cases s
  constructor <;> assumption

theorem hoist_cold [s : ColdPage z] : ColdPage (z.hoist h) := by
  cases s
  constructor <;> assumption

theorem hoist_plus [s : PlusPage z] : PlusPage (z.hoist h) := by
  cases s
  constructor <;> assumption

end Plates
end OAI.NumberTheory.RankCircuits.Square
