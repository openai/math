module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CR
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt

/-!
# Transfer aids for stationary fields
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
section
namespace Ext.Ell
open scoped Extensions.Matrix
open ZoomCalc Ultra

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

class CRToolsTheory : Prop where
  symM [Zoom] {S : KFieldM} {Sr : Hy FieldM} :
    ModelsOn S Sr Set.univ → Ev (SymM Sr) → KSymM S
  symV [Zoom] {H : KFieldV} {Hr : Hy FieldV} :
    ModelsOn H Hr Set.univ → Ev (SymV Hr) → KSymV H
  w [Zoom] {x} {g bg : KFieldM} {gr bgr : Hy FieldM} :
    DrawsAt g gr x → DrawsAt bg bgr x → (g x).det ≠ 0 → (bg x).det ≠ 0 →
    DrawsAt (DeT.w g bg) (DeT.w gr bgr) x
  symD [Zoom] {x} {g : KFieldM} {gr : Hy FieldM} {v : KFieldV} {vr : Hy FieldV} :
    DrawsAt g gr x → DrawsAt v vr x → (g x).det ≠ 0 →
    DrawsAt (DeT.symD g v) (DeT.symD gr vr) x
  gaugeDen [Zoom] {x} {g : KFieldM} {gr : Hy FieldM} {v : KFieldV} {vr : Hy FieldV}
      {μ : KV 4 → K} {μr : Hy (V 4 → ℝ)} :
    DrawsAt g gr x → DrawsAt v vr x → DrawsAt μ μr x → (g x).det ≠ 0 →
    DrawsAt (DeT.gaugeDen μ g v) (DeT.gaugeDen μr gr vr) x
  red [Zoom] {x} {g bg : KFieldM} {gr bgr : Hy FieldM} {H : KFieldV} {Hr : Hy FieldV} :
    DrawsAt g gr x → DrawsAt bg bgr x → DrawsAt H Hr x →
    (g x).det ≠ 0 → (bg x).det ≠ 0 →
    DrawsAt (DeT.red g bg H) (DeT.red gr bgr Hr) x
  redDen [Zoom] {x} {g bg : KFieldM} {gr bgr : Hy FieldM} {H : KFieldV} {Hr : Hy FieldV}
      {Λ : K} {Λr : Hy ℝ} {μ : KV 4 → K} {μr : Hy (V 4 → ℝ)} :
    DrawsAt g gr x → DrawsAt bg bgr x → DrawsAt H Hr x →
    Reads Λ Λr → DrawsAt μ μr x →
    (g x).det ≠ 0 → (bg x).det ≠ 0 →
    DrawsAt (DeT.redDen Λ μ g bg H) (DeT.redDen Λr μr gr bgr Hr) x

end Ext.Ell
end

section
namespace ZoomCalc.ModelsOn
export Ext.Ell.CRToolsTheory (symM symV)
end ZoomCalc.ModelsOn
end

namespace ZoomCalc.DrawsAt
export Ext.Ell.CRToolsTheory (w symD gaugeDen red redDen)
end ZoomCalc.DrawsAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
