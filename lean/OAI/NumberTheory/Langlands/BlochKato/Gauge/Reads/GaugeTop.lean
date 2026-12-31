module

public import OAI.NumberTheory.Langlands.BlochKato.CoreAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunEdges

/-! # Reading whole-model rank -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Gauge

open Section Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [F.Sound] [OrdinaryAPI]
  {g : Gauge F} (hg : g.Reads)

include hg

theorem Reads.valid : g.scope.Valid :=
  hg.toIsGlobalHeight.valid

section
variable [Scope.RoomAPI]

set_option backward.isDefEq.respectTransparency.types false in
theorem Reads.pt_free : g.scope.pt F.free = 0 := by
  simpa [scope, Fam.totalScope] using hg.valid.fm.pt_base 0

theorem Reads.pt_line [PaintAPI] [BasicAPI] (d) :
    g.scope.pt (F.line d) = shift 0 (g.val d) := by
  have : twist d F.free = F.line d := by rw [Fam.free, F.basic.twist_line, add_zero]
  rw [← this, ← hg.pt_free]
  exact F.pf.global_twist hg F.free d

end

theorem Reads.J_top [Scope.SunAPI] (M : F.Model) : g.J ⊤ M = rk (g.scope.pt M) :=
  hg.valid.J_top _

end OAI.NumberTheory.Langlands.BlochKato.Gauge
