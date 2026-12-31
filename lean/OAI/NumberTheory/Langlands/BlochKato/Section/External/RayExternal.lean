module

public import OAI.NumberTheory.Langlands.BlochKato.Read
public import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact
import OAI.NumberTheory.Langlands.BlochKato.Monomial
import OAI.NumberTheory.Langlands.BlochKato.Section.RailSymm
import OAI.NumberTheory.Langlands.BlochKato.Section.External.CoeffMeet
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.ColorMeet

/-!
# Ray window sees coefficient lattice exactly

Use external intersection with rails. At each value of the family
parameter this preserves joins by testing on lengths.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.External

open ArithmeticIntersections.Packet Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [F.Sound] [BasicAPI]
variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E] [MulAction Sym E]
variable (e : External F E) (he : e.Exact)

theorem rider_sup (h : F.Localized) (p : Nat.Primes) (s a b : ℝ) (x y : E) :
    F.rider (F.rail p s a) (F.rail p s b) (e.rankHom he x ⊔ e.rankHom he y) =
    F.rider (F.rail p s a) (F.rail p s b) (e.rankHom he x) ⊔
    F.rider (F.rail p s a) (F.rail p s b) (e.rankHom he y) := by
  funext t
  have hu : F.Small (F.rail p s b t) := F.free.small.mono (F.triangle_le ..)
  have hx (z : E) : Apart (F.rail p s b t) z := by
    obtain ⟨s,hs,hz⟩ := e.supported h z
    exact ⟨∅,s,Local.empty,hs,fun g _ => (F.ren g).rail .., hz, by simp⟩
  rw [← map_sup]
  simp only [rider, Pi.sup_apply, rankHom_apply, fun z => e.rep_inc (e.supported h z)]
  rw [e.inf_inc_sup hu (hx x) (hx y) (hx _) (hx _)]
  exact (sup_sup_sup_comm _ _ _ _ |>.trans (by rw [sup_idem])).symm

/-- Ray color preserves meets on the coefficient lattice. -/
theorem ray_color_inf [Scope.RoomAPI]
    (h : F.Localized) (hr : ∀ x, F.Regular (e.rankHom he x))
    {R : Radar F} {p s z} (hv : (R.ray p s z).Valid) (w : PosReal) (x y : E) :
    (R.ray p s z).color w (e.rankHom he x ⊓ e.rankHom he y) =
    (R.ray p s z).color w (e.rankHom he x) ⊓ (R.ray p s z).color w (e.rankHom he y) :=
  hv.color_inf_of_join _ (hr x) (hr y) (by rw [← map_sup]; exact hr _) (e.rider_sup he h ..)

end OAI.NumberTheory.Langlands.BlochKato.Section.External
