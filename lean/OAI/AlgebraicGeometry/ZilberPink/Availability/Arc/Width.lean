module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.SmallDisc
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.FrameCriterion
public import OAI.AlgebraicGeometry.ZilberPink.Availability.FlagPerturbation
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarExtension

/-! Continuity and bounded width. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open PeriodBounds
open FlagInterpolation MarkedSystems.FormalFlags
open Nonstandard
open scoped LaurentSeries

namespace SmallDisc

variable {K : Type} [Field K]
variable [M : World] [Arith M]
variable {p : ★ℝ → Prop} {σ : K →+* ★ℂ} (l : SmallDisc p σ)
variable {i : Type} [Fintype i]

open Classical in
def view (F : ModuleFlag K⸨X⸩ i) {z} (h : InSmallDisc p z) : ModuleFlag (★ℂ) i :=
  if hn : z ≠ 0 then (l.probe h hn).view F else F.sp.vecScale σ

omit [Fintype i] in
lemma view_origin (F : ModuleFlag K⸨X⸩ i) : l.view F (wet_zero p) = F.sp.vecScale σ :=
  dite_eq_right (not_ne_iff.mpr rfl)

omit [Fintype i] in
lemma view_ne (F : ModuleFlag K⸨X⸩ i) {z} (h : InSmallDisc p z) (n : z ≠ 0) :
    l.view F h = (l.probe h n).view F := dite_eq_left n

lemma show_view [DecidableEq i] {F : ModuleFlag K⸨X⸩ i} {a X} (e : l.d.FrameExists F a X) {z} (h : InSmallDisc p z) :
    l.view F h = framed (X.map (l.eval h)) a := by
  by_cases n : z = 0
  · subst z
    rw [view_origin, l.center]
    simpa only [l.sigma] using e.center
  · rw [view_ne _ _ _ n,e.view]
    rfl

lemma view_fits {F : ModuleFlag K⸨X⸩ i} (r : l.d.DescendsToFractionField F) {w} (b : Fits w F) {z} (h : InSmallDisc p z) :
    Fits w (l.view F h) := by
  by_cases n : z = 0
  · subst z
    rw [view_origin,fits_scale]
    exact ⟨(good_of_fits b).sp.anti, ModuleFlag.sp_top b.lo,ModuleFlag.sp_bot b.hi⟩
  · rwa [view_ne _ _ _ n,Loop.Probe.view,fits_scale,← fits_scale l.d.formal, r.back]

variable [DecidableEq i]

def readGL (g : GL i l.R) {z} (h : InSmallDisc p z) := g.map (l.eval h)

lemma read_both (g : GL i l.R) {z} (h : InSmallDisc p z) : Both p (l.readGL g h) :=
  ⟨fun _ _ => l.soft h _, fun _ _ => l.soft h _⟩

lemma read_near {q : ★ℝ → Prop} [MulTo q p q]
    (g : GL i l.R) {z} (h : InSmallDisc p z) (b : Holds q z) :
    MaxEntry q ((l.readGL g h).val - (l.readGL g (wet_zero p)).val) := by
  intro r s
  change Holds q (l.eval h (g.val r s) - l.eval _ _)
  obtain ⟨_,a,e⟩ := l.slope h (g.val r s)
  rw [l.center,e]
  exact b.mul a

lemma show_GL {F : ModuleFlag K⸨X⸩ i} {a} {g : GL i l.R} (e : l.d.FrameExists F a g.val)
    {z} (h : InSmallDisc p z) :
    l.view F h = framed (l.readGL g h).val a := l.show_view e h

lemma view_near [Alcove p] {q : ★ℝ → Prop} [AddCut q] [MulTo q p q]
    {F : ModuleFlag K⸨X⸩ i} (r : l.d.DescendsToFractionField F) (c : F.Good) {z} (h : InSmallDisc p z) (b : Holds q z) :
    NearFlags q (l.view F h) (l.view F (wet_zero p)) := by
  obtain ⟨a,X,e⟩ := r.showcase c
  let g := e.unit.unit
  have f : l.d.FrameExists F a g.val := e
  simp only [l.show_GL f]
  exact NearFlags.framed (q := p) a (l.read_near g h b) (l.read_both ..) (l.read_both ..)

end SmallDisc
end OAI.AlgebraicGeometry.ZilberPink.Availability
