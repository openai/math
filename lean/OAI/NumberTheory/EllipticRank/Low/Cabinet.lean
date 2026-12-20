module
public import OAI.NumberTheory.EllipticRank.Low.Jewels

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

def first (s p) : a.Chart p (z.Y₂ s p) :=
  (a.glaze _ p).via _ (a.total.ey₂_all s p)

@[legal] theorem legal_first : Legal a.first := by unfold first; legal

open Classical in
def gem (s p m) : a.Chart p (z.Y s p m) :=
  if h : z.Live s then
    ((a.first s p).sub (z.tray s p 0 m)).via _ (a.total.pour_all h p m)
  else
    (a.middle s.mu p).relabel (letI := a.pages; z.Y_off h p m)

theorem gem_off {s} (h : ¬ z.Live s) (p m) :
    (a.gem s p m).obj = a.sheets.Vy s.mu p := by
  rw [gem,dite_eq_right h,Booth.Facet.relabel_obj]; rfl

@[legal] theorem legal_gem : Legal a.gem := by unfold gem; legal

def face (s t p) : a.Chart p (z.Lens s t p) :=
  (a.gem s p .canon).via _ (a.total.lo_all s t p)

@[legal] theorem legal_face : Legal a.face := by unfold face; legal

def tab (s p m) := a.b.tune.score (z.cost s p m)

theorem fits_cost (s p m) : a.b.tune.Fits (z.cost s p m) := by
  have h : |z.cost s p m / z.unit| ≤ z.B ^ 2 := by
    rw [abs_div,abs_of_pos a.pos,div_le_iff₀ a.pos,mul_comm]
    exact a.total.cost_all s p m
  rw [abs_le,sq] at h
  change r.L.Mod (z.cost s p m / z.unit).val
  rtrop [r.bigger]

theorem span_cost (s p m) : a.b.tune.Span (z.cost s p m) (a.tab s p m) :=
  (a.fits_cost s p m).span

@[legal] theorem legal_tab : Legal a.tab := by
  legal_intro P s hs p hp m hm
  exact plot_iff_legal.mpr (Tune.legal_score (by legal) (fun _ => a.fits_cost ..))

end Ask
