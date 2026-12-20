module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Move
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Project

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
namespace Deck

/-- Glass move. -/
theorem flash {D : Lab C} {d : Deck E} {r : ℤˢ} (box : d.Box r)
    (n : 0 ≤ r) (m : polish.Mod r) (g : Glass E D (peak G)) :
    ∃ e : Deck D, d.Wed g.cable e ∧ e.Box r ∧ d.Expense e 1 := by
  let R : Reel (peak G) := ⟨r,n,by rtrop⟩
  obtain ⟨e,eq,w⟩ := send (Y:=fun t => g.emit R (d.tok t))
    (by legal) (fun t => g.wire R (box t))
  refine ⟨e,w,fun t => ?_,w.expense ?_⟩
  · rw [eq]; exact g.zbox R _
  intro t u
  rw [Ray.d2_formula, Ray.d2_formula,one_mul]
  xrtrop only [g.energy (w t),g.energy (w u),g.pair (w t) (w u)]

variable {d : Deck E} {R R' : E.Ray} {i j : ℤˢ} (s : Slice d.bay R R' i j)

/-- Slice move. -/
def slice : Deck s.tray.lab where
  bay := s.cable.bay _
  tok t := s.tray.see (d.tok t)
  legal := by legal
  wave _ _ := (s.twin (d.wave ..)).out

theorem slice_wed : d.Wed s.cable (slice s) := fun t => s.linked (d.duo t)

theorem slice_expense : d.Expense (slice s) s.tray.share⁻¹.val := by
  apply (slice_wed s).expense
  intro t u; dsimp [slice]
  xrtrop only [s.d2 (d.duo t) (d.duo u)]

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

open Dither

/-- Slice and dither; mirrors for permutations preserving slicing variable. -/
theorem dance {d : Deck (room Ω pos)} (p : d.Plays) (box : d.Box pathRad)
    {R R' : (room Ω pos).Ray} (s : Slice d.bay R R' i j)
    {t : Dither.Tilt G} [Testable (t.Hand Ω)]
    (P : Projector (peak G) s.tray t) :
    ∃ e : Deck P.lab, (slice s).Expense e 1 ∧ e.Box pathRad ∧ e.Plays ∧
      ∀ g, R.pull g ≈ᵣ[peak G] R → d.Mirror e g (every t.Col g) := by
  have b : (slice s).Box pathRad := fun _ => s.tray.zbox (box _)
  obtain ⟨e,w,eb,ex⟩ := flash b (by xtrop +cash) (by xtrop +cash) P.glass
  refine ⟨e,ex,eb,w.plays ((slice_wed s).plays p),fun g h a b k => ?_⟩
  exact P.follow (w a) (w b)
    (s.follows h (d.duo a).fst (d.duo b).fst k)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
