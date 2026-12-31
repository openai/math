module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot.Voyage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Extra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score

/-! # Onward route -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot

open First Search Bench Pave _root_.Filter

variable {o : OrdFrame} {T : PlaceTower} {F : GField} {M : Machine o T}
    {m : o.Axes} {W : o.Width} {g n : ℕ} (P : Plot M F m W g n)
    (p : Cfg g n) {S : Type} [CompleteLattice S] [Ranked S]
    (H : Score P.L → Score S) (h : S → EReal)

local notation "w" => W.w * (F.d : ℝ)
local notation "b" => P.b 1

public structure Pilot (r : ℝ) (V : Ax g → ℝ) : Prop extends P.Season p H h where
  fine : Fine p r V
  extra : P.Extra p r V

variable {P p H h} {r V} (t : P.Pilot p H h r V)
include t

public theorem Pilot.onward (X s) :
    Split ((b).onward p V X s) ∧ Route H h p r V 1 (P.next p X) ((b).onward p V X s) :=
  ⟨t.split _ (t.inner X) s _ (slope_ok t.fine.pos),
    t.seed.extra t.motor t.fine (t.plot.priced 1) t.extra X s⟩

public theorem Pilot.flight [PNT.Chebotarev] (c) {d} (hd : d.Good w) (s) {l}
    (hl : 0 ≤ l) (hl' : l ≤ slope V) (hv : V 0 = d.h / F.d * (1 - Real.exp (-d.ℓ)) / W.w)
    (hn : (1:ℝ) / N n ≤ d.h) :
    Flight H h p W.w 1 (1 / N n) d.ℓ (d.h / F.d) r V (P.tray p) (P.next p)
      (P.simplex c d s l) where
  toCruise := t.cruise
  meter := hv
  range := P.range ..
  moves := t.moves c hd s hl
  onward := by
    refine ⟨_, t.plot.postcard t.motor t.budget c hd s hl, .of_forall (fun X => ?_)⟩
    rw [one_mul]
    rintro y ⟨hy,hy'⟩ f ⟨s',_,rfl⟩
    refine ⟨P.range .., _, ?_, t.onward X s'⟩
    let d' := {d with x := X+y}
    have he : d'.Good w := ⟨hd.ℓ_pos,hd.h_pos,hd.3,hd.4⟩
    exact t.simplex_mono (t.inner X).weak he.weak (Tiny.engulf hy hy'.le hn) _ hl hl'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot
