module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crossings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.SkyBuild


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open _root_.CategoryTheory CategoryTheory SharedCat Filter P2
variable {C : Context} {W : WX C}

/-- In light budgets the exact time operations apply to all regular
slots; the obstruction estimates apply at high twists. -/
theorem clearSky (light : W.b.Light) : ClearSky W := by
  exact buildSky light

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.BlankG.sunlit
    {x : W.Tray} (h : x.BlankG (.rat _)) (light : W.b.Light) :
    Sunlit ((Sh.push (Obj.change W.toArch)).obj (x.slotG (.rat _))) :=
  (clearSky light).sunlit h

namespace Crossing
variable (e : Crossing W) (light : W.b.Light)
  {w : W.α → Wrd W.I} (hw : W.Valid w)
include light hw

theorem sunlit : Sunlit (e.day w) :=
  (e.blankG hw _).sunlit light

theorem sunlit_at (a : Marker W.b.u) : Sunlit (e.atDay w a) :=
  (e.blankG_at hw _ a).sunlit light

theorem watches_at (a : Marker W.b.u) : Watches (e.atDay w a) e.x e.y :=
  (e.sunlit_at light hw a).watches e (e.killed_atDay w a) (e.marked_atDay w a)

theorem high_sounding (f : Cut W.P) :
    ∀ᶠ d in W.rays.high, ∀ᶠ a in Marker.far W.b.u,
      Sounding (e.mark w a) e f d :=
  (clearSky light).high e hw f

omit light hw in
private lemma pay_zero : (e.pay 0).val = 0 := by
  change LegTwist.unary e.y 0 = (0 : W.T)
  rw [map_zero]

omit light hw in
private lemma split {X Y : Daylit W} {m : X ⟶ Y} {f : Cut W.P}
    {d t : W.T} (h : Sounding m e f d) (eq : d + (e.pay f).val = t) :
    IsSplitMono ((Γmap m).app t) :=
  Eq.mp (congrArg (fun u => IsSplitMono ((Γmap m).app u)) eq) h.split

theorem high_mark :
    ∀ᶠ d in W.rays.high, ∀ᶠ a in Marker.far W.b.u,
      IsSplitMono ((Γmap (e.mark w a)).app d) := by
  refine (e.high_sounding light hw 0).mono fun d hd => hd.mono fun _ h =>
    split e h (by rw [pay_zero,add_zero])

end Crossing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
