module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

/-!
# Soundness of the bead boxes

At the unary hub this holds with any background twist by the
full-length forest criterion, integrally since the budget is bounded.
In larger windows the same holds at the bead nominal background,
via step transport (for any glass permitting leg cuts).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Log P2 LegTwist SharedCat _root_.CategoryTheory CategoryTheory

@[expose] public noncomputable section

variable {C : Context}

open Bead

namespace WX

variable (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec)

/-- Bead leg thickness as a cut before choosing axis. -/
abbrev beadFibre (τ : ℕ := 1) : Cut W.L :=
  ⟨ClosedLeg.const h (τ • s.leg), map_nonneg _ (nsmul_nonneg s.leg_pos.le _)⟩

theorem beadCut_legCut (τ) : W.beadCut h r s τ = legCut r (W.beadFibre h s τ) :=
  rfl

theorem beadCut_rooted (τ) : W.Rooted true [W.beadCut h r s τ] [r] :=
  ⟨fun _ => 0, .cons (.mark (.leg (W.beadFibre h s τ) rfl)) (by simp) .nil⟩

theorem beadCut_forest (τ) : W.Forest true [W.beadCut h r s τ] :=
  P2.Rooted.forest (W.beadCut_rooted h r s τ)

variable (w : Wrd Unit) (τ : ℕ) {g : Glass C.R}

theorem beadTray_blankG (hg : W.Loose g) :
    (W.beadTray h r s w τ).BlankG g :=
  hg.blankG (W.beadTray_valid ..) (W.beadCut_forest ..)

theorem beadTray_solid (hg : W.Loose (.clear _)) :
    (W.beadTray h r s w τ).Solid :=
  hg.solid (W.beadTray_valid ..) (W.beadCut_forest ..)

end WX

namespace Bead

variable (C)

theorem hub_bounded : (hub C).b.Bounded := Budget.bounded_basic_const _

theorem hub_loose (g : Glass C.R) : (hub C).Loose g :=
  (hub C).loose_bounded g (hub_bounded C)

variable (s : Spec) (w : Wrd Unit) (τ : ℕ)

theorem tray_solid : (tray C s w τ).Solid := by
  rw [tray_eq]
  exact (hub C).beadTray_solid _ () s w τ (hub_loose C _)

theorem tray_sound (d) : ((tray C s w τ).box d).Sound :=
  (hub_loose C _).soundG_of_length (hub_valid C w) ((hub C).beadCut_forest ..)
    (by change 1 = Nat.card Unit; simp)

theorem tray_represented (d) :
    (reps (hub C).vp).essImage (((tray C s w τ).box d).sec) :=
  (tray_sound C s w τ d).blank.pm.repr (tray_sound C s w τ d).conc

end Bead

namespace WX

variable (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec) (w : Wrd Unit)
  (τ : ℕ) {g : Glass C.R}

theorem beadTray_soundG (hg : W.Loose g) (L) :
    ((W.beadTray h r s w τ).box (W.beadBase h r L)).SoundG g :=
  (W.beadStep h r).sound ((tray_sound C s w τ _).push g)
    (W.beadTray_blankG h r s w τ hg)
    ((W.match_beadTray h r s w τ).box (W.beadStep_hubBase h r L))

theorem beadBox_soundG (hg : W.Loose g) : (W.beadBox h r s w τ).SoundG g :=
  (W.beadStep h r).sound ((tray_sound C s w τ _).push g)
    (W.beadTray_blankG h r s w τ hg)
    (W.match_beadBox h r s w τ)

end WX

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
