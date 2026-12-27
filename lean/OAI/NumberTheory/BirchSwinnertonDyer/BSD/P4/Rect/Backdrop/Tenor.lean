module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Halo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Splitter.Opus

/-!
# Arithmetic residue steps and plates: primitives

Physical axes, frequencies as in `Plates`. A `Backdrop` fixes a rectangular
base; its display scales have no geometrical role here (gauges use the root
scale). A `Packet` is a step or a plate.

For a backdrop `D`, primary `Y`:

* `D.KZ Y p`: underlying integral projective.
* `D.K Y p`: over AQ; `cell` (plate), `step`.
* `Backdrop.fly` (see next file `Primitives`): transition. Available for base increase (scale change
  unrestricted), and any contact, simultaneously.
* `D.see`: reading from sections at any cutoff and high pole.

No live axes hypotheses. When the packet face isn't here `KZ` is zero.

This file declares these primitives; stay lightweight. See subsequent files for
laws and other APIs. (See Opus and Fetch.)
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Rect
open Packet


namespace Backdrop

variable {C : Context}

/-- Step/plate value, as integral arithmetic raw. -/
noncomputable def KZ (D : Backdrop C) (Y : Primary) (p : Packet) : Log.Raw C.R.A := by
  exact (Splitter.opus D Y).val p

variable (D : Backdrop C) (Y : Primary)

abbrev K (p : Packet) : QA C := (payQ C).obj (D.KZ Y p)


abbrev stepZ (s I) := D.KZ Y (.step s I)
abbrev step (s I) := D.K Y (.step s I)
abbrev cellZ (A) := D.KZ Y (.cell A)
abbrev cell (A) := D.K Y (.cell A)

/-- Wide at physical star, cutoff. -/
abbrev wide (s c) := (D.deed Y s c).wide C

/-- Reading from sections (into the AQ step). -/
noncomputable def see (s I c) {a} (ha : (D.wide Y s c).High a) :
    (payQ C).obj ((D.wide Y s c).E a) ⟶ D.step Y s I := by
  exact (Splitter.opus D Y).call s I c ha

open Limits

theorem KZ_out (p) (h : ¬ Here C p.face) : IsZero (D.KZ Y p) := by
  exact (Splitter.opus D Y).night p h

theorem K_out (p) (h : ¬ Here C p.face) : IsZero (D.K Y p) :=
  (payQ C).map_isZero (D.KZ_out Y p h)

theorem KZ_over (p) : (D.KZ Y p).over (C.inBlock (C.halo (D.foot p.face))) := by
  exact Splitter.support_packet D Y p

theorem stepZ_over (s I) : (D.stepZ Y s I).over (C.inBlock (D.foot s.face)) := by
  exact Splitter.support_step D Y s I

end Backdrop
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
