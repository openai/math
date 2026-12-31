module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Vertical
public import OAI.NumberTheory.Langlands.Cloud.CloudScalar

/-!
# Lower the vertical width

Static shortening formula for passive images in actual lamp coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor

open Depths
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
    {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}] [QLinear K]
    (d : Harbor M P Q σ)

/-- Read the vertical special image on a wire as a Weather cut. -/
theorem special_incl (w : SpanWidth) {X} (p : P.pred X) :
    Aperture.incl.sub ((d.vert.special w).sp p) = d.sky.w.cut w (d.amp p) :=
  ((steamer_read d.s.D d.s.root w (X := X) ((d.vert.special w).sp p)).trans
    (d.s.D.armorCompare_sb ..)).symm.trans (d.vert_signal w p)

variable {d}

theorem vert_shortens (h : d.Ready) {v w : SpanWidth} (le : v ≤ w)
    {X} (p : P.pred X) :
    (d.s.D.reduce le (d.vert.wire X)).push ((d.vert.special w).sp p)
      = (d.s.D.broaden le).sub ((d.vert.special v).sp p) := by
  apply (Aperture.faithful d.s.D.C w).sub_injective
  rw [(Aperture.exact d.s.D.C w).sub_push, ← (d.s.D.broaden_exact le).seq_sub]
  rw [d.special_incl]
  exact (h.sky.weather.down le _).trans (d.special_incl v p).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor
