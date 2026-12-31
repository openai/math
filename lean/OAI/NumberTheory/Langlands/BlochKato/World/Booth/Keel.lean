module

public import OAI.NumberTheory.Langlands.BlochKato.World.SkyLift
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Generated.Shave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart.Dawn

/-!
# A carried axial lamp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

structure Keel (b : W.Booth T) (j : Bool) where
  u : Set Wire
  d : ℝ
  c : T.Axis
  model : b.F.Model
  film : J → Cut W.fresh.space
  path : b.FilmPath j u d c model film

namespace Keel

variable {b : W.Booth T} {j : Bool} (H : b.Keel j)

abbrev high (P) := W.high (H.film P)
abbrev cap : (A).Divisor := b.ambient.axis H.c
def weight := -H.model.charges j

theorem deg : H.cap.deg ≤ H.d :=
  (b.ambient.deg H.path.nonneg).le.trans H.path.small

theorem nonneg : 0 ≤ H.d := H.cap.nonneg.trans H.deg

variable {P Q : Chart (C.G k) Early}

theorem gen (p : Sky H.u H.d P) (q : Sky H.u H.d Q) :
    Convolution.Generated A H.u P.dawn Q.dawn (H.high P) (H.high Q) :=
  H.path.gen p q

theorem has (p : Sky H.u H.d P) : ((A).obj P.dawn).Has (H.high P) :=
  W.high_has _ (H.path.has p)

theorem le (p : Sky H.u H.d P) : H.high P ≤ H.cap P.dawn := by
  rw [cap, Chart.dawn, b.extends_axis]
  exact Cut.map_mono _ (H.path.cap p)

theorem supports (p : Sky H.u H.d P) : Supports (insert P.wire H.u) (H.high P) :=
  ((H.gen p p).fst b.stagePayload.toSeams).supports

theorem clear : Motif.ClearOf H.cap 0 :=
  Motif.clear_of_onto b.stagePayload.mds (b.active H.c)

variable [b.F.Sound] [AxisAPI]

theorem size (p : Sky H.u H.d P) : ((A).obj P.dawn).size (H.high P) = H.weight :=
  (W.high_size _ _).trans (H.path.size p)

theorem crop {i : Early} (clear : Motif.ClearOf H.cap i.val)
    {f} (q : Sky H.u H.d (P.cut (.single i f))) :
    H.high (P.cut (.single i f)) = H.high P ⊔ (A).slot P.dawn (.single i.val f) := by
  have w : H.d < P.width - f.mass := by simpa using q.2
  have p : Sky H.u H.d P := ⟨q.1, w.trans_le (sub_le_self _ f.mass_nonneg)⟩
  have gen := H.gen p q
  have eq := (H.size p).trans (H.size q).symm
  rw [Chart.dawn_single] at gen eq
  exact gen.crop_eq b.stagePayload.toSeams eq clear (H.le p)
    (by rw [Chart.dawn, Chart.width_reindex]; linarith [H.deg])

end Keel
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
