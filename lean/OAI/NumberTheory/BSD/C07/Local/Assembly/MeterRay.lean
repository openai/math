module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Plate
public import OAI.NumberTheory.BSD.C07.Payload.Form

/-!
# Side tariff with calibrated margin
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet OrderDual
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}
variable [RFClosed] {κ : Type} [Finite κ] {D : Kit S E ⊤ κ} {K : ℝ}
variable {P : Probes E S.A.N} {m : Axis} {r : Ray}

variable [FormAPI]

namespace Veil

theorem margin (v : Veil κ) (hm : Port m) (hp : P.Good S.k.N)
    (h : Ready D K P) {q w} (fit : r.Fits v.B q w) :
    Marginal ay m (fun s =>
      (v.studio m).form D P s (v.diag D m r) (v.wt D m q w)) := by
  have hf := v.fit D m fit.pos
  have pos : 0 ≤ widthMinor (v.fill q) v.i * widthMinor (singleW w) () :=
    mul_nonneg (widthMinor_pos (fun i _ => hf.vert.pos i)).le
      (widthMinor_pos (fun j _ => hf.horiz j)).le
  refine Marginal.of_integral (D.law.coneMoment v.B r.l r.e) pos ?_
  intro s hs a
  have m0 := (v.valid_studio hm).moments h.toValid hp h.calibrated hs hf
    Beacon.y0 () r.τ fit.slope fit.reach (v.cap D m fit)
  have eq : ((v.studio m).z ()).val = m := Finset.mem_singleton.mp ((v.studio m).z ()).2
  rw [eq] at m0
  exact m0.diag h.calibrated.meas a.mark

end Veil

namespace Beacon

variable [Probes.PointAPI] [AG.stage.GradeAPI] [AG.EncodeAPI]
    [LexRedAPI] [ChorusAPI] [MarkAPI]
    [Probes.API] [Probes.ShortAPI] [Probes.SubstAPI]
variable [BoardAPI] [AmbientAPI] [CoupledActAPI] [CoupledCutsAPI]
    [MosaicAPI] [LocalMosaicAPI]

/-- Tariff on any deck whose base fits. -/
theorem tariff (b : Beacon S E p ω) (hp : P.Good S.k.N)
    (h : Ready D K P) {g : Grid E} {f} (deck : Deck g m f)
    (v : Veil κ) (fit : r.Fits v.B (g.o ay) (f g.o)) :
    Tariff ay m (b.gauge hp) g (b.side D v m f) (b.trench D v m f r)
      (b.lamp D v m f) := by
  have fit' {a} (ha : g.Live a) : r.Fits v.B (a ay) (f a) :=
    fit.mono (ha.le _) (deck.base_le ha)
  have ok := v.valid D m h.toValid deck.port
  exact tariff_of_shows (x := v.diag D m r) (t := v.through D m r)
    hp ok.linear (v.window D m deck)
    (b.tuned ok deck (fun ha => (fit' ha).pos))
    (fun ha => b.shows deck.port h.toValid (fun _ => h.special) (fit' ha))
    deck.scope (v.margin deck.port hp h fit)

end Beacon
end OAI.NumberTheory.BSD.C07.Local
