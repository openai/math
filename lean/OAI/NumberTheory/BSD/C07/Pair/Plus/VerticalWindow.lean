module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Frame
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VerticalPacket
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Marker
public import OAI.NumberTheory.BSD.C04.Slot.Point
import OAI.NumberTheory.BSD.C07.Pair.Plus.Act

/-!
# Vertical cut window

* Vertical packet API: reflection is the joint pencil surjectivity on
dual packets. Apply also at good points.
* Liftable sub-slot families: use reflection on the whole ambient of
the sub-slot.
-/

@[expose] public section
noncomputable section

open OrderDual
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable {κ : Type} {Y : Scope} {v : View κ Y} {a b : κ → ℚ}

theorem View.Fit.reflected_le (ha : v.Fit a) (hb : v.Fit b)
    (h : a ∘ v.e ≤ b ∘ v.e) : a ≤ b := by
  intro i
  by_cases hi : i ∈ Set.range v.e
  · obtain ⟨y,rfl⟩ := hi
    exact h y
  rw [ha.frozen i hi, hb.frozen i hi]

theorem View.Fit.reflected_step (ha : v.Fit a) (hb : v.Fit b) {y : Y}
    (h : AxisStep y (a ∘ v.e) (b ∘ v.e)) : AxisStep (v.e y) a b := by
  intro i ne
  by_cases hi : i ∈ Set.range v.e
  · obtain ⟨z,rfl⟩ := hi
    exact h z (ne_of_apply_ne _ ne)
  rw [ha.frozen i hi, hb.frozen i hi]

variable [Finite κ]

omit [Finite κ] in
private theorem fit_pd (ha : v.Fit a) (m : PktMode) : m.PD (Herm.diag a) :=
  m.pd (Herm.isDiag_diag _) (Herm.pd_diag_iff.mpr ha.pos)

omit [Finite κ] in
private theorem fit_frame (ha : v.Fit a) (m : PktMode) : m.Frame (Herm.diag a) Col.axis :=
  .axes m (Herm.isDiag_diag _) (fit_pd ha m).pd (.refl _)

theorem View.Fit.span (ha : v.Fit a) (i : κ) :
    (Herm.diag a).span ((Col.axis i).vec ℚ) = a i := by
  classical
  rw [Col.vec_axis, Herm.span, Herm.inv_diag (fun j => (ha.pos j).ne'),
    Herm.quad_single, Herm.diag_apply, ite_eq_left rfl, inv_inv]

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv : Color}
variable {pkt : PacketSys S G κ} {M : Marks pkt E cv}
variable {m : PktMode} {r : ℝ}

namespace Marks.Scored

variable (h : M.Scored v) (hv : v.Valid cv) (B : Box) (w : ℝ)

def window : Window (M.slot B w v) (κ → ℚ) where
  fit := v.Fit
  coord a := a ∘ v.e
  wt := v.wt
  obj a := pkt.slot (Herm.diag a) B w
  map := M.slotMap B w v
  Q P := P.Good (S.goodEnv G).place
  gen := S.A.genPoint_good _
  div := hv.uni.2
  inj ha hb e := (ha.reflected_le hb e.le).antisymm (hb.reflected_le ha e.ge)
  up {_ d} ha le :=
    ⟨_, hv.fit_fill (fun i => (ha.pos _).trans_le (le i)), funext (v.fill_e d)⟩
  diag _ := rfl
  good := h.slot_good B w hv
  bij ha := (h.slotIso B w ha).obj.bijective

open AG in
theorem lifts
    [MarkAPI] [MarkRR] [EncodeAPI] [stage.GradeAPI]
    [Curve.CoordAPI] [Curve.ThetaAPI] [stage.SetupAPI] [LexCogenAPI] [LexSiteAPI] [LexRedAPI]
    (P : S.A.Point) (U : ∀ a, (P.obj (pkt.slot (Herm.diag a) B w)).DCut)
    (hu : ∀ a b, v.Fit a → v.Fit b → ∀ y : Y, AxisStep (v.e y) a b →
      Reflection E y (b (v.e y) - a (v.e y))
        (fun s => P.map ((M.arrow y (v.e y) a b s).rf.slot B w))
        (U a) (U b)) :
    (h.window hv B w).Lifts P U := by
  refine (h.window hv B w).lifts (h.slot_linear B w) P U (fun a b ha hb _ y s => ?_)
  have t := View.Fit.reflected_step (v := v) ha hb s
  exact (hu a b ha hb y t).dmap _ _ (fun _ hs => h.slotAt_act hv B w P ha hb t hs)

end Marks.Scored

variable [MarkAPI] [GeoMarkAlg] [PacketSys.Shortening]

namespace Marks.Valid

variable (hM : M.Valid) (hp : pkt.Base m r) (hv : v.Valid cv)

section

variable {P : S.A.Point} (hP : P.Good (S.goodEnv G).place)
include hM hp hv hP

theorem reflect_packet (B : Box) (w : ℝ) {y : Y} (step : AxisStep (v.e y) a b)
    (i : κ) (g : Dyad) (d : ℝ) :
    Reflection E y (b (v.e y) - a (v.e y))
      (fun s => P.map ((M.arrow y (v.e y) a b s).rf.slot B w))
      (P.dspec _ (pkt.Y (Herm.diag a) B w (.axis i) g d))
      (P.dspec _ (pkt.Y (Herm.diag b) B w (.axis i) g d)) where
  step s _ :=
    ((P.map _).gc _ _).mp ((P.map_spec_le _ _).trans
      (P.spec_mono _ (hM.respects_arrow y (v.e y) a b s B w (.axis i) g d)))
  basic e :=
    (hM.reflect_arrow hp (hv.uni.fits y.property) step e hP B w (.axis i) g d).ge

theorem reflect_top (B : Box) (w : ℝ) (ha : v.Fit a) (hb : v.Fit b)
    {y : Y} (step : AxisStep (v.e y) a b) :
    Reflection E y (b (v.e y) - a (v.e y))
      (fun s => P.map ((M.arrow y (v.e y) a b s).rf.slot B w)) ⊤ ⊤ := by
  let i := v.e y
  let d := max (a i : ℝ) (b i : ℝ)
  have aux {x} (hx : v.Fit x) (hd : (x i : ℝ) ≤ d) :
      P.dspec _ (pkt.Y (Herm.diag x) B w (.axis i) 0 d) = ⊤ := by
    rw [(hp.law (fit_pd hx m) (m.column_axis i) B w).top 0 (by rwa [hx.span])]
    exact congrArg toDual (P.spec_bot _)
  rw [← aux ha (le_max_left ..), ← aux hb (le_max_right ..)]
  exact hM.reflect_packet hp hv hP B w step i 0 d

theorem reflect_slot [SlotAPI] (B : Box) (w : ℝ) (ha : v.Fit a) (hb : v.Fit b)
    {y : Y} (step : AxisStep (v.e y) a b) (D : Box) :
    Reflection E y (b (v.e y) - a (v.e y))
      (fun s => P.map ((M.arrow y (v.e y) a b s).rf.slot B w))
      (P.dspec _ ((pkt.R (Herm.diag a)).slotCut B w D))
      (P.dspec _ ((pkt.R (Herm.diag b)).slotCut B w D)) := by
  by_cases hD : D ≤ B
  · have e x : P.dspec _ ((pkt.R (Herm.diag x)).slotCut B w D) =
        (P.map ((pkt.R (Herm.diag x)).res hD w)).dmap ⊤ := by
      rw [(pkt.pre _).dspec_slotCut hP hD w, Hom.dmap_top]
      rfl
    rw [e, e]
    refine (hM.reflect_top hp hv hP D w ha hb step).dmap _ _ (fun s _ => ?_)
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg (P.map ·) ((M.arrow y (v.e y) a b s).rf.natural_res hD w).symm
  · have e x : P.dspec _ ((pkt.R (Herm.diag x)).slotCut B w D) = ⊥ := by
      rw [BDiag.slotCut, dite_eq_right hD]
      exact congrArg toDual (P.spec_top _)
    rw [e, e]
    exact ⟨fun _ _ => (Hom.dmap_bot _).le, fun _ => bot_le⟩

end
end Marks.Valid

variable [MarkRR] [AG.EncodeAPI] [AG.stage.GradeAPI]
variable [AG.Curve.CoordAPI] [AG.Curve.ThetaAPI] [AG.stage.SetupAPI]
variable [LexCogenAPI] [LexSiteAPI] [LexRedAPI] [VerticalAPI]

namespace Marks.Valid

variable (hM : M.Valid) (hp : pkt.Base m r) (hv : v.Valid cv)
variable (B : Box) (w : ℝ)

theorem liftable_slot [SlotAPI] (D : Box) :
    ((hM.scored hp hv).window hv B w).Liftable
      (fun a => (pkt.R (Herm.diag a)).slotCut B w D) :=
  fun _ hP => (hM.scored hp hv).lifts hv B w _ _ (fun _ _ ha hb _ step =>
    hM.reflect_slot hp hv hP B w ha hb step D)

theorem liftable_packet (i g d) :
    ((hM.scored hp hv).window hv B w).Liftable
      (fun a => pkt.Y (Herm.diag a) B w (.axis i) g d) :=
  fun _ hP => (hM.scored hp hv).lifts hv B w _ _ (fun _ _ _ _ _ step =>
    hM.reflect_packet hp hv hP B w step i g d)

private def frame : ((hM.scored hp hv).window hv B w).Frame κ where
  width a := a
  mono ha hx := View.Fit.reflected_le ha hx.fit hx.le
  axis y := ⟨v.e y, fun _ _ => rfl, fun _ _ ha hb => View.Fit.reflected_step ha hb⟩
  pkt i g d a := pkt.Y (Herm.diag a) B w (.axis i) g d
  cut := M.packet B w v
  lifts := hM.liftable_packet hp hv B w
  reads i g d := M.packet_spec B w v (hM.liftable_packet hp hv B w i g d).reads
  rank := by
    refine ⟨r * B.m, fun a ha => ?_⟩
    change (pkt.slot (Herm.diag a) B w).rank = _
    rw [hp.rank, (fit_pd (v := v) ha m).delta, cast_det_diag, mul_right_comm]
  primes := goodPrimes G
  env := S.goodEnv G
  good _ := id
  span a i := (Herm.diag a).span ((Col.axis i).vec ℚ)
  span_eq ha i := congrArg _ (View.Fit.span (v := v) ha i)
  law ha := (hp.packets (fit_frame (v := v) ha m)).law B w
  comm ha := (hp.packets (fit_frame (v := v) ha m)).pairwise B w

end Marks.Valid

variable [LexLength] [LexJoin]

theorem fillVerticalPacketAPI : VerticalPacketAPI where
  packetLaw hM _ _ hp _ hv B w := by
    let f := hM.frame hp hv B w
    exact {
      reads := f.reads
      single := fun ha i g _ hd => (f.single ha i g hd).here ha
      double := fun ha _ _ hne g g' _ _ hd hd' => (f.double ha hne g g' hd hd').here ha
    }

end OAI.NumberTheory.BSD.C07
