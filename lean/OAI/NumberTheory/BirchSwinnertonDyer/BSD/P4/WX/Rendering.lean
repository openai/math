module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layer


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

/-! ## Overlay of covers -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg
variable {C : Context} {W : WX C}
variable {x y u v : W.α → Wrd W.I}

abbrev oldDial (W : WX C) := Dial.ord W.b W.I
abbrev oldT (W : WX C) := OTb W.b W.I
abbrev old (W : WX C) := C.model.station W.b W.B

/-- Cover comparison from ordinary model to sliced leg model. -/
def coverSheet (r : Cover W.b x y) (hx : W.Valid x) (hy : W.Valid y) :
    PullSheet (LegTwist.slice r.legs) (W.old.X y) (W.station.X x) :=
  (layered hx).sheet r hy

lemma test_coverSheet (r : Cover W.b x y) (hx : W.Valid x) (hy : W.Valid y)
    (s : W.Probe) (v : Pt (W.old.X y)) :
    ((W.station.scan hx).test s).pt ((coverSheet r hx hy).pt v) =
      (r.change s.i s.sense).pt (((W.old.scan hy).test s).pt v) :=
  (layered hx).shows r hy s v

variable {ps : List (Cut W.oldT)} {qs : List (Cut W.T)}

abbrev MapsLeg (ps : List (Cut W.oldT)) (qs : List (Cut W.T)) :=
  ps.map LegTwist.plainCut = qs

lemma MapsLeg.gate (k : Gate W.b W.I) :
    MapsLeg (k.cuts W.oldDial) (k.cuts W.dial) := by
  rw [Gate.cuts_ord]; rfl

lemma MapsLeg.cuts (h : MapsLeg ps qs) (s : W.Probe) :
    s.cuts W.oldDial ps = s.cuts W.dial qs := by
  unfold MapsLeg at h
  rw [← h]
  unfold Sonde.cuts
  rw [List.map_map]
  congr 1

lemma MapsLeg.perm (h : MapsLeg ps qs) (l : W.I → W.L) :
    List.Perm (ps.map (LegTwist.slice l).cut) qs :=
  List.Perm.of_eq h

/-- Cover sheet for slots given by ordinary cuts. -/
def overlay (r : Cover W.b x y) (h : MapsLeg ps qs)
    (hx : W.station.Slot qs x) (hy : W.old.Slot ps y) :
    PullSheet (LegTwist.slice r.legs) (W.old.slot y ps) (W.station.slot x qs) :=
  (coverSheet r hx.valid hy.valid).qslotTo (h.perm _)

lemma test_overlay (r : Cover W.b x y) (h : MapsLeg ps qs)
    (hx : W.station.Slot qs x) (hy : W.old.Slot ps y)
    (s : W.Probe) (v : Pt (W.old.slot y ps)) :
    (hx.test s).pt ((overlay r h hx hy).pt v) =
      ((r.change s.i s.sense).qslot _).pt (hy.meter s (h.cuts s) v) := by
  refine Pt.eq_slot (W.old.scan hy.valid).pm hy.reg (hx.scan.pmSense s).toIsWeak
    (((overlay r h hx hy).flow (LegTwist.slice_rays _ _)).trans
      ((hx.test s).flow (s.rays_tw W.dial)))
    ((hy.flow_meter s (h.cuts s)).trans (Sat.flow _ _)) (fun a => ?_) v
  rw [overlay, ← ((coverSheet r hx.valid hy.valid).rel_qslotTo (h.perm _)).pt, hy.meter_π]
  refine (hx.meter_π s rfl _).trans ?_
  rw [test_coverSheet, ← Sat.pt_prepend, ← Sat.pt_append]
  congr 1
  exact Sat.ext (fun _ _ _ => (Sat.π_qslot ..).symm)

end BSD.P4.WX

/-! ## Render criterion -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg
variable {C : Context} {W : WX C}
variable {x y u v : W.α → Wrd W.I}

variable {k : Gate W.b W.I}

/-- Transfer diagram for a gate operation on arbitrary covered slices. -/
structure Render (k : Gate W.b W.I) (d : W.T) (f : ∀ i, WOp (x i) (u i))
    (r : Cover W.b x y) (s : Cover W.b u v) (e : W.oldT) (g : ∀ i, WOp (y i) (v i)) : Prop where
  leg : W.station.Permit k d f
  old : W.old.Works k e g
  fee : r.fee + d = LegTwist.plain e + s.fee
  mat : ∀ i p l, (g i).mat p l = ((f i).mat p l).submatrix (s.e i) (r.e i)

namespace Render

variable {r : Cover W.b x y} {s : Cover W.b u v}
variable {f : ∀ i, WOp (x i) (u i)} {g : ∀ i, WOp (y i) (v i)}
variable {d : W.T} {e : W.oldT}
variable (h : Render k d f r s e g)
include h

theorem fee_slice (a : W.oldT) :
    LegTwist.slice r.legs a + d = LegTwist.slice s.legs (a + e) := by
  have sl (x y) (t : Cover W.b x y) (a : W.oldT) :
      LegTwist.slice t.legs a = LegTwist.plain a + t.fee :=
    LegTwist.ext (by simp) (by simp)
  rw [sl, sl, add_assoc, h.fee, ← add_assoc, map_add]

theorem on (w : Pt (W.old.slot y (k.cuts W.oldDial))) :
    h.leg.On
      ((overlay r (.gate k) h.leg.src h.old.has.src).pt w)
      ((overlay s (.gate k) h.leg.tgt h.old.has.tgt).pt ((W.old.eval _ e g).pt w)) := by
  intro q
  rw [test_overlay, test_overlay, ← h.old.permit.follows q _ h.old.has]
  refine r.pt_square s (h.leg.keyed q) (h.old.permit.keyed q)
    (h.old.wf.key_wfAt q.i _) (q.cuts_gate k W.dial).symm ?_ (h.mat _ _) _
  simpa [dial] using congrArg (q.tw W.dial) h.fee

lemma realizes (a : W.oldT) :
    Sat.Realizes h.leg.On (LegTwist.slice r.legs a) (LegTwist.slice r.legs a + d) := by
  rw [h.fee_slice]
  exact PullSheet.realizes_sat _ _ _ h.on a

lemma hit (hf : W.station.Has (k.cuts W.dial) d f)
    (w : Pt (W.old.slot y (k.cuts W.oldDial))) :
    (W.station.eval _ d f).pt ((overlay r (.gate k) h.leg.src h.old.has.src).pt w) =
      (overlay s (.gate k) h.leg.tgt h.old.has.tgt).pt ((W.old.eval _ e g).pt w) :=
  h.leg.hit hf (h.on w) (h.fee_slice _)

end Render
end BSD.P4.WX

/-! ## Direct transfer -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg
variable {C : Context} {W : WX C}
variable {x y u v : W.α → Wrd W.I}

variable {k : Gate W.b W.I}

lemma gateSlot (h : k.WF) (hx : W.Valid x) :
    W.station.Slot (k.cuts W.dial) x :=
  ⟨hx, by
    have one (p : Cut W.oldT) : QSlot.Regular (W.station.X x) [LegTwist.plainCut p] :=
      QSlot.regular_singleton.mpr ((W.frameG _ hx).reg_plain (W.isPMatG _ hx).toIsSheaf p)
    cases k
    · exact QSlot.regular_nil _
    · exact one _
    · exact one _, fun s => by
      rw [← (MapsLeg.gate k).cuts s]
      exact (C.model.gate hx h).regSense s⟩

variable {e : W.oldT} {f : ∀ i, WOp (x i) (y i)}

lemma reprintPermit (h : W.old.Works k e f) :
    W.station.Permit k (LegTwist.plain e) f :=
  ⟨h.wf, h.single, h.avail, gateSlot h.wf h.src, gateSlot h.wf h.tgt, h.cost⟩

lemma reprintRender (h : W.old.Works k e f) (s : Coat W.b W.I) :
    Render k (LegTwist.plain e) f (.basic s x) (.basic s y) e
      (fun i => (f i).right (s.satin i).word) where
  leg := reprintPermit h
  old := h.right (Coat.valid_satin W.allows s.good)
  fee := add_comm _ _
  mat i p l := by
    rw [WOp.mat_right]
    ext
    simp
    rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _), mul_one]
    rfl

lemma reprintHas (h : W.old.Works k e f) :
    W.station.Has (k.cuts W.dial) (LegTwist.plain e) f := by
  let := Fintype.ofFinite W.I
  exact (reprintPermit h).has (fun a => (reprintRender h (.ofLegs a.leg)).realizes a.twist)

/-- Every working ordinary operation still works with leg twists. -/
lemma reprintWorks (h : W.old.Works k e f) :
    W.station.Works k (LegTwist.plain e) f :=
  ⟨h.wf, h.single, h.avail, reprintHas h, fun hw => reprintHas (h.right hw)⟩

lemma reprintStandard (W : WX C) : W.station.Standard where
  one _ := ModelPlan.Valid.one _ W.allows
  mul hx hy := ModelPlan.Valid.mul hx hy
  gate := gateSlot
  weave hx hy f := by
    simpa using (reprintWorks (W.old.weave hx hy f)).has

end BSD.P4.WX

/-! ## Rendering peel and wrap -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg
variable {C : Context} {W : WX C}
variable {x y u v : W.α → Wrd W.I}

variable {k : Gate W.b W.I}
variable {r : Cover W.b x y} {s : Cover W.b u v}
variable {f : ∀ i, WOp (x i) (u i)} {g : ∀ i, WOp (y i) (v i)}
variable {d : W.T} {e : W.oldT}
variable {z w : W.α → Wrd W.I}

lemma permit_right (p : W.station.Permit k d f) (hz : W.Valid z) :
    W.station.Permit k d (fun i => (f i).right (z i)) :=
  ⟨p.wf, fun i => (p.single i).right _, fun i => (p.avail i).right _,
   gateSlot p.wf (ModelPlan.Valid.mul p.src.valid hz),
   gateSlot p.wf (ModelPlan.Valid.mul p.tgt.valid hz), fun i => by simpa using p.cost i⟩

namespace Render

lemma right (h : Render k d f r s e g)
    (t : Cover W.b z w) (hz : W.Valid z) (hw : W.Valid w) :
    Render k d (fun i => (f i).right (z i)) (r.mul t) (s.mul t) e
      (fun i => (g i).right (w i)) where
  leg := permit_right h.leg hz
  old := h.old.right hw
  fee := by
    have h := h.fee
    simp [Coat.fee, Coat.mul] at h ⊢
    rw [add_right_comm, h, add_assoc]
  mat i p l := by
    rw [WOp.mat_right, WOp.mat_right, h.mat]
    ext ⟨_, _⟩ ⟨_, _⟩
    simp [Matrix.one_apply]
    exact if_congr ((t.e i).injective.eq_iff).symm rfl rfl

/-- A single rendering suffices. By extending both covers
on the right, we can position at an arbitrary slice. -/
theorem works (h : Render k d f r s e g) :
    W.station.Works k d f := by
  let := reprintStandard W
  refine .mk' h.leg.wf h.leg.src.valid h.leg.tgt.valid h.leg.single h.leg.avail (fun z hz => ?_)
  refine (permit_right h.leg hz).has (fun a => ?_)
  let := Fintype.ofFinite W.I
  let c := Coat.ofLegs (a.leg - r.legs)
  let t := Cover.basic c z
  have eq : LegTwist.slice (r.mul t).legs a.twist = a :=
    LegTwist.ext rfl (add_sub_cancel ..)
  have k := (h.right t hz (c.valid hz)).realizes a.twist
  rw [eq] at k
  exact k

end Render

variable (W) (c : Coat W.b W.I)

lemma peelRender (hx : W.Valid x) :
    Render .glob c.fee (c.peel x) (.id _ _) (.basic c x) 0 (fun _ => .id _) where
  leg :=
    ⟨trivial, by simp [WOp.Single], fun i => Satin.uncoat_avail (c.satin i) _,
     gateSlot trivial (c.valid hx), gateSlot trivial hx,
     fun i => (c.cost_peel x i).le⟩
  old := W.old.id trivial (c.valid hx)
  fee := by
    simp [Coat.fee]; rfl
  mat i p l := by
    rw [Coat.mat_peel]
    ext; simp [Matrix.one_apply, Satin.perm_apply]

lemma wrapRender (hx : W.Valid x) :
    Render .glob (-c.fee) (c.wrap x) (.basic c x) (.id _ _) 0 (fun _ => .id _) where
  leg :=
    ⟨trivial, by simp [WOp.Single], fun i => Satin.encoat_avail (c.satin i) _,
     gateSlot trivial hx, gateSlot trivial (c.valid hx),
     fun i => (c.cost_wrap x i).le⟩
  old := W.old.id trivial (c.valid hx)
  fee := by
    simp [Coat.fee]; rfl
  mat i p l := by
    rw [Coat.mat_wrap]
    ext; simp [Matrix.one_apply, Satin.perm_apply]

end BSD.P4.WX

/-! ## Zero-fee operations -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg
variable {C : Context} {W : WX C}
variable {x y u v : W.α → Wrd W.I}

variable {k : Gate W.b W.I} {f : ∀ i, WOp (x i) (y i)}

lemma reprintZero (h : W.old.Works k 0 f) :
    W.station.Works k 0 f := by
  simpa using reprintWorks h

variable (W)

lemma stampBasic : W.station.Basic where
  uniform hx hy F hu hb := reprintZero (Station.Basic.uniform (S := W.old) hx hy F hu hb)
  geo x y j _ hc g hx hy := reprintZero (Station.Basic.geo (S := W.old) x y j hc g hx hy)
  archWeight hx j s φ hl := reprintZero (Station.Basic.archWeight (S := W.old) hx j s φ hl)

lemma stampPorts : W.station.Ports where
  cutoff a j c d hh hc hd := reprintZero (Station.Ports.cutoff a j c d hh hc hd)
  reverse a j c d hh hc hd := reprintZero (Station.Ports.reverse a j c d hh hc hd)
  bettiOut a j c s hc hp := reprintZero (Station.Ports.bettiOut a j c s hc hp)
  bettiIn a j c s hc hp := reprintZero (Station.Ports.bettiIn a j c s hc hp)

end BSD.P4.WX

end
end

public section
noncomputable section

/-! ## Comparison at zero slice -/

namespace BSD.P4.WX

open P2 SharedCat Leg

variable {C : Context} (W : WX C) {w : W.α → Wrd W.I}

/-- Original model comparison. -/
noncomputable def fold (hw : W.Valid w) :
    PullSheet (LegTwist.slice 0) (C.model.X W.b W.B w) (W.XG (.clear _) w) :=
  coverSheet (.id _ _) hw hw

theorem scan_fold (hw : W.Valid w) (s : W.Probe) (x : Pt (C.model.X W.b W.B w)) :
    ((W.scan hw).test s).pt ((W.fold hw).pt x) = ((C.model.scan hw).test s).pt x :=
  (test_coverSheet (.id _ _) hw hw s x).trans (Cover.pt_id _)

noncomputable def scalarFolded :
    {f : PullSheet (LegTwist.slice 0)
         (Plain C.R W.b W.B) (W.XG (.clear _) (fun _ => 1)) //
      ∀ (s : W.Probe) (x : Pt (Plain C.R W.b W.B)),
        ((W.scan (ModelPlan.Valid.one W.b W.allows)).test s).pt (f.pt x) =
          s.scalarTest.pt x} := by
  refine ⟨(W.fold (ModelPlan.Valid.one _ W.allows)).pre (C.model.scalar W.b W.allows), ?_⟩
  intro s x
  rw [PullSheet.pt_pre, scan_fold]
  exact C.model.scalar_test _ _ _ _

end BSD.P4.WX

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
