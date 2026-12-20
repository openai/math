module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Wind
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Gear
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Cover
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-!
# Renewing to a restriction family

Use UI criterion to obtain the RF over the raw diagrams. Prescribe
generic objects on slots via pins. Compare arrows and morphisms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew.Line
open Sheet Coh Filter
universe u
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [UPTheory] [EvalTheory]
  {W D : Coh} [W.Here] [D.Here] {L : Limit U (fun _ => W) D}
  {S : GoodSet} {G : QGroup}
  {C : Clock L S G} (l : Line C) (F : PhaseRF W S G)

/-- Shift of width when building the renewed diagram. -/
abbrev b (k : ι) := C.c k - l.t

theorem shift (w k) : w + l.t + l.b k = C.width w k := by
  unfold b Clock.width; ring

abbrev raw (k : ι) : W.C.RF := F.raw C.R (l.s k) (l.b k)

theorem actual_box (B w k) :
    F.boxSlice C.R (l.s k) B (w + l.t + l.b k) = l.actual (F.boxRack C.R B) w k := by
  rw [l.shift]; rfl

theorem raw_obj (B w k) :
    (l.raw F k).obj (.slot B (w+l.t)) = (l.actual (F.boxRack C.R B) w k).obj := by
  rw [← l.actual_box]; rfl

/-- Reference for endpoint comparison. -/
abbrev refRF : D.C.RF :=
  (C.i.c.table F.fam).right l.j.tgt

variable {l F} {Y : D.C.RF}

/-- A pinned cover of the raw diagram in the limit. -/
structure Build (a : L.Cover (l.raw F) Y) : Prop where
  ready : F.Ready C.R
  law : ∀ᶠ k in U, F.RawLaw C.R (l.s k)
  test : TestRF U S (l.raw F) (C.i.c.table F.fam) 1
  rf : Y.IsRF S
  box (B w) : l.Pin (F.boxRack C.R B) w (a.pt (.slot B (w+l.t))).g

variable (l)

theorem build [L.Here] [C.i.Here] [FreeUl U] [W.Scaled] [D.Scaled]
    [W.TorComplete] [D.TorComplete] [HatTheory] [C08.CoreTheory]
    [PhaseRF.KernelTheory] [PhaseRF.PrSlotTheory] [RawTheory.{u}] [RFUITheory.{u}]
    (h : F.Ready C.R) :
    ∃ Y, ∃ a : L.Cover (l.raw F) Y, Build a := by
  have test : TestRF U S (l.raw F) (C.i.c.table F.fam) 1 :=
    RawTheory.test C.i.toStrong h C.high l.input
  have pass := RFUITheory.criterion L (fun p => (L.place p).toLines) test
  choose box pin using fun B w => l.pin w (h.boxValid B)
  have fits (j) : UP.Fits U (fun k => W.η.ob ((l.raw F k).obj j)) := .of_tendsto (test.rank j)
  let link : SlotV → L.g.UPLink
    | .tape w => L.g.upLink (fits (.tape w))
    | .slot B w => box B (w - l.t)
  have link_slot (B w) : link (.slot B (w+l.t)) = box B w := by
    change box B (w+l.t-l.t) = _
    rw [add_sub_cancel_right]
  have src (j) : (link j).src = fun k => W.η.ob ((l.raw F k).obj j) := by
    cases j with
    | tape => rfl
    | slot B w =>
      obtain ⟨w,rfl⟩ := unshift l.t w
      rw [link_slot, (pin B w).src]
      funext k
      rw [l.raw_obj]
  obtain ⟨Y,a,e⟩ := L.exists_cover (l.raw F) pass.adm pass.valid link src
  refine ⟨Y,a,h,?_,test,pass.rf a,?_⟩
  · filter_upwards [l.input.code] with k c
    exact RawTheory.law.{u} h c
  · intro B w
    rw [e, link_slot]
    exact pin B w

namespace Build
variable {l} {a : L.Cover (l.raw F) Y} (h : Build a)
include h

theorem rho : Y.ρ = F.fam.ρ := by
  have eq := tendsto_nhds_unique (a.pt (.tape 1)).r (h.test.rank (.tape 1))
  rw [SlotV.scale_tape, max_eq_left zero_le_one, mul_one, one_mul] at eq
  exact eq.trans (C.i.r (F.fam.T 1))

theorem obj (B w) :
    D.η.ob (Y.S B (w+l.t)) =
      C.i.g.ob (W.η.ob (F.fam.S B w)) * D.η.ob l.j.tgt :=
  (h.box B w).tgt

theorem obj' (B w) :
    D.η.ob (Y.S B (w+l.t)) = D.η.ob ((l.refRF F).S B w) := by
  rw [h.obj, ← C.i.eta_ob]
  rwₒ [← D.η.ob_mul]; rfl

theorem d (B w) :
    D.d (Y.S B w) = W.d (F.fam.S B w) := by
  have eq := tendsto_nhds_unique (a.pt (.slot B w)).d (h.test.degree B w)
  rw [one_mul] at eq
  exact eq.trans (C.i.d (F.fam.S B w))

theorem rad (B p u v) :
    D.η.arr ((Y.slot B).rad p (u+l.t) (v+l.t)) =
    D.η.arr (((l.refRF F).slot B).rad p u v) := by
  change _ = D.η.arr (C.i.c.arr ((F.fam.slot B).rad p u v) * l.j.tgt.id)
  rwₒ [D.η.arr_mul, D.η.arr_id, C.i.eta_arr]
  apply (a.arr (.slot B ⟨p,u+l.t,v+l.t⟩)).eta.unique
  have law := h.ready.rf.slot_laws B
  have valid := law.valid
  apply (h.box B u).transport (h.box B v) (valid.rad p u v)
    (fun k => (F.fam.slot B).rad p (C.width u k) (C.width v k))
  · exact .of_forall fun _ => valid.rad ..
  · exact .of_forall fun k => law.rad_comm (C.p k) p (by unfold Clock.width; ring)
  · filter_upwards [h.law] with k raw
    rw [← l.actual_box, ← l.actual_box, ← l.shift, ← l.shift]
    exact raw.rad ..

end Build

variable {l}

theorem Pin.natural {X X' : Rack W G} {w : ℝ} {x y : L.g.UPLink}
    (h : l.Pin X w x) (h' : l.Pin X' w y) {f} (hf : X.slot.IsHom X'.slot f)
    {r : ι → W.C.Arr}
    (over : ∀ᶠ k in U, (l.actual X w k).Over (l.actual X' w k)
      (f (C.width w k) * (l.s k).host.id) (r k)) :
    x.Arr y (fun k => W.η.arr (r k)) (C.i.g.arr (W.η.arr (f w)) * (D.η.ob l.j.tgt).id) :=
  h.transport h' (hf.on w) (fun k => f (C.width w k))
    (.of_forall fun _ => hf.on _) (.of_forall fun _ => hf.rad ..) over

namespace Build
variable {a : L.Cover (l.raw F) Y} (h : Build a)
include h

theorem res (B A w) :
    D.η.arr (Y.res B A (w+l.t)) = D.η.arr ((l.refRF F).res B A w) := by
  change _ = D.η.arr (C.i.c.arr (F.fam.res B A w) * l.j.tgt.id)
  rwₒ [D.η.arr_mul, D.η.arr_id, C.i.eta_arr]
  apply (a.arr (.res B A (w+l.t))).eta.unique
  apply (h.box B w).natural (h.box A w) (h.ready.rf.res_hom B A)
  filter_upwards [h.law] with k raw
  rw [← l.actual_box, ← l.actual_box, ← l.shift]
  exact raw.res ..

theorem hom {F' : PhaseRF W S G} {Y' : D.C.RF} {a' : L.Cover (l.raw F') Y'}
    (h' : Build a') {f} (hf : F.IsHom F' f) :
    ∃ g, Y.IsHom Y' g ∧
      ∀ B w, D.η.arr (g (.slot B (w+l.t))) =
        C.i.g.arr (W.η.arr (f (.slot B w))) * (D.η.ob l.j.tgt).id := by
  let m k := F.rawHom C.R (l.s k) (l.b k) F' f
  have ev : ∀ᶠ k in U, (l.raw F k).IsHom (l.raw F' k) (m k) :=
    h.law.mono fun _ raw => raw.isHom _ h'.ready hf
  refine ⟨_, a.isHom_hom a' ev, ?_⟩
  intro B w
  apply (a.arr_hom a' ev (.slot B (w+l.t))).eta.unique
  apply (h.box B w).natural (h'.box B w) (hf.fam.slot B)
  filter_upwards [h.law] with k raw
  rw [← l.actual_box, ← l.actual_box, ← l.shift]
  exact raw.hom _ h'.ready hf B _

end Build
end OAI.NumberTheory.BSD.RADCOM.Renew.Line
