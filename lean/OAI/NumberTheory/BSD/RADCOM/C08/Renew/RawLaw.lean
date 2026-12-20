module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Slice
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpCut
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.FlowOps
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Relations
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Red

/-! # Arrows on tape and hat slices, before taking limits -/

public section

set_option linter.unusedSectionVars false

noncomputable section
open OAI.NumberTheory.BSD.RADCOM Sheet OAI.NumberTheory.HeckeWeil.AR Coh Renew PhaseRF

namespace OAI.NumberTheory.BSD.RADCOM

variable {W : Coh}

/-- Sharpness passes to arrows induced on constant-rank intervals. -/
theorem Coh.Place.Sharp.of_slice_over [W.Strict] {s t : W.C.Slice}
    {v : W.Place} {f g : W.C.Arr} {lo hi : ℝ}
    (hf : v.Sharp s.host t.host f lo hi)
    (hs : W.Sat s) (ht : W.Sat t) (h : s.Over t f g)
    (em : W.r s.mid = W.r t.mid) (eo : W.r s.obj = W.r t.obj) :
    v.Sharp s.obj t.obj g lo hi := by
  obtain ⟨a,ha,hi,hp⟩ := h.sq
  have ia : W.Isogeny s.mid t.mid a := by
    refine Isogeny.of_mono ha ht.mid (Arr.Mono.of_comp (g := t.i) ?_) em.ge
    rw [← hi]
    exact hf.mono.comp hs.valid.mono (hs.valid.i.tgt.trans hf.on.src.symm)
  have sa := hf.of_square_sat_mono ia hs.valid.i ht.valid.i ht.valid.mono hs.hi ht.hi hi.symm
  have hg := h.obj
  have epi : (W.η.arr g).Epi := by
    refine Arr.Epi.of_comp (f := W.η.arr s.p) ?_
    rwₒ [← W.η.arr_compT, hp, W.η.arr_compT]
    exact (W.η.epi_arrT ht.valid.epi).comp ia.generic.epi (by wt)
  refine sa.of_square_epi ⟨hs.obj,ht.obj,hg,epi.iso_of_le ?_⟩ hs.valid.p ht.valid.p
    hs.valid.epi ht.valid.epi hp
  rw [(W.η.arr_on hg).src, (W.η.arr_on hg).tgt]
  exact eo.le

private theorem over_laws {C : Sheet} {P : GoodSet} {X Y : C.RF}
    (s : SlotV → C.Slice) (hs : ∀ i, (s i).Valid)
    (x : ∀ i, X.obj i = (s i).host) (y : ∀ i, Y.obj i = (s i).obj)
    (h : ∀ e : SlotE, (s e.src).Over (s e.tgt) (X.arr e) (Y.arr e))
    (hx : X.RFLaws P) : Y.RFLaws P := by
  choose a ha hi hp using fun e => (h e).sq
  let Z : C.RF := ⟨fun i => (s i).mid, a⟩
  have hz : Z.RFLaws P := hx.of_mono ha (m := fun i => (s i).i)
    ⟨fun i => by rw [x]; exact (hs i).i, fun e => (hi e).symm⟩ (fun i => (hs i).mono)
  refine hz.of_epi ?_ (m := fun i => (s i).p)
    ⟨fun i => by rw [y]; exact (hs i).p, fun e => (hp e).symm⟩ (fun i => (hs i).epi)
  intro e
  rw [y,y]
  exact (h e).obj

section
variable {C : Sheet} {P : GoodSet}

private theorem reindex_radial {X : C.Radial} (hx : X.RadialLaws P) (b : ℝ) :
    (show C.Radial from ⟨fun u => X.obj (u+b), fun e => X.arr (addRad b e)⟩).RadialLaws P where
  valid e := hx.valid (addRad b e)
  rad_zero {p u v} h := hx.rad_zero (p := p) (u := u+b) (v := v+b) (by simpa using h)
  rad_self hp u := hx.rad_self hp (u+b)
  rad_comp p _ _ _ hu hv := hx.rad_comp p (by gcongr) (by gcongr)
  rad_comm p q _ _ _ _ h := hx.rad_comm p q (by simpa using h)

private theorem reindex_laws {X : C.RF} (hx : X.RFLaws P) (b : ℝ) :
    (reindex X b).RFLaws P where
  tape_laws := reindex_radial hx.tape_laws b
  slot_laws B := reindex_radial (hx.slot_laws B) b
  eval_hom B := ⟨fun _ => (hx.eval_hom B).on _,
    fun e => (hx.eval_hom B).comm (addRad b e)⟩
  res_hom B A := ⟨fun _ => (hx.res_hom B A).on _,
    fun e => (hx.res_hom B A).comm (addRad b e)⟩
  res_zero h w := hx.res_zero h (w+b)
  res_self B w := hx.res_self B (w+b)
  res_comp ha hd w := hx.res_comp ha hd (w+b)
  res_eval ha w := hx.res_eval ha (w+b)
end

namespace PhaseRF

variable [EvalTheory] [W.Here] [W.Scaled] [W.TorComplete]
    [InputThm] [KernelTheory] [PrSlotTheory] [C08.SectionTheory] [HatTheory]
    {S : GoodSet} {G : QGroup} {F F' : PhaseRF W S G}
    {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
    (h : F.Ready R) {s : W.C.Slice} (c : Coded R.rotor.action s)
    {p q : Nat.Primes} {b d u v w : ℝ} {B A : Box} {P : Profile G}

variable (F R s) in
abbrev gammaSlice (w) := F.rawSlice R s (.tape w)

namespace Ready
include h c

theorem gammaHatted (w) :
    Hatted (F.fam.T w) (F.Γ R w) s (F.gammaSlice R s w) :=
  have x := ((h.input w).clear_Γ c.lo.core).toReg
  have y := ((h.input w).clear_Γ c.hi.core).toReg
  have l := (h.input w).Γ_mono c.lo.core c.hi.core (W.η.slice s).lo_le_hi
  ⟨x.slice y l, rfl, x.eta_lo_slice y l, x.eta_hi_slice y l⟩

theorem gammaPlain (w) : Plain (F.gammaSlice R s w) := by
  have x := h.gammaHatted c w
  refine ⟨x.sat, ?_, ?_⟩
  · rw [x.lo, x.host]
    exact (h.input w).clear_Γ c.lo.core
  · rw [x.hi, x.host]
    exact (h.input w).clear_Γ c.hi.core

theorem gammaHi (w) :
    len (W.η.slice (F.gammaSlice R s w)).hi =
      F.fam.ρ * W.cap s.host (W.η.slice s).hi (max w 0) := by
  rw [(h.gammaHatted c w).hi]
  exact (h.input w).len_Γ c.hi.core

theorem gammaLo (w) :
    len (W.η.slice (F.gammaSlice R s w)).lo =
      F.fam.ρ * W.cap s.host (W.η.slice s).lo (max w 0) := by
  rw [(h.gammaHatted c w).lo]
  exact (h.input w).len_Γ c.lo.core

theorem rawNeutralHost : W.Neutral s.host := by
  obtain ⟨_, hx, _⟩ := c.lo.core.hasOrbit
  exact Rotor.Family.neutral hx

theorem rawWeak : (F.fam.right s.host).WeakRF S :=
  h.rf.right (h.rawNeutralHost c)

theorem span_eval (hm : F.Mark B P) (w) :
    (F.gammaSlice R s w).Span (F.hatSlice R s B P w) (F.prEval B P w * s.host.id) := by
  have x := h.gammaHatted c w
  have y := h.hatted c hm w
  refine x.sat.span y.sat (((h.ps.eval hm.regular B).on w).mul (by wt)) ?_ ?_
  · rw [x.lo,y.lo]
    exact h.hats.eval hm w c.lo
  · rw [x.hi,y.hi]
    exact h.hats.eval hm w c.hi

theorem span_rad (hm : F.Mark B P) (hp : p ∈ S) (hu : u ≤ v) :
    (F.hatSlice R s B P u).Span (F.hatSlice R s B P v)
      ((F.prSlot B P).rad p u v * s.host.id) := by
  have x := h.hatted c hm u
  have y := h.hatted c hm v
  refine x.sat.span y.sat (((h.ps.flow hm.regular B).sharp hp hu).on.mul (by wt)) ?_ ?_
  · rw [x.lo,y.lo]
    exact ((h.hats.stable hm c.lo).map_eq hp hu).le
  · rw [x.hi,y.hi]
    exact ((h.hats.stable hm c.hi).map_eq hp hu).le

theorem rMid (hm : F.Mark B P) (w) :
    W.r (F.hatSlice R s B P w).mid = F.fam.ρ * P.mass * len (W.η.slice s).hi := by
  have x := h.hatted c hm w
  rw [x.sat.r_mid, x.hi, (h.hats.indu hm w).length c.hi, h.rank_PS hm]

theorem rawProfileSharp (hm : F.Mark B P) (hp : p ∈ S) (hu : u ≤ v) :
    (W.place p).Sharp (F.hatSlice R s B P u).obj (F.hatSlice R s B P v).obj
      ((F.hatSlice R s B P u).act (F.hatSlice R s B P v)
        ((F.prSlot B P).rad p u v * s.host.id))
      (B.lowDepth p (v-u)) (B.highDepth p (v-u)) :=
  (((h.ps.flow hm.regular B).right c.sat.host).sharp hp hu).of_slice_over
    (h.hatted c hm u).sat (h.hatted c hm v).sat (h.span_rad c hm hp hu).over
    (by rw [h.rMid c hm,h.rMid c hm]) (by rw [h.r_hat c hm,h.r_hat c hm])

theorem rawSharp (b B) (hp : p ∈ S) (hu : u ≤ v) :
    (W.place p).Sharp ((F.raw R s b).S B u) ((F.raw R s b).S B v)
      (((F.raw R s b).slot B).rad p u v)
      (B.lowDepth p (v-u)) (B.highDepth p (v-u)) := by
  have f := h.rawProfileSharp c (h.mark_box B) hp (show u+b ≤ v+b by gcongr)
  rw [h.ps.slot_box,h.hatSlice_box,h.hatSlice_box,add_sub_add_right_eq_sub] at f
  exact f

theorem gammaPreHi (hp : p ∈ S) (hu : u ≤ v) :
    (W.η.arr ((F.fam.right s.host).tape.rad p u v)).comap
      (W.η.slice (F.gammaSlice R s v)).hi =
        (W.η.slice (F.gammaSlice R s u)).hi := by
  rw [(h.gammaHatted c v).hi, (h.gammaHatted c u).hi]
  exact h.Γ_rad c.hi hp hu

theorem gammaPreLo (hp : p ∈ S) (hu : u ≤ v) :
    (W.η.arr ((F.fam.right s.host).tape.rad p u v)).comap
      (W.η.slice (F.gammaSlice R s v)).lo =
        (W.η.slice (F.gammaSlice R s u)).lo := by
  rw [(h.gammaHatted c v).lo, (h.gammaHatted c u).lo]
  exact h.Γ_rad c.lo hp hu

theorem rawSat : ∀ i, W.Sat (F.rawSlice R s i)
  | .tape w => (h.gammaPlain c w).sat
  | .slot B w => (h.box_hatted c B w).sat

omit h c in
private theorem rawHost (F : PhaseRF W S G) (R : Rotation (W.evalBase S) G) s i :
    (F.fam.right s.host).obj i = (F.rawSlice R s i).host := by cases i <;> rfl

theorem rawOver (e : SlotE) :
    (F.rawSlice R s e.src).Over (F.rawSlice R s e.tgt)
      ((F.fam.right s.host).arr e) ((F.unshifted R s).arr e) := by
  apply Slice.Span.over
  let X := F.fam.right s.host
  have hx := h.rawWeak c
  by_cases z : X.arr e = (X.obj e.src).zero (X.obj e.tgt)
  · rw [z,rawHost,rawHost]
    exact ((h.rawSat c _).valid.over_zero (h.rawSat c _).valid).span
  match e with
  | .eval B w =>
    have a := h.span_eval c (h.mark_box B) w
    rw [h.hatSlice_box,h.ps.eval_box] at a
    exact a
  | .slot B ⟨p,u,v⟩ =>
    have y : p ∈ S ∧ u ≤ v := Classical.byContradiction fun n => z ((hx.slot_laws B).rad_zero n)
    have a := h.span_rad c (h.mark_box B) y.1 y.2
    rw [h.hatSlice_box,h.hatSlice_box,h.ps.slot_box] at a
    exact a
  | .tape ⟨p,u,v⟩ =>
    have y : p ∈ S ∧ u ≤ v := Classical.byContradiction fun n => z (hx.tape_laws.rad_zero n)
    refine (h.gammaPlain c u).sat.span (h.gammaPlain c v).sat (hx.valid.tape.rad p u v) ?_ ?_
    · rw [← h.gammaPreLo c y.1 y.2, Arr.map_comap]
      exact inf_le_right
    · rw [← h.gammaPreHi c y.1 y.2, Arr.map_comap]
      exact inf_le_right
  | .res B A w =>
    have y : A ≤ B := Classical.byContradiction fun n => z (hx.res_zero n w)
    have x := h.box_hatted c B w
    have t := h.box_hatted c A w
    refine x.sat.span t.sat (hx.valid.res B A w) ?_ ?_
    · rw [x.lo,t.lo]; exact (h.hats.res y w c.lo).le
    · rw [x.hi,t.hi]; exact (h.hats.res y w c.hi).le

theorem rawLaws (b) : (F.raw R s b).RFLaws S :=
  reindex_laws (over_laws _ (fun i => (h.rawSat c i).valid)
    (rawHost F R s) (fun _ => rfl) (h.rawOver c) (h.rawWeak c).toRFLaws) b

theorem redRawOver (p : Nat.Primes) (d : ℝ) (e : SlotE) :
    ((W.place p).redSlice d (F.rawSlice R s e.src)).Over
      ((W.place p).redSlice d (F.rawSlice R s e.tgt))
      ((W.place p).redArr d ((F.fam.right s.host).arr e))
      ((W.place p).redArr d ((F.unshifted R s).arr e)) :=
  (h.rawSat c _).red_over _ _ (h.rawSat c _) (h.rawOver c e)

private theorem rawOverCross (b) (hp : p ∈ S) (hd : 0 ≤ d)
    (hx : Box.Cross p d B A) (w) :
    ((W.place p).redSlice d (F.boxSlice R s B (w+b))).Over
      ((W.place p).redSlice d (F.boxSlice R s A (w+b)))
      ((F.fam.right s.host).cross p d B A (w+b)) (F.rawCross R s b p d B A w) := by
  apply Slice.Span.over
  have x := h.box_hatted c B (w+b)
  have y := h.box_hatted c A (w+b)
  refine ⟨x.sat.red .., y.sat.red .., Table.cross_on .., ?_, ?_⟩
  · rw [← x.sat.spec_lo hd, ← y.sat.spec_lo hd, x.lo,y.lo]
    exact (h.hats.cross hp hd hx _ c.lo).le
  · rw [← x.sat.spec_hi hd, ← y.sat.spec_hi hd, x.hi,y.hi]
    exact (h.hats.cross hp hd hx _ c.hi).le

omit h c in
private theorem unique {C : Sheet} {s t : C.Slice} {f g f' g'}
    (x : s.Over t f g) (y : s.Over t f' g') (e : f = f') : g = g' :=
  x.unique (e ▸ y)

private theorem rawIsCross (b) (hp : p ∈ S) (hd : 0 ≤ d) (hx : Box.Cross p d B A) :
    (F.raw R s b).IsCross p d B A (F.rawCross R s b p d B A) := by
  have x := (h.rawWeak c).isCross hp hd hx
  have y := h.rawOverCross c b hp hd hx
  have o := h.redRawOver c p d
  exact {
    on w := (y w).obj
    eval w := unique ((y w).comp (o (.eval B (w+b)))) (o (.eval A (w+b))) (x.eval _)
    rad q u v := unique ((y v).comp (o (.slot B ⟨q,u+b,v+b⟩)))
      ((o (.slot A ⟨q,u+b,v+b⟩)).comp (y u)) (x.rad _ _ _)
  }

private theorem rawHomOver (h' : F'.Ready R) {f} (hf : F.IsHom F' f) (i : SlotV) :
    (F.rawSlice R s i).Span (F'.rawSlice R s i) (f i * s.host.id) := by
  cases i with
  | tape w =>
    have x := h.gammaHatted c w
    have y := h'.gammaHatted c w
    refine x.sat.span y.sat ((hf.fam.on _).mul (by wt)) ?_ ?_
    · rw [x.lo,y.lo]; exact h.Γ_hom c.lo h' hf w
    · rw [x.hi,y.hi]; exact h.Γ_hom c.hi h' hf w
  | slot B w =>
    have x := h.box_hatted c B w
    have y := h'.box_hatted c B w
    refine x.sat.span y.sat ((hf.fam.on _).mul (by wt)) ?_ ?_
    · rw [x.lo,y.lo]; exact h.hats.hom h' hf B w c.lo
    · rw [x.hi,y.hi]; exact h.hats.hom h' hf B w c.hi

theorem rawLaw : F.RawLaw R s where
  rad b B p u v := h.rawOver c (.slot B ⟨p,u+b,v+b⟩)
  res b B A w := h.rawOver c (.res B A (w+b))
  cross b _ hp _ hd _ _ hx := h.rawOverCross c b hp hd hx
  isCross b _ hp _ hd _ _ hx := h.rawIsCross c b hp hd hx
  hom b _ h' _ hf B w := (h.rawHomOver c h' hf (.slot B (w+b))).over
  isHom b F' h' f hf := by
    have k := hf.fam.right h.rf.valid h'.rf.valid (show s.host.id :ₒ _ ⟶ _ from ⟨rfl,rfl⟩)
    have x i := (h.rawHomOver c h' hf i).over
    refine ⟨fun i => (x (addWidth b i)).obj, fun e => ?_⟩
    have comm (u : SlotE) := unique ((x _).comp (h.rawOver c u))
      ((h'.rawOver c u).comp (x _)) (k.comm u)
    have y := comm (addEdge b e)
    cases e <;> exact y

end Ready
end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
