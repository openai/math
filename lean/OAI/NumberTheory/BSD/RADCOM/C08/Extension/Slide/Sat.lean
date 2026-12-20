module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Move
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Graph
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Map

/-!
Sub and quotient slides from a witness.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh Filter Topology
namespace Diag
universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}
  {Φ : CoreAction W G}



section
omit [D.Here] [V.Here]
theorem subSlices {l : L.g.UPLink} {xs} {x} (h : l.Cut xs x) :
    l.Slices (l.sub xs) (fun i => (l.src i).subSlice (xs i)) (l.tgt.subSlice x) := by
  rw [← h.eq]
  exact ⟨.of_forall fun _ => Ob.valid_subSlice .., Ob.valid_subSlice ..,
    l.sub xs, Map.UPLink.Arr.incl l xs, Map.UPLink.Arr.id (l.sub xs)⟩

theorem quotSlices {l : L.g.UPLink} {xs} {x} (h : l.Cut xs x) :
    l.Slices (l.quot xs) (fun i => (l.src i).quotSlice (xs i)) (l.tgt.quotSlice x) := by
  rw [← h.eq]
  exact ⟨.of_forall fun _ => Ob.valid_quotSlice .., Ob.valid_quotSlice ..,
    l, Map.UPLink.Arr.id l, Map.UPLink.Arr.proj l xs⟩
end

section

omit [UPTheory]
local notation "η" => W.η.slice

variable {s : W.C.Slice} {x : W.G.Cut}

omit [W.Here] in
theorem clear_pull {A} (hs : W.Sat s) (ha : s.host = A) (h : W.Clear A (η s).lo)
    (hx : W.Clear s.obj x) : W.Clear A ((η s).pull x) := by
  subst A
  exact ⟨hs.reg_pull hx.toReg, h.neutral, by rw [hs.deg_pull hx.toReg, hx.eq, h.eq, add_zero]⟩

abbrev prePart (s : W.C.Slice) (x : W.G.Cut) : W.C.Slice :=
  s.thenDo (W.preSlice s.obj x)

omit [W.Here] in
theorem preSat (hs : W.Sat s) (hx : W.Reg s.obj x) :
    W.Sat (prePart s x) := hs.thenDo hx.preSlice rfl

theorem preFlat (hs : W.Sat s) (hx : W.Reg s.obj x) :
    (η s).Flatten ((η s).obj.subSlice x) (η (prePart s x)) := by
  have h := (hs.valid.flatten hx.preSlice.valid rfl).map W.η
  rw [hx.eta_preSlice] at h
  exact h

theorem preFlatF (hs : W.Sat s) (hx : W.Reg s.obj x)
    {A} (ha : A = (F.g.slice (η s)).obj) :
    (F.g.slice (η s)).Flatten (A.subSlice (F.g.cut x)) (F.g.slice (η (prePart s x))) := by
  have h := (preFlat hs hx).map F.g
  rw [F.g.slice_subSlice (X := (η s).obj) hx.le] at h
  subst A
  exact h

abbrev postPart (s : W.C.Slice) (x : W.G.Cut) : W.C.Slice :=
  s.thenDo (W.postSlice s.obj x)

omit [W.Here] in
theorem postSat (hs : W.Sat s) (hx : W.Reg s.obj x) :
    W.Sat (postPart s x) := hs.thenDo hx.postSlice rfl

theorem postFlat (hs : W.Sat s) (hx : W.Reg s.obj x) :
    (η s).Flatten ((η s).obj.quotSlice x) (η (postPart s x)) := by
  have h := (hs.valid.flatten hx.postSlice.valid rfl).map W.η
  rw [hx.eta_postSlice] at h
  exact h

theorem postFlatF (hs : W.Sat s) (hx : W.Reg s.obj x)
    {A} (ha : A = (F.g.slice (η s)).obj) :
    (F.g.slice (η s)).Flatten (A.quotSlice (F.g.cut x)) (F.g.slice (η (postPart s x))) := by
  have h := (postFlat hs hx).map F.g
  rw [F.g.slice_quotSlice (X := (η s).obj) hx.le] at h
  subst A
  exact h

theorem preLo (hs : W.Sat s) (hx : W.Reg s.obj x) :
    (η (prePart s x)).lo = (η s).lo := by
  rw [(preFlat hs hx).lo, Ob.lo_subSlice]; rfl

theorem preHi (hs : W.Sat s) (hx : W.Reg s.obj x) :
    (η (prePart s x)).hi = (η s).pull x := by
  rw [(preFlat hs hx).hi, Ob.hi_subSlice (X := (η s).obj) hx.le]

theorem postLo (hs : W.Sat s) (hx : W.Reg s.obj x) :
    (η (postPart s x)).lo = (η s).pull x := by
  rw [(postFlat hs hx).lo, Ob.lo_quotSlice (X := (η s).obj) hx.le]

theorem postHi (hs : W.Sat s) (hx : W.Reg s.obj x) :
    (η (postPart s x)).hi = (η s).hi := by
  rw [(postFlat hs hx).hi, Ob.hi_quotSlice, hs.eta.pull_full]

end

variable [FreeUl U] [Pack.Theory.{u}]
variable {P Q : Pack F L} {x : D.G.Cut} {r : ι → W.G.Cut}

theorem clear_rec (hn : Q.NL) (hw : Q.Wit x)
    (he : ∀ᶠ i in U, W.Clear (Q.n i) (r i))
    (hc : Q.g.Cut (fun i => F.g.cut (r i)) x) :
    Q.b.Recover (fun i => F.g.cut (r i)) x := by
  have h : ∀ᶠ i in U, V.Clear (Q.src i) (F.g.cut (r i)) :=
    (hn.eq.and he).mono fun _ hi => hi.1.symm ▸ F.clear hi.2
  refine ⟨hc, hw.reg, h.mono fun _ hi => hi.toReg, ?_⟩
  rw [(hn.clear hw).eq]
  exact tendsto_const_nhds.congr' (h.mono fun _ hi => hi.eq.symm)

namespace Pack
variable {S : Pack F L} {f : D.G.Arr}

theorem of_mono (h : S.Tight P f) (g : Q.Tight P f) (m : f.Mono)
    (e : S.tgt = Q.tgt) : S.Same Q := by
  refine ⟨e, g.cancel_mono m ?_ ?_⟩
  · simp only [base, e]; wt
  · rw [Sheet.Arr.comp_id h.on.src]
    exact h.toGraph

theorem of_epi (h : P.Tight S f) (g : P.Tight Q f) (m : f.Epi)
    (e : S.tgt = Q.tgt) : S.Same Q := by
  refine ⟨e, h.cancel_epi m ?_ ?_⟩
  · simp only [base, e]; wt
  · rw [Sheet.Arr.id_comp h.on.tgt]
    exact g.toGraph

end Pack

theorem shadow_pre (hn : Q.NL) (hs : Q.Same P) (hw : P.Wit x)
    (he : ∀ᶠ i in U, W.Clear (Q.n i) (r i))
    (hc : Q.g.Cut (fun i => F.g.cut (r i)) x) :
    ∃ S : Pack F L, S.NL ∧ S.Same (P.pre x) ∧
      S.n = (fun i => W.pre (Q.n i) (r i)) ∧
      S.g = Q.g.sub (fun i => F.g.cut (r i)) := by
  have k := clear_rec hn (hs.symm.wit hw) he hc
  have e : ∀ᶠ i in U, k.pre.src i = F.c.ob (W.pre (Q.n i) (r i)) := by
    filter_upwards [hn.eq, he] with i a b
    unfold Pack.src at a
    simp only [k.src_pre]
    rw [a, F.ob_pre b.toReg]
  let S : Pack F L := ⟨k.pre, _, .of_ae ((he.and e).mono fun _ h =>
    ⟨h.1.neutral_pre, h.2.symm ▸ F.eta_ob _⟩)⟩
  have hsn : S.NL := ⟨e⟩
  refine ⟨S, hsn, ?_, rfl, rfl⟩
  have t : S.Tight Q (Q.base.incl x) := by
    apply Pack.linkTightNL hsn hn
      (fs := fun i => (W.η.ob (Q.n i)).incl (r i))
    · apply k.incl.congr
      filter_upwards [hn.eq, he] with i a b
      unfold Pack.src at a
      rw [F.g.arr_inclT b.le, a, F.eta_ob]
    · exact he.mono fun _ b => b.toReg.integral_incl
  rw [hs.base] at t
  refine Pack.of_mono ((Pack.Same.refl S).tight_congr hs t) hw.incl (Ob.mono_incl ..) ?_
  change D.pre Q.tgt x = _
  rw [hw.pre_tgt, hs.eq]

theorem shadow_post (hn : Q.NL) (hs : Q.Same P) (hw : P.Wit x)
    (he : ∀ᶠ i in U, W.Clear (Q.n i) (r i))
    (hc : Q.g.Cut (fun i => F.g.cut (r i)) x) :
    ∃ S : Pack F L, S.NL ∧ S.Same (P.post x) ∧
      S.n = (fun i => W.post (Q.n i) (r i)) ∧
      S.g = Q.g.quot (fun i => F.g.cut (r i)) := by
  have k := clear_rec hn (hs.symm.wit hw) he hc
  have e : ∀ᶠ i in U, k.post.src i = F.c.ob (W.post (Q.n i) (r i)) := by
    filter_upwards [hn.eq, he] with i a b
    unfold Pack.src at a
    simp only [k.src_post]
    rw [a, F.ob_post b.toReg]
  let S : Pack F L := ⟨k.post, _, .of_ae ((he.and e).mono fun _ h =>
    ⟨h.1.neutral_post, h.2.symm ▸ F.eta_ob _⟩)⟩
  have hsn : S.NL := ⟨e⟩
  refine ⟨S, hsn, ?_, rfl, rfl⟩
  have t : Q.Tight S (Q.base.proj x) := by
    apply Pack.linkTightNL hn hsn
      (fs := fun i => (W.η.ob (Q.n i)).proj (r i))
    · apply k.projG.congr
      filter_upwards [hn.eq, he] with i a b
      unfold Pack.src at a
      rw [F.g.arr_projT b.le, a, F.eta_ob]
    · exact he.mono fun _ b => b.toReg.integral_proj
  rw [hs.base] at t
  refine Pack.of_epi (hs.tight_congr (Pack.Same.refl S) t) hw.proj (Ob.epi_proj ..) ?_
  change D.post Q.tgt x = _
  rw [hw.post_tgt, hs.eq]

namespace Slide.Shows

variable {s : Slide F L G} {c : ι → ℝ} {B : ZSeq G ι → D.C.Ob} {v : ZSeq G ι → ι → W.G.Cut}
    (h : s.Shows Φ c P B) (hw : P.Wit x)
    (w : s.Witness Φ c x r v)

include h hw w

public theorem bare_pre :
    Bare Φ c (P.pre x) (fun z => D.pre (B z) x) := by
  obtain ⟨S, ns, ss, ne, ge⟩ := shadow_pre h.shadow_nl h.shadow_same hw
    ((h.clear_obj.and w.clear).mono fun _ k => k.1 ▸ k.2) w.clear_cut
  let t : Slide F L G := {
    host := s.host
    slice z i := prePart (s.slice z i) (v z i)
    clear i := prePart (s.clear i) (r i)
    shadow := S
    link z := (w.recover z).pre }
  have reg (z) : D.Reg (B z) x := h.tgt z ▸ (w.recover z).reg
  refine bare (s := t) {
    nl := h.nl.pre hw
    bundle z := (reg z).bundle_pre
    eta z := ?_
    shadow_nl := ns
    shadow_same := ss
    clear_host := h.clear_host
    clear_sat := (h.clear_sat.and w.clear).mono fun _ k => preSat k.1 k.2.toReg
    clear_obj := ?_
    clear_lo := ?_
    clear_hi := ?_
    host := h.host
    sat z := ((h.sat z).and (w.reg z)).mono fun _ k => preSat k.1 k.2
    lo := h.lo.changeCut fun z => ((h.sat z).and (w.reg z)).mono fun _ k =>
      (preLo k.1 k.2).symm
    hi := w.dancing.changeCut fun z => ((h.sat z).and (w.reg z)).mono fun _ k =>
      (preHi k.1 k.2).symm
    src z := ?_
    tgt z := congrArg (D.pre · x) (h.tgt z)
    align z := ?_
  }
  · rw [Pack.base, hw.pre_tgt, hw.reg.eta_pre, (reg z).eta_pre, h.eta]
  · filter_upwards [h.clear_obj] with i e
    change W.pre (s.clear i).obj (r i) = S.n i
    rw [ne, e]
  · filter_upwards [h.clear_sat, h.clear_lo, w.clear] with i a b d
    exact (preLo a d.toReg).symm ▸ b
  · filter_upwards [h.clear_sat, h.clear_lo, w.clear, h.clear_host] with i a b d e
    exact (preHi a d.toReg).symm ▸ clear_pull a e b d
  · filter_upwards [h.src z, w.reg z, w.shifted z] with i e a b
    change V.pre ((s.link z).src i) (F.g.cut (v z i)) = _
    rw [e, ← F.ob_pre b]
    exact congrArg F.c.ob ((W.place none).pre_shift _ a)
  · have hl := subSlices (w.recover z).cut
    rw [(h.align z).eq] at hl
    change Endpt.Align _ _ S.g _
    rw [ge]
    refine (h.align z).flatten ?_ ?_ hl (subSlices w.clear_cut)
    · filter_upwards [h.sat z, w.reg z, (h.align z).src.eq] with i a b e
      exact preFlatF a b e
    · filter_upwards [h.clear_sat, w.clear, (h.align z).tgt.eq] with i a b e
      exact preFlatF a b.toReg e

public theorem bare_post :
    Bare Φ c (P.post x) (fun z => D.post (B z) x) := by
  obtain ⟨S, ns, ss, ne, ge⟩ := shadow_post h.shadow_nl h.shadow_same hw
    ((h.clear_obj.and w.clear).mono fun _ k => k.1 ▸ k.2) w.clear_cut
  let t : Slide F L G := {
    host := s.host
    slice z i := postPart (s.slice z i) (v z i)
    clear i := postPart (s.clear i) (r i)
    shadow := S
    link z := (w.recover z).post }
  have reg (z) : D.Reg (B z) x := h.tgt z ▸ (w.recover z).reg
  refine bare (s := t) {
    nl := h.nl.post hw
    bundle z := (reg z).bundle_post
    eta z := ?_
    shadow_nl := ns
    shadow_same := ss
    clear_host := h.clear_host
    clear_sat := (h.clear_sat.and w.clear).mono fun _ k => postSat k.1 k.2.toReg
    clear_obj := ?_
    clear_lo := ?_
    clear_hi := ?_
    host := h.host
    sat z := ((h.sat z).and (w.reg z)).mono fun _ k => postSat k.1 k.2
    lo := w.dancing.changeCut fun z => ((h.sat z).and (w.reg z)).mono fun _ k =>
      (postLo k.1 k.2).symm
    hi := h.hi.changeCut fun z => ((h.sat z).and (w.reg z)).mono fun _ k =>
      (postHi k.1 k.2).symm
    src z := ?_
    tgt z := congrArg (D.post · x) (h.tgt z)
    align z := ?_
  }
  · rw [Pack.base, hw.post_tgt, hw.reg.eta_post, (reg z).eta_post, h.eta]
  · filter_upwards [h.clear_obj] with i e
    change W.post (s.clear i).obj (r i) = S.n i
    rw [ne, e]
  · filter_upwards [h.clear_sat, h.clear_lo, w.clear, h.clear_host] with i a b d e
    exact (postLo a d.toReg).symm ▸ clear_pull a e b d
  · filter_upwards [h.clear_sat, h.clear_hi, w.clear] with i a b d
    exact (postHi a d.toReg).symm ▸ b
  · filter_upwards [h.src z, w.reg z, w.shifted z] with i e a b
    change V.post ((s.link z).src i) (F.g.cut (v z i)) = _
    rw [e, ← F.ob_post b]
    exact congrArg F.c.ob ((W.place none).post_shift _ a)
  · have hl := quotSlices (w.recover z).cut
    rw [(h.align z).eq] at hl
    change Endpt.Align _ _ S.g _
    rw [ge]
    refine (h.align z).flatten ?_ ?_ hl (quotSlices w.clear_cut)
    · filter_upwards [h.sat z, w.reg z, (h.align z).src.eq] with i a b e
      exact postFlatF a b e
    · filter_upwards [h.clear_sat, w.clear, (h.align z).tgt.eq] with i a b e
      exact postFlatF a b.toReg e

end Slide.Shows
end
end Diag

end OAI.NumberTheory.BSD.RADCOM
