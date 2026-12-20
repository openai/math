module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Transfer
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Local
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.CoverDiag
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Red
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Align

/-!
# Local comparison of renewed slots

We also have a cover of the reference RF (the pushed-forward old RF,
tensored by the neutral comparison line). Hence crossings pass
there too. Use local endpoint comparison after escape by varying
radix, to obtain specializing isos and crossing comparison.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Filter
universe u

namespace Line
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [UPTheory] [EvalTheory]
  {W D : Coh} [W.Here] [D.Here] {L : Limit U (fun _ => W) D}
  {S : GoodSet} {G : QGroup}
  {C : Clock L S G}
  (l : Line C) (F : PhaseRF W S G)

/-- Diagram at each index for the reference RF. -/
def old (k : ι) : W.C.RF := F.fam.right (l.j.src k)

def dropMap (B : Box) (w : ℝ) (k : ι) : W.C.Arr :=
  C.escape (F.boxRack C.R B) w k * (l.j.src k).id

def bindJ : L.BBind l.j.src l.j.tgt :=
  .ofLink l.j.tighten rfl rfl rfl

namespace Build
variable {l F} {Y : D.C.RF} {a : L.Cover (l.raw F) Y} (h : Build a)
include h

/-- Cover of reference RF. -/
def refCover : L.Cover (l.old F) (l.refRF F) :=
  (C.i.cover h.ready.rf.valid h.ready.rf.bundle).right l.bindJ

theorem refValid : (l.refRF F).IsRF S :=
  h.test.refRF.right l.input.neutral

theorem ref_same (i) :
    (C.i.link (W.η.ob (F.fam.obj i)) * l.j.g).Same (h.refCover.pt i).g := by
  change Sheet.Map.UPLink.Same _ (((C.i.cover h.ready.rf.valid h.ready.rf.bundle).right l.bindJ).pt i).g
  rw [Ultra.Cover.pt_right, Ultra.Diag.pt_cover, bindJ, Ultra.BBind.link_ofLink]
  exact Sheet.Map.UPLink.Same.mul (.refl _) l.j.same_tighten.g

section
variable {p : Nat.Primes} (hp : p ∈ S) {d : ℝ} (hd : 0 ≤ d)
include hp hd

theorem localMatch (B w) :
    LocalMatch (W.place p) d (h.refCover.pt (.slot B w)) (a.pt (.slot B (w+l.t)))
      (l.cylinder (F.boxRack C.R B) w) (l.actual (F.boxRack C.R B) w) (l.dropMap F B w)
      ((C.spool (F.boxRack C.R B) w).g * l.j.g) where
  sat_x := (l.hats w (h.box B w).valid).mono fun _ hk => hk.2.sat
  sat_y := (l.hats w (h.box B w).valid).mono fun _ hk => hk.1.sat
  host := (l.hosts w _).mono fun _ hk => hk.symm
  src := .of_forall (l.raw_obj F B w)
  on := by
    filter_upwards [C.flight w (h.box B w).valid, l.input.src] with k f e
    exact f.on.mul ⟨rfl,e⟩
  iso := by
    filter_upwards [C.rises w, C.escapes p] with k r ne
    rw [dropMap, Place.redArr_mul]
    exact (h.ready.rf.other B hp (C.good k) ne r d hd).mul (Ob.iso_id _)
  align := (h.box B w).align.symm
  pass := by
    have g := (C.winds w (h.box B w).valid).arr.mul (.id l.j.g)
    rw [← Ob.id_mul] at g
    rw [Ultra.BLink.eta_tgt, ← (h.ref_same _).tgt]
    apply (g.same (h.ref_same (.slot B w)) (.refl _)).congr
    filter_upwards [l.j.eta_src] with k e
    rwₒ [dropMap, W.η.arr_mul, W.η.arr_id, e]

omit h hp hd [UPTheory] [EvalTheory] [W.Here] in
private theorem cylOver (v : W.Place) (d) {X Y : W.C.Ob} {s : W.C.Slice} (hs : s.Valid)
    (vx : (v.redSlice d (X.whole * s)).Valid)
    (vy : (v.redSlice d (Y.whole * s)).Valid)
    {m} (hm : m :ₒ v.red d X ⟶ v.red d Y) :
    (v.redSlice d (X.whole * s)).Over (v.redSlice d (Y.whole * s))
      (m * s.host.id) (m * s.obj.id) := by
  rw [Place.redSlice, ← mul_assoc, ← Slice.whole_mul] at vx
  rw [Place.redSlice, ← mul_assoc, ← Slice.whole_mul] at vy
  rw [Place.redSlice, ← mul_assoc, ← Slice.whole_mul,
      Place.redSlice, ← mul_assoc, ← Slice.whole_mul]
  exact (Slice.over_whole hm).mul_of_valid hs.over_id vx vy

variable {B A : Box} (ha : Box.Cross p d B A)
include ha

theorem square (w) :
    ∀ᶠ k in U, LocalMatch.Square (W.place p) d
      (l.cylinder (F.boxRack C.R B) w k) (l.actual (F.boxRack C.R B) w k) (l.dropMap F B w k)
      (l.cylinder (F.boxRack C.R A) w k) (l.actual (F.boxRack C.R A) w k) (l.dropMap F A w k)
      ((l.old F k).cross p d B A w)
      (F.rawCross C.R (l.s k) (l.b k) p d B A (w+l.t)) := by
  filter_upwards [(h.localMatch hp hd B w).sat_x, (h.localMatch hp hd A w).sat_x,
    l.input.plain, l.input.src, l.input.host, h.law] with k vx vy s e host law
  have on := F.fam.cross_on p d B A (C.width w k)
  refine ⟨_,_, cylOver _ _ s.sat.valid (vx.red ..) (vy.red ..) on, ?_, ?_⟩
  · rw [← h.ready.rf.cross_right s.lo.neutral hp hd ha, ← host,
      ← l.actual_box, ← l.actual_box, ← l.shift]
    exact law.cross _ hp hd ha _
  · rw [dropMap, dropMap, old, e, h.ready.rf.cross_right s.neutral hp hd ha,
      Place.redArr_mul, Place.redArr_mul]
    have esc (E) : C.escape (F.boxRack C.R E) w k =
        (F.fam.slot E).rad (C.p k) w (C.width w k) := rfl
    rw [esc, esc]
    have := (h.ready.rf.valid.slot B).rad (C.p k) w (C.width w k)
    have := (h.ready.rf.valid.slot A).rad (C.p k) w (C.width w k)
    have := F.fam.cross_on p d B A w
    rwₒ [← Arr.comp_mul_id, ← Arr.comp_mul_id]
    rw [← (h.ready.rf.isCross hp hd ha).rad]

theorem cross [RFUITheory.{u}] [FreeUl U] [L.Here] (w) :
    Y.cross p d B A (w+l.t) ⊚ matchArrow l.t (l.refRF F) Y B w p d =
      matchArrow l.t (l.refRF F) Y A w p d ⊚ (l.refRF F).cross p d B A w := by
  have old : ∀ᶠ k in U, (l.old F k).IsCross p d B A ((l.old F k).cross p d B A) := by
    filter_upwards [l.input.src, l.input.plain] with k e s
    rw [Line.old, e]
    exact (h.ready.rf.right s.neutral).isCross hp hd ha
  have raw : ∀ᶠ k in U, (l.raw F k).IsCross p d B A
      (F.rawCross C.R (l.s k) (l.b k) p d B A) :=
    h.law.mono fun _ law => law.isCross _ hp hd ha
  have loc := L.place p
  exact (h.localMatch hp hd B w).cross (h.localMatch hp hd A w) loc hd
    (RFUITheory.cross h.refCover h.refValid.toWeakRF hp hd ha loc.toLines old w)
    (RFUITheory.cross a h.rf.toWeakRF hp hd ha loc.toLines raw (w+l.t))
    (h.square hp hd ha w)

end
end Build
end Line

public theorem buildMatchTheory [RFUITheory.{u}] : BuildMatchTheory.{u} where
  matching := by
    intro ι _ _ _ U _ W D _ _ _ _ _ _ L _ S G C _ l F Y a h
    refine ⟨h.obj', h.rad, h.res, ?_, fun hp _ hd _ _ ha w => h.cross hp hd ha w⟩
    intro B w
    refine ⟨h.refValid.bundle_S .., h.rf.bundle_S .., ?_, Ob.iso_id _, ?_, ?_⟩
    · rw [h.obj']
      exact ⟨rfl,rfl⟩
    · intro p d hd
      exact ((h.localMatch p.property hd B w).spec (L.place _) hd).1
    · intro p d hd
      exact ((h.localMatch p.property hd B w).spec (L.place _) hd).2

end OAI.NumberTheory.BSD.RADCOM.Renew
