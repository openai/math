module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map

/-!
# Linearity and tensors on ultraproduct links
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}
variable [∀ i, (C i).Reg]

section
variable {K : Type*} [Field K] [∀ i, (C i).Linear K] [D.Linear K] [F.Linear K]

theorem Arr.sca (l : F.UPLink) (c : K) :
    l.Arr l (fun i => (l.src i).sca c) (l.tgt.sca c) := by
  refine arr_of _ _ (.of_forall fun _ => by wt) ?_
  rw [UP.arr_sca l.fits]
  exact Link.arr_sca ..

theorem Arr.smul (h : l.Arr m f a) (c : K) :
    l.Arr m (fun i => c • f i) (c • a) := by
  refine arr_of _ _ (h.host.mono fun i hi => by wt) ?_
  rw [UP.arr_smul h.fits, Link.arr_smul _ _ _ h.up_on, h.transport]

end

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [D.Tensor]
section
variable [F.Sym]

theorem commute_of_apart (l m : F.UPLink)
    (s : ∀ i, (l.src i).Apart (m.src i)) (t : l.tgt.Apart m.tgt) : Commute l m := by
  apply ext_link
  · exact funext fun i => (s i).eq
  · rw [toLink_mul, toLink_mul]
    exact Link.commute_of_apart _ _ (ob_apart l.fits m.fits (.of_forall s)) t

variable [D.Rectangle] [F.PP]

theorem Cut.one : (1 : F.UPLink).Cut (fun _ => 1) 1 := by
  simpa only [src_one, tgt_one, Ob.full_one] using Cut.full (1 : F.UPLink)

theorem Cut.mul [F.Rect] (h : l.Cut A u) (k : m.Cut B v) :
    (l * m).Cut (fun i => A i * B i) (u * v) := by
  refine cut_of _ ((h.host.and k.host).mono fun _ t => Sheet.Cut.mul_le_full t.1 t.2) ?_
  rw [UP.cut_mul h.fits k.fits, toLink_mul, Link.cut_mul _ _ h.up_le k.up_le,
    h.transport, k.transport]

end

variable [∀ i, (C i).Tag] [D.Tag]

def tag (l : F.UPLink) (r : ℝ) : F.UPLink where
  src i := (l.src i).tag r
  tgt := l.tgt.tag r
  fits := l.fits.tag r
  dom := by rw [UP.ob_tag l.fits]; exact F.dom_tag l.dom _
  iso := (l.toLink.tag r).iso
  iso_on := by
    simpa only [Link.src_tag, Link.tgt_tag, src_toLink, tgt_toLink, UP.ob_tag l.fits]
      using (l.toLink.tag r).iso_on
  isIso := Link.isIso _

@[simp, wt] theorem src_tag (l : F.UPLink) (r : ℝ) :
    (l.tag r).src = fun i => (l.src i).tag r := rfl

@[simp, wt] theorem tgt_tag (l : F.UPLink) (r : ℝ) :
    (l.tag r).tgt = l.tgt.tag r := rfl

@[simp] theorem toLink_tag (l : F.UPLink) (r : ℝ) :
    (l.tag r).toLink = l.toLink.tag r :=
  Link.ext (by simp [UP.ob_tag l.fits]) rfl

theorem Arr.enter (l : F.UPLink) (r : ℝ) :
    l.Arr (l.tag r) (fun i => (l.src i).enter r) (l.tgt.enter r) := by
  refine arr_of _ _ (.of_forall fun _ => Ob.enter_on ..) ?_
  rw [UP.arr_enter l.fits, toLink_tag]
  exact Link.arr_enter ..

theorem eq_tag {r : ℝ} (h : m.src = fun i => (l.src i).tag r)
    (e : l.Arr m (fun i => (l.src i).enter r) (l.tgt.enter r)) :
    m = l.tag r :=
  eq_of_epi h e (Arr.enter ..) (by wt)

theorem tag_commute [F.Sym] (l m : F.UPLink) {r s : ℝ} (h : r ≠ s) :
    Commute (l.tag r) (m.tag s) :=
  commute_of_apart _ _ (fun _ => Ob.tag_apart _ _ h) (Ob.tag_apart _ _ h)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
