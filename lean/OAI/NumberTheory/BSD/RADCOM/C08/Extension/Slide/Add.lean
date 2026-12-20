module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.RightProof
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.MapTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Graph
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Strict
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi

/-!
Direct sum of slides; constant presentation.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh Filter
namespace Diag

section
variable {ι : Type*} {U : Ultrafilter ι}
    {W : Coh} [W.Here] {G : QGroup} {Φ : CoreAction W G} [Φ.Basic]
    {A B : W.C.Ob} {X Y : W.G.Cut}

theorem clear_box (hx : W.Clear A X) (hy : W.Clear B Y) :
    W.Clear (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y) :=
  ⟨hx.toReg.box hy.toReg, hx.neutral.plus hy.neutral,
    by rw [hx.toReg.deg_box hy.toReg, hx.eq, hy.eq, add_zero]⟩

theorem Dancing.boxAdd {A B : ι → W.C.Ob} {x y}
    (hx : Dancing Φ U A x) (hy : Dancing Φ U B y) :
    Dancing Φ U (fun i => A i ⊞ B i)
      (fun z i => (W.η.ob (A i)).box (W.η.ob (B i)) (x z i) (y z i)) where
  code z := by
    filter_upwards [hx.code z, hy.code z] with i h k
    have n := h.neutral.plus k.neutral
    exact ⟨(h.core.map (W.integral_inl h.bundle k.bundle) n).sup
      (k.core.map (W.integral_inr h.bundle k.bundle) n), h.reg.box k.reg⟩
  tr z := by
    filter_upwards [hx.code 1, hy.code 1, hx.tr z, hy.tr z] with i h k e f
    have n := h.neutral.plus k.neutral
    have l := W.integral_inl h.bundle k.bundle
    have r := W.integral_inr h.bundle k.bundle
    unfold Ob.box
    rw [(h.core.map l n).tr_sup (k.core.map r n),
      h.core.tr_map l n, k.core.tr_map r n, e, f]

variable {s t : W.C.Slice}

theorem lo_pair (hs : W.Sat s) (ht : W.Sat t) (es : s.host = A) (et : t.host = B) :
    (W.η.slice (s ⊞ t)).lo = (W.η.ob A).box (W.η.ob B) (W.η.slice s).lo (W.η.slice t).lo := by
  rw [hs.eta_plus ht, hs.eta.lo_plus ht.eta, ← es, ← et]; rfl

theorem hi_pair (hs : W.Sat s) (ht : W.Sat t) (es : s.host = A) (et : t.host = B) :
    (W.η.slice (s ⊞ t)).hi = (W.η.ob A).box (W.η.ob B) (W.η.slice s).hi (W.η.slice t).hi := by
  rw [hs.eta_plus ht, hs.eta.hi_plus ht.eta, ← es, ← et]; rfl

end
universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}
  {Φ : CoreAction W G} [Φ.Optimal]

variable [FreeUl U] [Pack.Theory.{u}]

omit [FreeUl U] [Pack.Theory] [UPTheory] [Small.{1} ι] in
theorem eq_pair {s t : ι → W.C.Slice}
    (hs : ∀ᶠ i in U, W.Sat (s i)) (ht : ∀ᶠ i in U, W.Sat (t i)) :
    ∀ᶠ i in U, F.g.slice (W.η.slice (s i ⊞ t i)) =
      F.g.slice (W.η.slice (s i)) ⊞ F.g.slice (W.η.slice (t i)) := by
  filter_upwards [hs, ht] with i a b
  rw [a.eta_plus b, F.g.slice_plus a.eta b.eta (by wt) (by wt)]

public theorem Slide.Shows.addDiag {s t : Slide F L G} {c P Q B C}
    (h : s.Shows Φ c P B) (k : t.Shows Φ c Q C) :
    (s+t).Shows Φ c (P+Q) (fun z => B z ⊞ C z) where
  nl := h.nl.plus k.nl
  bundle z := (h.bundle z).plus (k.bundle z)
  eta z := by rw [D.η.ob_plusT, h.eta, k.eta, Pack.base_plus]
  shadow_nl := h.shadow_nl.plus k.shadow_nl
  shadow_same := h.shadow_same.plus k.shadow_same
  clear_host := (h.clear_host.and k.clear_host).mono fun _ e => congrArg₂ _ e.1 e.2
  clear_sat := (h.clear_sat.and k.clear_sat).mono fun _ e => e.1.plus e.2
  clear_obj := (h.clear_obj.and k.clear_obj).mono fun _ e => congrArg₂ _ e.1 e.2
  clear_lo := by
    filter_upwards [h.clear_lo, k.clear_lo, h.clear_sat, k.clear_sat,
      h.clear_host, k.clear_host] with i a b c d e f
    exact (lo_pair c d e f).symm ▸ clear_box a b
  lo := (h.lo.boxAdd k.lo).changeCut (by
    intro z
    filter_upwards [h.sat z, k.sat z, h.host z, k.host z] with i a b e f
    exact (lo_pair a b e f).symm)
  clear_hi := by
    filter_upwards [h.clear_hi, k.clear_hi, h.clear_sat, k.clear_sat,
      h.clear_host, k.clear_host] with i a b c d e f
    exact (hi_pair c d e f).symm ▸ clear_box a b
  hi := (h.hi.boxAdd k.hi).changeCut (by
    intro z
    filter_upwards [h.sat z, k.sat z, h.host z, k.host z] with i a b e f
    exact (hi_pair a b e f).symm)
  host z := ((h.host z).and (k.host z)).mono fun _ e => congrArg₂ _ e.1 e.2
  sat z := ((h.sat z).and (k.sat z)).mono fun _ e => e.1.plus e.2
  src z := by
    filter_upwards [h.src z, k.src z] with i a b
    change (s.link z).src i ⊞ (t.link z).src i =
      F.c.ob ((W.place none).shift _ (_ ⊞ _))
    rw [a, b, Place.shift_plus, F.c.ob_plusT]
    rfl
  tgt z := congrArg₂ _ (h.tgt z) (k.tgt z)
  align z := align_change ((h.align z).plus (k.align z))
    (eq_pair (h.sat z) (k.sat z)) (eq_pair h.clear_sat k.clear_sat)

public theorem Pack.NL.bare_blank {Q : Pack F L} (k : Q.NL) :
    Bare Φ 0 Q (fun _ => Q.tgt) := by
  let s : Slide F L G := {
    host := Q.n
    clear := fun i => (Q.n i).whole
    slice := fun _ i => (Q.n i).whole
    shadow := Q
    link := fun _ => Q.b }
  have lo : ∀ᶠ i in U, W.Clear (s.host i) (s.pale i).lo :=
    Q.termNeutral.mono fun _ h => by
      rw [Slide.pale]
      change W.Clear _ (W.η.slice (Q.n _).whole).lo
      rw [eta_whole, Ob.lo_whole]
      exact h.clear_bot
  have hi : ∀ᶠ i in U, W.Clear (s.host i) (s.pale i).hi :=
    Q.termNeutral.mono fun _ h => by
      change W.Clear _ (W.η.slice (Q.n _).whole).hi
      rw [eta_whole, Ob.hi_whole]
      exact h.clear_full
  have sat : ∀ᶠ i in U, W.Sat (s.clear i) :=
    Q.termNeutral.mono fun _ h => h.bundle.whole
  refine Slide.Shows.bare (s := s) {
    toPlaced := ⟨k, fun _ => Q.bundle, fun _ => rfl⟩
    shadow_nl := k
    shadow_same := .refl _
    clear_host := .of_forall fun _ => rfl
    clear_sat := sat
    clear_obj := .of_forall fun _ => rfl
    clear_lo := lo
    clear_hi := hi
    host := fun _ => .of_forall fun _ => rfl
    sat := fun _ => sat
    lo := .viaClear lo
    hi := .viaClear hi
    src := ?_
    tgt := fun _ => rfl
    align := fun z => .refl
      ⟨sat.mono fun _ a => a.eta.map F.g, Q.nSrc.mono fun _ e => e.symm⟩ }
  intro z
  filter_upwards [k.eq] with i e
  change Q.src i = F.c.ob ((W.place none).shift (_ * 0) (Q.n i))
  rw [e, mul_zero, Place.shift_zero]

end
end Diag

end OAI.NumberTheory.BSD.RADCOM
