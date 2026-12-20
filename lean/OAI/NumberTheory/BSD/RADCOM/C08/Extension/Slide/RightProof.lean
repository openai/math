module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Right
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.MapTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Tensor
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched

/-!
Tensor a Slide by neutral pack Q via the whole slice at Q.

The endpoint alignments tensor because Q's rank is bounded.
This construction also serves as a stepping stone to tensoring
by a seed.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh Filter
namespace Diag

/-! ## Dancing closure -/
namespace Dancing

variable {ι : Type*} {U : Ultrafilter ι}
  {W : Coh} {G : QGroup} {Φ : CoreAction W G}
  {A B : ι → W.C.Ob}
  {x y : ZSeq G ι → ι → W.G.Cut}

public theorem changeCut (hx : Dancing Φ U A x) (he : ∀ z, ∀ᶠ i in U, x z i = y z i) :
    Dancing Φ U A y where
  code z := by
    filter_upwards [he z, hx.code z] with i hi
    rw [hi]; exact id
  tr z := by
    filter_upwards [he z, he 1, hx.tr z] with i hi hi'
    rw [hi, hi']; exact id

variable [Φ.Basic]

public theorem viaClear {x : ι → W.G.Cut} (hx : ∀ᶠ i in U, W.Clear (A i) (x i)) :
    Dancing Φ U A (fun _ => x) where
  code _ := hx.mono fun _ h => h.code _
  tr _ := hx.mono fun _ h => h.tr ..

public theorem mul [W.Strict] (hx : Dancing Φ U A x) (hy : Dancing Φ U B y) :
    Dancing Φ U (fun i => A i * B i) (fun z i => x z i * y z i) where
  code z := (hx.code z).mp ((hy.code z).mono fun _ b a => a.mul b)
  tr z := by
    filter_upwards [hx.code 1, hy.code 1, hx.tr z, hy.tr z] with i hi hi' he he'
    rw [hi.core.tr_mul hi'.core, he, he']

end Dancing

public theorem align_change {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet}
    [∀ i, (C i).Length] {s t u v : (i : ι) → (C i).Slice}
    [Small.{1} ι] [UPTheory] {D : Sheet} {F : (UP U C).Map D} {l m : F.UPLink}
    (h : Endpt.Align l s m t) (e : ∀ᶠ i in U, u i = s i) (d : ∀ᶠ i in U, v i = t i) :
    Endpt.Align l u m v :=
  h.replace ((h.src.valid.and e).mono fun _ a => a.2.symm ▸ a.1.same)
    ((h.tgt.valid.and d).mono fun _ a => a.2.symm ▸ a.1.same)

/-! ## Endpoints -/

section
variable {W : Coh} [W.Here] {t : W.C.Slice} {A : W.C.Ob}

public theorem eta_rhs (ht : W.Sat t) (ha : W.Bundle A) :
    W.η.slice (t * A.whole) = W.η.slice t * (W.η.ob A).whole := by
  rw [ht.eta_mul ha.whole, eta_whole]

public theorem lo_rhs (ht : W.Sat t) (ha : W.Bundle A) :
    (W.η.slice (t * A.whole)).lo = (W.η.slice t).lo * (W.η.ob A).full := by
  rw [eta_rhs ht ha, ht.eta.lo_mul_whole]

public theorem hi_rhs (ht : W.Sat t) (ha : W.Bundle A) :
    (W.η.slice (t * A.whole)).hi = (W.η.slice t).hi * (W.η.ob A).full := by
  rw [eta_rhs ht ha, Slice.hi_mul, Ob.hi_whole]
end
universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}
  {Φ : CoreAction W G} [Φ.Optimal]

variable [FreeUl U] [Pack.Theory.{u}]

public theorem Pack.termNeutral (Q : Pack F L) :
    ∀ᶠ i in U, W.Neutral (Q.n i) :=
  Q.ae.mono fun _ => And.left

public theorem Pack.nSrc (Q : Pack F L) :
    ∀ᶠ i in U, F.g.ob (W.η.ob (Q.n i)) = Q.g.src i :=
  (Q.ae.and Q.b.eta_src).mono fun _ h => h.1.2.symm.trans h.2

theorem aligned_rhs {r : ι → W.C.Slice} (h : ∀ᶠ i in U, W.Sat (r i)) (Q : Pack F L) :
    ∀ᶠ i in U, F.g.slice (W.η.slice (r i * (Q.n i).whole)) =
      F.g.slice (W.η.slice (r i)) * (Q.g.src i).whole := by
  filter_upwards [h, Q.termNeutral, Q.nSrc] with i hi hb he
  rw [eta_rhs hi hb.bundle, F.g.slice_mul hi.eta (by wt) (by wt) (by wt),
    F.g.slice_whole (by wt), he]

/-! ## New presentation -/

public theorem Placed.mulDiag {P Q : Pack F L} {B C : ZSeq G ι → D.C.Ob}
    (h : Placed P B) (k : Placed Q C) :
    Placed (P*Q) (fun z => B z * C z) where
  nl := h.nl.mul k.nl
  bundle z := (h.bundle z).mul (k.bundle z)
  eta z := by rw [D.η.ob_mul (by wt) (by wt), h.eta, k.eta, Pack.base_mul]

public theorem Slide.Shows.right {s : Slide F L G} {c P B} {Q : Pack F L}
    (h : s.Shows Φ c P B) (k : Q.NL) :
    (s.right Q).Shows Φ c (P*Q) (fun z => B z * Q.tgt) where
  toPlaced := h.toPlaced.mulDiag ⟨k, fun _ => Q.bundle, fun _ => rfl⟩
  shadow_nl := h.shadow_nl.mul k
  shadow_same := h.shadow_same.mul (.refl _)
  clear_host := h.clear_host.mono fun i hi => congrArg (· * Q.n i) hi
  clear_sat := (h.clear_sat.and Q.termNeutral).mono fun _ hi => hi.1.mul hi.2.bundle.whole
  clear_obj := h.clear_obj.mono fun i hi => congrArg (· * Q.n i) hi
  clear_lo := by
    filter_upwards [h.clear_lo, h.clear_sat, Q.termNeutral] with i hi hs hk
    exact (lo_rhs hs hk.bundle).symm ▸ (hi.mul hk.clear_full)
  clear_hi := by
    filter_upwards [h.clear_hi, h.clear_sat, Q.termNeutral] with i hi hs hk
    exact (hi_rhs hs hk.bundle).symm ▸ (hi.mul hk.clear_full)
  host z := (h.host z).mono fun i hi => congrArg (· * Q.n i) hi
  sat z := ((h.sat z).and Q.termNeutral).mono fun _ hi => hi.1.mul hi.2.bundle.whole
  lo := (h.lo.mul (.viaClear (Q.termNeutral.mono fun _ a => a.clear_full))).changeCut fun z =>
    ((h.sat z).and Q.termNeutral).mono fun _ hi => (lo_rhs hi.1 hi.2.bundle).symm
  hi := (h.hi.mul (.viaClear (Q.termNeutral.mono fun _ a => a.clear_full))).changeCut fun z =>
    ((h.sat z).and Q.termNeutral).mono fun _ hi => (hi_rhs hi.1 hi.2.bundle).symm
  src z := by
    filter_upwards [h.src z, k.eq] with i hi hk
    change (s.link z).src i * Q.src i = F.c.ob ((W.place none).shift _
      ((s.slice z i).obj * Q.n i))
    rw [hi, hk, Place.shift_mul, F.c.ob_mul (by wt) (by wt)]
    rfl
  tgt z := congrArg (· * Q.tgt) (h.tgt z)
  align z := align_change ((h.align z).mul_whole Q.g)
    (aligned_rhs (h.sat z) Q) (aligned_rhs h.clear_sat Q)

end

public theorem provideRight [Pack.Theory.{u}] : RightTheory.{u} where
  shows h k := Slide.Shows.right h k

end Diag
end OAI.NumberTheory.BSD.RADCOM
