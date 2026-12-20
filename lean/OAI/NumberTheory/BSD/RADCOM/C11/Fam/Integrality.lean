module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.IntegralArr
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op

open AG Sheet

variable {k : Type} [Field k] {X : Space k}
variable {C : Sheet} [C.Linear k] {W : C.Ob} {P : Op W X}
variable {S : Shell C} {c : Chart S ℝ} {F : S.F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s : C.Stack ι} {t : C.Stack κ}

theorem Rational.ok (h : P.Rational c F) : S.Ok F := (h 0).ok_src

theorem Rational.eta (h : P.Rational c F) : S.η F = W :=
  (h 0).on.src.symm.trans (P.act 0).on.src

theorem Integral.ok (h : P.Integral c F) : S.Ok F := h.rational.ok

theorem Integral.eta (h : P.Integral c F) : S.η F = W := h.rational.eta

variable [C.Ab] {q : S.Shapes}

section
variable (h : P.Rational c F) (hc : c.Law) (hq : c.Full q)
include h hc hq

theorem Rational.amp (hs : ∀ i, s.part i = W) :
    c.Stable s (fun _ => F) (q.amp F s) :=
  hq.amp hc h.ok (by simp [h.eta, hs])

theorem Rational.single :
    c.Isom (q.amp F (.single W)) F W.id := by
  have a := h.amp hc hq (s := .single W) (fun _ => rfl)
  refine (a.pr ()).isom hc W.iso_id ?_
  exact (a.inc ()).d_le hc W.iso_id

theorem Rational.actArr (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (M : Matrix κ ι P.A) :
    c.Rational (q.amp F s) (q.amp F t) (P.actArr s t M) :=
  (h.amp hc hq hs).rational_mat hc (h.amp hc hq ht) (fun _ _ => h _)

theorem Rational.arr [DecidableEq κ] (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (e : Matrix ι ι P.aff.Fn) (e' : Matrix κ κ P.aff.Fn) (f : Matrix κ ι X.Fn) :
    c.Rational (q.amp F s) (q.amp F t) (P.arr s t e e' f) :=
  h.actArr hc hq hs ht _

end

variable [DecidableEq ι] [DecidableEq κ]
variable {U : Bundle X ι} {V : Bundle X κ} {e : Matrix ι ι P.aff.Fn} {e' : Matrix κ κ P.aff.Fn}
variable {j : Matrix κ ι X.Fn} {D : Presentation X ι}
variable {L : Line X} {u : P.aff.Fn}

namespace Integral
variable (h : P.Integral c F) (hc : c.Law) (hq : c.Full q)
include h hc hq

omit [DecidableEq ι] [DecidableEq κ] in
theorem actArr (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (M : Matrix κ ι P.A) :
    c.Integral (q.amp F s) (q.amp F t) (P.actArr s t M) :=
  h.integral_actArr hc (h.rational.amp hc hq hs) (h.rational.amp hc hq ht) _

omit [DecidableEq ι] in
theorem arr (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (e : Matrix ι ι P.aff.Fn) (e' : Matrix κ κ P.aff.Fn) (f : Matrix κ ι X.Fn) :
    c.Integral (q.amp F s) (q.amp F t) (P.arr s t e e' f) :=
  h.actArr hc hq hs ht _

theorem tight_amp_arr (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (he : P.Frame U e) (he' : P.Frame V e') {f : Matrix κ ι X.Fn}
    (hf : f ∈ U.hom V) (exactness : Mat.SplitMono f ∨ Mat.SplitEpi f) :
    c.Tight (q.amp F s) (q.amp F t) (P.arr s t e e' f) := by
  exact h.tight_arr hc (h.rational.amp hc hq hs) (h.rational.amp hc hq ht) he he' hf exactness

end Integral

namespace Rational

variable (h : P.Rational c F) (hc : c.Law) (hq : c.Full q)
include h hc hq

/-- Inclusion on a model is a tight mono into standard powers. -/
theorem tight_objModel (hs : ∀ i, s.part i = W) (he : P.Frame U e) (hj : Model U j) :
    c.Tight (P.objModel q F s j e) (q.amp F (W.colsStack κ)) (P.arr s (W.colsStack κ) e 1 j) := by
  have a := h.arr hc hq hs (t := W.colsStack κ) (fun _ => rfl) e 1 j
  exact hq.domain hc
    (P.arr_mono hs (fun _ => rfl) he P.frame_one hj.mem hj.mono)
    a.on.tgt (a.im hc)

/-- The model frame and standard frame are rationally identified. -/
theorem objModel (hs : ∀ i, s.part i = W) (he : P.Frame U e) (hj : Model U j) :
    c.Rational (P.objModel q F s j e) (q.amp F s) s.total.id := by
  have a := h.arr hc hq hs (t := W.colsStack κ) (fun _ => rfl) e 1 j
  apply (a.rational_post hc
    (P.arr_mono hs (fun _ => rfl) he P.frame_one hj.mem hj.mono) a.on.src).mp
  simp
  exact (h.tight_objModel hc hq hs he hj).toRational

/-- Presentation arrow to unframed target is rational. -/
theorem map_objWith (hs : ∀ i, s.part i = W) (hD : D.Presents U) :
    c.Rational (P.objModel q F (W.colsStack D.m) D.j (P.frame D.U))
      (q.amp F s) (P.arr (W.colsStack D.m) s (P.frame D.U) e D.p) := by
  have hi := h.objModel hc hq (s := W.colsStack D.m)
    (fun _ => rfl) (P.frame_spec _) hD.model
  simpa using
    (h.arr hc hq (s := W.colsStack D.m)
      (fun _ => rfl) hs (P.frame D.U) e D.p).comp hc hi

/-- Presentation arrow onto framed target is tight. -/
theorem tight_objWith (hs : ∀ i, s.part i = W) (he : P.Frame U e)
    (hD : D.Presents U) :
    c.Tight (P.objModel q F (W.colsStack D.m) D.j (P.frame D.U))
      (P.objWith q F s D e) (P.arr (W.colsStack D.m) s (P.frame D.U) e D.p) := by
  have a := h.map_objWith hc hq (e := e) hs hD
  exact hq.range hc
    (P.arr_epi (fun _ => rfl) hs (P.frame_spec _) he hD.mem hD.epi) a.on.src (a.ker hc)

theorem objWith (hs : ∀ i, s.part i = W) (he : P.Frame U e)
    (hD : D.Presents U) :
    c.Rational (P.objWith q F s D e) (q.amp F s) s.total.id := by
  have a := h.tight_objWith hc hq hs he hD
  apply (a.rational_pre hc
    (P.arr_epi (fun _ => rfl) hs (P.frame_spec _) he hD.mem hD.epi)
    a.on.tgt).mp
  simp
  exact h.map_objWith hc hq hs hD

/-- Evaluation is rationally identified with standard powers. -/
theorem obj (hx : Presentable X) (hs : ∀ i, s.part i = W) (he : P.Frame U e) :
    c.Rational (P.obj q F s U e) (q.amp F s) s.total.id :=
  h.objWith hc hq hs he (hx.core U)

theorem objL (hx : Presentable X) (hu : P.LFrame L u) :
    c.Rational (P.objL q F L u) F W.id :=
  (h.obj hc hq (U := L.bundle) (s := .single W) hx (fun _ => rfl) hu.bundle).change_tgt hc
    (h.single hc hq)

end Rational

namespace Integral

variable (h : P.Integral c F) (hc : c.Law) (hq : c.Full q)
include h hc hq

theorem objModel (hs : ∀ i, s.part i = W) (he : P.Frame U e) (hj : Model U j) :
    c.Isom (P.objModel q F s j e) (q.amp F s) s.total.id :=
  (h.rational.tight_objModel hc hq hs he hj).isom_src hc
    (h.tight_amp_arr hc hq hs (fun _ => rfl) he P.frame_one hj.mem (.inl hj.mono))
    (P.arr_mono hs (fun _ => rfl) he P.frame_one hj.mem hj.mono) rfl

theorem objWith (hs : ∀ i, s.part i = W) (he : P.Frame U e)
    (hD : D.Presents U) :
    c.Isom (P.objWith q F s D e) (q.amp F s) s.total.id :=
  (h.rational.tight_objWith hc hq hs he hD).isom_tgt hc
    ((h.tight_amp_arr hc hq (fun _ => rfl) hs (P.frame_spec _) he hD.mem (.inr hD.epi)).change_src hc
      ((h.objModel hc hq (fun _ => rfl) (P.frame_spec _) hD.model).symm hc))
    (P.arr_epi (fun _ => rfl) hs (P.frame_spec _) he hD.mem hD.epi) rfl

/-- If actors are integral, evaluation is isometric to standard powers. -/
theorem obj (hx : Presentable X) (hs : ∀ i, s.part i = W) (he : P.Frame U e) :
    c.Isom (P.obj q F s U e) (q.amp F s) s.total.id :=
  h.objWith hc hq hs he (hx.core U)

theorem objL (hx : Presentable X) (hu : P.LFrame L u) :
    c.Isom (P.objL q F L u) F W.id :=
  (h.obj hc hq (U := L.bundle) (s := .single W) hx (fun _ => rfl) hu.bundle).change_tgt hc
    (h.rational.single hc hq)

/-- Actor integrality implies goodness (at a lawful chart with shapes). -/
theorem good (hq' : q.Strict) (hx : Presentable X) : P.Good c q F where
  presentable := hx
  law := hc
  full := hq
  strict := hq'
  ok := h.ok
  eta := h.eta
  isom_zero := (h.objL hc hq hx P.lframe_one).symm hc
  integral hs ht he he' _ :=
    ((h.arr hc hq hs ht _ _ _).change_src hc
      ((h.obj hc hq hx hs he).symm hc)).change_tgt hc
      ((h.obj hc hq hx ht he').symm hc)
  tight hs ht he he' hf ex :=
    ((h.tight_amp_arr hc hq hs ht he he' hf ex).change_src hc
      ((h.obj hc hq hx hs he).symm hc)).change_tgt hc
      ((h.obj hc hq hx ht he').symm hc)

end Integral

end OAI.NumberTheory.BSD.RADCOM.C11.Op

namespace OAI.NumberTheory.BSD.RADCOM.Chart.Rational

open Sheet

variable {C : Sheet} {S : Shell C} {c : Chart S ℝ} {A B A' B' : S.F}
variable {X : C.Ob} {U : C.Cut} {f : C.Arr}

theorem swap_id (e : c.Rational A B X.id) (hc : c.Law) :
    c.Rational B A X.id := by
  have eq : X.id.inv = X.id := X.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)
  exact eq ▸ e.inv hc X.iso_id

theorem reg_iff_id (e : c.Rational A B X.id) (hc : c.Law) :
    c.Reg A U ↔ c.Reg B U := by
  constructor
  · intro hu
    have h := hc.le hu
    rw [← e.on.src] at h
    simpa only [Ob.map_id, inf_eq_left.mpr (show U ≤ X.full from h)] using e.map hc hu
  · intro hu
    have h := hc.le hu
    rw [← e.on.tgt] at h
    simpa only [Ob.map_id, inf_eq_left.mpr (show U ≤ X.full from h)] using (e.swap_id hc).map hc hu

theorem rerat_src (h : c.Rational A B f) (hc : c.Law) (e : c.Rational A A' X.id) :
    c.Rational A' B f := by
  have src : X = S.η A := e.on.src
  simpa [h.on.src, src] using h.comp hc (e.swap_id hc)

theorem rerat_tgt (h : c.Rational A B f) (hc : c.Law) (e : c.Rational B B' X.id) :
    c.Rational A B' f := by
  have src : X = S.η B := e.on.src
  simpa [h.on.tgt, src] using e.comp hc h

end OAI.NumberTheory.BSD.RADCOM.Chart.Rational
