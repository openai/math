module
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Naturality
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Integrality
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Edge
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Restrict
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice

/-!
# Twisting and purity

By naturality, purity (actor integrality) of a coordinate edge
is preserved by twisting the base, and implies that evaluations
pulled from that edge are isometric to standard powers.

Also, if evaluation is good both before and after twisting
by a line, we can compare the evaluation after twisting the
base vs after twisting the argument: exhibit both as the same
subquotient using a presentation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op
open AG Sheet CategoryTheory

variable {k : Type} [Field k] {X Y : Space k}
variable {C : Sheet} [C.Linear k] [C.Ab] {W : C.Ob} {S : Shell C} {c : Chart S ℝ}
variable {q : S.Shapes} {F : S.F} {P : Op W X}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : C.Stack ι}
variable {L M : Line X} {u v : P.aff.Fn}
variable {π : X ⟶ Y} {r : P.Edge π}

theorem Pure.twist (p : P.Pure c F r) (h : P.Good c q F) (hu : P.LFrame L u) :
    P.Pure c (P.objL q F L u) r :=
  fun a => h.integral_line_of_centralizes (P.commute_act _) (p a) hu

namespace Good

variable (h : P.Good c q F)
include h

theorem isom_pull (hy : Presentable Y) (p : P.Pure c F r)
    (hs : ∀ i, s.part i = W) {V : Bundle Y ι} {e} (he : r.spot.Frame V e) :
    c.Isom (P.obj q F s (V.pull π) (e.map r.map.comap)) (q.amp F s) s.total.id := by
  obtain ⟨D, hD⟩ := hy V
  have ge := p.integral.good h.law h.full h.strict hy
  have i : c.Isom (P.obj q F s (V.pull π) (e.map r.map.comap))
      ((P.edge r).obj q F s V e) s.total.id :=
    (h.exhibits_pull hs r.map hD (r.spot.frame_spec _) he).unique h.law h.ok
      (ge.exhibits hs hD (r.spot.frame_spec _) he)
  exact i.change_tgt h.law (p.integral.obj h.law h.full hy hs he)

theorem isom_pull_line (hy : Presentable Y) (p : P.Pure c F r)
    {K : Line Y} {x} (hx : r.spot.LFrame K x) :
    c.Isom (P.objL q F (K.pull π) (r.map.comap x)) F W.id :=
  (h.isom_pull hy p (s := .single W) (V := K.bundle)
    (fun _ => rfl) hx.bundle).change_tgt h.law (p.integral.rational.single h.law h.full)

variable {V : Bundle X ι} {e : Matrix ι ι P.aff.Fn}

omit h [C.Ab] in
private theorem frame_twist (hu : P.LFrame L u) (he : P.Frame V e) :
    P.Frame (V.twist L) (u • e) := he.twist hu

theorem stable_free_twist (hu : P.LFrame L u) (hs : ∀ i, s.part i = W) :
    c.Stable s (fun _ => P.objL q F L u)
      (P.obj q F s ((Bundle.free X ι).twist L) (u • 1)) := by
  have st := h.stable_lines hs (fun _ => hu)
  have e : u • (1 : Matrix ι ι P.aff.Fn) = Matrix.diagonal (fun _ => u) := by
    ext i j : 1
    by_cases h : i = j <;> simp [h]
  rw [e, ← Bundle.lines_const]
  exact st

private theorem exhibits_twist (hu : P.LFrame L u) (hs : ∀ i, s.part i = W)
    {D : Presentation X ι} (hD : D.Presents V) {a}
    (ha : P.Frame D.U a) (he : P.Frame V e) :
    Exhibits c (P.objL q F L u) (P.mat a 1 D.j) (P.mat a e D.p)
      s (P.obj q F s (V.twist L) (u • e)) := by
  rw [← P.mat_twist ha P.frame_one hD.model.mem hu, ← P.mat_twist ha he hD.mem hu]
  exact h.exhibits_of hs (frame_twist hu ha) (frame_twist hu P.frame_one)
    (frame_twist hu he)
    (Bundle.twist_mem L hD.model.mem) (Bundle.twist_mem L hD.mem)
    hD.model.mono hD.epi h.eta_objL (h.stable_free_twist hu (fun _ => rfl))

theorem isom_obj_twist (hu : P.LFrame L u) (h' : P.Good c q (P.objL q F L u))
    (hs : ∀ i, s.part i = W) (he : P.Frame V e) :
    c.Isom (P.obj q (P.objL q F L u) s V e) (P.obj q F s (V.twist L) (u • e)) s.total.id := by
  obtain ⟨D, hD⟩ := h.presentable V
  exact (h'.exhibits hs hD (P.frame_spec _) he).unique h.law h'.ok
    (h.exhibits_twist hu hs hD (P.frame_spec _) he)

theorem isom_objL_twist (hu : P.LFrame L u) (h' : P.Good c q (P.objL q F L u))
    (hv : P.LFrame M v) :
    c.Isom (P.objL q (P.objL q F L u) M v) (P.objL q F (L + M) (u * v)) W.id :=
  h.isom_obj_twist hu h' (V := M.bundle) (s := .single W) (fun _ => rfl) hv.bundle

end Good

namespace Robust

variable (h : P.Robust c q F)
include h

theorem isom_objL_twist (hu : P.LFrame L u) (hv : P.LFrame M v) :
    c.Isom (P.objL q (P.objL q F L u) M v) (P.objL q F (L + M) (u * v)) W.id :=
  h.good.isom_objL_twist hu (h.twist hu).good hv

theorem isom_objL_cancel (hu : P.LFrame L u) (hv : P.LFrame M v)
    (lm : L + M = 0) (uv : u * v = 1) :
    c.Isom (P.objL q (P.objL q F L u) M v) F W.id := by
  have hi := h.isom_objL_twist hu hv
  rw [lm, uv] at hi
  exact hi.change_tgt h.good.law (h.good.isom_zero.symm h.good.law)

theorem isom_objL_neg (hu : P.LFrame L u) :
    c.Isom (P.objL q (P.objL q F L u) (-L) (Ring.inverse u)) F W.id :=
  h.isom_objL_cancel hu hu.inv (add_neg_cancel _) (Ring.mul_inverse_cancel _ hu.unit)

theorem isom_objL_neg' (hu : P.LFrame L u) :
    c.Isom (P.objL q (P.objL q F (-L) (Ring.inverse u)) L u) F W.id :=
  h.isom_objL_cancel hu.inv hu (neg_add_cancel _) (Ring.inverse_mul_cancel _ hu.unit)

variable {V : C.Ob} {G : S.F} {b : P.A →ₐ[k] V.End} {f : C.Arr}

theorem integral_id_twist (h' : P.Robust c q G)
    (hf : c.Integral F G W.id) (hu : P.LFrame L u) :
    c.Integral (P.objL q F L u) (P.objL q G L u) W.id :=
  h.good.integral_line (a := P.act) h'.good ⟨⟨rfl,rfl⟩, fun _ => by simp⟩ hf hu

/-- Tight subobject transport. To check degree, realize the new
image also as a saturated restriction. Comparing back via the
inverse twist and using tightness at the original frame shows
the saturation maps integrally into the claimed frame. -/
theorem tight_mono_twist (h' : (P.withAct b).Robust c q G)
    (i : Intertwines b P.act f) (hf : c.Tight G F f) (mf : f.Mono)
    (hu : P.LFrame L u) :
    c.Tight ((P.withAct b).objL q G L u) (P.objL q F L u) f := by
  have hc := h.good.law
  have one : c.Integral ((P.withAct b).objL q G L u) (P.objL q F L u) f :=
    h'.good.integral_line h.good i hf.toIntegral hu
  apply one.tight_mono hc mf
  -- saturation
  let H := q.domain (P.objL q F L u) f
  have hh : (P.withAct b).Robust c q H :=
    (h.twist hu).domainAct mf (one.im hc) i
  have th : c.Tight H (P.objL q F L u) f :=
    h.good.full.domain hc mf one.on.tgt (one.im hc)
  rw [th.deg_im_mono hc mf]
  -- untwist
  have inv : P.LFrame (-L) (Ring.inverse u) := hu.inv
  have neg : c.Integral ((P.withAct b).objL q H (-L) (Ring.inverse u)) G V.id := by
    apply (hf.integral_post hc mf h'.good.eta.symm).mp
    rw [Arr.comp_id i.on.src]
    exact (hh.good.integral_line (h.twist hu).good i th.toIntegral inv).change_tgt hc
      (h.isom_objL_neg hu)
  -- twist
  exact (((hh.twist inv).integral_id_twist h' neg hu).change_src hc
    (hh.isom_objL_neg' hu)).d_le hc V.iso_id

theorem tight_epi_twist (h' : (P.withAct b).Robust c q G)
    (i : Intertwines P.act b f) (hf : c.Tight F G f) (ef : f.Epi)
    (hu : P.LFrame L u) :
    c.Tight (P.objL q F L u) ((P.withAct b).objL q G L u) f := by
  have hc := h.good.law
  have one := h.good.integral_line h'.good i hf.toIntegral hu
  apply one.tight_epi hc ef
  -- saturation
  let H := q.range (P.objL q F L u) f
  have hh : (P.withAct b).Robust c q H :=
    (h.twist hu).rangeAct ef (one.ker hc) i
  have th : c.Tight (P.objL q F L u) H f :=
    h.good.full.range hc ef one.on.src (one.ker hc)
  -- untwist
  have inv : P.LFrame (-L) (Ring.inverse u) := hu.inv
  have neg : c.Integral G ((P.withAct b).objL q H (-L) (Ring.inverse u)) V.id := by
    apply (hf.integral_pre hc ef h'.good.eta.symm).mp
    rw [Arr.id_comp i.on.tgt]
    exact ((h.twist hu).good.integral_line hh.good i th.toIntegral inv).change_src hc
      (h.isom_objL_neg hu)
  -- twist
  have le := ((h'.integral_id_twist (hh.twist inv) neg hu).change_tgt hc
    (hh.isom_objL_neg' hu)).d_le hc V.iso_id
  calc
    _ ≤ c.deg (P.objL q F L u) f.ker + c.d H := by gcongr
    _ = _ := by rw [th.deg_ker_epi ef, sub_add_cancel]

variable {U : C.Cut}

theorem tight_sub_twist (r : c.Reg F U) (s : P.Stable U) (hu : P.LFrame L u) :
    c.Tight ((P.sub s).objL q (q.sub F U) L u) (P.objL q F L u) (W.incl U) := by
  have th := h.good.full.incl r
  rw [h.good.eta] at th
  exact h.tight_mono_twist (h.sub r s) (P.intertwines_sub s) th (W.mono_incl _) hu

theorem tight_quot_twist (r : c.Reg F U) (s : P.Stable U) (hu : P.LFrame L u) :
    c.Tight (P.objL q F L u) ((P.quot s).objL q (q.quot F U) L u) (W.proj U) := by
  have th := h.good.full.proj r
  rw [h.good.eta] at th
  exact h.tight_epi_twist (h.quot r s) (P.intertwines_quot s) th (W.epi_proj _) hu

theorem tight_domain_twist (mf : f.Mono) (r : c.Reg F f.im)
    (i : Intertwines b P.act f) (hu : P.LFrame L u) :
    c.Tight ((P.withAct b).objL q (q.domain F f) L u) (P.objL q F L u) f :=
  h.tight_mono_twist (h.domainAct mf r i) i
    (h.good.full.domain h.good.law mf (i.on.tgt.trans h.good.eta.symm) r) mf hu

theorem tight_range_twist (ef : f.Epi) (r : c.Reg F f.ker)
    (i : Intertwines P.act b f) (hu : P.LFrame L u) :
    c.Tight (P.objL q F L u) ((P.withAct b).objL q (q.range F f) L u) f :=
  h.tight_epi_twist (h.rangeAct ef r i) i
    (h.good.full.range h.good.law ef (i.on.src.trans h.good.eta.symm) r) ef hu

theorem rational_objL (hu : P.LFrame L u) :
    c.Rational (P.objL q F L u) F W.id :=
  h.rational.objL h.good.law h.good.full h.good.presentable hu

theorem reg_twist_iff (hu : P.LFrame L u) :
    c.Reg (P.objL q F L u) U ↔ c.Reg F U :=
  (h.rational_objL hu).reg_iff_id h.good.law

end Robust

theorem Rational.twist (hr : P.Rational c F) (h : P.Good c q F)
    (hu : P.LFrame L u) : P.Rational c (P.objL q F L u) := by
  have e := (hr.objL h.law h.full h.presentable hu).swap_id h.law
  exact fun a => ((hr a).rerat_src h.law e).rerat_tgt h.law e

end OAI.NumberTheory.BSD.RADCOM.C11.Op
