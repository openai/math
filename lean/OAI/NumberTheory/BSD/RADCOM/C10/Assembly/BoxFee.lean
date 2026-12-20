module

public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Box
public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.StarLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.BoxAPI
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Transit
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.StarBasic
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Fresh
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Fits
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product

/-!
# Penalty for a box

Test formula: penalty is expressed by intersection with
a fresh lifted test. Allows independent calculations with
one-slot probes on narrow products.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Arr

variable {s : Kit} {I I' J L L' : Type}
  [Fintype I] [Fintype I'] [Fintype J] [Fintype L] [Fintype L']
  {P : Pins I} {P' : Pins I'} {Q : Pins J}
  {R : Pins L} {R' : Pins L'}
  {X Y D D' : s.N.Ob}

namespace Term

private noncomputable def passes (A : HMat I) (T : Term s P D) (U : Term s P X) : ℝ :=
  (T.amp X ⊓ U.lamp D).rk A

private theorem passes_cast (A : HMat I) (T : Term s P D) (U : Term s P X) (h : D = D') :
    passes A (T.cast h) U = passes A T U := by cases h; rfl

variable [s.PPRank] {A : HMat I}

/-- Rank of a preimage test. -/
private theorem rk_inf_comap (ha : P.Legal A)
    (U : Term s P X) (V : Term s P Y) (p : s.N.Arr) :
    (U ⊓ V.comap X p).rk A =
      ((U.map Y p) ⊓ V).rk A + (U ⊓ (⊥ : Term s P Y).comap X p).rk A := by
  simpa only [map_inf_comap, inf_assoc, inf_eq_right.mpr
    (comap_mono (bot_le (a := V)) X p)] using
    (rk_map_add ha (U ⊓ V.comap X p) Y p).symm

private theorem passes_eq (ha : P.Legal A) (T : Term s P D) (U : Term s P X) :
    passes A T U = (T.lamp X ⊓ U.amp D).rk A := by
  rwₒ [passes, ← rk_map_of_mono ha (swap_on D X), map_inf_of_mono,
    lamp, map_map, swap_swap, map_id]
  rfl

end Term

namespace Kit
open Term

variable (s)

/-- Routing through fresh query window. -/
private noncomputable def test (P : Pins I) (v : Ind I) (w : ℝ) :
    Term s P (s.window v 0 0 w) :=
  (s.query P v 0).map _ (s.project v 0 0 w)

private theorem rk_star_eq [s.PlugLaw] [s.PPRank] {A} (ha : P.Legal A)
    (v : Ind I) (U : Term s P X) (w : ℝ) :
    (s.star v 0 (.single w U) 0).rk A =
      passes A (s.test P v w) U + (s.star v 0 (.single w (⊥ : Term s P X)) 0).rk A := by
  have he : s.session P v 0 X = (s.query P v 0).lamp X := rfl
  simp only [star_single, Pi.zero_apply, zero_add]
  simp only [constraint, amp_bot, he]
  rwₒ [rk_inf_comap ha, passes_eq ha, test, lamp_map]

private theorem passes_lift_test [s.PPLaw] (e : PinEmb P P') (v : Ind I) (w : ℝ)
    (A : HMat I') (U : Term s P' X) :
    passes A (s.test P' (v.map e.anc) w) U =
      passes A ((s.test P v w).lift e) U := by
  rw [← passes_cast (h := s.window_map ..), test, test, lift_map,
    lift_query, map_cast, cast_map, project_map]

private structure Trial (A : HMat I) (z : QCol I) (t r : ℝ)
    (i : PinEmb P P') (v : Ind I') (A' : HMat I') : Prop where
  fresh : i.Fresh v.ask
  legal : P'.Legal A'
  cov : A'.select i.anc = A
  probe : QMat.select i.anc * (A'.mat * v.col) = z
  b : v.b = s.M A' v.col + t
  fits : t + r ≤ v.h

variable {s} {A : HMat I} {z : QCol I} {t r : ℝ}
  {i : PinEmb P P'} {v : Ind I'} {A' : HMat I'}

private theorem Trial.F_eq [s.PlugLaw] [s.PPRank] [s.StarLaw]
    (g : s.Trial A z t r i v A') (ha : P.Legal A)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (U : Term s P X) :
    U.F A z t r = t * U.rk A - passes A' (s.test P' v (t+r)) (U.lift i) := by
  have h (V : Term s P X) : (s.star v 0 (.single (t+r) (V.lift i)) 0).rk A' =
      s.W A z (.single (t+r) V) t := by
    rw [← g.cov, ← g.probe, ← rk_star g.legal g.fresh _ g.b
      (lo := 0) ((Fits.singleton (add_nonneg ht hr)).mono g.fits) 0]
    rfl
  have h0 := F_bot (Y := X) ha z ht hr
  rw [F, rk_bot ha, mul_zero, ← h, lift_bot, sub_eq_zero, eq_comm] at h0
  rw [F, ← h, rk_star_eq _ g.legal, h0, add_zero]

/-- Extend environment on the passive side. -/
private theorem Trial.glue
    (g : s.Trial A z t r i v A') {B} (hb : Q.Legal B)
    {e : PinEmb P R} {f : PinEmb Q R} {j : PinEmb R R'} {e' : PinEmb P' R'}
    (h : PinSum e f) (h' : PinSum e' (f.trans j)) (sq : i.trans e' = e.trans j) :
    s.Trial (h.anc.block A B) ((QMat.select e.anc).adj * z) t r
      j (v.map e'.anc) (h'.anc.block A' B) := by
  have hr k : (v.map e'.anc).ask ((f.trans j).anc k) = 0 := by
    apply Ind.ask_off
    rintro ⟨l, el⟩
    exact h'.anc.disj l k el
  have cl : QMat.select e'.anc * (v.map e'.anc).col = v.col := by
    apply QMat.ext
    intro l _
    rw [QMat.select_mul_apply]
    exact congrArg Signal.q (Ind.ask_map ..)
  have cr : QMat.select (f.trans j).anc * (v.map e'.anc).col = 0 := by
    apply QMat.ext
    intro k _
    rw [QMat.select_mul_apply]
    exact (congrArg Signal.q (hr k)).trans Signal.q_zero
  constructor
  · constructor
    · intro k
      induction k using h'.pin.eliminate with
      | left l =>
        obtain ⟨n, rfl⟩ := g.fresh.surj l
        exact ⟨e.pin n, congrArg (fun a => a.pin n) sq.symm⟩
      | right k =>
        exact ⟨f.pin k, rfl⟩
    · intro k
      induction k using h.anc.eliminate with
      | left l =>
        rw [show j.anc (e.anc l) = e'.anc (i.anc l) from congrArg (fun a => a.anc l) sq.symm,
          Ind.ask_map, g.fresh.zero]
      | right k => exact hr k
  · exact h'.legal g.legal hb
  · rw [h.anc.block_select h'.anc (l := i.anc) (r := .refl _)
      (congrArg PinEmb.anc sq) rfl, g.cov, show B.select (Function.Embedding.refl _) = B from
        B.select_id]
  · rw [h.anc.qblock_select h'.anc (l := i.anc) (r := .refl _)
      (congrArg PinEmb.anc sq) rfl, ← QMat.mul_assoc, Split.mat_block, Split.qblock_mul,
      Split.qblock, QMat.add_mul]
    simp only [QMat.mul_assoc, cl, cr, QMat.mul_zero, add_zero, g.probe]
  · rw [M, Split.block_quad, cl, cr, HMat.quad_zero, add_zero]
    exact g.b
  · exact g.fits

end Kit

namespace Term
variable {e : PinEmb P R} {f : PinEmb Q R} {A : HMat I} {B : HMat J}

public theorem lamp_box (e : PinEmb P R) (f : PinEmb Q R)
    (U : Term s P X) (V : Term s Q Y) (D : s.N.Ob) :
    ((box e f U V).lamp D).cast (mul_assoc ..).symm =
      box e f (U.lamp D) V := by
  rw [box, lamp_inf, lamp_lamp, box, lift_lamp, amp_lamp]
  rfl

private theorem castInf (h : X = Y) (U V : Term s P X) :
    (U ⊓ V).cast h = U.cast h ⊓ V.cast h := rfl

private theorem castSup (h : X = Y) (U V : Term s P X) :
    (U ⊔ V).cast h = U.cast h ⊔ V.cast h := rfl

variable [s.AtomLaw] [s.PPLaw] [s.PPRank]
  {U u : Term s P X} {V v : Term s Q Y}

private theorem passes_lo_box (h : PinSum e f) (ha : P.Legal A) (hb : Q.Legal B)
    (hu : u ≤ U) (hv : v ≤ V) (T : Term s P D) :
    passes (h.anc.block A B) (T.lift e) (box e f u V ⊔ box e f U v) =
      passes A T U * v.rk B + passes A T u * (V.rk B - v.rk B) := by
  rw [passes, lamp_sup, ← rk_cast _ (mul_assoc ..).symm, castInf, castSup, lamp_box, lamp_box,
    ← amp_amp, ← lift_amp, rk_inf_lo_box h ha hb _ (lamp_mono hu _) hv]
  rfl

omit [s.AtomLaw] [s.PPLaw] [s.PPRank] in
private theorem lift_box_sq
    {e' : PinEmb P' R'} {j : PinEmb R R'} {i : PinEmb P P'}
    (sq : i.trans e' = e.trans j) :
    (box e f U V).lift j = box e' (f.trans j) (U.lift i) V := by
  rw [lift_box, ← sq]
  rfl

variable [s.StarLaw] {t r : ℝ}

public theorem F_lo_box (h : PinSum e f) (ha : P.Legal A) (hb : Q.Legal B)
    (hu : u ≤ U) (hv : v ≤ V) (z : QCol I) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (box e f u V ⊔ box e f U v).F (h.anc.block A B) ((QMat.select e.anc).adj * z) t r =
      U.F A z t r * v.rk B + u.F A z t r * (V.rk B - v.rk B) := by
  obtain ⟨I', _, P', i, q, A', hq, ha', hc, hp, hw, hf⟩ := s.exists_fresh ha z t (t+r)
  have g : s.Trial A z t r i q A' := ⟨hq, ha', hc, hp, hw, hf⟩
  obtain ⟨R', j, e', h', sq⟩ := h.extend i
  rw [(g.glue hb h h' sq).F_eq (h.legal ha hb) ht hr,
    rk_lo_box h ha hb hu hv,
    lift_sup, lift_box_sq sq, lift_box_sq sq,
    Kit.passes_lift_test, passes_lo_box h' ha' hb (lift_mono hu i) hv,
    g.F_eq ha ht hr, g.F_eq ha ht hr]
  ring

public theorem F_box (h : PinSum e f) (ha : P.Legal A) (hb : Q.Legal B)
    (U : Term s P X) (V : Term s Q Y) (z : QCol I) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (box e f U V).F (h.anc.block A B) ((QMat.select e.anc).adj * z) t r =
      U.F A z t r * V.rk B := by
  simpa only [sup_idem, sub_self, mul_zero, add_zero] using
    F_lo_box h ha hb (le_refl U) (le_refl V) z ht hr

end Term

end OAI.NumberTheory.BSD.RADCOM.C10
