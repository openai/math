module

public import OAI.NumberTheory.BSD.C04.Diagonal.Criteria
public import OAI.NumberTheory.BSD.C04.Diagonal.Climate
public import OAI.NumberTheory.BSD.C04.Diagonal.Grading
public import OAI.NumberTheory.BSD.C04.Diagonal.Step
import OAI.NumberTheory.BSD.C04.Panel.Stable
import OAI.NumberTheory.BSD.Prob.Degree.Opt
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Calls, slices, and the high-label argument with optimized companion
-/

noncomputable section
set_option autoImplicit false

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped Topology OAI.NumberTheory.HeckeWeil.AR.DualLen

@[expose] public section

/-!
## Upper-tail calls for the fee

The high-height argument uses only calls on whole dual cuts, always on the high-cost tail.
We set up convenient dual notation for this specialization of the primal between-call.
-/

namespace OAI.NumberTheory.BSD.AC.Bundle
open OrderDual

variable {A : AC} (B : A.Bundle) {X Y : B.DCut}

/-- For rational X, the maximum of (fee difference from rational subcut) minus strike
times length difference. -/
def qFee (X : B.DCut) : ℝ → ℝ := B.D.callBetween (ofDual X) ⊤

@[simp] theorem qFee_bot (s : ℝ) : B.qFee ⊥ s = 0 :=
  B.D.callBetween_self B.D.reg_top s

theorem qFee_top : B.qFee ⊤ = B.call := rfl

private theorem cutScore (X Y : B.DCut) (s : ℝ) :
    B.fee X - B.fee Y - s * (len X - len Y) =
      B.D.d (ofDual Y) - B.D.d (ofDual X) - s * (len (ofDual Y) - len (ofDual X)) := by
  rw [d_D, fee, fee, X.len_def, Y.len_def]
  cash

theorem le_qFee (g : B.DGood Y) (h : Y ≤ X) (s : ℝ) :
    B.fee X - B.fee Y - s * (len X - len Y) ≤ B.qFee X s :=
  (cutScore ..).trans_le (B.D.le_callBetween g.good h le_top s)

theorem qFee_le (g : B.DGood X) {s z : ℝ}
    (h : ∀ Y, B.DGood Y → Y ≤ X → B.fee X - B.fee Y - s * (len X - len Y) ≤ z) :
    B.qFee X s ≤ z :=
  B.D.callBetween_le g.good le_top fun y gy hy _ =>
    (cutScore B X (toDual y) s).symm.trans_le (h _ gy hy)

theorem qFee_nonneg (g : B.DGood X) (s : ℝ) : 0 ≤ B.qFee X s :=
  B.D.callBetween_nonneg g.good le_top s

theorem antitone_qFee (g : B.DGood X) : Antitone (B.qFee X) :=
  B.D.antitone_callBetween g.good le_top

theorem qFee_sup_le (gx : B.DGood X) (gy : B.DGood Y) (s : ℝ) :
    B.qFee (X ⊔ Y) s ≤ B.qFee X s + B.qFee Y s := by
  rw [add_comm]
  exact (B.D.callBetween_le_add (B.D.reg_inf gx.good gy.good) gx.good
    inf_le_left le_top s).trans (add_le_add
      ((B.D.callBetween_diamond gx.good gy.good s).trans
        (B.D.callBetween_mono gy.good le_sup_right le_top s)) le_rfl)

/-- We can bound the increase of the call by a single subcut test, with subcut
between the two cuts. -/
theorem qFee_step (gx : B.DGood X) (gy : B.DGood Y) (l : Y ≤ X) (s : ℝ) :
    ∃ Z, B.DGood Z ∧ Y ≤ Z ∧ Z ≤ X ∧
      B.qFee X s - B.qFee Y s ≤ B.fee X - B.fee Z - s * (len X - len Z) := by
  change ofDual X ≤ ofDual Y at l
  obtain ⟨z,h⟩ := B.closed_D.exists_optBetween gx.good l s
  refine ⟨toDual z, h.reg, h.hi, h.lo, ?_⟩
  rw [cutScore, ofDual_toDual, h.eqBetween, sub_le_iff_le_add]
  exact B.D.callBetween_le_add gx.good gy.good l le_top s

theorem fee_ge_neg_put (g : B.DGood X) : -B.put 0 ≤ B.fee X := by
  unfold fee
  cash only [B.le_put g.good 0]

theorem qFee_le_add_put (g : B.DGood X) {s : ℝ} (hs : 0 ≤ s) :
    B.qFee X s ≤ B.fee X + B.put 0 := by
  refine (B.antitone_qFee g hs).trans (B.qFee_le g fun Y gy _ => ?_)
  cash only [B.fee_ge_neg_put gy]

end OAI.NumberTheory.BSD.AC.Bundle

/-!
## Palette consequences and the three-cut configuration

* The triangle rank estimate modulo any prefix.
* For a test cut and two packets as in the three-label comparison,
  we give the join/meet calculations on any age interval.
* On each such slice, transfer from a depth cut to a depth cut
  holds with just the additional depth loss given by the age span,
  using exact specialization of the age-vs-packet diamonds.
-/

namespace OAI.NumberTheory.BSD.Diagonal

variable {S : ArithSys} {E : Geo} {a b c h : ℝ}

namespace Palette

variable (W : Palette S E a b c h)

include W in
theorem a_pos : 0 < a := W.panel.pos.trans_eq W.width

include W in
theorem c_pos : 0 < c := W.b_pos.trans_le W.b_le_c

def weather : Weather :=
  fun _ _ _ _ v => LocalInfo S v b W.bundle W.age W.pkt W.tri

theorem usually : Usually W.weather := W.locals

def k := W.bundle.rank / a

theorem k_nonneg : 0 ≤ W.k := div_nonneg W.bundle.rank_nonneg W.a_pos.le

@[simp] theorem pkt_zero (P) : W.pkt P 0 = ⊥ := W.panel.pkt_zero P

theorem pkt_good (P d) : W.bundle.DGood (W.pkt P d) := W.good_pkt ..

theorem pkt_mono (P) : Monotone (W.pkt P) := W.panel.mono P

theorem pkt_top (P) {d : ℝ} (hd : a ≤ d) : W.pkt P d = ⊤ :=
  W.panel.pkt_of_ge P (W.width.trans_le hd)

theorem pkt_bot (P) {d : ℝ} (hd : d ≤ 0) : W.pkt P d = ⊥ := W.panel.pkt_of_nonpos P hd

theorem tri_bot (P) {t : ℝ} (ht : t ≤ 0) : W.tri P t = ⊥ := by
  have h := W.tri_le P t ⟨le_rfl, W.h_pos.le⟩
  rw [W.age_zero, bot_sup_eq, sub_zero, W.panel.pkt_of_nonpos P ht] at h
  exact le_bot_iff.mp h

theorem into_tri (P) {u d t} (hu : u ∈ Set.Icc 0 h) (ht : u+d ≤ t) :
    W.age u ⊓ W.pkt P d ≤ W.tri P t :=
  le_trans (inf_le_inf le_rfl (W.pkt_mono P (le_sub_iff_add_le'.mpr ht))) (W.le_tri P t hu)

def clip (a d : ℝ) := min d⁺ a

lemma len_cell (P) (d u : ℝ) :
    len (W.pkt P d ⊓ W.age u) = len (W.age u) / a * clip a d := by
  let := alg_infinite E
  rw [inf_comm, (W.stable u).len_inf_pkt, W.width, clip, div_mul_eq_mul_div, mul_div_assoc,
    ← min_div_div_right W.a_pos.le, div_self W.a_pos.ne', min_comm]
  rfl

lemma clip_self {d} (hd : d ∈ Set.Icc 0 a) : clip a d = d := by
  rw [clip, posPart_eq_self.mpr hd.1, min_eq_left hd.2]

lemma len_pkt (P) {d} (hd : d ∈ Set.Icc 0 a) : len (W.pkt P d) = W.k * d := by
  have l := W.len_cell P d h
  rw [W.age_h, inf_top_eq, DCut.len_top, clip_self hd] at l
  exact l

lemma gap_tri
    (density : ∀ {u}, u ∈ Set.Icc 0 h → len (W.age u) = W.bundle.rank * (u / h))
    (P t) {u} (hu : u ∈ Set.Icc 0 h) :
    gap (W.tri P t) (W.age u) ≤ W.k / h * ((t-u)⁺^2 - (t-h)⁺^2) / 2 := by
  have hk := div_nonneg W.k_nonneg W.h_pos.le
  refine triangle_gap (p := W.pkt P) hu hk (W.mono_age.monotoneOn _) W.age_h
    (fun d => ?_) (fun _ hv => W.tri_le _ _ hv)
  refine ⟨_ * clip a d, mul_le_mul_of_nonneg_left (min_le_left ..) hk, fun v hv => ?_⟩
  rw [W.len_cell, density hv, k]
  ring

/-- An age interval. -/
structure Slice (_W : Palette S E a b c h) where
  l : ℝ
  u : ℝ
  l_nonneg : 0 ≤ l
  le : l ≤ u
  u_le : u ≤ h

namespace Slice

variable {W} (I : Slice W)

lemma l_mem : I.l ∈ Set.Icc 0 h := ⟨I.l_nonneg, I.le.trans I.u_le⟩

lemma u_mem : I.u ∈ Set.Icc 0 h := ⟨I.l_nonneg.trans I.le, I.u_le⟩

abbrev lo := W.age I.l
abbrev hi := W.age I.u

lemma lohi : I.lo ≤ I.hi := W.mono_age I.le

def part := gr I.lo I.hi

lemma lower (x) : I.lo ≤ I.part x := le_gr ..
lemma upper (x) : I.part x ≤ I.hi := gr_le I.lohi _

lemma mono : Monotone I.part := gr_mono ..

def k := (len I.hi - len I.lo) / a

lemma k_nonneg : 0 ≤ I.k :=
  div_nonneg (sub_nonneg.mpr (len_mono I.lohi)) W.a_pos.le

lemma len_hi : len I.hi = len I.lo + I.k*a := by
  rw [k, div_mul_cancel₀ _ W.a_pos.ne', add_sub_cancel]

lemma len_pkt (P d) :
    len (I.part (W.pkt P d)) = len I.lo + I.k * clip a d := by
  rw [part, ← sub_eq_iff_eq_add', len_gr_sub I.lohi]
  rw [k, hi, lo, W.len_cell, W.len_cell, sub_div, sub_mul]

end Slice

/-- A test cut in a configuration with companion and third. -/
structure Trial (w : Step a) where
  C : Climate E
  ok : C.Ensures W.weather
  P : Algebraic E
  Q : Algebraic E
  R : Algebraic E
  hp : C.Holds P
  hq : C.Holds Q
  hr : C.Holds R
  pq : P ≠ Q
  pr : P ≠ R
  qr : Q ≠ R
  sep (v : C.Site) : v.L P R = 0 ∨ v.L Q R = 0
  X : W.bundle.DCut
  gx : W.bundle.DGood X
  le_X : W.pkt P w.y ≤ X
  X_le : X ≤ W.pkt P w.t

namespace Trial

variable {W} {w : Step a} (T : Trial W w)

abbrev Y := W.pkt T.Q w.z
abbrev Z := W.pkt T.R w.s

lemma gy : W.bundle.DGood T.Y := W.good_pkt ..
lemma gz : W.bundle.DGood T.Z := W.good_pkt ..

variable (I : Slice W)

def x := len (I.part T.X) - len I.lo

lemma len_X : len (I.part T.X) = len I.lo + T.x I := by rw [x, add_sub_cancel]

lemma len_Y : len (I.part T.Y) = len I.lo + I.k * w.z := by
  rw [Y, I.len_pkt, clip_self w.z_mem]

private lemma span (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t+s = w.t) :
    I.part (W.pkt T.P t) ⊔ I.part T.Y ⊔ I.part (W.pkt T.R s) = I.hi := by
  classical
  refine le_antisymm (sup_le (sup_le (I.upper _) (I.upper _)) (I.upper _)) ?_
  let d (U : Algebraic E) := if U = T.R then s else if U = T.Q then w.z else t
  have hdP : d T.P = t := by simp [d, T.pr, T.pq]
  have hdQ : d T.Q = w.z := by simp [d, T.qr]
  have hdR : d T.R = s := ite_eq_left rfl
  have e := W.stable I.u {T.P,T.Q,T.R} d (by
    simp [T.pq, T.pr, T.qr, hdP, hdQ, hdR, max_eq_left ht, max_eq_left hs, max_eq_left w.hz.le,
      W.width]
    cash only [h] unfold [Step.z])
  rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton,
    hdP, hdQ, hdR, ← sup_assoc] at e
  have h' (x) : W.age I.u ⊓ x ≤ I.part x := by rw [inf_comm]; exact le_sup_right
  exact e.ge.trans (sup_le_sup (sup_le_sup (h' _) (h' _)) (h' _))

lemma tops : I.part T.X ⊔ I.part T.Y ⊔ I.part T.Z = I.hi :=
  le_antisymm (sup_le (sup_le (I.upper _) (I.upper _)) (I.upper _))
    ((T.span I _ _ w.hy w.hs.le (add_sub_cancel ..)).ge.trans
      (sup_le_sup (sup_le_sup (I.mono T.le_X) le_rfl) le_rfl))

lemma bottoms : I.part T.X ⊓ I.part T.Y = I.lo := by
  have bot : I.part (W.pkt T.R 0) = I.lo := by simp [Slice.part, gr]
  have e := T.span I w.t 0 w.ht0.le le_rfl (add_zero _)
  rw [bot, sup_eq_left.mpr ((I.lower _).trans le_sup_left)] at e
  have h := len_val (I.part (W.pkt T.P w.t)) (I.part T.Y)
  rw [e, I.len_hi, T.len_Y, I.len_pkt, clip_self w.t_mem] at h
  symm
  apply eq_of_len_eq (le_inf (I.lower _) (I.lower _))
  apply le_antisymm (len_mono (le_inf (I.lower _) (I.lower _)))
  exact (len_mono (inf_le_inf (I.mono T.X_le) le_rfl)).trans (by
    cash only [h] unfold [Step.z])

lemma third_gap :
    gap (I.part T.Z) (I.part T.X ⊔ I.part T.Y) = I.k*w.t - T.x I := by
  have h := len_val (I.part T.X) (I.part T.Y)
  rw [T.bottoms, T.len_X, T.len_Y] at h
  rw [gap_eq_sup, sup_comm, T.tops, I.len_hi]
  cash only [h] unfold [Step.z]

end Trial
end Palette

abbrev Climate.Site.place {C : Climate E} (v : C.Site) (S : ArithSys) := S.spot v.2

namespace Palette

variable (W : Palette S E a b c h)

lemma transfer {C : Climate E} (ok : C.Ensures W.weather) (v : C.Site)
    {P Q} (hp : C.Holds P) (hq : C.Holds Q) (hc : 0 < v.L P Q)
    {t t' r : ℝ} (ht : t < t') (hr : r = (t' - t) * v.L P Q * b) :
    (v.place S).dspec r W.bundle (W.tri P t) ≤
      (v.place S).dspec r W.bundle (W.tri Q t') := by
  rcases le_or_gt t 0 with g|g
  · simp [W.tri_bot P g]
  · subst r
    exact LocalInfo.transfer (ok v) hp hq hc g ht

namespace Slice

variable {W} (I : Slice W)
variable {C : Climate E} (ok : C.Ensures W.weather) (v : C.Site)
include ok

local notation "sp(" t ")" => AC.Place.dspec (Climate.Site.place v S) t (bundle W)

private lemma rigid {P} (hp : C.Holds P) (d u r : ℝ) :
    sp(r) (W.age u ⊔ W.pkt P d) = sp(r) (W.age u) ⊔ sp(r) (W.pkt P d) :=
  LocalInfo.rigid (ok v) hp ..

private lemma meet {P} (hp : C.Holds P) (d u r : ℝ) :
    sp(r) (W.pkt P d ⊓ W.age u) = sp(r) (W.pkt P d) ⊓ sp(r) (W.age u) := by
  have m := (v.place S).dspec_mono r W.bundle
  rw [inf_comm, inf_comm (sp(r) (W.pkt P d))]
  refine eq_of_len_eq (le_inf (m inf_le_left) (m inf_le_right)) ?_
  have h := len_val (sp(r) (W.age u)) (sp(r) (W.pkt P d))
  rw [← rigid ok v hp] at h
  simp only [AC.Place.len_dspec] at h ⊢
  cash only [h, len_val (W.age u) (W.pkt P d)]

private lemma spec_part {P} (hp : C.Holds P) (d r : ℝ) :
    sp(r) (I.part (W.pkt P d)) =
      gr (sp(r) I.lo) (sp(r) I.hi) (sp(r) (W.pkt P d)) := by
  have m := (v.place S).dspec_mono r W.bundle
  apply le_antisymm
  · rw [part, gr_eq I.lohi, gr_eq (m I.lohi), lo, ← rigid ok v hp]
    exact le_inf (m inf_le_left) (m inf_le_right)
  · rw [gr, hi, ← meet ok v hp]
    exact sup_le (m le_sup_left) (m le_sup_right)

lemma transfer_part {P Q} (hp : C.Holds P) (hq : C.Holds Q) (hc : 0 < v.L P Q)
    {d d' r δ : ℝ} (hδ : 0 < δ) (hr : r = δ * (b * v.L P Q))
    (hd : d + δ + (I.u-I.l) ≤ d') :
    sp(r) (I.part (W.pkt P d)) ≤ sp(r) (I.part (W.pkt Q d')) := by
  have m := (v.place S).dspec_mono r W.bundle
  rw [I.spec_part ok v hp, I.spec_part ok v hq]
  apply gr_le_gr (m I.lohi)
  rw [hi, ← meet ok v hp, lo, ← rigid ok v hq, inf_comm]
  let t := I.u + d
  calc
    _ ≤ sp(r) (W.tri P t) := m (W.into_tri P I.u_mem le_rfl)
    _ ≤ sp(r) (W.tri Q (t+δ)) :=
      W.transfer ok v hp hq hc (lt_add_of_pos_right _ hδ) (by cash only [hr])
    _ ≤ _ := m ((W.tri_le _ _ I.l_mem).trans
      (sup_le_sup le_rfl (W.pkt_mono Q (by cash only [hd]))))

end Slice
end Palette

end OAI.NumberTheory.BSD.Diagonal

end

/-!
## The increment estimate

Modular step: assuming payment of three-label gains, prove the
quadratic increment bound for the scaled limit of calls. Key is to
fix the test-cut sequence *before* choosing the companion path. The
test rank therefore stays put while optimizing the ratio by density.

This file also treats the resulting endpoint estimate on a sufficiently
narrow band; the step size and narrowness depend only on numerical
parameters, not on any uniformity of the additive cost estimates.
-/

namespace OAI.NumberTheory.BSD.Diagonal

@[expose] public section

def scale (n : ℕ) : ℝ := (n : ℝ)^2

lemma scale_nonneg (n) : 0 ≤ scale n := sq_nonneg _

lemma grows : Tendsto scale High.U atTop :=
  ((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop).mono_left High.le_atTop

lemma negligible (K : ℝ) :
    Tendsto (fun n => K / scale n) High.U (𝓝 0) :=
  tendsto_const_nhds.div_atTop grows

lemma has_limit {a b : ℝ} {f : ℕ → ℝ}
    (h : ∀ᶠ n in High.U, f n ∈ Set.Icc a b) :
    ∃ x ∈ Set.Icc a b, Tendsto f High.U (𝓝 x) :=
  isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc (High.U.map f) h

end

variable {S : ArithSys} {E : Geo} {a b c h : ℝ}

@[expose] public def tall {E : Geo} (P : Algebraic E) : ℝ := height E P

public theorem tall_nonneg (P : Algebraic E) : 0 ≤ tall P := height_nonneg P.2

public theorem March.tall_limit (m : March E) :
    Tendsto (fun n => tall (m.pt n) / scale n) High.U (𝓝 m.H) := m.high

namespace Palette

variable (W : Palette S E a b c h)

@[expose] public section

/-- The payment claim (to prove separately). -/
def Paid : Prop :=
  ∀ w : Step a, ∃ K, ∀ T : W.Trial w,
    w.gain b W.k (len T.X)
      (T.C.total T.P T.Q) (T.C.total T.P T.R) (T.C.total T.Q T.R) ≤
    W.bundle.fee T.X + W.bundle.fee T.Y + W.bundle.fee T.Z + K

/-- Call at the allowed height coefficient times height. -/
def q (P : Algebraic E) (d : ℝ) : ℝ :=
  W.bundle.qFee (W.pkt P d) (c*a*tall P)

lemma q_nonneg (P d) : 0 ≤ W.q P d := W.bundle.qFee_nonneg (W.pkt_good P d) _

/-- Asymptotic call on a path. -/
def qbar (m : March E) (d : ℝ) : ℝ :=
  limUnder High.U (fun n => W.q (m.pt n) d / scale n)

end

private lemma headroom (C : Climate E) {d} (hd : d ∈ Set.Ioo 0 a) :
    ∃ K, ∀ P : Algebraic E, C.Holds P →
      W.bundle.fee (W.pkt P d) ≤ c*a*tall P * (W.k*d) + K := by
  obtain ⟨K,bill⟩ := W.fee C.F hd
  refine ⟨K, fun P hp => ?_⟩
  rw [← W.len_pkt P ⟨hd.1.le,hd.2.le⟩]
  exact bill P hp

private lemma residual (P : Algebraic E) (d : ℝ) :
    W.q P d ≤ W.bundle.fee (W.pkt P d) + W.bundle.put 0 :=
  W.bundle.qFee_le_add_put (W.pkt_good _ _)
    (mul_nonneg (mul_nonneg W.c_pos.le W.a_pos.le) (tall_nonneg P))

variable (m : March E)

private lemma inside {d} (hd : d ∈ Set.Ioo 0 a) :
    ∃ x, Tendsto (fun n => W.q (m.pt n) d / scale n) High.U (𝓝 x) := by
  obtain ⟨C,h⟩ := m.climate
  obtain ⟨K,height⟩ := W.headroom C hd
  let top := c*a*m.H * (W.k*d) + 0
  let g (n : ℕ) := c*a*(tall (m.pt n) / scale n) * (W.k*d) + (K + W.bundle.put 0) / scale n
  have lim : Tendsto g High.U (𝓝 top) :=
    ((m.tall_limit.const_mul _).mul_const _).add (negligible _)
  have up (n : ℕ) : W.q (m.pt n) d / scale n ≤ g n := by
    unfold g
    rw [← mul_div_assoc, div_mul_eq_mul_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (scale_nonneg n)
    rw [← add_assoc]
    exact (W.residual _ _).trans (add_le_add (height _ (h n)) le_rfl)
  refine (has_limit (a := 0) (b := top + 1) ?_).imp (fun _ => And.right)
  filter_upwards [lim.eventually (ge_mem_nhds (lt_add_one top))] with n hn
  exact ⟨div_nonneg (W.q_nonneg _ _) (scale_nonneg _), (up n).trans hn⟩

private lemma outside {d} (hd : d ∉ Set.Ioo 0 a) :
    Tendsto (fun n => W.q (m.pt n) d / scale n) High.U (𝓝 0) := by
  rcases le_or_gt d 0 with hd|hd'
  · simp [q, W.pkt_bot _ hd]
  have ha : a ≤ d := le_of_not_gt fun hl => hd ⟨hd',hl⟩
  refine squeeze_zero
    (fun n => div_nonneg (W.q_nonneg _ _) (scale_nonneg _)) (fun n => ?_)
    (negligible (W.bundle.fee ⊤ + W.bundle.put 0))
  exact div_le_div_of_nonneg_right
    (by simpa only [W.pkt_top _ ha] using W.residual (m.pt n) d)
    (scale_nonneg n)

public lemma qbar_outside {d} (hd : d ∉ Set.Ioo 0 a) : W.qbar m d = 0 :=
  (W.outside m hd).limUnder_eq

public lemma tendsto_q (d) :
    Tendsto (fun n => W.q (m.pt n) d / scale n) High.U (𝓝 (W.qbar m d)) := by
  by_cases hd : d ∈ Set.Ioo 0 a
  · obtain ⟨x,hx⟩ := W.inside m hd
    rwa [qbar, hx.limUnder_eq]
  · rw [W.qbar_outside m hd]
    exact W.outside m hd

public lemma qbar_nonneg (d) : 0 ≤ W.qbar m d :=
  ge_of_tendsto' (W.tendsto_q m d)
    fun _ => div_nonneg (W.q_nonneg _ _) (scale_nonneg _)

private lemma compare (w : Step a) (paid : W.Paid) :
    ∃ x ∈ Set.Icc (W.k*w.y) (W.k*w.t), ∀ r : ℚ, 0 < r →
      W.qbar m w.t - W.qbar m w.y ≤ w.bill b c m.H W.k x r := by
  have tests (P) : ∃ X, W.bundle.DGood X ∧ W.pkt P w.y ≤ X ∧ X ≤ W.pkt P w.t ∧
      W.q P w.t - W.q P w.y ≤
      W.bundle.fee (W.pkt P w.t) - W.bundle.fee X - c*a*tall P * (W.k*w.t - len X) := by
    rw [← W.len_pkt P w.t_mem]
    exact W.bundle.qFee_step (W.pkt_good _ _) (W.pkt_good _ _) (W.pkt_mono P w.lt.le) _
  choose X gx lo hi step using (fun n => tests (m.pt n))
  have ranks (n) : len (X n) ∈ Set.Icc (W.k*w.y) (W.k*w.t) := by
    rw [← W.len_pkt (m.pt n) w.y_mem, ← W.len_pkt (m.pt n) w.t_mem]
    exact ⟨len_mono (lo n), len_mono (hi n)⟩
  obtain ⟨x,hx,xlim⟩ := has_limit (.of_forall ranks)
  refine ⟨x, hx, fun r hr => ?_⟩
  obtain ⟨q,C,ok,h0,hp,hq,height,pq,sep,joint⟩ := m.companion W.usually hr
  obtain ⟨K, pay⟩ := paid w
  obtain ⟨Kt,ft⟩ := W.headroom C ⟨w.ht0,w.ht⟩
  obtain ⟨Kz,fz⟩ := W.headroom C ⟨w.hz,w.z_lt⟩
  refine w.le_bill grows xlim m.tall_limit (height ▸ q.tall_limit) joint
    (m.against hp h0) (height ▸ q.against hq h0) (W.tendsto_q _ _) (W.tendsto_q _ _)
    (Kt+Kz+W.bundle.fee (W.pkt m.P w.s)+K) ?_
  filter_upwards [pq, m.eventually_ne m.P, q.eventually_ne m.P] with n hpq hpr hqr
  let T : W.Trial w := ⟨C,ok,m.pt n,q.pt n,m.P,hp n,hq n,h0,hpq,hpr,hqr,fun v => sep v n,
    X n,gx n,lo n,hi n⟩
  have paid' :
      w.gain b W.k (len (X n)) (C.total (m.pt n) (q.pt n)) (C.total (m.pt n) m.P)
        (C.total (q.pt n) m.P) ≤
      W.bundle.fee (X n) + W.bundle.fee (W.pkt (q.pt n) w.z) + W.bundle.fee (W.pkt m.P w.s) + K :=
    pay T
  cash only [step n, paid', ft _ (hp n), fz _ (hq n)]

/-- Endpoint bound on a narrow band. -/
public lemma narrow (paid : W.Paid) {d C} (hd : d ∈ Set.Ioo 0 a)
    (hc : c ≤ C) {n : ℕ} (hn : 0 < n) (width : c-b ≤ (d/n)^2) :
    W.qbar m d ≤ W.k * Step.coeff a d C m.H * d^2 / n := by
  refine depth hd.1 hd.2 _ (W.qbar_outside m (by simp)) hn _ ?_
  intro w ht hs
  obtain ⟨x,hx,args⟩ := W.compare m w paid
  rw [← hs] at width
  exact w.settle hd.2 ht W.b_pos W.b_le_c hc width m.H_pos W.k_nonneg hx.1 hx.2 args

@[expose] public def Flat : Prop := ∀ m d, W.qbar m d = 0

public lemma flat_of_endpoints (K : March E → ℝ → ℝ)
    (h : ∀ (m : March E) (d), d ∈ Set.Ioo 0 a → ∀ n : ℕ, 0 < n → W.qbar m d ≤ K m d / n) :
    W.Flat := by
  intro m d
  by_cases hd : d ∈ Set.Ioo 0 a
  · exact le_antisymm (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _)
      ((eventually_gt_atTop 0).mono (h m d hd))) (W.qbar_nonneg _ _)
  · exact W.qbar_outside m hd

public lemma flat_of_equal (paid : W.Paid) (e : c = b) : W.Flat :=
  W.flat_of_endpoints _ fun m _ hd _ hn =>
    W.narrow m paid hd le_rfl hn ((sub_nonpos.mpr e.le).trans (sq_nonneg _))

end Palette
end OAI.NumberTheory.BSD.Diagonal
