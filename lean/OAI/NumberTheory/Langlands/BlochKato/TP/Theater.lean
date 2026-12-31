module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Filter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Deck.Coat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor

/-!
# Arithmetic viewing after insertion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Tower Arith
open scoped Ac

namespace Deck

variable {B : Base} [B.Valid] {T : Tower B} [B.R.NeutralTensor]
  {q qx : LieQuotient T.K} {e : T.Active true} [e.Valid] (d : e.Diagonal)
  [SendAPI]

variable (Y : Deck q) (hy : 0 ≤ Y.w)

/-- The three atoms seen by this camera: darkening, clear saturation,
and the ink of a gentle (or continuous) seam with rational kernel. -/
structure Theater extends Camera (Y.send e).source Y.w where
  dark {A : e.R.Bundle} (ha : A.Neutral) {p : Pole T.K} (hp : Pole.Valid q p) :
    seen (A.dark (coat d p)) ∧
    toCamera.wire A (A.dark (coat d p)) = (⊤ : A.Cut).tensor (Y.bright e hy p)
  clear {A : e.R.Bundle} (ha : A.Neutral) {c : A.Cut} (hc : A.Clear c) :
    seen (A.sat c) ∧ toCamera.wire A (A.sat c) = c.tensor ⊤
  ink (X : Deck q) (hx : 0 ≤ X.w)
      {f : Profile T.K} (on : OnLevel q f) (cont : Continuous f)
      (rat : X.source.Rational (X.ker f)) :
    seen ((X.send e).ink f) ∧
    toCamera.wire (X.send e).source ((X.send e).ink f) = (X.send e).J (Y.send e) f

/-- Booths at all decks. -/
def Festival := ∀ {q : LieQuotient T.K} (Y : Deck q) (hy : 0 ≤ Y.w),
  Nonempty (Theater d Y hy)

omit [SendAPI] in
theorem dark_capacity {R : Arith} [R.Coherent] {A : R.Bundle}
    (ha : A.Neutral) {u : R.UnitForm} (hu : u ≤ 0) (w : ℝ) :
    R.capacity w (A.dark u).obj = max (w + u.deg) 0 * R.rk A.obj := by
  rw [← A.eclipse_top hu, Shade.capacity hu, ← ha.obj.capacity]
  exact R.capacity_iso _ ((Sb.incl_monic _).iso (Mor.IsIso.aid A.obj).monic (by simp))

section
variable [T.Valid] [SecondCountableTopology T.K] [KnobAPI]

theorem Theater.prior (s : Theater d Y hy) {p : Pole T.K} (hp : Pole.Valid q p) :
    rk (Y.prior p) = max (Y.w - Pole.width p) 0 := by
  have hr := s.toCamera.rank NeutralTensor.unit.obj (s.dark NeutralTensor.unit hp).1
  rw [(s.dark NeutralTensor.unit hp).2, dark_capacity NeutralTensor.unit
    (coat_nonpos d hp.nonneg), coat_deg d hp.nonneg] at hr
  rw [show e.R.rk e.R.unit.obj = 1 from e.R.rk_unit, mul_one] at hr
  rw [(Y.step_prior (e := e) hy hp).rank, ← Sb.lunit_push_tensor (Y.bright e hy p)]
  exact ((len _).sb_push_monic (tLUnit _).hom_monic _).trans hr

end

/-- Paired escape, also at different levels. -/
abbrev spill (X : Deck qx) (hx : 0 ≤ X.w) (Y : Deck q) (hy : 0 ≤ Y.w)
    (e : T.Active true) [e.Valid] :
    Link (Sb (X.space ⊗ₒ Y.space)) (Sb ((X.send e).space ⊗ₒ (Y.send e).space)) :=
  Scatter.pair e false (X.wire hx) (Y.wire hy)


/-- Mixed-dark shadow. -/
abbrev soot (X : Deck qx) (p : Pole T.K) :=
  (X.send e).source.dark (coat d p)

/-- Input of an escaped rectangle. -/
def gate (X : Deck qx) (hx : 0 ≤ X.w) (p r : Pole T.K) :=
  X.white e hx p ⊓ X.soot d r

/-- Active ink. -/
abbrev dye (e : T.Active true) [e.Valid] (X : Deck qx) (f : Profile T.K) :=
  (X.send e).ink f

namespace Theater
variable {Y d hy} (s : Theater d Y hy)

section
variable {X : Deck qx} (hx : 0 ≤ X.w)

/-- A coherent charge seen, giving the indicated original cut. -/
structure Scene (a : Sb (X.send e).source.obj) (c : Sb (X.space ⊗ₒ Y.space)) : Prop where
  seen : s.seen a
  step : (X.spill hx Y hy e).rel c (s.toCamera.wire (X.send e).source a)

namespace Scene

variable {s hx}
variable {a b l : Sb (X.send e).source.obj} {c g k : Sb (X.space ⊗ₒ Y.space)}

lemma inf (h : s.Scene hx a c) (j : s.Scene hx b g) :
    s.Scene hx (a ⊓ b) (c ⊓ g) := by
  have n := ((X.send e).neutral hx).obj
  refine ⟨s.seen_inf n h.seen j.seen, ?_⟩
  rw [s.toCamera.wire_inf n]
  exact h.step.inf j.step

lemma rk_eq (h : s.Scene hx a c) : rk c = e.R.capacity Y.w a.obj :=
  h.step.rank.trans (s.toCamera.rank ((X.send e).neutral hx).obj h.seen)

lemma host (h : s.Scene hx a c) (j : s.Scene hx b g)
    (t : s.Scene hx l k) (faded : afterimage Y.w (a ⊓ b) = 0)
    (le : l ≤ a ⊔ b) :
    k ≤ c ⊔ g :=
  (t.step.le (h.step.sup j.step)).mpr
    (s.toCamera.host ((X.send e).neutral hx).obj h.seen j.seen faded le)

lemma price (h : s.Scene hx a c) (j : s.Scene hx b g)
    (t : s.Scene hx l k) {m : Sb (X.send e).source.obj}
    (ha : a ≤ m) (hb : b ≤ m) (hl : l ≤ m) :
    gap (c ⊔ g) k ≤ e.R.capacity Y.w m.obj - e.R.capacity Y.w l.obj := by
  have n := ((X.send e).neutral hx).obj
  have mono := s.toCamera.mono n
  rw [gap_eq, ((h.step.sup j.step).sup t.step).rank, t.rk_eq]
  apply sub_le_sub_right
  exact (rk_mono (sup_le (sup_le (mono ha) (mono hb)) (mono hl))).trans
    (s.toCamera.rank_le n m)

end Scene

variable [T.Valid] [SecondCountableTopology T.K] [KnobAPI]

lemma left {p : Pole T.K} (hp : Pole.Valid qx p) :
    s.Scene hx (X.white e hx p) ((X.prior p).tensor ⊤) := by
  have a := s.clear ((X.send e).neutral hx) (X.bright_clear hx hp)
  refine ⟨a.1, ?_⟩
  rw [white, a.2]
  exact Scatter.tensor e false (X.step_prior hx hp) (Scatter.top ..)

lemma right {r : Pole T.K} (hr : Pole.Valid q r) :
    s.Scene hx (X.soot d r) ((⊤ : X.source.Cut).tensor (Y.prior r)) := by
  have a := s.dark ((X.send e).neutral hx) hr
  refine ⟨a.1, ?_⟩
  rw [soot, a.2]
  exact Scatter.tensor e false (Scatter.top ..) (Y.step_prior hy hr)

lemma pair {p r : Pole T.K} (hp : Pole.Valid qx p) (hr : Pole.Valid q r) :
    s.Scene hx (X.gate d hx p r) (X.box Y p r) := by
  rw [box, Sb.tensor_eq_inf, ← Sb.tensor_top, ← Sb.top_tensor]
  exact (s.left hx hp).inf (s.right hx hr)

end

lemma diagonal [T.Valid] [SecondCountableTopology T.K] [MasterAPI]
    {X : Deck q} (hx : 0 ≤ X.w)
    {f : Profile T.K} (hf : GentleAt q f) (rat : X.source.Rational (X.ker f)) :
    s.Scene hx (X.dye e f) (X.J Y f) := by
  have a := s.ink X hx hf.onLevel hf.continuous rat
  refine ⟨a.1, ?_⟩
  rw [dye, a.2]
  exact X.jump_J e Y hx hy f (X.J_clear Y hx hy hf.onLevel hf.continuous)

/-- Common deletion: link all scenes billed against these fixed negatives
via any common witness. -/
lemma bridge {X : Deck qx} (hx : 0 ≤ X.w) {Y' : Deck q} {hy'} (s' : Theater d Y' hy')
    {p r : Pole T.K} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hw : Y.free p = Y'.free r) :
    ∃ L : Link _ _, ∀ (a : Sb (X.send e).source.obj) {c g},
      s.Scene hx ((coat d p).eclipse a) c →
      s'.Scene hx ((coat d r).eclipse a) g →
      L.rel c g := by
  let cam := s.toCamera.tint (coat_nonpos d hp)
  let cam' := s'.toCamera.tint (coat_nonpos d hr)
  have he : Y.w + (coat d p).deg = Y'.w + (coat d r).deg := by
    rw [coat_deg d hp, coat_deg d hr]
    exact hw
  have n := ((X.send e).neutral hx).obj
  refine ⟨(X.spill hx Y hy e).trans
    ((cam.link cam' n he).trans (X.spill hx Y' hy' e).rev), ?_⟩
  intro a c g h j
  exact h.step.trans ((cam.pair cam' n he (a := a) h.seen j.seen).trans j.step.rev)

end Theater

variable {X : Deck qx} {hx : 0 ≤ X.w}

lemma dye_rat (e : T.Active true) [e.Valid] {f : Profile T.K}
    (rat : X.source.Rational (X.ker f)) :
    (X.send e).source.Rational ((X.send e).ker f) :=
  (X.send_rational _).mpr rat

lemma dye_sat (e : T.Active true) [e.Valid] {f : Profile T.K}
    (rat : X.source.Rational (X.ker f)) :
    IsBundle (X.dye e f).quot :=
  (dye_rat e rat).isSat.2

lemma fade_dye {f : Profile T.K} (rat : X.source.Rational (X.ker f))
    {r : Pole T.K} (hr : 0 ≤ r) (w : ℝ) :
    afterimage w (X.dye e f ⊓ X.soot d r) =
      afterimage (w - Pole.width r) (X.dye e f) := by
  rw [inf_comm, soot, ← (X.send e).source.eclipse_sat (coat_nonpos d hr) _ (dye_sat e rat),
    Shade.fade (coat_nonpos d hr), coat_deg d hr]
  rfl

variable [T.Valid] [SecondCountableTopology T.K] [KnobAPI] {p b r : Pole T.K}
variable (X hx)

lemma white_sat (hp : Pole.Valid qx p) : IsBundle (X.white e hx p).quot :=
  (X.bright_clear hx hp).asRat.isSat.2

lemma white_neutral (hp : Pole.Valid qx p) : NeutralObj (X.white e hx p).obj :=
  (X.bright_clear hx hp).sat_neutral ((X.send e).neutral hx)

lemma gate_eq (hp : Pole.Valid qx p) (hr : 0 ≤ r) :
    X.gate d hx p r = (coat d r).eclipse (X.white e hx p) :=
  (inf_comm ..).trans ((X.send e).source.eclipse_sat (coat_nonpos d hr) _ (X.white_sat hx hp)).symm

lemma gate_fade (hp : Pole.Valid qx p) (hr : 0 ≤ r) {w : ℝ} (hw : Pole.width r ≤ w) :
    afterimage w (X.gate d hx p r) = 0 := by
  rw [X.gate_eq d hx hp hr, Shade.fade (coat_nonpos d hr), coat_deg d hr]
  have n := X.white_neutral (e := e) hx hp
  rw [afterimage, n.capacity, chi, n.deg, ← sub_eq_add_neg, max_eq_left (sub_nonneg.mpr hw)]
  ring

lemma tint_gate (hp : Pole.Valid qx p) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (coat d b).eclipse (X.gate d hx p r) = X.gate d hx p (b+r) := by
  rw [X.gate_eq d hx hp hr, X.gate_eq d hx hp (add_nonneg hb hr),
    coat_add d hb hr, Form.add_eclipse (coat_nonpos d hb) (coat_nonpos d hr)]

variable {d Y hy X}
lemma Theater.scene_gate (s : Theater d Y hy)
    (hp : Pole.Valid qx p) (hb : Pole.Valid q b) (hr : Pole.Valid q r) :
    s.Scene hx ((coat d b).eclipse (X.gate d hx p r)) (X.box Y p (b+r)) := by
  rw [X.tint_gate d hx hp hb.nonneg hr.nonneg]
  exact s.pair hx hp (hb.add hr)

variable [MasterAPI]

lemma Theater.scene_Z {X : Deck q} (hx : 0 ≤ X.w) (s : Theater d Y hy)
    (hp : Pole.Valid q p) (hb : Pole.Valid q b) (hr : Pole.Valid q r)
    {f : Profile T.K} (hf : GentleAt q f) (rat : X.source.Rational (X.ker f)) :
    s.Scene hx ((coat d b).eclipse (X.gate d hx p r ⊓ X.dye e f)) (X.Z Y f p (b+r)) := by
  rw [Shade.stitch (coat_nonpos d hb.nonneg) _ (dye_sat e rat)]
  exact (s.scene_gate hx hp hb hr).inf (s.diagonal hx hf rat)

theorem Festival.transit (h : Festival d)
    (rat : ∀ {q : LieQuotient T.K} (X : Deck q), 0 ≤ X.w → ∀ {f}, GentleAt q f →
      X.source.Rational (X.ker f)) :
    TransitLaw T where
  remote X Y Y' hx hy hy' _ _ hb hb' hw := by
    obtain ⟨s⟩ := h Y hy
    obtain ⟨s'⟩ := h Y' hy'
    obtain ⟨L, g⟩ := s.bridge hx s' hb.nonneg hb'.nonneg hw
    exact ⟨L, fun hx' hy' ↦ g _ (s.scene_gate hx hx' hb hy') (s'.scene_gate hx hx' hb' hy')⟩
  right X Y Y' hx hy hy' _ _ hb hb' hw := by
    obtain ⟨s⟩ := h Y hy
    obtain ⟨s'⟩ := h Y' hy'
    obtain ⟨L, g⟩ := s.bridge hx s' hb.nonneg hb'.nonneg hw
    refine ⟨L, fun hf i j ↦ ?_⟩
    rw [zero_add]
    have k := rat X hx hf
    exact g _ (s.scene_Z hx i hb j hf k) (s'.scene_Z hx i hb' j hf k)

end Deck

open Deck
theorem blankLaw {B : Base} [B.Valid] (T : Tower B) : BlankLaw T where
  fiber X _ hp := X.source.fiber_dark (negative_pin B hp)
  fade X p hp _ rat v := by
    have hu := negative_pin B hp
    change afterimage v (X.ink _ ⊓ X.source.dark _) = _
    rw [inf_comm, ← X.source.eclipse_sat hu _ rat.isSat.2, Shade.fade hu,
      ← pinLine_deg B, sub_eq_add_neg, ← Twist.deg_neg]
    rfl

end OAI.NumberTheory.Langlands.BlochKato.TP
