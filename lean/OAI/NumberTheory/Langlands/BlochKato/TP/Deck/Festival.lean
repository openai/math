module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.AimRegular
public import OAI.NumberTheory.Langlands.BlochKato.TP.Theater
public import OAI.NumberTheory.Langlands.BlochKato.TP.Erode
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.SeeSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SeeArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SeeDark
public import OAI.NumberTheory.Langlands.FundamentalCurve.StandaloneAPI

/-!
# Cameras by asymptotic visibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Tower Arith Filter
open scoped Ac

namespace Deck

attribute [local instance] MasterAPI.ambient

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {q : LieQuotient T.K} [MasterAPI] [PenaltyAPI] [StandaloneAPI]

def focus (Y : Deck q) := Y.k.focusing 1 1

section
variable (Y : Deck q)

omit [PenaltyAPI] [StandaloneAPI] in
local instance focusNeBot : Y.focus.NeBot := KernelSource.CanFocus.neBot Y.good.canFocus zero_lt_one _

omit [StandaloneAPI] in
lemma view : Y.k.Vision Y.focus :=
  Y.good.vision (show Y.focus ≤ _ from le_rfl)

variable (hy : 0 < Y.w)

def slotCamera (hy : 0 < Y.w) : Camera Y.source Y.w where
  read := Y.k.eye Y.focus Y.w
  seen := Y.k.Sees Y.focus
  upper hx a := by
    have h := (Y.view.law hy).bound hx a
    rw [Y.k_mult, one_mul] at h
    exact h
  cost _ _ h := by
    let f' : Filter (Profile (Level.lie (T := T) q).K) := Y.focus
    have : f'.NeBot := focusNeBot Y
    have p : Y.k.Perfect Y.focus Y.w _ := Y.valid.perfect Y.uses (F := f') le_rfl h hy
    rwa [KernelSource.Perfect, k_mult, one_mul] at p
  read_inf := (Y.view.law hy).eye_inf
  seen_inf _ _ _ h j := h.inf j Y.view
  read_prod h j a b := by
    change Y.k.eye _ _ (bip.fst.pull a ⊓ bip.snd.pull b) = _
    let l := Y.view.law hy
    rw [l.eye_inf (h.bip j), l.eye_pull (h.bip j) h, l.eye_pull (h.bip j) j]
    rfl
  seen_prod h j _ _ i k :=
    (i.pull Y.view (h.bip j) bip.fst).inf (k.pull Y.view (h.bip j) bip.snd) Y.view
  read_res h j f a := by
    let l := Y.view.law hy
    rw [l.eye_inf h, ← Mor.pull_bot, l.eye_pull h j, l.eye_bot j, Mor.pull_bot]
    rfl
  seen_res h j f _ i := i.inf (Y.view.sees_neutral h (h.ker j f)) Y.view
lemma slot_wire (A : B.R.Bundle) (a : Sb A.obj) :
    (Y.slotCamera hy).wire A a =
      (tBraid _ _).hom.push (Y.k.retina Y.focus Y.w A a) := rfl

lemma slot_clear {A : B.R.Bundle} (ha : A.Neutral) {c : A.Cut} (hc : A.Clear c) :
    (Y.slotCamera hy).seen (A.sat c) ∧ (Y.slotCamera hy).wire A (A.sat c) = c.tensor ⊤ := by
  have hn := hc.sat_neutral ha
  refine ⟨Y.view.sees_neutral ha.obj hn, ?_⟩
  rw [slot_wire, (Y.view.law hy).retina_of_neutral ha hn, hc.asRat.fiber_sat,
    ← Sb.top_tensor, Sb.braid_push_tensor]

lemma slot_ink {X : Deck q} (hx : 0 ≤ X.w)
    {f : Profile T.K} (on : OnLevel q f) (cont : Continuous f)
    (rat : X.source.Rational (X.ker f)) :
    (Y.slotCamera hy).seen (X.ink f) ∧
      (Y.slotCamera hy).wire X.source (X.ink f) = X.J Y f := by
  have le : Y.focus ≤ Y.k.focusing 1 1 := le_rfl
  have c := X.core_ker hx f
  refine ⟨Y.good.sees_sat le c rat, ?_⟩
  rw [slot_wire, ink, Y.good.retina_sat hy (Y.good.focus_width le hy) c rat,
    X.J_eq_sections Y hx hy.le on cont, ← Mor.seq_push]
  simp

lemma slot_dark {u : B.R.UnitForm} {c : Y.source.Cut}
    (h : Y.k.Beacon Y.focus Y.w u c) (d : Y.k.Decodes Y.focus u)
    {A : B.R.Bundle} (ha : A.Neutral) :
    (Y.slotCamera hy).seen (A.dark u) ∧
      (Y.slotCamera hy).wire A (A.dark u) = (⊤ : A.Cut).tensor c := by
  refine ⟨d.sees Y.view ha, ?_⟩
  rw [slot_wire, h.retina_dark (Y.view.law hy) ha, ← Sb.tensor_top, Sb.braid_push_tensor]

omit [PenaltyAPI] [StandaloneAPI] in
lemma blindCamera (hz : Y.w = 0) :
    ∃ c : Camera Y.source Y.w, ∀ {A : B.R.Bundle} (a : Sb A.obj) v,
      c.seen a ∧ c.wire A a = v := by
  have hw := Y.top_rk hz.ge
  rw [Sb.rk_top, hz] at hw
  rw [hz]
  refine ⟨Camera.blind _, fun {A} _ _ ↦ ⟨trivial, ?_⟩⟩
  have eq : (⊥ : Sb (A.gen ⊗ₒ Y.source.gen)) = ⊤ := by
    apply eq_of_le_of_rk_ge bot_le
    rw [Sb.rk_top, TensorMeasured.len_tObj, hw, mul_zero, Sb.rk_bot]
  exact le_antisymm (le_top.trans (eq.symm.le.trans bot_le))
    (le_top.trans (eq.symm.le.trans bot_le))

end

variable [KnobSectorAPI] [DeepDiagonalAPI] [SendAPI]
  {e : T.Active true} [e.Valid] (d : e.Diagonal) [d.Good]

omit [StandaloneAPI] in
lemma sends_dark (Y : Deck q) (hy : 0 < Y.w)
    {p : Pole T.K} (hp : Pole.Valid q p) :
    (Y.send e).k.Beacon (Y.send e).focus Y.w (coat d p) (Y.bright e hy.le p) := by
  let := e.tower_valid
  let Z := Y.send e
  have le : Z.focus ≤ Z.k.focusing Y.w 1 := Z.good.focus_width le_rfl hy
  have m := Z.good.penalty hy le
  have c := Y.bright_clear (e := e) hy.le hp
  have b := Erode.near d Y hy hp
  have feq : Z.focus = Z.k.focusing Y.w 1 :=
    Z.good.regular.focusing_eq zero_lt_one hy _
  have near : Z.k.NearDark Z.focus Y.w (coat d p) (Y.white e hy.le p) := feq.symm ▸ b
  refine near.beacon m c ?_
  rw [k_mult, one_mul, coat_deg d hp.nonneg, ← (Y.step_prior (e := e) hy.le hp).rank]
  exact Y.prior_lower hy.le hp

theorem festival : Festival d := by
  let := e.tower_valid
  intro q Y hy
  let Z := Y.send e
  rcases hy.eq_or_lt with hz | hw
  · obtain ⟨c,h⟩ := Z.blindCamera hz.symm
    exact ⟨⟨c,fun _ _ _ ↦ h _ _, fun _ _ _ ↦ h _ _, fun _ _ _ _ _ _ ↦ h _ _⟩⟩
  refine ⟨⟨Z.slotCamera hw, ?_, fun ha _ hc ↦ Z.slot_clear hw ha hc,
    fun X hx _ l c rat ↦ Z.slot_ink hw hx l c (dye_rat e rat)⟩⟩
  intro A ha p hp
  refine Z.slot_dark hw (sends_dark d Y hw hp) ⟨coat_nonpos d hp.nonneg,?_⟩ ha
  exact (eventually_gt_atTop 0).mono fun w hw ↦ ⟨_, sends_dark d (Y.resize w) hw hp⟩

end Deck
end OAI.NumberTheory.Langlands.BlochKato.TP
