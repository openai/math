module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.State
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SwitchZoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Caps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone

/-!
# The arithmetic backend: coefficients and spacing

`Song`: nominal data. Geometry (`Theme`) in nominal physical units.
Each marked vertex inserts the whole coefficient (`Instruments`)
at the vertex cutoffs. Mark on A uses the **dual**, and takes the
**negative** cap; all inequalities are for the positive cap.

`Perf`: the performance at actual placements and budget.
The nominal data determine the actual words and all twisting, and
thus the static geometry of the snake calculation. This file
covers the word, cap and switch geometry; see Pitch for twists.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

/-- Archimedean place. -/
abbrev arch : BSD.Place ℚ := .infinite ratInf

/-- Axis on board. -/
abbrev Note.axis {K} (hx : Note s K x) : ↥s := ⟨x,hx.here⟩

/-- The finite coordinate shape at each arity, from the shape `n` of the coefficient. -/
abbrev Arity.shape (n : Shape) : Arity → Shape
  | .vac => .one
  | .solo => n
  | .pair => n.prod n
  | .tri => n.prod (n.prod n)

/-- Coefficient word with cutoff functions. -/
abbrev Instruments := WW (ℝ → ℝ)

/-- Nominal coefficient at vertex `x`. -/
@[instance_reducible] def Instruments.tune (d : Instruments) (x : ℝ) : Wrd Unit :=
  d.stage (· x)

/-- A nominal profile. Fees and caps are in nominal units; `fee` is the
archimedean charge for phase, `bonus` the extra archimedean pin paid at
a vertex on arrival (for the `Bill` construction). -/
structure Song (C : Context) (T : Theme) (v : I → ℝ) where
  zone : C.Zone T.all
  b : T.b = C.R.b
  coeff : Instruments
  cap : ℝ → Caps v
  fee : Edge ℝ → Ctrl v ℝ
  fee_nonneg (e : Edge ℝ) : 0 ≤ fee e
  bonus : ℝ → ℝ
  bonus_nonneg (x : ℝ) : 0 ≤ bonus x
  switch {e : Edge ℝ} : Live T.all e →
    (T.clock e).Switch (coeff.tune e.1) (coeff.tune e.2)
  pay {e : Edge ℝ} : Live T.all e → T.clock e ≠ 0 → ∀ i,
    ((T.clock e).switchFee coeff).pay (cap e.1 i) +
      Finsupp.single arch (fee e i + bonus e.2) ≤ cap e.2 i

/-- Performing this profile at actual placements. -/
structure Perf (C : Context) (T : Theme) (v : I → ℝ) (u : J → ℝ) where
  song : Song C T v
  S : Scale v (Budget.basic u).u

namespace Song
variable (Y : Song C T v)

/-- Nominal coefficient at a vertex. -/
abbrev tune := Y.coeff.tune

/-- On an axis. -/
@[instance_reducible]
def mark (x : ↥s) : Wrd ↥s := (Y.tune x).reaxis (fun _ => x)

@[instance_reducible]
def tree : (σ : State T s) → WTree (↥s × ℝ) (Arity.shape Y.coeff.ι σ.arity)
  | .vac => .base _
  | .pos hx => (Y.mark hx.axis).tree
  | .neg ha => (Y.mark ha.axis).dual.tree
  | .ba hi ha => (Y.mark hi.axis * (Y.mark ha.axis).dual).tree
  | .al ha hx => ((Y.mark ha.axis).dual * Y.mark hx.axis).tree
  | .tri hi ha hx => (Y.mark hi.axis * ((Y.mark ha.axis).dual * Y.mark hx.axis)).tree

/-- Nominal word of a state. The shape is defined to depend only on arity. -/
@[instance_reducible]
def word (σ : State T s) : Wrd ↥s := ⟨_,Y.tree σ⟩

lemma word_vac :
    Y.word (.vac : State T s) = 1 := rfl

lemma word_pos {x} (hx : Note s T.posLists x) :
    Y.word (.pos hx : State T s) = Y.mark hx.axis := rfl

lemma word_neg {a} (ha : Note s T.A a) :
    Y.word (.neg ha : State T s) = (Y.mark ha.axis).dual := rfl

lemma word_ba {i} (hi : Note s T.B i) {a} (ha : Note s T.A a) :
    Y.word (.ba hi ha : State T s) = Y.mark hi.axis * (Y.mark ha.axis).dual := rfl

lemma word_al {a} (ha : Note s T.A a) {x} (hx : Note s T.L x) :
    Y.word (.al ha hx : State T s) = (Y.mark ha.axis).dual * Y.mark hx.axis := rfl

lemma word_tri {i} (hi : Note s T.B i) {a} (ha : Note s T.A a) {x} (hx : Note s T.L x) :
    Y.word (.tri hi ha hx : State T s) = Y.mark hi.axis * ((Y.mark ha.axis).dual * Y.mark hx.axis) := rfl

lemma charge_tune (x : ℝ) (w : Spoke) :
    w.charge (Y.tune x) = w.charge Y.coeff :=
  Spoke.charge_stage ..

lemma switchFee_tune (x : ℝ) (w : Spoke) :
    w.switchFee (Y.tune x) = w.switchFee Y.coeff :=
  Spoke.switchFee_stage ..

end Song

namespace Perf

variable (X : Perf C T v u)

include X in
/-- Zone of a voice. -/
lemma zone (o : Voice) : C.Zone (o.axes T) := X.song.zone.mono (o.sub T)

/-- Native window. -/
abbrev W (o : Voice) := (X.zone o).wx u

abbrev coeff := X.song.coeff
abbrev place := X.S.place

/-- Actual coefficient. -/
@[instance_reducible]
def tone (x : ℝ) (k : J) : Wrd Unit :=
  (X.song.tune x).shift (X.place k).logLen

@[instance_reducible]
def mark (x : ↥s) (k : J) : Wrd ↥s :=
  (X.tone x k).reaxis (fun _ => x)

@[instance_reducible]
def tree : (σ : State T s) → J → WTree (↥s × ℝ) (Arity.shape X.coeff.ι σ.arity)
  | .vac, _ => .base _
  | .pos hx, k => (X.mark hx.axis k).tree
  | .neg ha, k => (X.mark ha.axis k).dual.tree
  | .ba hi ha, k => (X.mark hi.axis k * (X.mark ha.axis k).dual).tree
  | .al ha hx, k => ((X.mark ha.axis k).dual * X.mark hx.axis k).tree
  | .tri hi ha hx, k => (X.mark hi.axis k * ((X.mark ha.axis k).dual * X.mark hx.axis k)).tree

/-- Actual word of a state. The shape is defined to depend only on arity. -/
@[instance_reducible]
def word (σ : State T s) (k : J) : Wrd ↥s := ⟨_,X.tree σ k⟩

lemma word_vac (k) :
    X.word (.vac : State T s) k = 1 := rfl

lemma word_pos {x} (hx : Note s T.posLists x) (k) :
    X.word (.pos hx : State T s) k = X.mark hx.axis k := rfl

lemma word_neg {a} (ha : Note s T.A a) (k) :
    X.word (.neg ha : State T s) k = (X.mark ha.axis k).dual := rfl

lemma word_ba {i} (hi : Note s T.B i) {a} (ha : Note s T.A a) (k) :
    X.word (.ba hi ha : State T s) k = X.mark hi.axis k * (X.mark ha.axis k).dual := rfl

lemma word_al {a} (ha : Note s T.A a) {x} (hx : Note s T.L x) (k) :
    X.word (.al ha hx : State T s) k = (X.mark ha.axis k).dual * X.mark hx.axis k := rfl

lemma word_tri {i} (hi : Note s T.B i) {a} (ha : Note s T.A a) {x} (hx : Note s T.L x) (k) :
    X.word (.tri hi ha hx : State T s) k = X.mark hi.axis k * ((X.mark ha.axis k).dual * X.mark hx.axis k) := rfl

lemma mark_eq (x : ↥s) (k) :
    X.mark x k = (X.song.mark x).shift (X.place k).logLen :=
  (WW.shift_reaxis ..).symm

lemma word_eq (σ : State T s) (k) :
    X.word σ k = (X.song.word σ).shift (X.place k).logLen := by
  cases σ <;> simp only [
    word_vac, Song.word_vac,
    word_pos, Song.word_pos,
    word_neg, Song.word_neg,
    word_ba, Song.word_ba,
    word_al, Song.word_al,
    word_tri, Song.word_tri,
    WW.shift_one, WW.shift_mul, WW.shift_dual, mark_eq]

lemma tone_ctrl (x : ℝ) :
    WrdCtrl (Budget.basic u).u (X.tone x) :=
  (WrdCtrl.const _ _).shift_cutoff X.S.lin_logLen

lemma mark_ctrl (x : ↥s) :
    WrdCtrl (Budget.basic u).u (X.mark x) :=
  (X.tone_ctrl x).reaxis _

lemma word_ctrl (σ : State T s) :
    WrdCtrl (Budget.basic u).u (X.word σ) :=
  ((WrdCtrl.const _ _).shift_cutoff X.S.lin_logLen).congr fun k =>
    (X.word_eq σ k).symm

open scoped NNReal in
/-- Actual edge window. -/
def spoke (e : Edge ℝ) (k : J) : Spoke :=
  let z : NNReal := ⟨(X.place k).len,(X.place k).len_pos.le⟩
  fun g => z • T.clock e g

lemma zoom (e) (k) : Spoke.Zoom (X.place k).len (T.clock e) (X.spoke e k) :=
  ⟨(X.place k).len_pos, fun _ _ => rfl⟩

lemma spoke_ctrl (e) : Spoke.Ctrl (Budget.basic u).u (X.spoke e) :=
  (Spoke.Ctrl.const _ (T.clock_valid e)).zoom X.S.len.expLin (X.zoom e)

lemma switch (he : Live T.all e) (k) :
    (X.spoke e k).Switch (X.tone e.1 k) (X.tone e.2 k) :=
  Spoke.Zoom.move_switch (X.zoom e k) (X.song.switch he)

lemma charge_tone (w : Spoke) (x) (k) :
    w.charge (X.tone x k) = w.charge X.coeff :=
  (Spoke.charge_shift_cutoff ..).trans (X.song.charge_tune ..)

lemma switchFee_tone (w : Spoke) (x) (k) :
    w.switchFee (X.tone x k) = w.switchFee X.coeff :=
  (Spoke.switchFee_shift_cutoff ..).trans (X.song.switchFee_tune ..)

scoped instance instCaps : IsOrderedModule ℝ (Wide.Pole (Place ℚ)) where

/-- Actual cap. -/
def cap (x : ℝ) : Caps (Budget.basic u).u := X.S.sc (X.song.cap x)

/-- Actual fee (archimedean). -/
def fee (e : Edge ℝ) : Ctrl (Budget.basic u).u ℝ := X.S.sc (X.song.fee e)

/-- Actual bonus (archimedean). -/
def bonus (x : ℝ) : Ctrl (Budget.basic u).u ℝ :=
  X.S.sc (.const _ (X.song.bonus x))

lemma cap_apply (x) (k) : X.cap x k = (X.place k).len • X.song.cap x (X.S.idx k) := rfl

lemma fee_apply (e) (k) : X.fee e k = (X.place k).len * X.song.fee e (X.S.idx k) := rfl

lemma bonus_apply (x) (k) : X.bonus x k = (X.place k).len * X.song.bonus x := rfl

lemma fee_nonneg (e) : 0 ≤ X.fee e := map_nonneg X.S.sc (X.song.fee_nonneg e)

lemma bonus_nonneg (x) : 0 ≤ X.bonus x := fun k =>
  mul_nonneg (X.place k).len_pos.le (X.song.bonus_nonneg x)

lemma pay (he : Live T.all e) (nonzero : T.clock e ≠ 0) (k) :
    ((X.spoke e k).switchFee (X.tone e.1 k)).pay (X.cap e.1 k) +
      Finsupp.single arch (X.fee e k + X.bonus e.2 k) ≤ X.cap e.2 k := by
  rw [cap_apply, cap_apply, fee_apply, bonus_apply,
    X.switchFee_tone, (X.zoom e k).switchFee_pay,
    ← mul_add, ← smul_eq_mul, ← Finsupp.smul_single, ← smul_add]
  exact smul_le_smul_of_nonneg_left (X.song.pay he nonzero _) (X.place k).len_pos.le

end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
