module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Rack
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Coupled
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Fixture.Piston
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Workshop spool and fixture

The piston realizes pairings with a positive-score shift, aligning
the spray rebate with the station potential after zoom.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

variable (T : Rack F)

variable {b a : Band B}

def patch (s : Scale) (w : Belt b a) : Patch w F.Generic :=
  letI : Nonempty (Patch w F.Generic) := ⟨⟨fun _ => ⟨fun _ _ => 0⟩⟩⟩
  Classical.epsilon (T.D.Nozzle s w)

def coal (r : T.Frame A) (s : Scale) (x) :=
  (T.draw r x).addConst (s 2 / 2)

def spray (r : T.Frame A) (s : Scale) (x) {ι : Type*} (g : ι → Gate A A) :=
  fun i => T.coal r s (push (g i) x)

def core : Spool B where
  Y := T.Y
  Fine := T.Fine
  fee := T.fee
  fog := T.fog
  ticket s _ _ w {A} x g :=
    let r := T.pin A
    √((T.patch s w).motion s (fun _ => T.coal r s x) (T.spray r s x g))
  Shot _ _ _ _ _ _ := False

def boiler : Fixture T.core (Score2 F.Generic) where
  free := T.D.pair F.free
  pair := T.D.matchlit
  Frame := T.Frame
  pin := T.pin
  draw := T.draw

def spool : Spool B := T.boiler.start

def motor : T.boiler.Piston where
  zoom s X := dilate (s (-10)) (X.addConst (s 2 / 2))
  bias s X := (s 2 / 2) * X.mean
  fire r s b x g :=
    T.D.spray s (s (Fixture.tempo b.i)) b (T.coal r s x) (T.spray r s x g)

variable [F.Sound] [RackAPI]

lemma basis : T.boiler.Basis where
  zero := T.fine_zero
  widen hx h := Deck.Fine.mono hx h
  norm := Fine.norm
  nonneg := Fine.nonneg
  perm e _ _ := T.fine_push e
  tens hx hy := (T.fine_tens hx hy).1
  fee_zero := T.fee_zero
  fee_perm := T.fee_push
  fee_tens hx hy := (T.fine_tens hx hy).2
  origin := T.draw_zero
  iso := T.dist_draw
  dom r _ _ hx := (Fine.draw hx r).fit.dom
  cheap r x _ _ := by
    change _ = -T.fee x
    erw [← T.fee_eq r, Deck.fee, neg_neg]
    rfl
  read r i d := T.read i d r
  clear x i d := T.clear i d x
  four r i d := T.four i d r
  prism r i d := T.prism i d r
  left := T.left

variable {T} {s : Scale} {x : State T.Y A}

lemma Fine.kindled (hx : T.Fine x (2*s 1)) (r : T.Frame A) :
    T.D.Kindled s (T.coal r s x) := by
  have k : 2*s 1 ≤ s 2 / 2 := by
    have : 100 * s 1 ≤ s 2 := (mul_le_mul_of_nonneg_right s.hundred (s.nn 1)).trans_eq (s.mul ..)
    linarith only [this, s.nn 1]
  have h := hx.draw r
  refine ⟨(h.fit.shift _).mono (by linarith [s.nn 2]),
    brief (s.pos _) (h.finite.map _ (fun _ _ h' => add_le_add h' le_rfl))
      ((h.range.addConst _).mono (by linarith) (by linarith))⟩

omit [F.Sound] in
lemma coal_turn (T : Rack F) (r : T.Frame A) (s : Scale) (e : Gate A A) :
    ∃ σ, T.D.radar.symm σ ∧ ∀ x, Deck.litBy σ (T.coal r s x) (T.coal r s (push e x)) := by
  obtain ⟨g, h⟩ := T.turn r r e
  refine ⟨_, T.valid.gate g, fun x t => ?_⟩
  simp only [coal, h, Score2.toScore_addConst, Score.ge_addConst, Score2.toScore_smul, Score.ge_smul,
    smul_eq_generic_gate]

omit [Scene F] [Gates F] [F.Sound] [RackAPI] in
lemma gates_finite (A : Lab finiteKit) : Finite (Gate A A) :=
  Finite.of_injective (fun e => (e : A → A)) (by intro x y h; ext a; exact congrFun h a)

lemma Fine.shower {ι : Type} (hx : T.Fine x (2*s 1)) (r : T.Frame A) (g : ι → Gate A A) :
    T.D.Shower s (T.coal r s x) (T.spray r s x g) where
  root := hx.kindled r
  each i := (T.fine_push (g i) hx).kindled r
  like i := by
    obtain ⟨_, h, h'⟩ := T.coal_turn r s (g i)
    exact .inr ⟨_, h, h' _⟩
  finite :=
    letI := gates_finite A
    (Set.finite_range (fun e : Gate A A => T.coal r s (push e x))).subset <| by
      rintro _ ⟨i, rfl⟩; exact ⟨g i, rfl⟩

lemma Fine.port {i} (hx : T.Fine x (2*s 1)) (r : T.Frame A) (hb : b.Hot s i) (g) :
    T.D.Port s (s (Fixture.tempo b.i)) b i (T.coal r s x) (T.spray r s x g) := by
  refine ⟨hb, hx.shower r g, s.nn _, ?_⟩
  rw [← s.zero]
  cases b.i <;> exact s.mono

end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## The rack motor: zoom and single ports
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

lemma unshift (X : Score2 L) (c) : (X.addConst c).addConst (-c) = X := by
  ext1
  simp [Score.addConst_addConst]

lemma mean_shift (h : rk (⊤ : L) = 1) (X : Score2 L) (c) :
    (X.addConst c).mean = X.mean + c := by
  rw [Score2.toScore_addConst, Score.addConst_eq_add, Score.mean_add X.l2.l1,
    Score.mean_constant, h, one_mul]
  exact (Score2.constant c).l2.l1

lemma pair_shift (X Y : Score2 L) (c) :
    pairing (X.addConst c) Y = pairing X Y + c * Y.mean := by
  have low (Z : Score2 L) t : pairing Z Y + t * Y.mean ≤ pairing (Z.addConst t) Y := by
    rw [Score2.pairing_eq, ← Score.constant_pair, Score2.pairing_eq, Score2.toScore_addConst,
      Score.addConst_eq_add]
    exact Score.pair_add_le Z.l2 (Score2.constant t).l2 Y.l2
  have r := low (X.addConst c) (-c)
  rw [unshift] at r
  exact le_antisymm (by linarith) (low X c)

lemma mean_interp (X Y : Score2 L) {t} (h : 0 ≤ t) (h' : t ≤ 1) :
    (interp X Y t).mean = (1-t)*X.mean + t*Y.mean := by
  rw [Score2.interp_eq X Y h h', Score2.toScore_add,
    Score.mean_add (X.scale _).l2.l1 (Y.scale _).l2.l1]
  simp [Score.mean_scale _ h, Score.mean_scale _ (sub_nonneg.mpr h')]

end

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

variable (T : Rack F)

lemma zoom_eq (s : Scale) (X) :
    T.motor.zoom s X = dilate (s (-10)) (X.addConst (s 2 / 2)) := rfl

lemma bias_eq (s : Scale) (X) :
    T.motor.bias s X = s 2 / 2 * X.mean := rfl

variable [F.Sound] [RackAPI]

lemma ax_zoom (s : Scale) (i) {X} (h : X ∈ (T.D.g F.free i).dom) :
    T.D.g F.free i (T.motor.zoom s X) = s (-10) * T.D.g F.free i X := by
  rw [T.zoom_eq, Score2.dilate_eq, T.D.g_scale _ _ _ (s.nn _), T.D.shift_free i h]

lemma zoom : T.motor.Zoom where
  center p s x := by
    change T.motor.bias _ (T.draw _ _) = _
    erw [T.bias_eq, T.mean, mul_zero]
  continuous s := (continuous_const.mul (continuous_const.mul continuous_scoreMean)).neg
  affine s := by
    refine ⟨?_, fun x _ y _ t h h' => ?_⟩
    · unfold GeoConvex; intros; trivial
    · simp only [T.bias_eq, mean_interp _ _ h h']
      exact le_of_eq (by ring)
  surj s y := by
    use (dilate (s 10) y).addConst (-(s 2 / 2))
    have u := unshift (dilate (s 10) y) (-(s 2 / 2))
    rw [neg_neg] at u
    rw [T.zoom_eq, u, dilate_dilate _ (s.nn _) (s.nn _), s.mul]
    change dilate (s 0) y = y
    rw [s.zero]
    simp
  zoom_norm s y := by
    rw [T.zoom_eq, dist_comm, dist_dilate_zero _ (s.nn _), mul_pow,
      ← pairing_self, pair_shift, mean_shift F.basic.rk_top,
      pairing_comm, pair_shift, pairing_self, T.bias_eq, dist_comm 0 y]
    ring
  value s y := by
    rw [T.bias_eq, T.bias_eq, T.zoom_eq, Score2.dilate_eq, Score2.toScore_scale,
      Score.mean_scale _ (s.nn _), mean_shift F.basic.rk_top]
    ring
  zoom_dom s y := by
    have d (i) :
        T.motor.zoom s y ∈ (T.D.g F.free i).dom ↔ y ∈ (T.D.g F.free i).dom := by
      rw [T.zoom_eq, Score2.dilate_eq, T.D.scale_dom _ _ _ (s.pos _), T.D.shift_dom]
    exact and_congr (d false) (d true)
  h s _ h := T.ax_zoom s false h.1
  v s _ h := T.ax_zoom s true h.2
  pair p s i d y x := by
    change T.D.matchlit _ _ _ (T.draw _ _) = _ * T.D.matchlit i d y (T.draw _ _)
    erw [T.zoom_eq, Score2.dilate_eq, Deck.matchlit, T.D.view_scale, T.D.view_shift,
      ← Score2.dilate_eq, pairing_dilate _ _ (s.nn _), pair_shift, T.D.view_mean, T.mean,
      mul_zero, add_zero]
    rfl

lemma match_shift (i d X Y c) :
    T.D.matchlit i d (X.addConst c) Y = T.D.matchlit i d X Y + c * Y.mean := by
  rw [Deck.matchlit, T.D.view_shift, pair_shift, T.D.view_mean]; rfl

lemma match_shift_right (i d X Y c) :
    T.D.matchlit i d X (Y.addConst c) = T.D.matchlit i d X Y + c * X.mean := by
  rw [Deck.matchlit, T.D.view_shift, pairing_comm, pair_shift, T.D.view_mean, pairing_comm]; rfl

omit [F.Sound] [RackAPI] in
lemma focus_eq (r : T.Frame A) (b x g Y) :
    T.boiler.focus r b x g Y =
      b.p.expect fun c => T.D.matchlit b.i (b.d c) Y (T.draw r (push (g c) x)) := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma gleam (r : T.Frame A) (s : Scale) (b Y x g) :
    T.D.gleam b Y (T.spray r s x g) = T.boiler.focus r b x g Y + T.motor.bias s Y := by
  simp only [Deck.gleam, spray, coal, T.match_shift_right, FinLaw.expect_add,
    FinLaw.expect_const, T.bias_eq, T.focus_eq]

set_option backward.isDefEq.respectTransparency.types false in
lemma gleam_coal (r : T.Frame A) (s : Scale) (b y x g) :
    T.D.gleam b (T.coal r s y) (T.spray r s x g) =
      T.boiler.focus r b x g (T.draw r y) + (s 2 / 2)^2 := by
  rw [T.gleam]
  simp only [coal, T.focus_eq, T.bias_eq, T.match_shift, T.mean,
    mean_shift F.basic.rk_top, mul_zero, add_zero, zero_add, sq]

omit [F.Sound] [RackAPI] in
lemma axis (i) : Fixture.axis T.boiler.free i = T.D.g F.free i := by
  cases i <;> rfl

lemma working : T.motor.Working where
  toBasis := T.basis
  toZoom := T.zoom
  nonpos i y hy := by
    rw [T.axis]
    apply T.D.nonpos
    cases i; exact hy.1; exact hy.2
  fires := by
    intro A r s i b hb x hx g
    have p := Fine.port hx r hb g
    have e := hb.side; subst i
    constructor
    · rw [T.axis, ← s.mul]
      exact p.test T.dv
    · intro y
      exact (p.signal y).trans (congrArg (_ * ·) (T.gleam ..))

end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump
