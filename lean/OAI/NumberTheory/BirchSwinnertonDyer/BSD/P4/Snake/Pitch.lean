module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Song
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme.Restore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZoneLimb

/-!
# The twisting geometry

* `level`: formal twists to nominal.
* `Song.pitch`: with all offsets, per state.
* `Perf.pitch`: then scaling up to actual twists.
* On restoring all negative axes (`T.restore`), the scalar term
  of the pitch is exactly the empty-word baseline.
* External compatibility at every twist via crop.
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

lemma Duet.split (d : Duet) (T : Theme) :
    SplitZone (d.left.axes T) (d.right.axes T) (d.out.axes T) :=
  ⟨d.disjoint T, by rw [d.axes_out, Finset.union_comm]⟩

/-- Formal twists, in the nominal twist group with axes restricted to a zone. -/
def level (v : I → ℝ) (s : Finset ℝ) : Form →+o NT v s :=
  (Twist.constHom v).comp (Twist.restrictHom (enter s))

variable (v)

lemma level_def (s) (f : Form) :
    level v s f = (f.restrict (enter s)).const v := rfl

lemma level_eval (s) (f : Form) (i) :
    (level v s f).eval i = f.restrict (enter s) := rfl

lemma level_pole (s) (f : Form) (a) :
    (level v s f).pole a = Ctrl.const v (f.pole a) := rfl

lemma level_seam (s) (f : Form) (a b) :
    (level v s f).seam a b = Ctrl.const v (f.seam a b) := rfl

lemma level_crop (s) (f) : level v s (crop s f) = level v s f := by
  rw [level_def,crop_restrict]; rfl

lemma level_restrict (h : s ⊆ t) (f) :
    (level v t f).restrict (incZone h) = level v s f := rfl

lemma level_extend (h : s ⊆ t) (f) :
    level v t (crop s f) = (level v s f).extend (incZone h) := by
  have eq : (incZone h).trans (enter t) = enter s := rfl
  rw [level_def, level_def, crop_def, ← Twist.const_extend]
  congr 1
  nth_rw 2 [← eq]
  rw [← Twist.extend_extend, Twist.restrict_extend]

lemma level_glue {z} (h : SplitZone s t z) (f g) :
    level v z (crop s f + crop t g) = h.glue (level v s f) (level v t g) := by
  rw [map_add, level_extend v h.sub_left, level_extend v h.sub_right]
  rfl

lemma level_dead {f} (h : crop s f = 0) : level v s f = 0 := by
  rw [← level_crop, h, map_zero]

lemma level_unary (hx : x ∈ s) (p) :
    level v s (Twist.unary x p) = Twist.unary ⟨x,hx⟩ (Ctrl.const v p) := by
  erw [level_def, Twist.restrict_unary (enter s) ⟨x,hx⟩, Twist.const_unary]

lemma level_pair (hx : x ∈ s) (hy : y ∈ s) (w) :
    level v s (Twist.pair x y w) = Twist.pair ⟨x,hx⟩ ⟨y,hy⟩ (Ctrl.const v w) := by
  erw [level_def, Twist.restrict_pair (enter s) ⟨x,hx⟩ ⟨y,hy⟩, Twist.const_pair]

namespace Theme
variable (T)

/-- Baseline before placements. -/
def ground (s : Finset ℝ) : NT v s :=
  Twist.rectangle fun a => Ctrl.const v (if a.val ∈ T.A then T.dark else T.light)

lemma ground_pole (s) (a) :
    (T.ground v s).pole a = Ctrl.const v (if a.val ∈ T.A then T.dark else T.light) :=
  rfl

lemma ground_seam (s) : (T.ground v s).seam = 0 := rfl

lemma ground_glue {z} (h : SplitZone s t z) :
    h.glue (T.ground v s) (T.ground v t) = T.ground v z :=
  h.rectangle_glue (fun a => Ctrl.const v (if a.val ∈ T.A then T.dark else T.light))

lemma ground_restore (s) :
    T.ground v s + level v s T.restore = Twist.base (Ctrl.const v T.light) := by
  apply Twist.ext
  · funext a
    rw [Twist.pole_add, Pi.add_apply, ground_pole, level_pole, ← map_add]
    split
    · rw [T.dark_add_restore (by assumption)]; rfl
    · rw [T.restore_zero (by assumption), add_zero]; rfl
  · apply SeamTuple.ext; funext a b
    simp [ground_seam, level_seam, restore, raise_seam]

end Theme

variable {v}

/-- Nominal-units pin at an axis (compatible with the `Caps` notation). -/
def stake (a : ↥s) : Caps v →+o NT v s where
  toFun p := Twist.unary a p.uniform
  map_add' _ _ := by simp
  map_zero' := by simp
  monotone' _ _ h := Twist.unary_mono _ ((Ctrl.uniform_le_uniform ..).mpr h)

lemma stake_eq (a : ↥s) (p : Caps v) : stake a p = Twist.unary a p.uniform := rfl

lemma stake_extend (h : s ⊆ t) (a : ↥s) (p : Caps v) :
    (stake a p).extend (incZone h) = stake (incZone h a) p :=
  Twist.extend_unary ..

namespace Song

variable (Y : Song C T v)

/-- Cap contribution (positive sign). -/
def extra (x : ↥s) := stake x (Y.cap x)

lemma extra_eq (x : ↥s) :
    Y.extra x = Twist.unary x (Y.cap x).uniform := rfl

lemma extra_extend (h : s ⊆ t) (x : ↥s) :
    (Y.extra x).extend (incZone h) = Y.extra (incZone h x) :=
  stake_extend ..

/-- Total cap contribution of a state, negative sign for an A-mark. -/
def bias : State T s → NT v s
  | .vac => 0
  | .pos hx => Y.extra hx.axis
  | .neg ha => -Y.extra ha.axis
  | .ba hi ha => Y.extra hi.axis + -Y.extra ha.axis
  | .al ha hx => -Y.extra ha.axis + Y.extra hx.axis
  | .tri hi ha hx => Y.extra hi.axis + (-Y.extra ha.axis + Y.extra hx.axis)

lemma bias_seam (σ : State T s) : (Y.bias σ).seam = 0 := by
  cases σ <;> simp [bias, extra_eq]

lemma bias_glue {d : Duet} {σ τ υ} (j : d.Join (T := T) σ τ υ) :
    Y.bias υ = (d.split T).glue (Y.bias σ) (Y.bias τ) := by
  cases j <;> simp only [SplitZone.glue, bias,
    Twist.extend_zero, zero_add, add_zero, Twist.extend_add,
    Twist.extend_neg, extra_extend, add_assoc] <;> rfl

variable {σ τ : State T s}

lemma bias_run (r : Run e σ τ) :
    Y.bias τ - Y.bias σ =
      Y.extra ⟨e.2,r.live.head⟩ - Y.extra ⟨e.1,r.live.tail⟩ := by
  cases r <;> dsimp only [bias,Note.axis] <;> abel

/-- Formal pitch in nominal twists. -/
def pitch (σ : State T s) : TMap Form (NT v s) :=
  (TMap.withOffset (T.ground v s) (level v s)).shift (Y.bias σ)

lemma pitch_lin (σ : State T s) : (Y.pitch σ).lin = level v s := rfl

lemma pitch_eq (σ : State T s) (f) :
    Y.pitch σ f = T.ground v s + level v s f + Y.bias σ := rfl

lemma pitch_zero (σ : State T s) :
    Y.pitch σ 0 = T.ground v s + Y.bias σ := by
  rw [pitch_eq, map_zero, add_zero]

lemma pitch_restore (σ : State T s) :
    Y.pitch σ T.restore = reference C.R v s + Y.bias σ := by
  rw [pitch_eq, T.ground_restore, Theme.light, Y.b]

lemma pitch_sub (σ τ : State T s) (f) :
    Y.pitch τ f - Y.pitch σ f = Y.bias τ - Y.bias σ :=
  add_sub_add_left_eq_sub ..

lemma pitch_glue {d : Duet} {σ τ υ} (j : d.Join (T := T) σ τ υ) (f g) :
    Y.pitch υ (crop (d.left.axes T) f + crop (d.right.axes T) g) =
      (d.split T).glue (Y.pitch σ f) (Y.pitch τ g) := by
  rw [pitch_eq, pitch_eq, pitch_eq, SplitZone.glue_add, SplitZone.glue_add,
    T.ground_glue, level_glue v (d.split T), Y.bias_glue j]

end Song

namespace Perf

variable (X : Perf C T v u)

/-- Scaling nominal to actual on the board. -/
abbrev scale (s : Finset ℝ) := X.S.actual C.R s

lemma sc_uniform (w : Caps v) :
    X.S.sc w.uniform = (X.S.sc w).uniform :=
  Ctrl.ext (funext fun _ => (Pole.uniform_smul ..).symm)

lemma scale_stake (x : ↥s) (w : Caps v) :
    (X.scale s).lin (stake x w) = LegTwist.plain (stake x (X.S.sc w)) := by
  rw [stake_eq, stake_eq, Scale.actual_lin, Scale.lin_unary, sc_uniform]

/-- Effect on a formal twist increment. -/
def amp (s : Finset ℝ) : Form →+o Actual (Budget.basic u) s :=
  (X.scale s).lin.comp (level v s)

lemma amp_eq (s f) : X.amp s f = (X.scale s).lin (level v s f) := rfl

lemma amp_crop (s f) : X.amp s (crop s f) = X.amp s f :=
  congrArg (X.scale s).lin (level_crop v s f)

lemma amp_dead {f} (h : crop s f = 0) : X.amp s f = 0 := by
  rw [← amp_crop,h,map_zero]

lemma amp_unary (hx : x ∈ s) (p) :
    X.amp s (Twist.unary x p) =
      LegTwist.plain (.unary ⟨x,hx⟩ (X.S.sc (.const v p))) := by
  rw [amp_eq, level_unary v hx, Scale.actual_lin, Scale.lin_unary]

lemma amp_pair (hx : x ∈ s) (hy : y ∈ s) (w) :
    X.amp s (Twist.pair x y w) =
      LegTwist.plain (.pair ⟨x,hx⟩ ⟨y,hy⟩ (X.S.sc (.const v w))) := by
  rw [amp_eq, level_pair v hx hy, Scale.actual_lin, Scale.lin_pair]

lemma amp_extend (h : s ⊆ t) (f) :
    X.amp t (crop s f) = (X.amp s f).extend (incZone h) := by
  rw [amp_eq, amp_eq, level_extend v h, Scale.actual_lin, Scale.actual_lin,
    Scale.lin_extend]
  exact (LegTwist.extend_plain ..).symm

/-- Effect on cuts. -/
abbrev magnify (s : Finset ℝ) := (TMap.ofHom (X.amp s)).cut

lemma magnify_val (s) (p) :
    (X.magnify s p).val = X.amp s p := rfl

/-- The actual twist at a formal pitch. -/
def pitch (σ : State T s) : TMap Form (Actual (Budget.basic u) s) :=
  (X.song.pitch σ).trans (X.scale s)

lemma pitch_eq (σ : State T s) (f) :
    X.pitch σ f = X.scale s (X.song.pitch σ f) := rfl

lemma pitch_lin (σ : State T s) : (X.pitch σ).lin = X.amp s := rfl

lemma pitch_cut (σ : State T s) : (X.pitch σ).cut = X.magnify s := rfl

lemma pitch_add (σ : State T s) (f g) :
    X.pitch σ (f + g) = X.pitch σ f + X.amp s g :=
  (X.pitch σ).add ..

lemma pitch_crop (σ : State T s) (f) :
    X.pitch σ (crop s f) = X.pitch σ f := by
  rw [pitch_eq, pitch_eq, Song.pitch_eq, Song.pitch_eq, level_crop]

/-- Actual cap contribution (positive sign). -/
def extra (x : ↥s) := (X.scale s).lin (X.song.extra x)

/-- Total actual cap contribution. -/
def bias (σ : State T s) := (X.scale s).lin (X.song.bias σ)

/-- Baseline at positive widths. -/
abbrev base (s : Finset ℝ) : Actual (Budget.basic u) s :=
  LegTwist.plain (baseline C.R _ s X.S.dock)

lemma extra_eq (x : ↥s) : X.extra x = LegTwist.plain (stake x (X.cap x)) :=
  X.scale_stake ..

lemma bias_vac : X.bias (.vac : State T s) = 0 :=
  map_zero (X.scale s).lin

lemma bias_pos {x} (hx : Note s T.posLists x) :
    X.bias (.pos hx) = X.extra hx.axis :=
  rfl

lemma bias_neg {a} (ha : Note s T.A a) :
    X.bias (.neg ha) = -X.extra ha.axis :=
  map_neg (X.scale s).lin _

lemma pitch_vac (σ : State T s) (f) :
    X.pitch σ f = X.pitch (.vac : State T s) f + X.bias σ := by
  rw [pitch_eq, pitch_eq, Song.pitch_eq, Song.pitch_eq]
  rw [show X.song.bias (.vac : State T s) = 0 from rfl, add_zero]
  exact (X.scale s).add ..

lemma pitch_restore (σ : State T s) :
    X.pitch σ T.restore = X.base s + X.bias σ := by
  rw [pitch_eq, Song.pitch_restore, TMap.add, Scale.actual_apply, Scale.tau_reference]
  rfl

lemma pitch_vac_restore (s) :
    X.pitch (.vac : State T s) T.restore = X.base s := by
  rw [pitch_restore,bias_vac,add_zero]

lemma pitch_sub (σ τ : State T s) (f) :
    X.pitch τ f - X.pitch σ f = X.bias τ - X.bias σ := by
  rw [X.pitch_vac τ, X.pitch_vac σ, add_sub_add_left_eq_sub]

lemma bias_run {σ τ : State T s} (r : Run e σ τ) :
    X.bias τ - X.bias σ =
      X.extra ⟨e.2,r.live.head⟩ - X.extra ⟨e.1,r.live.tail⟩ := by
  rw [bias, bias, ← map_sub, X.song.bias_run r, map_sub]
  rfl

/-- External sum of actual twists. -/
abbrev link (d : Duet) :
    TMap₂ (X.W d.left).T (X.W d.right).T (X.W d.out).T :=
  (d.split T).tm (X.zone _) u

lemma amp_left (d : Duet) (f) :
    (X.link d).lin₁ (X.amp (d.left.axes T) f) =
      X.amp (d.out.axes T) (crop (d.left.axes T) f) :=
  (X.amp_extend (d.left_out T) f).symm

lemma amp_right (d : Duet) (f) :
    (X.link d).lin₂ (X.amp (d.right.axes T) f) =
      X.amp (d.out.axes T) (crop (d.right.axes T) f) :=
  (X.amp_extend (d.right_out T) f).symm

lemma pitch_link {d : Duet} {σ τ υ} (j : d.Join (T := T) σ τ υ) (f g) :
    X.link d (X.pitch σ f) (X.pitch τ g) =
      X.pitch υ (crop (d.left.axes T) f + crop (d.right.axes T) g) := by
  rw [pitch_eq, pitch_eq, pitch_eq, X.song.pitch_glue j]
  exact SplitZone.tm_actual ..

end Perf

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
