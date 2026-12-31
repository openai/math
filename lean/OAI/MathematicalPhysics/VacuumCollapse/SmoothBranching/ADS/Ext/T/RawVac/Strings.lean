module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Horn

/-!
# The hard-mode setter

We now construct the full metric used for evaluating the Einstein residual.
The hard part has six metric components on each mode. We choose half of the
Fourier lattice; everywhere the other half is fixed by reality. On a pure
mode we use the null gauge in its boosted frame, on a mixed mode the null
gauge in the unboosted frame for direction zero. The independent data are

* four cross variables per mode (these parametrize a constraint system);
* two polarizations, given by the tune in the pure case and set
  independently in the mixed case.

Besides the independent, normalized unit-ball variables (`Strings`),
we will also need further data not decided at this step: notably
the output of the soft metric solver. We group everything together in
`Session`. This file: the setter (`hard`, then `metric`), basic estimates,
symmetries and regularity. We give the rule (`strum`) for updating
the slots, using the actual Ricci tensor computed in the ring. The
pure-mode TT equations are reserved as output (`song`).

Companion to ADS, “From transverse states to a vacuum metric.”
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Tempo

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn

/-! ## Mode split -/

abbrev Mix := {k : Note // 0 < k 0 ∧ k 1 ≠ 0}

/-- Positive frequencies. -/
inductive Key
  | line (i : Fin 2) (m : ℕ+)
  | blend (k : Mix)

namespace Key

def hand : Key → Fin 2
  | line i _ => i
  | blend _ => 0

def mode : Key → Note
  | line i m => solo i m
  | blend k => k

lemma hit (k : Key) : k.mode k.hand ≠ 0 := by
  cases k with
  | line i m => exact (solo_pos i m).ne'
  | blend k => exact k.property.1.ne'

lemma ne (k : Key) : k.mode ≠ 0 := fun h => k.hit (congrFun h _)

private lemma lex (k : Key) : 0 < k.mode 0 ∨ (k.mode 0 = 0 ∧ 0 < k.mode 1) := by
  cases k with
  | line i m =>
    fin_cases i
    · exact .inl (solo_pos _ _)
    · exact .inr ⟨rfl,solo_pos _ _⟩
  | blend k => exact .inl k.property.1

lemma apart (k l : Key) : -k.mode ≠ l.mode := by
  intro e
  have h := l.lex
  rw [← e,Pi.neg_apply,Pi.neg_apply] at h
  rcases k.lex with g|⟨g,t⟩ <;> omega

lemma both_ne (k : Mix) (i : Fin 2) : k.val i ≠ 0 :=
  both i k.property.1.ne' k.property.2

lemma off (i m) : solo i m i.rev = 0 := by fin_cases i <;> rfl

lemma mix_ne (k : Mix) (i m) : k.val ≠ solo i m :=
  fun h => (both_ne k i.rev) (by rw [h]; exact off ..)

lemma inj : Function.Injective mode := by
  rintro (⟨i,m⟩|⟨k⟩) (⟨j,n⟩|⟨l⟩) h
  · have : i = j := by
      by_contra e
      have t : i.rev = j := by fin_cases i <;> fin_cases j <;> first | rfl | exact (e rfl).elim
      apply (solo_pos j n).ne'
      simp only [mode] at h
      rw [← h,← t,off]
    subst j
    rw [solo_inj i h]
  · exact (mix_ne _ _ _ h.symm).elim
  · exact (mix_ne _ _ _ h).elim
  · rw [show k=l from Subtype.ext h]

instance : Countable Key := inj.countable

private lemma single {k : Note} {i : Fin 2} (g : k i.rev = 0) (h : 0 < k i) :
    ∃ m, k = solo i m := by
  refine ⟨⟨(k i).toNat, by omega⟩, funext (Horn.two i ?_ ?_)⟩
  · simp [solo,h.le]
  · rw [g]; exact (off ..).symm

@[elab_as_elim] lemma axis {P : Note → Prop} (k : Note) {i : Fin 2} (g : k i.rev = 0)
    (zero : P 0) (pos : ∀ m, P (solo i m)) (neg : ∀ m, P (-solo i m)) : P k := by
  rcases lt_trichotomy 0 (k i) with h|h|h
  · obtain ⟨m,rfl⟩ := single g h
    exact pos m
  · have : k = 0 := funext (Horn.two i h.symm g)
    rw [this]; exact zero
  · obtain ⟨m,e⟩ := single (k := -k) (i := i) (by simp [g]) (by simpa)
    rw [← neg_neg k,e]
    exact neg m

@[elab_as_elim] lemma both_cases {P : Note → Prop} (k : Note) (g : ∀ i, k i ≠ 0)
    (pos : ∀ l : Mix, P l) (neg : ∀ l : Mix, P (-l.val)) : P k := by
  rcases (g 0).lt_or_gt with h|h
  · rw [← neg_neg k]
    exact neg ⟨-k, by simp [h], by simp [g]⟩
  · exact pos ⟨k,h,g 1⟩

@[elab_as_elim] lemma cases {P : Note → Prop} (k : Note)
    (zero : P 0) (pos : ∀ l : Key, P l.mode) (neg : ∀ l : Key, P (-l.mode)) : P k := by
  by_cases h : ∃ i : Fin 2, k i.rev = 0
  · obtain ⟨i,e⟩ := h
    exact axis k e zero (fun m => pos (.line i m)) (fun m => neg (.line i m))
  · refine both_cases k (fun i e => h ⟨i.rev,by simpa⟩)
      (fun k => pos (.blend k)) (fun k => neg (.blend k))

lemma fades_key {A : Type} [Prices A] {f : Key → A}
    (l : ∀ i, Fades (fun m => f (.line i m))) (b : Fades (fun k => f (.blend k))) :
    Fades f := by
  intro p
  refine ((Set.finite_iUnion (fun i => ((l i).finite p).image (line i))).union
    ((b.finite p).image blend)).subset ?_
  rintro (⟨i,m⟩|⟨k⟩) h
  · exact .inl (Set.mem_iUnion.mpr ⟨i,m,h,rfl⟩)
  · exact .inr ⟨k,h,rfl⟩

end Key

/-! ## Slot weights -/

variable [Request] [Design] [Block]

/-- Hard peak price. -/
abbrev loudVal : ℝ := 2*hVal + 2*τVal

/-- Mixed price. -/
abbrev mixVal : ℝ := 2*loudVal - 0.1*τVal

/-- Price for axis cross variables (the v-coordinate determines the trace). -/
def bridgeVal (i : Fin 2) (a : Ix) : ℝ :=
  if a = vx i then loudVal + 1.7*hVal else loudVal + 0.8*hVal

def neck (a : Ix) : Bass Key where
  mode := Key.mode
  inj := Key.inj
  root
    | .line i _ => bridgeVal i a
    | .blend _ => mixVal
  floor := by
    refine ⟨loudVal, fun k => ?_⟩
    cases k with
    | line => simp only [bridgeVal]; split <;> tune_time
    | blend => simp only; tune_time
  cap := by
    refine ⟨mixVal, fun k => ?_⟩
    cases k with
    | line => simp only [bridgeVal]; split <;> tune_time
    | blend => exact le_rfl

def tailpiece : Bass Mix where
  mode := Subtype.val
  inj := Subtype.val_injective
  root _ := mixVal
  floor := ⟨_,fun _ => le_rfl⟩
  cap := ⟨_,fun _ => le_rfl⟩

variable [Radii.Spec]

abbrev Strings := (Ix → R) × Vo

def Strings.Rev (x : Strings) :=
  (∀ a, Echo true (stripe true a) (x.1 a)) ∧ (∀ s, Echo true false (x.2 s))

variable [Arts]

lemma Strings.choir : Choir Strings.Rev :=
  (Choir.pi fun _ => Echo.choir _ _).prod (Choir.pi fun _ => Echo.choir _ _)

/-! ## Setter session -/

structure Session (j : Center) where
  tune : Tune
  field : Mat
  δ : KV 2
  forcing : Mat
  strings : Strings

namespace Session
open scoped Band Scale
variable {j : Center}

structure Good (S : Session j) : Prop where
  tune : S.tune.Good
  on : On S.δ
  slow : Slow S.field
  real : Paired false S.field
  near : Price (hVal+εVal) (S.field - eta)
  silent : Price (10*hVal) S.forcing
  actual : Paired false S.forcing
  symm : S.forcing.IsSymm
  slot : Price 0 S.strings

structure Rev (S : Session j) : Prop where
  tune : S.tune.Rev
  field : Paired true S.field
  forcing : Paired true S.forcing
  slot : S.strings.Rev

structure Moves (S : K → Session j) : Prop where
  good : ∀ t ∈ delta, (S t).Good
  tune : Tune.Moving (fun t => (S t).tune)
  field : Arc (fun t => (S t).field)
  detune : Arc (fun t => (S t).δ)
  forcing : Arc (fun t => (S t).forcing)
  slot : Arc (fun t => (S t).strings)

attribute [tune_rule] Moves.tune Moves.field Moves.detune Moves.forcing Moves.slot
  Good.tune Good.on Good.silent Good.slot Rev.tune

lemma Moves.on {S : K → Session j} (h : Moves S) :
    ∀ t ∈ delta, On (S t).δ := fun t ht => (h.good t ht).on

variable [Ridge]

abbrev gainVal : ℝ := 2*hVal + 3*τVal

/-- metric amplitude per unit profile -/
def gain (S : Session j) (i : Fin 2) :=
  (4*K.pi * S.tune.scale i.rev).sqrt * hZ^2 / Round.kAct j i

def aim (S : Session j) (i : Fin 2) (m : ℕ+) : Vo :=
  S.gain i • S.tune.score i m

@[tune_rule] lemma Good.chord_aim {S : Session j} (h : S.Good) (i m b) :
    Chord (solo i m) (S.aim i m b) := by
  rw [aim,Pi.smul_apply]; tune_play [h]

@[tune_rule] lemma Rev.aim {S : Session j} (h : S.Rev) (i m b) :
    Echo true false (S.aim i m b) := by
  rw [Session.aim,Pi.smul_apply]; tune_play [h]

namespace Good
variable {S : Session j} (h : S.Good)
include h

omit [Ridge] in
lemma gain_pos (i : Fin 2) : 0 ≤ 4*K.pi * S.tune.scale i.rev :=
  mul_nonneg (mul_nonneg (by norm_num) K.pi_pos.le) (h.tune.positive _).le

lemma gain_sq (i) :
    S.gain i ^ 2 = 4*K.pi * S.tune.scale i.rev * (hZ^2/Round.kAct j i)^2 := by
  rw [gain,mul_div_assoc,mul_pow,K.sq_sqrt (h.gain_pos i)]

omit [Ridge] in
private lemma gain_base (i : Fin 2) :
    ExactPrice 0 (4*K.pi * S.tune.scale i.rev) := by tune_exact [h]; tune_time

variable [Ridge.Valid]

@[tune_rule] lemma exact_gain (i) : ExactPrice gainVal (S.gain i) := by
  unfold gain; tune_exact [(h.gain_base i).sqrt (h.gain_pos i)]; tune_time

@[tune_rule] lemma price_gain (i) : Price gainVal (S.gain i) :=
  (h.exact_gain i).price

@[tune_rule] lemma price_aim (i m) : Price loudVal (S.aim i m) := by
  unfold aim; tune_price [h]; price [verse_min m]

lemma aim_high (i) {m} (n : m ≠ 1) :
    Price (loudVal+1.7*hVal) (S.aim i m) := by
  unfold aim; tune_price [h]; rw [verse,ite_eq_right n]; tune_time

end Good

namespace Moves
variable [ArcTheory] [ElemTheory] {S : K → Session j} (h : Moves S)
include h

@[tune_rule] lemma gain [Ridge.Valid] (i) :
    Arc (fun t => (S t).gain i) := by
  unfold Session.gain
  tune_play [h,fun t ht => (h.good t ht).gain_base i]; assumption

@[tune_rule] lemma aim [Ridge.Valid] (i m) :
    Arc (fun t => (S t).aim i m) := by unfold Session.aim; tune_play [h]

end Moves

variable [FourierTheory]

variable (S : Session j)

def cord (k : Key) (a : Ix) := (neck a).read (S.strings.1 a) k

def player : Key → Vo
  | .line i m => S.aim i m
  | .blend k => fun a => tailpiece.read (S.strings.2 a) k

variable {S}
section
omit [Ridge]

@[tune_rule] lemma chord_cord (S : Session j) (k a) :
    Chord k.mode (S.cord k a) := (neck a).chord_read _ _

@[tune_rule] lemma Rev.cord (g : S.Rev) (k a) :
    Echo true (stripe true a) (S.cord k a) := (neck a).echo_read (g.slot.1 a) _

@[tune_rule] lemma Moves.cord {S : K → Session j} (g : Moves S) (k) :
    Arc (fun t => (S t).cord k) := by unfold Session.cord; tune_play [g]

namespace Good
variable (g : S.Good)
include g

lemma cord_cost (k a) : Price ((neck a).root k) (S.cord k a) :=
  (neck a).price_read (g.slot.1 a) k

lemma cord_blend (k) : Price mixVal (S.cord (.blend k)) :=
  fun a => g.cord_cost _ a

lemma cord_size (k) : Price (loudVal+0.8*hVal) (S.cord k) := by
  cases k with
  | blend k => exact (g.cord_blend k).mono (by tune_time)
  | line i m =>
    intro a; apply (g.cord_cost _ a).mono
    change _ ≤ bridgeVal _ _; unfold bridgeVal; split <;> tune_time

lemma cord_v (i m) :
    Price (loudVal+1.7*hVal) (S.cord (.line i m) (vx i)) := by
  apply (g.cord_cost (.line i m) (vx i)).mono
  change _ ≤ bridgeVal _ _; rw [bridgeVal,ite_eq_left rfl]

end Good
end

@[tune_rule] lemma Good.chord_player (g : S.Good) (k s) :
    Chord k.mode (S.player k s) := by
  cases k with
  | line i m => exact g.chord_aim i m s
  | blend k => exact tailpiece.chord_read _ _

@[tune_rule] lemma Rev.player (g : S.Rev) (k s) :
    Echo true false (S.player k s) := by
  cases k with
  | line i m => exact g.aim i m s
  | blend k => exact tailpiece.echo_read (g.slot.2 s) _

lemma Good.player_blend (g : S.Good) (k) :
    Price mixVal (S.player (.blend k)) :=
  fun a => tailpiece.price_read (g.slot.2 a) k

variable [Ridge.Valid]

lemma Good.player_size (g : S.Good) (k) :
    Price loudVal (S.player k) := by
  cases k with
  | line i m => exact g.price_aim i m
  | blend k => exact (g.player_blend k).mono (by tune_time)

@[tune_rule] lemma Moves.player [ArcTheory] [ElemTheory] {S : K → Session j} (g : Moves S) (k) :
    Arc (fun t => (S t).player k) := by
  cases k <;> simp only [Session.player] <;> tune_play [g]

variable [IntegrationTheory]

omit [Ridge] [Ridge.Valid] in
lemma fade_cord (S : Session j) : Fades S.cord :=
  .pi fun a => (neck a).fade _

lemma Good.fade_player (g : S.Good) : Fades S.player := by
  apply Key.fades_key
  · intro i
    apply (g.tune.fade_score i).map gainVal
    intro p m hp
    simp only [player, aim]
    tune_price [g,hp]; price []
  · exact .pi fun _ => tailpiece.fade _

variable [ArcTheory] [ElemTheory]

variable (S)

def dial : Key → Kit
  | .line i _ => peak j S.δ i
  | .blend _ => main j S.δ

def fret (k : Key) :=
  setter k.hand (S.dial k) (ζ j S.δ k.hand k.mode) (S.cord k) (S.player k)

/-- Positive-mode piece (physical frame). -/
def part (k : Key) : Mat :=
  match k with
  | .line i _ => lift i.rev (S.fret k)
  | .blend _ => S.fret k

section
omit [Ridge.Valid]

lemma fret_gauge (k) : Gauge k.hand (S.fret k) := gauge_setter ..
lemma fret_hel (k) : hel (pane (S.fret k)) = S.player k := hel_setter ..

lemma part_gauge (k) : Gauge k.hand (S.part k) := by
  cases k with
  | line i m => exact lift_gauge (S.fret_gauge _) i.rev
  | blend k => exact S.fret_gauge _

lemma part_screen (k) : pane (S.part k) = pane (S.fret k) := by
  cases k <;> simp [part,pane_lift]

lemma lift_part (i m) : lift i (S.part (.line i m)) = S.fret (.line i m) :=
  lift_cancel ..
end
variable {S}

namespace Good
variable (g : S.Good)
include g

@[tune_rule] lemma sound (k) : Sound (S.dial k) := by
  cases k <;> simp only [dial] <;> tune_play [g]

lemma tone (k) :
    Tone (S.dial k) k.mode (vx k.hand) (z j S.δ k.hand k.mode) (ζ j S.δ k.hand k.mode) := by
  have h := k.hit
  cases k with
  | line => exact g.on.high j h
  | blend => exact g.on.tone j h

lemma cross (k) :
    cross k.hand (S.dial k) (z j S.δ k.hand k.mode) (S.fret k) = S.cord k :=
  cross_setter _ (g.tone k) (S.chord_cord k)

@[tune_rule] lemma chord_fret (k a b) :
    Chord k.mode (S.fret k a b) := by unfold fret; tune_play [g]

@[tune_rule] lemma chord_part (k a b) :
    Chord k.mode (S.part k a b) := by cases k <;> simp only [part] <;> tune_play [g]

lemma paired_fret (r : S.Rev) (k) : Paired true (S.fret k) := by
  intro a b; unfold fret; tune_play [g,r]

lemma paired_part (r : S.Rev) (k) : Paired true (S.part k) := by
  have e := g.paired_fret r
  unfold Paired at e ⊢
  cases k <;> simp only [part] <;> tune_play [e]

variable {p : ℝ}

private lemma fret_cost {k} (h : Price p (S.cord k)) (f : Price p (S.player k)) :
    Price p (S.fret k) :=
  price_setter _ (g.sound k) (g.tone k).inv_price h f

omit [Ridge.Valid] g in
private lemma part_cost {k} (h : Price p (S.fret k)) : Price p (S.part k) := by
  cases k with
  | line i m => exact price_return (S.fret_gauge (.line i m)) h
  | blend => exact h

lemma fade_part : Fades S.part := by
  intro p
  filter_upwards [S.fade_cord p, g.fade_player p] with k h f
  exact part_cost (g.fret_cost h f)

lemma blend_price (k) :
    Price mixVal (S.fret (.blend k)) :=
  g.fret_cost (g.cord_blend k) (g.player_blend k)

@[tune_rule] lemma price_fret (k) :
    Price loudVal (S.fret k) :=
  g.fret_cost ((g.cord_size k).mono (by tune_time)) (g.player_size k)

@[tune_rule] lemma price_part (k) :
    Price loudVal (S.part k) :=
  part_cost (g.price_fret k)

lemma trace (i m) :
    Price (loudVal+1.7*hVal) (Solo.tr (S.fret (.line i m))) := by
  change Price _ (∑ a, pane (setter _ _ _ _ _) a a)
  rw [trace_setter]
  exact ((g.tone (.line i m)).inv_price.neg.mul (g.cord_v i m)).mono (by tune_time)

lemma pane_control (i m) :
    Price (loudVal+1.7*hVal)
      (pane (S.fret (.line i m)) - emb (S.aim i m)) := by
  rw [fret,pane_setter,player,add_sub_cancel_left]
  apply Price.mono ((price_half.mul
    ((g.tone (.line i m)).inv_price.neg.mul (g.cord_v i m))).smul price_screen_one)
  tune_time

lemma high_boost (i) {m} (n : m ≠ 1) :
    Price (loudVal+0.8*hVal) (S.fret (.line i m)) :=
  g.fret_cost (g.cord_size _) ((g.aim_high i n).mono (by tune_time))

lemma high (i) {m} (n : m ≠ 1) :
    Price (loudVal+1.7*hVal) (S.part (.line i m)) := by
  refine price_blocks (i := i) (S.part_gauge (.line i m)) ?_ (fun a => ?_) ?_
  · rw [S.part_screen]
    simpa using (g.pane_control i m).add (price_emb (g.aim_high i n))
  · simp only [part, return_um]; tune_price [g.high_boost i n]; tune_time
  · simp only [part, return_uu]; tune_price [g.high_boost i n]; tune_time

end Good

namespace Moves
variable {S : K → Session j} (g : Moves S)
include g

omit [Ridge.Valid] in
@[tune_rule] lemma dial (k) : Moving (fun t => (S t).dial k) := by
  cases k <;> simp only [Session.dial] <;> tune_play [g]

@[tune_rule] lemma fret (k) : Arc (fun t => (S t).fret k) := by
  unfold Session.fret; tune_play [g,g.on,k.hit]; assumption

@[tune_rule] lemma part (k) : Arc (fun t => (S t).part k) := by
  cases k <;> simp only [Session.part] <;> tune_play [g]

end Moves

/-! ## The full metric -/

def loop (S : Session j) (a b) := mix (fun k => S.part k a b)

def hard (S : Session j) : Mat :=
  Matrix.of fun a b => S.loop a b + conj (S.loop a b)

def metric (S : Session j) : Mat := S.field + S.hard

section
omit [Ridge.Valid]

lemma real_hard (S : Session j) : Paired false S.hard := by
  intro a b; apply Echo.real_iff.mpr; simp [hard, add_comm]

lemma symm_hard (S : Session j) : S.hard.IsSymm := by
  ext1 a b
  have : S.loop b a = S.loop a b :=
    congrArg mix (funext fun k => (S.part_gauge k).symm.apply a b)
  simp [hard,this]

lemma band_negative (S : Session j) (k) :
    band (-k) S.hard = (band k S.hard).map conj :=
  Matrix.ext fun a b => S.real_hard.band_real k a b

end

namespace Good
variable (g : S.Good)
include g

lemma fades_loop (a b) : Fades (fun k => S.part k a b) :=
  Fades.eval (Fades.eval g.fade_part a) b

lemma soft_hard (a b) : Thin (S.hard a b) :=
  have h : Thin (S.loop a b) :=
    Thin.lim (g.fades_loop a b).lim fun _ => Thin.sum fun k _ =>
      (g.chord_part k a b).thin k.ne
  h.add h.cj

@[tune_rule] lemma price_hard : Price loudVal S.hard := by
  intro a b
  have h : Price loudVal (S.loop a b) :=
    (g.fades_loop a b).price fun k => g.price_part k a b
  exact h.add (price_conj h)

lemma reverse_hard (r : S.Rev) : Paired true S.hard :=
  fun a b =>
    have h : Echo true (stripe true a ^^ stripe true b) (S.loop a b) :=
      Echo.lim (g.fades_loop a b).lim fun _ => Echo.sum fun _ _ => g.paired_part r _ a b
    h.add h.cj

lemma positive (k : Key) : band k.mode S.hard = S.part k := by
  ext1 a b
  have lim := (g.fades_loop a b).lim
  rw [band_apply,hard,Matrix.of_apply,map_add,note_cj,loop,
      R.select lim (fun l => g.chord_part l a b) Key.inj k,
      absent lim (fun l => g.chord_part l a b) k.apart,map_zero,add_zero]

lemma line (i m) : band (solo i m) S.hard = S.part (.line i m) :=
  g.positive (.line i m)

lemma peak (i m) : lift i (band (solo i m) S.hard) = S.fret (.line i m) := by
  rw [g.line,S.lift_part]

lemma blend (k : Mix) : band k S.hard = S.fret (.blend k) :=
  g.positive (.blend k)

lemma zero : band 0 S.hard = 0 := by
  ext1 a b
  rw [band_apply,hard,Matrix.of_apply,map_add,note_cj,neg_zero,loop,
    absent (g.fades_loop a b).lim (fun k => g.chord_part k a b)
      (fun k => k.ne.symm),map_zero,add_zero]
  rfl

lemma proper : Ricci.Good S.metric :=
  g.slow.toGood.add S.symm_hard (g.price_hard.high (by tune_time))

lemma metric_near : Price (hVal+εVal) (S.metric - eta) := by
  rw [metric,add_sub_right_comm]
  exact g.near.add (g.price_hard.mono (by tune_time))

omit [Ridge.Valid] in
lemma real_metric : Paired false S.metric :=
  fun a b => (g.real a b).add (S.real_hard a b)

lemma reverse_metric (r : S.Rev) : Paired true S.metric :=
  fun a b => (r.field a b).add (g.reverse_hard r a b)

lemma mixed {k : Note} (h : ∀ i, k i ≠ 0) :
    Price mixVal (band k S.hard) := by
  refine Key.both_cases k h (fun l => ?_) (fun l => ?_)
  · rw [g.blend]; exact g.blend_price l
  · rw [S.band_negative,g.blend]; exact fun a b => price_conj (g.blend_price l a b)

lemma square (i : Fin 2) :
    Price (4*hVal) (S.hard (ux i) (ux i)) := by
  suffices h : Price (4*hVal) (S.loop (ux i) (ux i)) from h.add (price_conj h)
  apply (g.fades_loop _ _).price
  rintro (⟨l,m⟩|⟨k⟩)
  · refine Horn.two l (P := fun a => Price _ (S.part (.line l m) (ux a) (ux a))) ?_ ?_ i
    · simp only [part,return_uu]; tune_price [g]; tune_time
    · rw [ux_rev]
      have u : Gauge l _ := S.part_gauge (.line l m)
      rw [u.row]; exact .zero
  · exact (g.blend_price k _ _).mono (by tune_time)

end Good

namespace Moves
variable {S : K → Session j} (g : Moves S)
include g

@[tune_rule] lemma loop (a b) : Arc (fun t => (S t).loop a b) :=
  Fades.arc (fun t ht => (g.good t ht).fades_loop a b) (fun k => g.part k a b)

@[tune_rule] lemma hard : Arc (fun t => (S t).hard) := by
  unfold Session.hard; tune_play [g]

@[tune_rule] lemma metric : Arc (fun t => (S t).metric) := by
  unfold Session.metric; tune_play [g]

end Moves

/-! ## Curvature -/

variable (S)

/-- Twice Ricci minus the prescribed curvature, in period units. -/
def problem := wave (main j S.δ) S.metric - down S.metric S.forcing

/-- The same residual, as density. -/
def gap := signal (main j S.δ) S.metric - S.forcing

def measure : Key → Mat
  | .line i m => sharp i (band (solo i m) S.problem)
  | .blend k => band k S.problem

def hear (k : Key) :=
  hel (curl k.hand (S.dial k) (ζ j S.δ k.hand k.mode) (S.measure k))

def dialGain (i : Fin 2) (m : ℕ+) : K := 2 * count j i m ^ 2 * S.gain i

def song : Song :=
  fun i m => (S.dialGain i m)⁻¹ • sway (-S.tune.tilt i) (S.hear (.line i m))

def recross (k : Key) (a : Ix) :=
  S.cord k a - ζ j S.δ k.hand k.mode * S.measure k (vx k.hand) a

def pluck (k : Mix) :=
  S.player (.blend k) +
    (half * ζ j S.δ 0 k * ζ j S.δ 1 k) • S.hear (.blend k)

/-- Update of independent variables. -/
def strum : Strings :=
  (fun a => (neck a).pack (fun k => S.recross k a),
   fun s => tailpiece.pack (fun k => S.pluck k s))

omit [Ridge.Valid] in
@[tune_rule] lemma chord_measure (k a b) :
    Chord k.mode (S.measure k a b) := by
  cases k <;> simp only [measure,Key.mode] <;> tune_play []

omit [Ridge.Valid] in
@[tune_rule] lemma chord_recross (k a) :
    Chord k.mode (S.recross k a) := by unfold recross; tune_play []

omit [Ridge.Valid] in
lemma fade_measure : Fades S.measure :=
  Key.fades_key
    (fun i => ((fades_band S.problem).comp (solo_inj i)).map (-(4*hVal))
      (fun _ _ h => price_sharp h i))
    ((fades_band S.problem).comp Subtype.val_injective)

variable {S}

namespace Good
variable (g : S.Good)
include g

lemma down_gap : down S.metric S.gap = S.problem := by
  rw [gap,signal,map_sub,g.proper.down_up,problem]

lemma up_problem : up S.metric S.problem = S.gap := by
  rw [← g.down_gap,g.proper.up_down]

lemma gap_symm : S.gap.IsSymm :=
  (g.proper.up_symm (g.proper.wave_symm _)).sub g.symm

lemma real_gap : Paired false S.gap :=
  fun a b =>
    (g.proper.paired_up g.real_metric
      (g.proper.paired_wave g.real_metric (g.on.sound j)) a b).sub (g.actual a b)

lemma paired_problem (r : S.Rev) : Paired true S.problem :=
  fun a b =>
    (g.proper.paired_wave (g.reverse_metric r) (g.on.sound j) a b).sub
      (g.proper.paired_down (g.reverse_metric r) r.forcing a b)

@[tune_rule] lemma echo_measure (r : S.Rev) (k a b) :
    Echo true (stripe true a ^^ stripe true b) (S.measure k a b) := by
  have h := g.paired_problem r; unfold Paired at h
  cases k <;> simp only [measure] <;> tune_play [h]

omit [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory] in
@[tune_rule] lemma exact_dialGain (i m) : ExactPrice gainVal (S.dialGain i m) := by
  unfold dialGain; tune_exact [g]; tune_time

@[tune_rule] lemma chord_hear (k a) :
    Chord k.mode (S.hear k a) := by unfold hear; tune_play [g]

@[tune_rule] lemma echo_hear (r : S.Rev) (k a) :
    Echo true false (S.hear k a) := by unfold hear; tune_play [g,r]

@[tune_rule] lemma chord_song (i m a) :
    Chord (solo i m) (S.song i m a) := by
  unfold song; rw [Pi.smul_apply]
  exact (chord_sway (g.chord_hear _) _ _).smulK _

lemma song_rev (r : S.Rev) : Song.Rev S.song := by
  intro i m a; unfold song; rw [Pi.smul_apply]; tune_play [g,r]

lemma echo_recross (r : S.Rev) (k a) :
    Echo true (stripe true a) (S.recross k a) := by unfold recross; tune_play [g,r]

lemma chord_pluck (k : Mix) (s) :
    Chord k.val (S.pluck k s) := by
  change Chord (Key.blend k).mode _
  simp only [pluck,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; tune_play [g]

lemma echo_pluck (r : S.Rev) (k s) :
    Echo true false (S.pluck k s) := by
  simp only [pluck,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; tune_play [g,r]

lemma fade_hear : Fades S.hear := by
  intro p
  filter_upwards [S.fade_measure p] with k h
  exact price_hel (price_curl _ (g.sound k) (g.tone k).inv_price
    (h _ _) (fun _ => h _ _) (fun _ _ => h _ _))

lemma fade_recross (a) : Fades (fun k => S.recross k a) := by
  apply (S.fade_cord.eval a).sub
  apply S.fade_measure.map 0
  intro k p h
  tune_price [(g.tone k).inv_price,h]; price []

omit g [Request] [Design] [Block] [Arts] [Ridge.Valid] [Radii.Spec] [Ridge]
    [FourierTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
private lemma inj_blend : Function.Injective Key.blend := by intro _ _ h; cases h; rfl

lemma fade_pluck : Fades S.pluck := by
  apply (g.fade_player.comp inj_blend).add
  apply (g.fade_hear.comp inj_blend).map 0
  intro k p h
  tune_price [g,h,Key.both_ne k]; price []

lemma strum_rev (r : S.Rev) : S.strum.Rev :=
  ⟨fun a => (neck a).echo_pack (g.fade_recross a) (fun k => g.echo_recross r k a),
   fun s => tailpiece.echo_pack (g.fade_pluck.eval s) (fun k => g.echo_pluck r k s)⟩

lemma sung : Song.Sung S.song where
  chord := g.chord_song
  fade i := by
    have h : Function.Injective (Key.line i) := by intro _ _ e; cases e; rfl
    apply (g.fade_hear.comp h).map (-gainVal)
    intro m p hp
    unfold song; tune_price [g,hp]; price []

lemma sing_back (i m) :
    S.hear (.line i m) = S.dialGain i m • sway (S.tune.tilt i) (S.song i m) := by
  rw [song,LinearMap.map_smul_of_tower,sway_right (g.tune.slight i),
    smul_inv_smul₀ (g.exact_dialGain i m).ne_zero]

end Good

namespace Moves
variable {S : K → Session j} (g : Moves S)
include g

@[tune_rule] lemma problem : Arc (fun t => (S t).problem) :=
  have h := fun t ht => (g.good t ht).proper
  Audio.sub (arc_wave (moving_main g.detune j) g.metric h) (arc_down g.metric h g.forcing)

@[tune_rule] lemma measure (k) : Arc (fun t => (S t).measure k) := by
  cases k <;> simp only [Session.measure] <;> tune_play [g]

@[tune_rule] lemma hear (k) : Arc (fun t => (S t).hear k) := by
  unfold Session.hear; tune_play [g,g.on,k.hit]; assumption

omit [FourierTheory] [IntegrationTheory] in
@[tune_rule] lemma dialGain (i m) : Arc (fun t => (S t).dialGain i m) := by
  unfold Session.dialGain; tune_play [g]

@[tune_rule] lemma song : Arc (fun t => (S t).song) := by
  unfold Session.song; tune_play [g,g.good]; assumption

@[tune_rule] lemma recross (k a) : Arc (fun t => (S t).recross k a) := by
  unfold Session.recross; tune_play [g,g.on,k.hit]; assumption

@[tune_rule] lemma pluck (k) : Arc (fun t => (S t).pluck k) := by
  unfold Session.pluck; tune_play [g,g.on,Key.both_ne k] <;> assumption

@[tune_rule] lemma strum : Arc (fun t => (S t).strum) :=
  ⟨fun a => (neck a).arc_pack (fun k => g.recross k a) (fun t ht => (g.good t ht).fade_recross a),
   fun s => tailpiece.arc_pack (fun k => g.pluck k s) (fun t ht => (g.good t ht).fade_pluck.eval s)⟩

end Moves

/-! ## Exact equations reserved by the iteration -/

namespace Good
variable (g : S.Good) (fp : S.strum = S.strings)
include g fp

lemma row (k a) : S.measure k (vx k.hand) a = 0 := by
  have e : S.cord k a = S.recross k a := by
    rw [cord,← fp]
    exact (neck a).get (g.fade_recross a) (fun k => S.chord_recross k a) k
  rw [recross,eq_sub_iff_add_eq,add_eq_left] at e
  have h := congrArg (z j S.δ k.hand k.mode * ·) e
  rwa [← mul_assoc,(g.tone k).mul,one_mul,mul_zero] at h

lemma constraint (k : Key) (a) :
    band k.mode S.problem (vx k.hand) a = 0 := by
  cases k with
  | blend k => exact g.row fp (.blend k) _
  | line i m =>
    rw [← sharp_restore i (band _ _),Matrix.smul_apply,lift_apply]
    change _ • (_ * S.measure (.line i m) _ _) = 0
    rw [g.row fp,mul_zero,smul_zero]

lemma hear_direct (k) : S.hear k = hel (pane (S.measure k)) := by
  rw [hear,curl_pane _ (g.row fp k _) (fun _ => g.row fp k _)]

lemma resonance (i m) :
    hel (pane (band (solo i m) S.problem)) =
      (hZ^2 * S.dialGain i m) • sway (S.tune.tilt i) (S.song i m) := by
  rw [mul_smul, ← g.sing_back, g.hear_direct fp, ← sharp_restore i (band _ _),
      map_smul,pane_lift,map_smul]
  rfl

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] fp in
lemma invert (k : Mix) :
    2 * z j S.δ 0 k * z j S.δ 1 k * (half * ζ j S.δ 0 k * ζ j S.δ 1 k) = 1 := by
  rw [mul_mul_mul_comm, g.on.cancel j (Key.both_ne k 1),mul_one,
    mul_mul_mul_comm,two_half,g.on.cancel j (Key.both_ne k 0),one_mul]

lemma nonresonance (k : Mix) :
    hel (pane (band k S.problem)) = 0 := by
  have e : S.player (.blend k) = S.pluck k := by
    funext s
    simp only [player]
    rw [← fp]
    exact tailpiece.get (g.fade_pluck.eval s) (fun l => g.chord_pluck l s) k
  rw [pluck, left_eq_add] at e
  change hel (pane (S.measure (.blend k))) = 0
  rw [← g.hear_direct fp, ← one_smul R (S.hear _), ← g.invert k,mul_smul,e,smul_zero]

end Good

end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
