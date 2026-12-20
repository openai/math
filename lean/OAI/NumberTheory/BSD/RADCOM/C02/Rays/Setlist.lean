module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Emit
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Peal
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Concert
public import OAI.NumberTheory.BSD.RADCOM.C02.Zoom
public import OAI.NumberTheory.BSD.RADCOM.C02.Repertoire

/-!
# Local rays in the concert

An arithmetic grammar admitting caption atoms and records lets us
admit our played rays. Their raw paths are literal slips in this grammar.
In particular the representative inputs are the same across **all**
outer beats, not just modulo equality of points.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open CT C02 Fan
open OAI.NumberTheory.HeckeWeil G AR Ent

structure Setlist (F : NF) (M : Tape.WeightPlan) (S : Finset Nat.Primes)
    (C : ℝ) {τ : Type} (Δ : Stamp.Decor τ) where
  camp : Camp F M S
  grammar : Grammar (world F M S)
  reads : grammar.Reads camp.deck C
  dir : Δ.dir = zen
  concert : Concert (camp.venue Δ)

variable {F : NF} {M : Tape.WeightPlan} {S : Finset Nat.Primes}

abbrev Ranges (F : NF) (S : Finset Nat.Primes) (A : Rows ℕ) :=
  ∀ v : Tape.Local F S, Range v.val.1 A

namespace Ranges

variable {A : Rows ℕ}

/-- Same path used for comparison. -/
def path (M : Tape.WeightPlan) (x : Ranges F S A) : Path F S (copies N A) :=
  fun i v t y => ((x v (t / CT.rate i)).rep N).ship M i y.n y.t

lemma route (x : Ranges F S A) (i : ℕ) (v : Tape.Local F S) (t : ℝ) :
    (x.path M).route M i v t = ((x v (t / CT.rate i)).rep N).slip M i := rfl

lemma ledger (x : Ranges F S A) (D : TPM.Deck E)
    (i : ℕ) (v : Tape.Local F S) (t : ℝ) (n : ℕ) (ι : Tilt) (a : Base) :
    (x.path M).ledger M D i v t n ι a =
      ((x v (t / CT.rate i)).rep N).bill D n ι a :=
  Vox.drops_ship ..

/-- Uniform records. -/
def records (F : NF) (S : Finset Nat.Primes) (A : Rows ℕ) : Ranges F S A :=
  fun _ => Vox.record _ _

lemma static (D : TPM.Deck E) :
    ((records F S A).path M).Static M D 1 := by
  intro i v t _
  apply (Vox.like_record_rep (p := v.val.1) (A := A) (D := D) (t / CT.rate i) N).mono
  intro n e ι a
  rw [ledger, records, e, Vox.bill_record, mul_one]
  exact ⟨_, rfl⟩

lemma play {D : TPM.Deck E} {R : Tape.Request F M} {W : Tape.Modulus}
    {m : ∀ p, Draft M p}
    {ψ : ℕ → Profile R.B.band} {x : Ranges F S (labels (R.reg W))}
    (h : ∀ v : Tape.Local F S, Caption D v.val (m _) R W ψ (x v)) :
    (x.path M).Play R W D ψ := by
  intro i v t ht
  apply ((h v).bills (div_pos ht (rate_pos i))).mono
  intro n e ι a
  rw [ledger]
  exact e ι a

end Ranges

namespace Setlist
variable {C : ℝ} {τ : Type} {Δ : Stamp.Decor τ}
  (q : Setlist F M S C Δ)

abbrev rhythm := q.camp.rhythm.outer
abbrev Beat := q.rhythm.Beat
abbrev signals := q.concert.U.signals q.grammar
abbrev room := q.rhythm.zoom (q.concert.U.room q.grammar)

/-- One tuned room. -/
@[instance_reducible] def bell (a : q.Beat) :
    Bell q.camp.deck M a.v.val.1 a.i Δ where
  F := q.concert.U a
  works := q.concert.works a
  s := q.camp.outer a.i a.v a.j
  rib := q.concert.tower a.i a.v a.j
  test := q.concert.tested a
  cal {_ _ _ _} h {_} hJ := Vox.Cross.calibrate q.dir _ _ _ _ h hJ

variable {A : Rows ℕ} {x : Ranges F S A} {m fee : ℝ}

/-- Sufficient for acceptance in our palette. -/
structure Tune (m fee : ℝ) (x : Ranges F S A) : Prop where
  good (v) : (x v).Good q.camp.deck M m
  ok : q.grammar.OK (rackReg (copies N A)) fee ((x.path M).route M)

/-- The family of printed rays in all rooms. -/
def song (x : Ranges F S A) : q.concert.U.Song (rackReg (copies N A)) :=
  fun a t => (q.bell a).out (x a.v (t / CT.rate a.i))

lemma song_zero (h : q.Tune m fee x) (a : q.Beat) : q.song x a 0 = 0 := by
  rw [song, zero_div]
  exact ((q.bell a).out_like ((h.good a.v).echo le_rfl) (h.good a.v).zero Vox.close_origin).trans
    ((q.bell a).out_origin _)

lemma song_dist (h : q.Tune m fee x) (a : q.Beat) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (q.song x a s) (q.song x a t) ^ 2 = m * (s - t)^2 := by
  have r := rate_pos a.i
  have hs' := div_nonneg hs r.le
  have ht' := div_nonneg ht r.le
  have g := h.good a.v
  calc
    _ = CT.rate a.i ^ 2 * (m * (s / CT.rate a.i - t / CT.rate a.i)^2) :=
      (q.bell a).out_dist (g.echo hs') (g.echo ht') (g.cross hs' ht')
    _ = _ := by field_simp

lemma song_ray (h : q.Tune m fee x) (a : q.Beat) : IsRay (q.song x a) := by
  intro s t hs ht
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg),
    mul_pow, sq_abs, q.song_dist h a hs ht, q.song_dist h a le_rfl zero_le_one]
  ring

variable [StrikeAPI] [DisplAPI.{1}] [ProductDisplAPI.{1}]

lemma song_sharp (h : q.Tune m fee x) (a : q.Beat) :
    Sharp (displ (q.song x a 1) 0) m := by
  have r := rate_pos a.i
  have e : CT.rate a.i ^ 2 * (m * (1 / CT.rate a.i)^2) = m := by field_simp
  rw [← e]
  exact (q.bell a).sharp ((h.good a.v).echo (div_nonneg zero_le_one r.le))

lemma surf (h : q.Tune m fee x) :
    q.concert.U.Surf q.grammar fee (q.song x) ((x.path M).route M) where
  tone := ⟨q.song_zero h, q.song_ray h, fun a b => (q.song_sharp h a).agree (q.song_sharp h b)⟩
  ok := h.ok
  near i v t ht := by
    rw [Ranges.route]
    exact ((h.good v).echo (div_pos ht (rate_pos i)).le).full.close.near M i
  live i v t ht := by
    rw [Ranges.route]
    obtain ⟨j⟩ := (q.rhythm.mean i v).nonempty
    exact (q.bell ⟨i,v,j⟩).live ((h.good v).echo (div_pos ht (rate_pos i)).le).full
  note a t ht := by
    rw [Ranges.route]
    have e := (h.good a.v).echo (div_pos ht (rate_pos a.i)).le
    exact ⟨⟨_, (q.bell a).align e.full, rfl⟩, (q.bell a).exact_out e⟩

def wave (h : q.Tune m fee x) : q.signals.Var (rackReg (copies N A)) :=
  ⟨fee, q.song x, _, q.surf h⟩

lemma play {A : Reg M.scale} {x : Ranges F S (labels A)} (h : q.Tune m fee x) (a : q.Beat) (t : ℝ) :
    (q.room a).play (q.wave h) t = (q.bell a).send (x a.v t) := by
  change (q.bell a).send (x a.v (CT.rate a.i * t / CT.rate a.i)) = _
  rw [mul_div_cancel_left₀ _ (rate_pos _).ne']

variable [Records]

omit [StrikeAPI] [DisplAPI.{1}] [ProductDisplAPI.{1}] in
lemma record_tune (A : Reg M.scale) :
    q.Tune A.rate 0 (Ranges.records F S (labels A)) where
  good _ := Records.good ..
  ok := q.reads.static _ zero_le_one (Ranges.static _)

@[instance_reducible] def buoy : Buoy M.scale q.signals where
  r := tapeRecode M
  anchor A := q.wave (q.record_tune A)
  free _ := le_rfl

lemma buoy_room (a : q.Beat) : q.buoy.atRoom (q.room a) = (q.bell a).anchor := by
  funext A t
  exact q.play (q.record_tune A) a t

variable [Material]

lemma repertoire :
    Repertoire F M S C q.buoy Rhythm.Beat.v q.room := by
  obtain ⟨m,hm,h⟩ := Material.has q.camp.deck M
  let stage (c : ∀ a : q.Beat, ∀ A : Reg M.scale, ℝ → (q.room a).W (tapeRecode M A)) :=
    ∃ model : ∀ a : q.Beat, Tape.ModelMaps a.v.val.1 (tapeRecode M) (c a),
      ∀ (R : Tape.Request F M) (w : ℝ),
      ∃ W : Tape.Modulus, w ≤ W.width ∧
      ∃ x : q.signals.Var (tapeRecode M (R.reg W)),
        q.signals.cost x ≤ R.budget C W.width ∧
        ∀ a, Center ((q.room a).play x 1) ∧ size ((q.room a).play x 1)^2 ≤ R.mass ∧
          Tape.Meets R W a.v.val (model a) ((q.room a).play x)
  change stage (fun a => q.buoy.atRoom (q.room a))
  have e : (fun a => q.buoy.atRoom (q.room a)) =
      fun a => (q.bell a).anchor := funext q.buoy_room
  rw [e]
  refine ⟨fun a => (q.bell a).model (hm _), fun R w => ?_⟩
  obtain ⟨W,hw,div,ok⟩ := q.reads.caption R w
  obtain ⟨ψ,t,c⟩ := h F R W
  choose x hc using (fun v : Tape.Local F S => c v.val (div _ v.property))

  have tune : q.Tune R.mass (R.budget C W.width) x :=
    ⟨fun v => (hc v).good, ok _ ψ t (Ranges.play hc)⟩
  refine ⟨W,hw,q.wave tune,le_rfl,fun a => ?_⟩
  rw [funext (q.play tune a)]
  exact (q.bell a).meets (hm _) (hc a.v)

end Setlist
end OAI.NumberTheory.BSD.RADCOM.Rays
