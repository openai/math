module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.KBrokerPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.KBrokerCalm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Price

/-!
# Trying a twist

Replay plays with one pen's veil changed on a dial. We vary the
veil uniformly over scenarios, getting a single new stack.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Logic Score ZoomCalc Set

variable [Zoom]

theorem Logic.TwistMat.fixed {t : Tune} {σ : Type} {τ : Dial σ} {d : MI σ} {w : ℝ}
    {g : ℕ → Meter σ t.key} {f : Meter σ t.key}
    (e : ∀ n, g n = f)
    (hb : ∀ i ≤ d, Price w (f i))
    (hr : ∀ i ≤ d, f i ≠ 0 → τ.rate i = 0) : TwistMat τ (Iic d) g := by
  rw [show g = fun _ => f from funext e]
  intro j k
  refine Twist.const (MI.down_le d) (fun i hi => ⟨_, fun x _ => hb i hi x j k⟩) ?_
  intro i hi r x _
  have h : f i = 0 := not_ne_iff.mp (mt (hr i hi) r)
  show f i x j k = 0
  rw [h]
  rfl

namespace Crown.User
open Pen

variable [Request] [Design] [Forecast] [Press] [Chief]
  {p : Plan} {σ ρ : Type} [Finite σ] {a : Agency p σ ℕ ρ} {u : User a}
  {k : Plays p σ ℕ ρ} {d : MI σ}

omit [Chief] in
theorem Stereo.tape (st : u.Stereo k) : FlatCase u.tape := by
  intro n m v
  unfold User.tape
  congr 1
  · exact funext fun i => st.stage i n m v
  · exact funext fun h => st.single h n m v
  · funext h j θ
    rw [st.tone h j n m v]

theorem Stereo.pilot (st : u.Stereo k) (f) (l) : FlatCase (u.lines f l).pilot := by
  intro n m v
  cases l using p.noteCases with
  | pen i j =>
    rw [pilot_pen, pilot_pen, Agency.snap, Agency.snap,
      show a.terrain.stage (n,v) i = a.terrain.stage (m,v) i from st.stage i n m v]
  | guest h => rw [lines_guest]; exact st.guest h n m v
  | tone h j => rw [lines_tone]; exact st.tone h j n m v

theorem Stereo.score (st : u.Stereo k) : FlatCase u.score := by
  intro n m v
  rw [User.score, User.score, st.tape n m v]

theorem Stereo.ink (st : u.Stereo k) : FlatCase (u.ink 0 k) := by
  intro n m v
  rw [User.ink, User.ink, st.tape n m v, st.plays n m v]
  rfl

/-- A trial variation required on the single hard seed. -/
structure Test (u : User a) (k : Plays p σ ℕ ρ) (i : p.Leaf) (d : MI σ)
    (τ : Dial σ) (f : a.Drapes) : Prop where
  hit : τ.rate d ≠ 0
  fresh {e} : e ∘ a.stamps.pen i = 0 → τ.rate e = 0
  allows : a.Allows f
  lone (b j) : j ≠ i → f b j = 0
  zero (v) : (u.ink f k (0,v)).seed i.seat.hard = (u.ink 0 k (0,v)).seed i.seat.hard
  twist (v) : TwistMat τ (Iic d) (fun n => (u.ink f k (n,v)).seed i.seat.hard)

variable {i : p.Leaf} {τ : Dial σ} {f : a.Drapes} {b : Cases ℕ ρ}

namespace Test

omit [Finite σ] in
theorem other (t : u.Test k i d τ f) (b) (l) (hl : l ≠ i.seat.hard) :
    (u.ink f k b).seed l = (u.ink 0 k b).seed l := by
  cases l using p.noteCases with
  | pen j l =>
    rw [ink, ink, Tape.seed_pen, Tape.seed_pen]
    by_cases h : l = 0
    · subst l
      rw [t.lone b j (by rintro rfl; exact hl rfl)]
      rfl
    · simp only [Device.seed, ite_eq_right h]
  | guest => rw [seed_guest, seed_guest]
  | tone => rw [seed_tone, seed_tone]

omit [Finite σ] in
theorem idle (t : u.Test k i d τ f) (v) :
    u.ink f k (0,v) = u.ink 0 k (0,v) := by
  apply congrArg (Score.Ink.mk (k.bed _))
  funext l
  by_cases h : l = i.seat.hard
  · exact h ▸ t.zero v
  · exact t.other _ _ h

variable {plus : a.Plus} {G : a.board.Stack}

theorem roll (t : u.Test k i d τ f) (st : u.Stereo k)
    (h : u.Installed plus f G) (hd : d ∈ a.D)
    (loose : k.Loose a b i d)
    (apart : ∀ l, l ≠ i.seat.hard → ∀ e ≤ d, (u.ink 0 k b).seed l e ≠ 0 →
      e ∘ a.stamps.pen i = 0) :
    a.hall.Roll (u.lines f) (a.board.cuts G) (u.ink f k) τ (Iic d) (fun n => (n,b.2)) := by
  have played := h.played st.playsUse
  obtain ⟨w, hp⟩ := played.bound_box hd
  refine {
    played := played
    down := MI.down_le d
    through := fun _ he => played.chain.ok.down.mem hd he
    port n := st.ports ..
    lambda _ := rfl
    pilot _ _ := st.pilot ..
    star n := congrArg (fun z => z.bed 0) (st.plays ..)
    bed := ?_
    seed := ?_ }
  · refine TwistMat.fixed (w := w) (f := (u.ink f k b).meter) ?_ ?_ ?_
    · intro n
      change (u.ink f k (n,b.2)).meter = _
      suffices h : (u.ink f k (n,b.2)).bed = (u.ink f k b).bed by rw [Ink.meter, Ink.meter, h]
      exact congrArg (fun z => z.bed) (st.plays n b.1 b.2)
    · exact fun e he x => (hp e he b).1 x.2
    · refine fun e he hn => t.fresh (loose.bed he (fun hz => hn ?_))
      funext x
      exact congrFun hz x.2
  · intro l
    by_cases hl : l = i.seat.hard
    · exact hl ▸ t.twist b.2
    refine TwistMat.fixed (w := w) (f := (u.ink 0 k b).seed l) ?_ ?_
      (fun e he hn => t.fresh (apart l hl e he hn))
    · intro n
      exact (t.other _ _ hl).trans (congrArg (fun z => z.seed l) (st.ink n b.1 b.2))
    · intro e he
      rw [← t.other _ _ hl]
      exact (hp e he b).2 l

end Test

/-- A cut where only calm expressions are visible, even when the
veils are changed. -/
structure Reveals (u : User a) (s : Set p.tune.Note) : Prop where
  cut : IsLowerSet s
  install (f : a.Drapes) : a.Allows f → ∃ plus G q, u.Installed plus f G ∧
    ∀ v, a.hall.Calm (a.board.cuts G) q s (fun n => (n,v))

variable [Finite ρ] [ArcTheory] [RawTheory] [Lucid.LucidTheory]
  [Score.Theory] [Logic.Theory] [Avg.PersistTheory] {s : Set p.tune.Note}

/-- A calm cut can't speak at a degree tested by a replay. -/
theorem Reveals.empty (hs : u.Reveals s) (st : u.Stereo k)
    (t : u.Test k i d τ f) (hd : d ∈ a.D)
    (loose : k.Loose a b i d)
    (apart : ∀ l, l ≠ i.seat.hard → ∀ e ≤ d, (u.ink 0 k b).seed l e ≠ 0 →
      e ∘ a.stamps.pen i = 0) :
    (u.score b).EmptyAt (u.ink 0 k b) (a.Ω b) s d := by
  obtain ⟨plus, G, q, h, c⟩ := hs.install _ t.allows
  have e := (t.roll st h hd loose apart).empty (c _) (le_refl d) t.hit
  rw [h.score, t.idle] at e
  change (u.score (0,b.2)).EmptyAt _ (a.Ω _) s d at e
  rw [st.score 0 b.1 b.2, st.ink 0 b.1 b.2, st.ports 0 b.1 b.2] at e
  exact e

end Crown.User

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
