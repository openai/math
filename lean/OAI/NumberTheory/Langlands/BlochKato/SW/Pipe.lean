module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Sockets
public import OAI.NumberTheory.Langlands.BlochKato.SW.Visor
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Sweeping valves on the reading head

Postprocessing keeping linear delta upon shifting marker.
Series of valves over all seats. Last two-wire switch, for relay.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

structure Pipe (V : Type) [AddCommGroup V] where
  run : V → V
  add (x y) : run (x+y) = run x + run y
  inj : Function.Injective run

variable {V : Type} [AddCommGroup V]

lemma Valve.zero (g : Valve V) : g.run (0,0) = (0,0) :=
  add_left_cancel ((g.add 0 0).symm.trans (by simp))

namespace Pipe

lemma bij [Finite V] (p : Pipe V) : Function.Bijective p.run :=
  Finite.injective_iff_bijective.mp p.inj

section
variable {C : Type}

def pair (a b : C) (x : C → V) := (x a, x b)

variable {a b : C} (ne : a ≠ b) (g : Valve V)

/-- Route a valve at two slots. -/
def routeFn (a b : C) (g : Valve V) (x : C → V) (c : C) :=
  if c = a then (g.run (pair a b x)).1
  else if c = b then (g.run (pair a b x)).2 else x c

include ne in
private lemma at_pair (x) :
    pair a b (routeFn a b g x) = g.run (pair a b x) := by
  simp [pair,routeFn,ne.symm]

lemma add_pair (a b : C) (x y : C → V) :
    pair a b (x+y) = pair a b x + pair a b y := rfl

include ne
def route (ne : a ≠ b) (g : Valve V) : Pipe (C → V) where
  run := routeFn a b g
  add x y := by funext; simp only [routeFn,Pi.add_apply,add_pair,g.add]; split; rfl; split <;> rfl
  inj := by
    intro x y h
    have e : pair a b x = pair a b y := by
      apply g.inj
      rw [← at_pair ne,← at_pair ne,h]
    funext c
    by_cases h₁ : c = a
    · rw [h₁]; exact congrArg Prod.fst e
    by_cases h₂ : c = b
    · rw [h₂]; exact congrArg Prod.snd e
    simpa [routeFn,h₁,h₂] using congrFun h c

lemma route_pair (x) : pair a b ((route ne g).run x) = g.run (pair a b x) := at_pair ne g x

lemma route_off {c : C} (ha : c ≠ a) (hb : c ≠ b) (x) :
    (route ne g).run x c = x c := by simp [route, routeFn, ha, hb]

end

variable {T : Type}

def both (s : T) := pair (s,false) (s,true) (V:=V)

omit [AddCommGroup V] in
lemma both_inj (x y : Cable T → V) (h : ∀ s, both s x = both s y) : x = y := by
  funext ⟨s,i⟩
  cases i
  · exact congrArg Prod.fst (h s)
  · exact congrArg Prod.snd (h s)

variable (g : T → Valve V)

def lineFn (x : Cable T → V) (c : Cable T) :=
  if c.2 then ((g c.1).run (both c.1 x)).2 else ((g c.1).run (both c.1 x)).1

def line : Pipe (Cable T → V) where
  run := lineFn g
  add x y := both_inj _ _ (fun s => (g s).add (both s x) (both s y))
  inj := fun _ _ e => both_inj _ _ (fun s => (g s).inj (congrArg (both s) e))

lemma both_line (s x) : both s ((line g).run x) = (g s).run (both s x) := rfl

end Pipe

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] {k : ℕ}

abbrev DrumVec (B : Movie K n 1) (k : ℕ) := Sq n → B.D.W k
abbrev RollVec (B : Movie K n 1) (T : Type) (k : ℕ) := Cable T → DrumVec B k
abbrev StripVec (B : Movie K n 1) (T : Type) (k : ℕ) := ReelIx n T → B.D.W k

open Pipe

namespace Head

variable (h : Head B T k) (p : Pipe (RollVec B T k))

def post : Head B T k where
  get x := p.run (h.get x)
  bij x := p.bij.comp (h.bij x)

def Moves (v : StripVec B T k) (r : RollVec B T k) :=
  ∀ x : Tape B T k, h.get (x.1,x.2 + v) = h.get x + r

def Level := ∀ v, ∃ r, h.Moves v r

variable {h} {v w : StripVec B T k} {r t : RollVec B T k}

lemma Moves.add (a : h.Moves v r) (b : h.Moves w t) : h.Moves (v+w) (r+t) := by
  intro x
  rw [← add_assoc, ← add_assoc]
  calc
    _ = _ := b (x.1,x.2+v)
    _ = _ := by rw [a x]

lemma Moves.post (a : h.Moves v r) : (h.post p).Moves v (p.run r) := by
  intro x; simp only [Head.post,a x,p.add]

lemma Level.post (a : h.Level) : (h.post p).Level :=
  fun v => (a v).elim fun _ e => ⟨_,e.post p⟩

lemma Moves.keep (a : h.Moves v r) {c} (off : ∀ e, e ≠ c → r e = 0)
    (x : Tape B T k) (i) (ne : i ≠ some c) :
    h.parts.get i x = h.parts.get i (x.1,x.2+v) := by
  cases i with
  | none => rfl
  | some d =>
    change h.get x d = h.get _ d
    rw [a x, Pi.add_apply, off d (by simpa using ne), add_zero]

lemma Level.shift (a : h.Level) (u : Track T → ℝ) (x y : Tape B T k) (v) :
    Tone.ofParts h.parts u (x.1,x.2+v) (y.1,y.2+v) = Tone.ofParts h.parts u x y := by
  obtain ⟨r,e⟩ := a v
  by_cases k : x = y
  · simp [k]
  have n : (x.1,x.2+v) ≠ (y.1,y.2+v) := by
    simpa only [Ne, Prod.mk.injEq,add_left_inj, ← Prod.ext_iff] using k
  apply eq_of_forall_ge_iff
  intro c
  rw [Tone.ofParts_le _ _ n,Tone.ofParts_le _ _ k]
  refine forall_congr' fun i => imp_congr (not_congr ?_) Iff.rfl
  cases i with
  | none => rfl
  | some d =>
    change (h.get _ d = h.get _ d) ↔ h.get x d = h.get y d
    rw [e x,e y,Pi.add_apply,Pi.add_apply,add_left_inj]

variable (h)

lemma le_both (d x y) {c} (hc : 0 ≤ c) :
    h.tone d x y ≤ c ↔
      ∀ s, both s (h.get x) ≠ both s (h.get y) → d s ≤ c := by
  rw [h.le _ _ _ hc]
  constructor
  · intro t s ne
    by_cases e : h.get x (s,false) = h.get y (s,false)
    · exact t (s,true) fun k => ne (Prod.ext e k)
    · exact t _ e
  · rintro t ⟨s,_|_⟩ ne
    · exact t s (fun e => ne (congrArg Prod.fst e))
    · exact t s (fun e => ne (congrArg Prod.snd e))

end Head

namespace Hall

variable (H) (l : T → B.C.A k) (g : T → Valve (DrumVec B k))

lemma moves (v) : (H.head l).Moves v (fun c => socket n c *ᵥ v) :=
  fun x => funext (H.get_shift l x v)

lemma level : (H.head l).Level := fun v => ⟨_, H.moves l v⟩

def sweep := (H.head l).post (line g)

lemma level_sweep : (H.sweep l g).Level := (H.level l).post _

lemma both_sweep (s x) : both s ((H.sweep l g).get x) =
    (g s).run (both s ((H.head l).get x)) := rfl

variable {H}

lemma Sound.tone_sweep (hs : H.Sound) (a) (z : Patch.X B.C k a)
    (e : ∀ s, z ∈ (H.seat s).life a → l s = a.label z) :
    (H.sweep l g).tone (H.temps a z) = H.sound a z := by
  funext x y
  apply eq_of_forall_ge_iff
  intro c
  by_cases hc : 0 ≤ c
  · rw [Hall.sound,Head.le_both _ _ _ _ hc,Head.le_both _ _ _ _ hc]
    apply forall_congr'
    intro s
    by_cases hz : z ∈ (H.seat s).life a
    · rw [both_sweep,both_sweep]
      simp [Ne, (g s).inj.eq_iff]
      simp [both,pair,H.get, e s hz]
    · rw [Hall.temps,Seat.depth_off hz]
      simp [hc]
  · exact iff_of_false
      (fun e => hc (le_trans (Head.nonneg _ (hs.temps a z) ..) e))
      (fun e => hc (le_trans (hs.sound ..) e))

end Hall

end OAI.NumberTheory.Langlands.BlochKato.SW
