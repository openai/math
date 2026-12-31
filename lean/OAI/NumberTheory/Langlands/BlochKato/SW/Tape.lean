module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Panel
public import OAI.NumberTheory.Langlands.BlochKato.Tone
public import OAI.NumberTheory.Langlands.BlochKato.BlowUp
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Physical tape of the hall

Common to model building, calibration compression, local ticket realization.
Hidden and marker tape registers; lanes for a product presentation; mechanical
readings per label vector; source tones at the patches; panel with diagonal
frame.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Filter Cal _root_.Matrix Lab
open scoped Classical

/-- Dummy if second component true. -/
abbrev Cable (T : Type) := T × Bool

/-- Index marker positions. -/
abbrev ReelIx (n : ℕ) (T : Type) := Cable T × Sq n

/-- Index lanes, none for the payload. -/
abbrev Track (T : Type) := Option (Cable T)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type}

section
variable (B)
abbrev Voice (k : ℕ) := Lab.ofFinite (Payload B k)
abbrev Speaker (k : ℕ) := Lab.ofFinite (Sq n → B.D.W k)
abbrev DeckTape (T : Type) [Fintype T] (k : ℕ) :=
  Lab.ofFinite (ReelIx n T → B.D.W k)
abbrev Tape (T : Type) [Fintype T] (k : ℕ) :=
  (Voice B k).prod (DeckTape B T k)
abbrev tracks (T : Type) (k : ℕ) (i : Track T) :=
  Option.elim i (Voice B k) fun _ => Speaker B k
end

/-- Reading output per cable; payload-dependence is fine. -/
abbrev AudioHead (B : Movie K n 1) (T : Type) [Fintype T] (k : ℕ) :=
  Tape B T k → Cable T → (Sq n → B.D.W k)

variable [Fintype T] {k : ℕ}

/-- Every permutation fiberwise gives parts. -/
structure Head (B : Movie K n 1) (T : Type) [Fintype T] (k : ℕ) where
  get : AudioHead B T k
  bij (x) : Function.Bijective (fun z => get (x,z))

namespace Head
variable (h : Head B T k)

def parts : Parts (Tape B T k) (tracks B T k) where
  get
    | none => fun x => x.1
    | some c => fun x => h.get x c
  isMap _ := Lab.isMap_finiteKit ..
  bij := by
    constructor
    · rintro ⟨x,z⟩ ⟨y,w⟩ e
      obtain rfl : x = y := congrFun e none
      obtain rfl : z = w := (h.bij x).1 (funext fun c => congrFun e (some c))
      rfl
    · intro s
      obtain ⟨z,hz⟩ := (h.bij (s none)).2 (fun c => s (some c))
      refine ⟨⟨s none,z⟩, funext fun i => ?_⟩
      cases i
      · rfl
      · exact congrFun hz _

def temps (d : T → ℝ) (i : Track T) :=
  i.elim 0 fun c => d c.1

omit [Fintype T] in
lemma temp_nonneg {d : T → ℝ} (hd : ∀ s, 0 ≤ d s) (i) : 0 ≤ temps d i := by
  cases i
  · exact le_rfl
  · exact hd _

def tone (d : T → ℝ) : Tone (Tape B T k) :=
  .ofParts h.parts (temps d)

lemma good (d) : (h.tone d).Good := Tone.good_ofParts ..

lemma le (d x y) {r} (hr : 0 ≤ r) :
    h.tone d x y ≤ r ↔ ∀ c, h.get x c ≠ h.get y c → d c.1 ≤ r := by
  by_cases e : x = y
  · simp [tone, e, hr]
  unfold tone
  rw [Tone.ofParts_le _ _ e]
  exact ⟨fun h c => h (some c), fun h i => by cases i; exact fun _ => hr; exact h _⟩

lemma nonneg {d} (hd : ∀ s, 0 ≤ d s) (x y) : 0 ≤ h.tone d x y := by
  by_cases e : x = y
  · simp [tone,e]
  obtain ⟨i,-,he⟩ := Tone.ofParts_eq h.parts (temps d) e
  rw [tone, he]; exact temp_nonneg hd i

lemma at_le (x y) (d) {c} (ne : h.get x c ≠ h.get y c) : d c.1 ≤ h.tone d x y :=
  Tone.le_ofParts h.parts (temps d) (i:=some c) ne

def feed (s : Cable T → Payload B k → (Sq n → B.D.W k)) : Head B T k where
  get x c := s c x.1 + fun a => x.2 (c,a)
  bij x := by
    constructor
    · intro z w e
      refine funext fun (c,a) => ?_
      exact congrFun (add_left_cancel (congrFun e c)) a
    · intro v
      refine ⟨fun (c,a) => (v c - s c x) a, funext fun c => ?_⟩
      exact add_sub_cancel _ _

end Head

namespace Hall

variable (H : Hall B T)

/-- Per-cable linear reading matrix on hidden words. -/
def sample (c : Cable T) (l : B.C.A k) :=
  blowUp n (if c.2 then 0 else (H.seat c.1).colored H.gear l)

def head (l : T → B.C.A k) : Head B T k :=
  .feed fun c x => H.sample c (l c.1) *ᵥ x

def temps (a : Patch) (z : a.X B.C k) (s : T) := (H.seat s).depth a z

def sound (a : Patch) (z : a.X B.C k) : Tone (Tape B T k) :=
  (H.head (fun _ => a.label z)).tone (H.temps a z)

lemma sound_good (a) (z : Patch.X B.C k a) : (H.sound a z).Good :=
  Head.good ..

variable {H}

omit [Fintype T] in
lemma Sound.temps (h : H.Sound) (a) (z : Patch.X B.C k a) (s) :
    0 ≤ H.temps a z s := (h.seat s).nonneg ..

lemma Sound.sound (h : H.Sound) (a) (z : Patch.X B.C k a) (x y) :
    0 ≤ H.sound a z x y := Head.nonneg _ (h.temps a z) _ _

lemma Sound.sound_off (h : H.Sound) (a) (z : Patch.X B.C k a)
    (hz : z ∉ H.zone a) : H.sound a z = 0 := by
  funext x y
  apply le_antisymm _ (h.sound ..)
  exact (Head.le _ _ x y le_rfl).mpr (fun c _ =>
    le_of_eq (Seat.depth_off fun hz' => hz ((h.seat _).zone hz')))

variable (H)

def volume (i : ReelIx n T) := (H.seat i.1.1).σ

variable [NeZero n]

def panel : Panel B (ReelIx n T) where
  stack := (Cal.Stack.sigma fun c : Cable T => (H.seat c.1).stamp B).reindex
    (Equiv.sigmaEquivProd _ _)
  F := diagonal fun i => (H.volume i : ℂ)
  G := diagonal fun i => (H.volume i : ℂ)⁻¹

end Hall

end OAI.NumberTheory.Langlands.BlochKato.SW
