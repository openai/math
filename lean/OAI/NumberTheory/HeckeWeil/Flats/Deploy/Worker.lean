module

public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Blocks
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.LoadTag

/-! # Worker implementation: two tags certify socket and table reads -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Scale

variable (c : Scale)

/-- Settings content: table, scripts for banks, sources for their shelves. -/
@[ext] structure Pageant where
  keypad : c.Keypad
  script : c.Bank → c.Script
  slot : c.Bank → c.Position → c.Slot

set_option synthInstance.maxSize 512 in -- large composite Ready instance
derive_bus Pageant c

variable {c}

lemma pageant_width : width c.Pageant ≤ c.settingLen := by oom

@[wire_rule] def Pageant.showing (p : c.Pageant) : c.Setting := enc pageant_width p

def Pageant.reading (p : c.Pageant) (x : c.Socket) (b : c.Bank) : c.Shelf :=
  fun a => x (p.slot b a.1) a.2

/-- Gives product result on good settings. -/
def Presents (w : c.Worker) : Prop :=
  ∀ (p : c.Pageant) (d : c.Dictionary), p.keypad.Opens d →
    (∀ b, (p.script b).fits) →
    ∀ x, w (p.showing, x) = ∏ b, ((p.script b).value d (p.reading x b) : ℚ)

namespace Player

variable (c)

@[oom_inline] abbrev Slice := Fin (c.q / c.h)
@[oom_inline] abbrev Taps := Fin 2 → Call (2 ^ c.h) c.topWidth

@[ext] structure Guesses where
  shelf : c.Bank → c.Shelf
  sheet : c.Bank → c.Sheet

derive_bus Guesses c

instance : Fintype (Guesses c) := Fintype.ofFinite _

-- The two batches fit (length and record width).
lemma sock_len :
    Nat.card (c.Slot × Slice c) + Nat.card (c.Bank × c.Position × Slice c) ≤ 2 ^ c.h := by
  oom

lemma sock_width :
    width (((c.Slot × Slice c) × Bits c.h) × Fin (2 ^ c.h)) ≤ c.topWidth := by oom

lemma ask_len : Nat.card c.Challenge + Nat.card (c.Bank × c.BlockId) ≤ 2 ^ c.h := by oom

lemma ask_width : width ((c.Challenge × Bool) × Fin (2 ^ c.h)) ≤ c.topWidth := by oom

def lanes : Slice c × Fin c.h ≃ Fin c.q :=
  Fintype.equivOfCardEq (by oom)

variable {c}

-- For socket reads, batch slice-level reads by cutting the chunks
-- including the guesses into slices of `h`.
@[wire_rule] def requests (p : c.Pageant) : c.Bank × c.Position × Slice c → c.Slot × Slice c :=
  fun i => (p.slot i.1 i.2.1, i.2.2)

@[wire_rule] def chunks (x : c.Socket) : c.Slot × Slice c → Bits c.h :=
  fun i j => x i.1 (lanes c (i.2, j))

@[wire_rule] def responses (g : Guesses c) : c.Bank × c.Position × Slice c → Bits c.h :=
  fun i j => g.shelf i.1 (i.2.1, lanes c (i.2.2, j))

def challenges (p : c.Pageant) (g : Guesses c) :
    c.Bank × c.BlockId → c.Challenge :=
  let all := fun b => (g.sheet b).play (p.script b) (g.shelf b)
  fun i => all i.1 i.2

@[wire_rule] lemma challenges_gates :
    Gates (fun q : c.Pageant × Guesses c => challenges q.1 q.2) (c.P * c.s ^ 16) := by
  unfold challenges; wire; oom

local instance : Nonempty (c.Slot × Slice c) :=
  ⟨((⟨0, by oom⟩, ⟨0, by oom⟩), ⟨0, by oom⟩)⟩

/-- Verification, apart from tag validity. -/
def Pass (p : c.Pageant) (x : c.Socket) (g : Guesses c) (t : Taps c) : Prop :=
  (∀ b, (g.sheet b).states 0 = Micro.clean) ∧
  LoadTag.verify (sock_width c) (chunks x) (requests p) (responses g) (t 0) ∧
  LoadTag.verify (ask_width c) p.keypad (challenges p g) (fun _ => true) (t 1)

@[wire_rule] lemma pass_gates :
    Gates (fun q : c.Pageant × c.Socket × Guesses c × Taps c =>
      Pass q.1 q.2.1 q.2.2.1 q.2.2.2) (c.P * c.s ^ ⌜120⌝) := by
  unfold Pass; wire; oom

def emit (p : c.Pageant) (x : c.Socket) (g : Guesses c) : Taps c :=
  ![LoadTag.witness (sock_width c) (chunks x) (requests p) (responses g),
    LoadTag.witness (ask_width c) p.keypad (challenges p g) (fun _ => true)]

lemma resp_iff (p : c.Pageant) (x : c.Socket) (g : Guesses c) :
    responses g = chunks x ∘ requests p ↔ g.shelf = p.reading x := by
  constructor
  · intro e; funext b; ext ⟨j, k⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (lanes c).surjective k
    exact congrFun (congrFun e (b, j, i)) l
  · intro e; unfold responses; rw [e]; rfl

lemma pass_iff (p : c.Pageant) (x : c.Socket) (g : Guesses c) (t : Taps c) :
    Pass p x g t ∧ (∀ i, (t i).Valid) ↔
      g.shelf = p.reading x ∧
      (∀ b, (g.sheet b).Won p.keypad (p.script b) (g.shelf b)) ∧
      t = emit p x g := by
  have sv := LoadTag.verify_iff (sock_width c) (sock_len c) (chunks x) (requests p)
    (responses g)
  have av := LoadTag.verify_iff (ask_width c) (ask_len c) p.keypad (challenges p g)
    (fun _ => true)
  rw [resp_iff] at sv
  constructor
  · rintro ⟨⟨start, s, a⟩, v⟩
    obtain ⟨read, ts⟩ := (sv _).mp ⟨s, v 0⟩
    obtain ⟨answers, ta⟩ := (av _).mp ⟨a, v 1⟩
    exact ⟨read, fun b => ⟨start b, fun i => congrFun answers.symm (b, i)⟩,
      funext <| Fin.forall_fin_two.mpr ⟨ts, ta⟩⟩
  · rintro ⟨read, w, rfl⟩
    obtain ⟨s, vs⟩ := (sv (emit p x g 0)).mpr ⟨read, rfl⟩
    obtain ⟨a, va⟩ := (av (emit p x g 1)).mpr ⟨funext (fun i => ((w i.1).2 i.2).symm), rfl⟩
    exact ⟨⟨fun b => (w b).1, s, a⟩, Fin.forall_fin_two.mpr ⟨vs, va⟩⟩

@[wire_rule] def rate (q : c.Setting × c.Socket) (t : Taps c) (z : Option (Guesses c)) :
    SignType :=
  let p := dec pageant_width q.1
  if h : p.isSome ∧ z.isSome then
    let g := z.get h.2
    if Pass (p.get h.1) q.2 g t then ∏ b, (g.sheet b).sign else 0
  else 0

/-- Sign sum over passing, valid witnesses (`t`, `g`). Even on malformed settings. -/
def worker (c : Scale) : c.Worker := fun q =>
  ∑ t, (∑ g, (rate q t (some g) : ℚ)) * ∏ i, (t i).eval

lemma taggable : c.Taggable (worker c) := by
  refine ⟨2, by oom, (fun r => ∑ g, (rate r.1 r.2 (some g) : ℚ)), ?_, fun _ => rfl⟩
  refine ⟨width (Guesses c), by oom, (fun z => rate z.1.1 z.1.2 (dec le_rfl z.2)), ?_, ?_⟩
  · wire; oom
  · intro x
    exact (sum_dec le_rfl (fun y => (rate x.1 x.2 y : ℚ)) (by simp [rate])).symm

lemma presents : Presents (worker c) := by
  intro p d k f x
  -- Good settings; each bank has a unique winning sheet.
  choose u won sign using
    fun b => k (p.script b) (f b) (p.reading x b)
  let g0 : Guesses c := ⟨p.reading x, u⟩
  let t0 := emit p x g0
  -- Thus a unique witness (`t0`, `g0`) passes with valid calls.
  have h (t : Taps c) (g : Guesses c) :
      (rate (p.showing, x) t (some g) : ℚ) * ∏ i, (t i).eval =
        if t = t0 ∧ g = g0 then ∏ b, ((u b).sign : ℚ) else 0 := by
    have iff : Pass p x g t ∧ (∀ i, (t i).Valid) ↔ t = t0 ∧ g = g0 := by
      rw [pass_iff]
      constructor
      · rintro ⟨read, w, rfl⟩
        rw [read] at w
        have : g = g0 := Guesses.ext read (funext fun b => (won b _).mp (w b))
        exact ⟨by rw [this], this⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, fun b => (won b _).mpr rfl, rfl⟩
    simp only [rate, Pageant.showing, dec_enc, Option.isSome_some, true_and, dite_true,
      Option.get_some]
    split_ifs with ok uniq uniq
    · have v := (iff.mpr uniq).2
      simp [Call.eval, v, uniq.2, g0, cast_sign_prod]
    · rw [← iff, not_and] at uniq
      obtain ⟨i, e⟩ := not_forall.mp (uniq ok)
      rw [prod_eq_zero (mem_univ i) (by simp [Call.eval, e]), mul_zero]
    · exact (ok (iff.mpr uniq).1).elim
    · simp
  simp only [worker, sum_mul, h]
  rw [sum_eq_single_of_mem t0 (mem_univ _)]
  · simp [sign]
  · intro t _ ne; simp [ne]

end OAI.NumberTheory.HeckeWeil.Flats.Scale.Player
