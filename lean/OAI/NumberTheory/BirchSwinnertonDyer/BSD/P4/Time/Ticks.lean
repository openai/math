module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Time grid and step functions

Elementary definitions for the time-multiplier arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open Set

variable {α β γ : Sort*}

def Stair (f : ℝ → α) : Prop :=
  ∀ B : ℝ, ∃ s : Finset ℝ, ∀ ⦃x⦄, |x| ≤ B → ∀ ⦃y⦄, |y| ≤ B →
    (∀ c ∈ s, (c ≤ x ↔ c ≤ y)) → f x = f y

abbrev Tidy (s : Set ℝ) : Prop :=
  Stair fun x => x ∈ s

lemma Stair.const (a : α) : Stair (fun _ => a) :=
  fun _ => ⟨∅, by intros; rfl⟩

lemma Stair.then {f : ℝ → α} (hf : Stair f) (g : α → β) :
    Stair fun x => g (f x) := by
  intro B
  obtain ⟨s,h⟩ := hf B
  exact ⟨s, fun _ hx _ hy hxy => congrArg _ (h hx hy hxy)⟩

lemma Stair.join {f : ℝ → α} {g : ℝ → β} (hf : Stair f) (hg : Stair g)
    (k : α → β → γ) : Stair fun x => k (f x) (g x) := by
  intro B
  obtain ⟨s,h⟩ := hf B
  obtain ⟨t,h'⟩ := hg B
  refine ⟨s∪t, fun x hx y hy hxy => ?_⟩
  dsimp only
  rw [h hx hy fun i hi => hxy i (Finset.mem_union_left _ hi),
    h' hx hy fun i hi => hxy i (Finset.mem_union_right _ hi)]

lemma Tidy.univ : Tidy Set.univ := Stair.const True
lemma Tidy.empty : Tidy ∅ := Stair.const False
lemma Tidy.compl {s} (h : Tidy s) : Tidy sᶜ := Stair.then h Not
lemma Tidy.inter {s t} (h : Tidy s) (i : Tidy t) : Tidy (s∩t) :=
  Stair.join h i And
lemma Tidy.union {s t} (h : Tidy s) (i : Tidy t) : Tidy (s∪t) :=
  Stair.join h i Or
lemma Tidy.diff {s t} (h : Tidy s) (i : Tidy t) : Tidy (s\t) :=
  h.inter i.compl

lemma tidy_Ici (a) : Tidy (Ici a) :=
  fun _ => ⟨{a},fun _ _ _ _ h => propext (h a (Finset.mem_singleton_self a))⟩

lemma tidy_Iio (a) : Tidy (Iio a) := by
  simpa using (tidy_Ici a).compl

lemma tidy_Ico (a b) : Tidy (Ico a b) :=
  (tidy_Ici a).inter (tidy_Iio b)

lemma Stair.set {f : ℝ → α} (hf : Stair f) (p : α → Prop) :
    Tidy {x | p (f x)} :=
  Stair.then hf p

/-- Generated on bounded sets by threshold choices and constants. -/
lemma Stair.generate {f : ℝ → α} (hf : Stair f)
    (p : (ℝ → α) → Prop)
    (ct : ∀ a, p (fun _ => a))
    (step : ∀ c : ℝ, ∀ g h, p g → p h → p fun x => if c ≤ x then g x else h x)
    (B : ℝ) : ∃ g, p g ∧ ∀ x, |x| ≤ B → f x = g x := by
  suffices aux : ∀ s : Finset ℝ, ∀ U : ℝ → Prop,
      (∀ ⦃x⦄, U x → ∀ ⦃y⦄, U y → (∀ c ∈ s, c ≤ x ↔ c ≤ y) → f x = f y) →
        ∃ g, p g ∧ ∀ x, U x → f x = g x by
    obtain ⟨s, h⟩ := hf B
    exact aux s _ h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U base
    by_cases e : ∃ x, U x
    · obtain ⟨x,h⟩ := e
      exact ⟨_,ct (f x),fun _ w => base w h (by simp)⟩
    exact ⟨_,ct (f 0),fun y h => (e ⟨y,h⟩).elim⟩
  | @insert a s _ ih =>
    intro U hab
    obtain ⟨g,pg,gx⟩ := ih (fun x => U x ∧ a ≤ x)
      (fun _ hx _ hy h => hab hx.1 hy.1 fun c hc => by
        obtain rfl|hc := Finset.mem_insert.mp hc
        · exact iff_of_true hx.2 hy.2
        exact h c hc)
    obtain ⟨h,ph,hx⟩ := ih (fun x => U x ∧ ¬ a ≤ x)
      (fun _ hx _ hy h => hab hx.1 hy.1 fun c hc => by
        obtain rfl|hc := Finset.mem_insert.mp hc
        · exact iff_of_false hx.2 hy.2
        exact h c hc)
    refine ⟨_,step a g h pg ph,fun x m => ?_⟩
    split
    · exact gx x ⟨m, ‹_›⟩
    exact hx x ⟨m, ‹_›⟩

lemma Tidy.generate {s} (hs : Tidy s) (p : Set ℝ → Prop)
    (full : p Set.univ) (zero : p ∅)
    (step : ∀ c, ∀ s t, p s → p t → p ((Ici c ∩ s) ∪ (Iio c ∩ t)))
    (B : ℝ) : ∃ t, p t ∧ ∀ x, |x| ≤ B → (x ∈ s ↔ x ∈ t) := by
  obtain ⟨g,pg,h⟩ := Stair.generate hs (fun f => p {x | f x}) (fun P => by
    by_cases e : P
    · simpa [e]
    simpa [e]) (fun c g h pg ph => by
      convert step c _ _ pg ph using 1
      ext x
      by_cases hc : c ≤ x <;> simp [hc, ←not_le]) B
  exact ⟨_,pg,fun x hx => iff_of_eq (h x hx)⟩

lemma Stair.image_finite {X : Type*} {f : ℝ → X} (h : Stair f)
    (B : ℝ) : (f '' {x | |x| ≤ B}).Finite := by
  obtain ⟨g,gf,hg⟩ := h.generate (fun g => (range g).Finite)
    (fun a => by simp)
    (fun _ g h hg hh => (hg.union hh).subset (by
      rintro _ ⟨x,rfl⟩
      dsimp only
      split
      · exact Or.inl (mem_range_self _)
      · exact Or.inr (mem_range_self _))) B
  apply gf.subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,(hg x hx).symm⟩

/-- A time grid. -/
@[ext] structure Ticks where
  o : ℝ
  h : ℝ
  pos : 0 < h

namespace Ticks

variable (g : Ticks) {x y : ℝ} {n : ℤ}

def bin (x : ℝ) : ℤ := ⌊(x - g.o) / g.h⌋
def atBin (n : ℤ) : ℝ := g.o + n * g.h
def round (x : ℝ) : ℝ := g.atBin (g.bin x)
def stripe : Set ℝ := {x | Odd (g.bin x)}

lemma mem_stripe : x ∈ g.stripe ↔ Odd (g.bin x) := Iff.rfl

lemma le_bin : n ≤ g.bin x ↔ g.atBin n ≤ x := by
  rw [bin, Int.le_floor, le_div_iff₀ g.pos, le_sub_iff_add_le', atBin]

lemma atBin_add_one (n : ℤ) : g.atBin (n+1) = g.atBin n + g.h := by
  simp [atBin, add_mul, add_assoc]

lemma bin_mono : Monotone g.bin :=
  fun _ _ h => g.le_bin.mpr ((g.le_bin.mp le_rfl).trans h)

lemma bin_eq : g.bin x = n ↔ g.atBin n ≤ x ∧ x < g.atBin n + g.h := by
  rw [← atBin_add_one, ← le_bin, ← not_le, ← le_bin]
  omega

lemma round_le (x) : g.round x ≤ x := g.le_bin.mp le_rfl

lemma lt_round_add (x) : x < g.round x + g.h := (g.bin_eq.mp rfl).2

lemma stair : Stair g.bin := by
  intro B
  refine ⟨(Finset.Icc (g.bin (-B)) (g.bin B)).image g.atBin,
    fun x hx y hy h => le_antisymm (g.le_bin.mpr ?_) (g.le_bin.mpr ?_)⟩
  · refine (h _ (Finset.mem_image_of_mem _ ?_)).mp (g.round_le x)
    exact Finset.mem_Icc.mpr ⟨g.bin_mono (abs_le.mp hx).1, g.bin_mono (abs_le.mp hx).2⟩
  · refine (h _ (Finset.mem_image_of_mem _ ?_)).mpr (g.round_le y)
    exact Finset.mem_Icc.mpr ⟨g.bin_mono (abs_le.mp hy).1, g.bin_mono (abs_le.mp hy).2⟩

lemma stair_round : Stair g.round := g.stair.then _
lemma tidy : Tidy g.stripe := g.stair.set _

def Clear (d x : ℝ) : Prop :=
  g.round x + d ≤ x ∧ x + d ≤ g.round x + g.h

lemma clear_mono {d d'} (h : d' ≤ d) (k : g.Clear d x) :
    g.Clear d' x :=
  ⟨(add_le_add_right h _).trans k.1,(add_le_add_right h _).trans k.2⟩

lemma clear_zero : g.Clear 0 x := by
  simpa [Clear] using And.intro (g.round_le x) (g.lt_round_add x).le


lemma bin_same {d} (k : g.Clear d x) (near : |y-x| < d) :
    g.bin y = g.bin x := by
  have := (abs_lt.mp near)
  unfold Clear round at k
  exact g.bin_eq.mpr ⟨by linarith, by linarith⟩

lemma bin_translation (x : ℝ) (n : ℤ) :
    g.bin (x + n * g.h) = g.bin x + n := by
  rw [g.bin_eq]
  have k := g.bin_eq (x:=x) |>.mp rfl
  unfold atBin at k ⊢
  rw [Int.cast_add, add_mul]
  exact ⟨by linarith, by linarith⟩

lemma stripe_near_right (h : g.o ≤ x) (h' : x < g.o + g.h) :
    x ∉ g.stripe := by
  have z : g.bin x = 0 := g.bin_eq.mpr (by simpa [atBin] using And.intro h h')
  simp [mem_stripe,z]

lemma stripe_near_left (h : g.o ≤ x + g.h) (h' : x < g.o) :
    x ∈ g.stripe := by
  have z : g.bin x = -1 := g.bin_eq.mpr (by
    simp [atBin]
    constructor <;> linarith)
  simp [mem_stripe,z]

/-- Grid at zero with the same mesh. -/
def atZero : Ticks := {g with o := 0}

/-- Correction in `{0,1}` for the floored difference. -/
def carry (x y : ℝ) : ℤ := g.bin x - g.atZero.bin y - g.bin (x-y)

lemma round_sub (x y : ℝ) :
    g.round (x - y) = g.round x - g.atZero.round y - g.carry x y * g.h := by
  simp [round, atBin, carry, atZero]
  ring

lemma carry_values (x y : ℝ) : g.carry x y = 0 ∨ g.carry x y = 1 := by
  have h := g.round_sub x y
  have hm := g.round_le x
  have hn := g.lt_round_add x
  have hy := g.atZero.round_le y
  have hz : y < _ + g.h := g.atZero.lt_round_add y
  have hp := g.round_le (x-y)
  have hq := g.lt_round_add (x-y)
  obtain ⟨_,_⟩ : -1 < g.carry x y ∧ g.carry x y < 2 := by
    constructor
    · have : ((-1:ℤ):ℝ) * g.h < g.carry x y * g.h := by push_cast; linarith
      exact_mod_cast (lt_of_mul_lt_mul_right this g.pos.le)
    · have : g.carry x y * g.h < ((2:ℤ):ℝ) * g.h := by push_cast; linarith
      exact_mod_cast (lt_of_mul_lt_mul_right this g.pos.le)
  omega

lemma carry_one_iff (x y : ℝ) :
    g.carry x y = 1 ↔
      (x∈g.stripe ↔ (y∈g.atZero.stripe ↔ x-y∈g.stripe)) := by
  have := g.carry_values x y
  unfold carry at *
  simp only [mem_stripe, Int.odd_iff]
  omega

/-- Mesh divided by 2^n. The stripe of g.dyadic (j+1) is bit j. -/
def dyadic (n : ℕ) : Ticks where
  o := g.o
  h := g.h / 2^n
  pos := div_pos g.pos (pow_pos (by norm_num) _)

lemma dyadic_zero : g.dyadic 0 = g := by ext <;> simp [dyadic]

lemma dyadic_succ (n : ℕ) :
    (g.dyadic n).h = 2 * (g.dyadic (n+1)).h := by
  simp [dyadic, pow_succ]
  rw [←div_div]
  ring

lemma bin_doubled (j : ℕ) (x : ℝ) :
    (g.dyadic (j+1)).bin x = 2 * (g.dyadic j).bin x ∨
    (g.dyadic (j+1)).bin x = 2 * (g.dyadic j).bin x + 1 := by
  let p := g.dyadic (j+1)
  let q := g.dyadic j
  let b := 2 * q.bin x
  have eq : p.atBin b = q.round x := by
    change g.o + _ * p.h = g.o + _ * (g.dyadic j).h
    rw [dyadic_succ g j]
    change g.o + ((2 * q.bin x : ℤ):ℝ) * p.h = g.o + _ * (2 * p.h)
    push_cast; ring
  change p.bin x = b ∨ p.bin x = b+1
  rcases lt_or_ge x (p.atBin b + p.h) with h|h
  · exact Or.inl (p.bin_eq.mpr ⟨eq ▸ q.round_le x, h⟩)
  · right; rw [p.bin_eq, atBin_add_one]
    have k : x < q.round x + (g.dyadic j).h := q.lt_round_add x
    rw [dyadic_succ g j] at k
    exact ⟨h, by rw [eq]; linarith⟩

open Classical

lemma round_dyadic (x) (j) :
    (g.dyadic (j+1)).round x =
      (g.dyadic j).round x +
        if x ∈ (g.dyadic (j+1)).stripe then (g.dyadic (j+1)).h else 0 := by
  simp only [round, atBin, mem_stripe, Int.odd_iff]
  rw [dyadic_succ g j]
  have : (g.dyadic j).o = (g.dyadic (j+1)).o := rfl
  rw [this]
  rcases g.bin_doubled j x with h|h <;> rw [h]
  · rw [_root_.ite_eq_right (by omega)]
    push_cast
    ring
  · rw [_root_.ite_eq_left (by omega)]
    push_cast
    ring

lemma bin_coarser {j k : ℕ} (h : j ≤ k)
    (eq : (g.dyadic k).bin x = (g.dyadic k).bin y) :
    (g.dyadic j).bin x = (g.dyadic j).bin y := by
  induction h with
  | refl => exact eq
  | @step k _ ih =>
    have xx := g.bin_doubled k x
    have := g.bin_doubled k y
    change (g.dyadic (k+1)).bin x = (g.dyadic (k+1)).bin y at eq
    exact ih (by omega)

lemma round_first (x : ℝ) (hx : x ∈ Ico g.o (g.o + g.h)) :
    g.round x = g.o := by
  have b : g.bin x = 0 := g.bin_eq.mpr (by simpa [atBin] using hx)
  simp [round,atBin,b]


lemma cap (H a : ℝ) (pos : 0 < H) :
    ∃ p : Ticks, p.h = min g.h H ∧ ∀ x ∈ Ico a (a+H), p.bin x = g.bin x := by
  rcases le_total g.h H with h|h
  · exact ⟨g,(min_eq_left h).symm,fun _ _ => rfl⟩
  let n := g.bin a
  let b := g.atBin (n+1)
  let c := min b (a+H)
  let p : Ticks := ⟨c-H-n*H,H,pos⟩
  refine ⟨p,(min_eq_right h).symm, ?_⟩
  have cut {t : Ticks} (tb : t.atBin n ≤ a)
      (ta : a < t.atBin (n+1)) (th : H ≤ t.h)
      {x} (hx : x ∈ Ico a (a+H)) :
      t.bin x = if x < t.atBin (n+1) then n else n+1 := by
    split
    · exact t.bin_eq.mpr ⟨le_trans tb hx.1, by rwa [←atBin_add_one]⟩
    · exact t.bin_eq.mpr ⟨le_of_not_gt ‹_›, hx.2.trans (add_lt_add_of_lt_of_le ta th)⟩
  have ba : a < g.atBin (n+1) := by
    rw [atBin_add_one]; exact g.lt_round_add _
  have ca : a < c := lt_min ba (by linarith)
  have eq : p.atBin (n+1) = c := by
    rw [atBin, Int.cast_add,Int.cast_one]
    dsimp only [p]
    ring
  have pb : p.atBin n ≤ a := by
    rw [atBin]; dsimp only [p]
    have : c ≤ a+H := min_le_right ..
    linarith
  intro x hx
  rw [cut pb (by rwa [eq]) le_rfl hx, cut (g.round_le _) ba h hx, eq]
  simp [c,b,hx.2]

lemma threshold (a B : ℝ) (h : 0 < B) :
    ∃ p : Ticks, p.h = B+B ∧
      ∀ x ∈ Ico (-B) B, x ∈ p.stripe ↔ x < a := by
  let g : Ticks := ⟨a,|a|+B+B, by linarith [abs_nonneg a]⟩
  obtain ⟨p,hp,e⟩ := g.cap (B+B) (-B) (by linarith)
  have : B+B ≤ g.h := by dsimp [g]; linarith [abs_nonneg a]
  refine ⟨p,hp.trans (min_eq_right this),fun x hx => ?_⟩
  rw [mem_stripe, e x (by simpa using hx), ←mem_stripe]
  obtain ⟨lo,hi⟩ := hx
  rcases lt_or_ge x a with k|k
  · exact iff_of_true (g.stripe_near_left (by dsimp [g]; linarith [le_abs_self a]) k) k
  exact iff_of_false (g.stripe_near_right k (by dsimp [g]; linarith [neg_le_abs a])) k.not_gt

end Ticks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
