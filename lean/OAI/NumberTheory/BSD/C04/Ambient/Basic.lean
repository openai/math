module

public import OAI.NumberTheory.BSD.C05.Flags.More
public import OAI.NumberTheory.HeckeWeil.AR.WithTop

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C04

universe u v

variable {V : Type*} {L : Type*} [RankLat L]

/-- Laws of the directed gap of reductions. E.g., `g d x y = 0` says the
reduction of `x` through duration `d` is contained in that of `y`. Duration
is clipped at zero. -/
structure IsLocalGap (g : ℝ → L → L → ℝ) : Prop where
  nonneg (d x y) : 0 ≤ g d x y
  le_gap (d x y) : g d x y ≤ max d 0 * gap x y
  sub_rev (d x y) : g d x y - g d y x = max d 0 * (len x - len y)
  triangle (d x y z) : g d x z ≤ g d x y + g d y z
  mono_d {d d'} : d ≤ d' → ∀ x y, g d x y ≤ g d' x y
  sub_d {d d'} : d ≤ d' → ∀ x y, g d' x y - g d x y ≤ (max d' 0 - max d 0) * gap x y

/-- Limit ambient, with numerical local data for each sector of interest. -/
structure Ambient (V : Type v) where
  L : Type u
  [lat : RankLat L]
  ht : L → WithTop ℝ
  ht_nonneg (x) : 0 ≤ ht x
  ht_submod (x y) : ht (x ⊓ y) + ht (x ⊔ y) ≤ ht x + ht y
  ht_lsc : LowerSemicontinuous ht
  ht_bot : ht ⊥ = 0
  ht_top : ht ⊤ = 0
  localGap : V → ℝ → L → L → ℝ
  isLocalGap (v) : IsLocalGap (localGap v)

attribute [instance] Ambient.lat

namespace Ambient

variable (A : Ambient V)

/-- Overlap of reductions through (positive part of) duration `d`, **not**
multiplied by sector weight. -/
def overlap (v : V) (d : ℝ) (x y : A.L) : ℝ :=
  max d 0 * len x - A.localGap v d x y

/-- Local inclusion test for a profile flag: each strict positive level
at its own duration, modulo (i.e., joined with) `x`. -/
def IncludesOver (v : V) (x : A.L) (f : F A.L) (z : A.L) : Prop :=
  ∀ d, 0 < d → A.localGap v d (scut f d ⊔ x) z = 0

/-- Disjoint at every positive duration modulo `x`, used when `x ≤ y`, `x ≤ z`. -/
def DisjointOver (v : V) (x y z : A.L) : Prop :=
  ∀ d, 0 < d → A.overlap v d y z = d * len x

/-- Quotient by a cost-zero cut. -/
abbrev above (x : A.L) (h : A.ht x = 0) : Ambient V where
  L := Set.Ici x
  ht y := A.ht y
  ht_nonneg y := A.ht_nonneg y
  ht_submod y z := A.ht_submod y z
  ht_lsc := A.ht_lsc.comp continuous_subtype_val
  ht_bot := h
  ht_top := A.ht_top
  localGap v d y z := A.localGap v d y z
  isLocalGap v := {
    nonneg := fun d y z => (A.isLocalGap v).nonneg d y z
    le_gap := fun d y z => by rw [gap_Ici]; exact (A.isLocalGap v).le_gap d y z
    sub_rev := fun d y z => by
      rw [len_Ici, len_Ici, sub_sub_sub_cancel_right]
      exact (A.isLocalGap v).sub_rev d y z
    triangle := fun d y z w => (A.isLocalGap v).triangle d y z w
    mono_d := fun hd y z => (A.isLocalGap v).mono_d hd y z
    sub_d := fun hd y z => by rw [gap_Ici]; exact (A.isLocalGap v).sub_d hd y z
  }

lemma above_overlap (x : A.L) (h : A.ht x = 0) (v d) (y z : Set.Ici x) :
    (A.above x h).overlap v d y z = A.overlap v d y z - max d 0 * len x := by
  change max d 0 * len y - A.localGap v d y z = _
  rw [len_Ici, mul_sub, sub_right_comm]
  rfl

end Ambient

/-- Specified flags (and hence specified cuts, via strict levels). -/
@[ext] structure SpecSet (L : Type*) [RankLat L] where
  flag : F L → Prop
  capped {f} : flag f → Capped f
  flag_zero : flag 0
  flag_shift {f} : flag f → ∀ t, flag (shift f t)
  flag_dil {f} : flag f → ∀ t, flag (dil t f)
  flag_sup {f g} : flag f → flag g → flag (f ⊔ g)

def SpecSet.cut (S : SpecSet L) (x : L) : Prop :=
  ∃ f, S.flag f ∧ scut f 0 = x

/-- A match pairs specified flags with flags on the second ambient. -/
structure FlagMatch (L : Type*) (L' : Type*) [RankLat L] [RankLat L'] (S : SpecSet L) where
  Rel : F L → F L' → Prop
  specified (f) : S.flag f ↔ ∃ f', Rel f f'
  rel_zero : Rel 0 0
  rel_shift {f f'} : Rel f f' → ∀ t, Rel (shift f t) (shift f' t)
  rel_dil {f f'} : Rel f f' → ∀ t, Rel (dil t f) (dil t f')
  rel_sup {f f' g g'} : Rel f f' → Rel g g' → Rel (f ⊔ g) (f' ⊔ g')
  len_scut_eq {f f'} : Rel f f' → ∀ d, len (scut f' d) = len (scut f d)

namespace FlagMatch

variable {L' : Type*} [RankLat L'] {S : SpecSet L} (m : FlagMatch L L' S)

def Cut (x : L) (x' : L') : Prop :=
  ∃ f f', m.Rel f f' ∧ scut f 0 = x ∧ scut f' 0 = x'

open scoped Classical in
/-- Matched flag (zero if not specified). -/
def flag (f : F L) : F L' :=
  if h : ∃ f', m.Rel f f' then h.choose else 0

open scoped Classical in
/-- Matched cut (bottom if not specified). -/
def cut (x : L) : L' :=
  if h : ∃ x', m.Cut x x' then h.choose else ⊥

end FlagMatch

/-- A match between two ambients. The local conditions are a separate
predicate `LocalMatch`. -/
structure Match (A : Ambient V) (B : Ambient V) (S : SpecSet A.L) extends FlagMatch A.L B.L S where
  ht_eq {x x'} : toFlagMatch.Cut x x' → B.ht x' = A.ht x

/-- Local tests preserved by a match in a given sector. -/
structure LocalMatch {A : Ambient V} {B : Ambient V} {S : SpecSet A.L}
    (m : Match A B S) (v : V) : Prop where
  includesOver {x x' f f' z z'} :
    m.Cut x x' → m.Rel f f' → m.Cut z z' → x ≤ z → A.ht z ≠ ⊤ →
    A.IncludesOver v x f z → B.IncludesOver v x' f' z'
  disjointOver {x x' y y' z z'} :
    m.Cut x x' → m.Cut y y' → m.Cut z z' → x ≤ y → x ≤ z → A.ht x ≠ ⊤ → A.ht z ≠ ⊤ →
    A.DisjointOver v x y z → B.DisjointOver v x' y' z'

section

variable {L' : Type*} [RankLat L'] {c : ℝ} {p : L → L'} (hp : Push c p)
  (hs : ∀ y z, p (y ⊔ z) = p y ⊔ p z)

include hp hs in
lemma _root_.OAI.NumberTheory.ShaFiniteness.Push.pushF_sup_of_sup (f g) :
    pushF p (f ⊔ g) = pushF p f ⊔ pushF p g := by
  apply cut_ext
  intro t
  rw [hp.cut_pushF, cut_sup, hs, cut_sup, hp.cut_pushF, hp.cut_pushF]

/-- Pushforward of the specified set under a sup-preserving map. -/
def SpecSet.map (S : SpecSet L) (hp : Push c p)
    (hs : ∀ y z, p (y ⊔ z) = p y ⊔ p z) : SpecSet L' where
  flag g := ∃ f, S.flag f ∧ pushF p f = g
  capped := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, b, hl, hr⟩ := S.capped hf
    exact ⟨a, b, (hp.pushF_anchor a).ge.trans (hp.pushF_mono hl),
      (hp.pushF_mono hr).trans_eq (hp.pushF_anchor b)⟩
  flag_zero := ⟨_, S.flag_zero, hp.pushF_zero⟩
  flag_shift := by
    rintro _ ⟨_, hf, rfl⟩ t
    exact ⟨_, S.flag_shift hf t, hp.pushF_shift ..⟩
  flag_dil := by
    rintro _ ⟨_, hf, rfl⟩ t
    exact ⟨_, S.flag_dil hf t, hp.pushF_dil ..⟩
  flag_sup := by
    rintro _ _ ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩
    exact ⟨_, S.flag_sup hf hg, hp.pushF_sup_of_sup hs ..⟩

end

/-- Projection to the quotient. -/
def toAbove (x y : L) : Set.Ici x := ⟨y ⊔ x, le_sup_right⟩

lemma push_toAbove (x : L) : Push 1 (toAbove x) where
  nonneg := zero_le_one
  bot := Subtype.ext (bot_sup_eq x)
  top := Subtype.ext (top_sup_eq x)
  gap_le y z := by rw [gap_Ici, one_mul]; exact gap_sup_right_le ..

lemma toAbove_sup (x y z : L) : toAbove x (y ⊔ z) = toAbove x y ⊔ toAbove x z :=
  Subtype.ext (sup_sup_distrib_right ..)

/-- Specified flags projected to a quotient. -/
def SpecSet.above (S : SpecSet L) (x : L) : SpecSet (Set.Ici x) :=
  S.map (push_toAbove x) (toAbove_sup x)

end OAI.NumberTheory.BSD.C04
