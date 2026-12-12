module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AffinePeriodChartPair
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ProductSpecials
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PeriodTile

/-!
# Positive powers and tile
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG Period.AffineSystem DegreeEstimates

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AffinePeriodChart
variable {s : System} {i : FI}

abbrev Vec (i : FI) (n) := keys i n → ℂ

def tape : (i → ℂ) → Vec i 1 := fun x t => x t.2
lemma qmorph_tape : QMorph (tape (i := i)) :=
  qmorph_pi_iff.mpr fun _ => qmorph_apply _

def tap {n} (t : Fin n) (x : Vec i n) : Vec i 1 := fun a => x (t,a.2)

lemma tap_one (x : Vec i 1) (t) : tap t x = x :=
  funext fun _ => congrArg x (Prod.ext (Subsingleton.elim ..) rfl)

/-- Given an index-set split, the projections of the pieces. -/
lemma all_tap {m} {B : Type} (f : B → Vec i (m+1))
    (P : (B → Vec i 1) → Prop) :
    (∀ t, P (tap t ∘ f)) ↔
      (∀ t, P (tap t ∘ cutL (unzip i m 1) ∘ f)) ∧ P (cutR (unzip i m 1) ∘ f) := by
  rw [← (finSumFinEquiv (m := m) (n := 1)).forall_congr_right,Sum.forall]

  refine and_congr Iff.rfl ?_
  change (∀ b, P (tap b ∘ cutR (unzip i m 1) ∘ f)) ↔ _
  simp [Function.comp_def,tap_one]

variable (l : AffinePeriodChart s (keys i 1))

def row : (n : ℕ) → AffinePeriodChart s (keys i (n+1))
  | 0 => l
  | n+1 => (row n).pair l (unzip i (n+1) 1)

lemma base_row (n) (x) :
    x ∈ (l.row n).base ↔ ∀ t, tap t x ∈ l.base := by
  induction n with
  | zero => simp [row,tap_one]
  | succ n ih =>
    rw [row,mem_pair,ih]
    exact (all_tap (fun _ : Unit => x) (fun f => f () ∈ l.base)).symm

lemma pipe_row {j} (b : AffinePeriodChart s j) (n) (f) :
    Pipe b (l.row n) f ↔ ∀ t, Pipe b l (tap t ∘ f) := by
  induction n with
  | zero => simp [row,Function.comp_def,tap_one]
  | succ n ih =>
    rw [row,pipe_pair,ih]
    exact (all_tap f (Pipe b l)).symm

@[implicit_reducible]
def tile : Tile where
  I := i
  M := tape ⁻¹' l.base
  special
    | 0 => fun W => W = univ
    | n+1 => (l.row n).Special

lemma base_tile (n) : l.tile.base (n+1) = (l.row n).base :=
  ext fun x => (l.base_row n x).symm

lemma reindex_pipe {m n} (f : Fin (m+1) → Fin (n+1)) :
    Pipe (l.row n) (l.row m) (l.tile.reindex f) := by
  rw [pipe_row]
  intro t
  exact (l.pipe_row ..).mp (Pipe.ident (l.row n)) (f t)

private lemma base_zero : l.tile.base 0 = univ :=
  eq_univ_of_forall (fun _ a => Fin.elim0 a)

private lemma full_zero {A : Set (l.tile.Pow 0)} (n : A.Nonempty) : A = univ :=
  let ⟨x,h⟩ := n
  eq_univ_of_forall fun y => (show x = y from funext fun a => Fin.elim0 a.1) ▸ h

private lemma least_zero {A : Set (l.tile.Pow 0)} (a : ZI A) :
    IsLeast {W | l.tile.special 0 W ∧ zcl A ⊆ W} (l.tile.scl A) := by
  refine ⟨⟨?_,zcl_subset_specialClosure _⟩,fun _ k => specialClosure_min_zcl _ k.1 k.2⟩
  exact l.full_zero (a.nonempty.mono (subset_specialClosure _))

lemma spec : l.tile.Spec where
  closedM := l.zc.preimage qmorph_tape.morph
  definedM := l.special_base.defined.preimage qmorph_tape
  sub := @fun
    | 0, _, _ => by rw [base_zero]; exact subset_univ _
    | _+1, _, h => by rw [base_tile]; exact Special.sub h
  closed := @fun
    | 0, _, rfl => zc_univ
    | _+1, _, h => Special.zc h
  irr := @fun
    | 0, _, rfl => by rw [← l.full_zero (singleton_nonempty 0)]; exact zi_singleton
    | _+1, _, h => Special.zi h
  defined := @fun
    | 0, _, rfl => defined_univ
    | _+1, _, h => Special.defined h
  dense := @fun
    | 0, _, rfl => l.full_zero ⟨0,subset_zcl ⟨trivial,l.full_zero (singleton_nonempty _)⟩⟩
    | _+1, _, h => Special.dense h
  countable := @fun
    | 0 => countable_singleton _
    | n+1 => (l.row n).countable_special
  least := @fun
    | 0, _, h, _ => l.least_zero h
    | n+1, _, h, k => (l.row n).least h (by rwa [← base_tile])
  gain := @fun
    | _, 0, f, A, B, _, a, b, h, _ => by
      rw [l.full_zero (a.nonempty.image (l.tile.reindex f)),
        l.full_zero (b.nonempty.image (l.tile.reindex f)), sub_self]
      exact sub_nonneg.mpr (Int.ofNat_le.mpr (amplitude_mono _ h))
    | 0, _+1, f, _, _, _, _, _, _, _ => Fin.elim0 (f 0)
    | _+1, _+1, f, _, _, _, a, b, h, k =>
      (l.reindex_pipe f).gain a b h (by rwa [← base_tile])

def portal : ProductReduction l.p l.tile where
  M := l.M
  nonempty := l.nonempty
  spec := l.spec
  j := l.j
  e := l.e
  closed := l.closed
  emb := l.emb
  mem x := by rw [l.base_tile 0]; exact ⟨x,rfl⟩
  cm := l.cm
  amp h := (l.closure h).2.2

lemma ships {P : Tile → Prop} (t : P l.tile) : Ships s P l.p.m := ⟨_,_,_,rfl,_,t,⟨l.portal⟩⟩
