module

public import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Venue
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.RectTask

/-! # Masks at finite mesh

Assume suitable auxiliary cells and an absorbing isomorphism.
Amplify the center tape by the product of the auxiliaries, impose
diagonals to the cells of a portion, and transport to the center.
Here we show the basic properties, and distribute portion constraints
across cells in preparation for the star comparison.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}
variable [W.Core] {R : Rotor W G} {T : Kernel W G} {n : ℕ}

/-- Data to make masks on center tape `T`, at mesh level `n`. -/
structure Reel (R : Rotor W G) (T : Kernel W G) (n : ℕ) where
  center : T.Normal R
  tape : Spot n → Kernel W G
  profile : Spot n → Profile G
  normal (i : Spot n) : (tape i).Normal R
  apart : Pairwise fun i j => (tape i).obj.Apart (tape j).obj
  separated : T.obj.Apart (Finset.univ.ten fun i => (tape i).obj)
  basic : (T.amplify (Finset.univ.ten fun i => (tape i).obj)).Basic
  absorb : TapeIso (T.amplify (Finset.univ.ten fun i => (tape i).obj)) T
  lsc (i : Spot n) : (profile i).Lsc
  cell (z : Z G) (i : Spot n) :
    SoftHard.Cell z.R (step n) (tape i).obj ((tape i).ker ((profile i).rt z))

namespace Reel
variable (a : Reel R T n)

def tile (i : Spot n) : W.C.Ob := (a.tape i).obj

/-- Product of the auxiliaries. -/
def obj : W.C.Ob := Finset.univ.ten a.tile

def rest (i : Spot n) : W.C.Ob := SoftHard.rest a.tile i

/-- Amplified center. -/
abbrev thick : Kernel W G := T.amplify a.obj

def iso : TapeIso a.thick T := a.absorb

omit [W.Core] in lemma thick_basic : a.thick.Basic := a.basic

omit [W.Core] in lemma sep : T.obj.Apart a.obj := a.separated

/-- Edge diagonal on the amplified center. -/
def edge (i : Spot n) : W.G.Cut :=
  T.diag (a.tape i) (a.profile i) * host (a.rest i)

/-- Mask at a portion, on the amplified center. -/
def piece (l r : ℝ) : W.G.Cut :=
  meets (host a.thick.obj)
    fun i : {i : Spot n // pos i ∈ Set.Ico l r} => a.edge i

/-- Mask on T. -/
def mask (l r : ℝ) : W.G.Cut := a.iso.f.map (a.piece l r)

/-- Opposite cut for an auxiliary edge. -/
def kernel (z : Z G) (i : Spot n) : W.G.Cut := (a.tape i).ker ((a.profile i).rt z)

/-- Its cylinder on the auxiliary product. -/
def slab (z : Z G) (i : Spot n) : W.G.Cut := a.kernel z i * host (a.rest i)

lemma gen_sep : (W.η.ob T.obj).Apart (W.η.ob a.obj) :=
  W.η.apart_ob (by wt) (by wt) a.sep

lemma thick_obj : a.thick.obj = T.obj * a.obj :=
  a.sep.symm.commute.eq

lemma neutral : W.Neutral a.obj :=
  W.neutral_ten (fun i _ => (a.normal i).neutral)

lemma neutral_rest (i) : W.Neutral (a.rest i) :=
  W.neutral_ten (fun j _ => (a.normal j).neutral)

lemma peel (i) : a.obj = (a.tape i).obj * a.rest i := by
  have hs : insert i (Finset.univ.filter (· ≠ i)) = Finset.univ := by
    ext j
    simp [em]
  unfold obj
  rw [← hs, Finset.ten_insert (by simp)]
  · unfold rest SoftHard.rest
    congr 2
    ext j
    simp
  exact fun _ _ _ _ h => (a.apart h).commute

lemma slab_le (z i) : a.slab z i ≤ host a.obj := by
  rw [a.peel i, host_mul]
  exact mul_le_mul' ((a.normal i).ker_le _) le_rfl

lemma edge_le [C08.AlgebraTheory] (i) : a.edge i ≤ host a.thick.obj := by
  rw [a.thick_obj, a.peel i, ← mul_assoc, host_mul]
  exact mul_le_mul' ((a.center.diag (a.normal i).toBasic).diag_le _) le_rfl

lemma piece_le (l r) : a.piece l r ≤ host a.thick.obj :=
  meets_le_self ..

lemma mask_anti {l r l' r'} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
    a.mask l r ≤ a.mask l' r' := by
  unfold mask
  apply Arr.map_mono
  unfold piece
  rw [le_meets_iff]
  refine ⟨meets_le_self .., fun i => ?_⟩
  exact meets_le (host a.thick.obj)
    (fun j : {j : Spot n // pos j ∈ Set.Ico l r} => a.edge j) ⟨i.val, h i.2⟩

lemma clear_mask [C08.RectangleTheory] [W.Scaled] [R.Law] [R.HasTapes] (l r) :
    W.Clear T.obj (a.mask l r) := by
  refine Coh.Clear.map ?_ a.iso.integral a.center.neutral
  refine a.thick_basic.neutral.clear_full.meets fun i => ?_
  rw [a.thick_obj, a.peel i, ← mul_assoc]
  exact (a.center.clear_diag (a.normal i).toInput _).mul
    (a.neutral_rest i).clear_full

variable [C08.AlgebraTheory] {B : W.C.Ob}

lemma cyl_piece {C : W.G.Cut} (hc : C ≤ host B) (l r) :
    W.cyl a.thick.obj B (a.piece l r) C =
      meets (host a.thick.obj * host B)
        (fun i : {i : Spot n // pos i ∈ Set.Ico l r} =>
          W.cyl a.thick.obj B (a.edge i) C) := by
  unfold Coh.cyl piece host
  rw [cross_meets_left le_rfl _ hc, cross_full_left _ hc, full_mul]
  exact fun i => a.edge_le i

variable {C : J → W.G.Cut}

/-- Portion constraints across cells. -/
lemma distribute (p : Portions J) {U : W.G.Cut}
    (hu : U ≤ host a.thick.obj * host B) (hc : ∀ j, C j ≤ host B) :
    meets U (fun j => W.cyl a.thick.obj B (a.piece (p.l j) (p.r j)) (C j)) =
      meets U (fun i => W.cyl a.thick.obj B (a.edge i) (p.targets n B C i)) := by
  apply eq_of_forall_le_iff
  intro Y
  rw [le_meets_iff, le_meets_iff]
  unfold Portions.targets
  refine and_congr_right fun h => ⟨fun d i => ?_, fun d j => ?_⟩
  · by_cases e : ∃ j, pos i ∈ p.part j
    · obtain ⟨j, hj⟩ := e
      rw [p.spread_mem _ _ hj]
      have dj := d j
      rw [a.cyl_piece (hc j), le_meets_iff] at dj
      exact dj.2 ⟨i, hj⟩
    · rw [p.spread_out _ _ (not_exists.mp e), Coh.cyl, cross_full_right (a.edge_le _),
        full_mul]
      exact h.trans hu
  · rw [a.cyl_piece (hc j), le_meets_iff]
    refine ⟨h.trans hu, ?_⟩
    rintro ⟨i, hi⟩
    have di := d i
    rw [p.spread_mem _ _ (j := j) hi] at di
    exact di

variable [L.Ready] [Finite I] (v : Venue L I)

/-- Amplified trial in grouped form, with an arbitrary target per cell. -/
def augmented (M : W.G.Cut) (E : Spot n → W.G.Cut) : W.G.Cut :=
  meets (meets (host a.thick.obj * M) (v.beam a.thick))
    (fun i => W.cyl a.thick.obj v.obj (a.edge i) (E i))

lemma len_play (p : Portions J) {M : W.G.Cut} (hm : M ≤ host v.obj)
    (hc : ∀ j, C j ≤ host v.obj) :
    len (v.play T (fun j => a.mask (p.l j) (p.r j)) M C) =
      len (a.augmented v M (p.targets n v.obj C)) := by
  rw [show (fun j => a.mask (p.l j) (p.r j)) =
      (fun j => a.iso.f.map (a.piece (p.l j) (p.r j))) from rfl,
    ← v.len_play a.thick_basic a.center.toBasic a.iso
      (K := fun j => a.piece (p.l j) (p.r j)) (fun _ => a.piece_le ..) hm hc,
    v.play_meets a.thick_basic _ hm]
  exact congrArg len (a.distribute p ((meets_le_self ..).trans (mul_le_mul' le_rfl hm)) hc)

lemma beam_thick (i) :
    v.beam a.thick i = host a.obj * v.beam T i := by
  unfold Venue.beam thick
  rw [((a.center.diag (v.c.basic i)).amplify), mul_assoc]

end Reel
end OAI.NumberTheory.BSD.RADCOM.C09.Masks
