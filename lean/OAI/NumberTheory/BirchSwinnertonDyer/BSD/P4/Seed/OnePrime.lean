module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Request
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Tidy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Family

/-!
# The local seed problem and the flag
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open P2 Log BSD.Bound _root_.CategoryTheory CategoryTheory Category Limits Preadditive

variable (R : Realization) [R.World] {β B : ℝ}

namespace Request

variable (r : Request β B) (m : BSD.Shape)

/-- Return from the prefix. -/
abbrev inHead : R.archL r.x m r.lo r.mass ⟶ r.arch R m :=
  R.cropL r.x m r.lo r.mass r.lo r.hi

/-- Project to the tail. -/
abbrev outTail : r.arch R m ⟶ R.archL r.x m r.cut r.hi :=
  R.cropL r.x m r.lo r.hi r.cut r.hi

open Set

@[reassoc] lemma in_head (h : 0 ≤ β) :
    r.inHead R m ≫ r.head R m = 𝟙 _ :=
  (R.cropL_comp (inter_subset_left.trans (Ico_subset_Ico le_rfl
    ((r.mass_le h).trans r.detect)))).trans R.cropL_id

@[reassoc] lemma tail_out (h : 0 ≤ β) :
    r.tail R m ≫ r.outTail R m = 𝟙 _ :=
  (R.cropL_comp (inter_subset_left.trans (Ico_subset_Ico
    ((r.le_mass h).trans (r.mass_le h)) le_rfl))).trans R.cropL_id

@[reassoc] lemma tail_head (h : 0 ≤ β) :
    r.tail R m ≫ r.head R m = 0 := by
  unfold tail head
  rw [R.cropL_comp (inter_subset_left.trans
    (Ico_subset_Ico ((r.le_mass h).trans (r.mass_le h)) le_rfl))]
  exact R.cropL_zero (Set.disjoint_left.mpr fun _ hx hy =>
    not_lt_of_ge ((r.mass_le h).trans hx.1) hy.2)

def flag : Flag (End (r.arch R m)) :=
  ⟨r.head R m ≫ r.inHead R m, r.outTail R m ≫ r.tail R m⟩

lemma flag_start (h : 0 ≤ β) :
    (r.flag R m).Holds (r.flag R m).k 1 := by
  constructor
  · rw [mul_one, flag, End.mul_def]
    rw [assoc, in_head_assoc _ _ _ h]
  · rw [flag, End.mul_def, assoc, tail_head_assoc _ _ _ h, zero_comp, comp_zero]

lemma flag_make (a : ℕ) (f : r.arch R m ⟶ r.arch R m)
    (hl : f ≫ r.head R m = a • r.head R m) (hr : r.tail R m ≫ f = 0) :
    (r.flag R m).Holds f (a • 1) := by
  constructor
  · suffices f ≫ r.head R m ≫ r.inHead R m =
      (a • 𝟙 _) ≫ r.head R m ≫ r.inHead R m from this
    rw [← assoc, hl, nsmul_comp, nsmul_comp, id_comp]
  · change (r.outTail R m ≫ r.tail R m) ≫ f = 0
    rw [assoc, hr, comp_zero]

lemma flag_iff (h : 0 ≤ β) (f : r.arch R m ⟶ r.arch R m) :
    (r.flag R m).Holds f 1 ↔
      f ≫ r.head R m = r.head R m ∧ r.tail R m ≫ f = 0 := by
  constructor
  · intro a
    have hl := a.head
    rw [mul_one] at hl
    have hl' : f ≫ r.head R m ≫ r.inHead R m = r.head R m ≫ r.inHead R m := hl
    have hr' : (r.outTail R m ≫ r.tail R m) ≫ f = 0 := a.tail
    constructor
    · have e := congrArg (· ≫ r.head R m) hl'
      simpa only [assoc, r.in_head R m h, comp_id] using e
    · have e := congrArg (r.tail R m ≫ ·) hr'
      simpa only [assoc, r.tail_out_assoc R m h, comp_zero] using e
  · rintro ⟨l,t⟩
    simpa only [one_smul] using r.flag_make R m 1 f (by simpa) t

lemma span {I : Type} {u s t : I → ℝ}
    (hs : Moderate u s) (ht : Moderate u t) :
    ScaledModerate u 0 (fun i => (t i - s i)⁺) :=
  ((ht.sub hs).max (Moderate.const _ 0)).scaled _

/-- Tidy family indexed on requests. -/
abbrev Nice {X Y : Request β B → Raw R.A} (f : ∀ i, X i ⟶ Y i) :=
  R.plot.Tidy (.basic key) (live R) f

lemma nice_crop {s t s' t' : Request β B → ℝ}
    (hs : Moderate key s) (ht : Moderate key t)
    (hs' : Moderate key s') (ht' : Moderate key t') :
    Nice R (fun r => R.cropL r.x m (s r) (t r) (s' r) (t' r)) :=
  ⟨R.good_cropL _ (Budget.room _ m) (span hs ht) (span hs' ht'),
    fun _ => R.cropL_over (Set.mem_insert ..)⟩

lemma nice_id : Nice R (fun r : Request β B => 𝟙 (r.arch R m)) :=
  ⟨R.good_archL _ (Budget.room _ m) (span exp_lo.moderate exp_hi.moderate),
    fun _ => R.archL_over (Set.mem_insert ..)⟩

lemma nice_head : Nice R (fun r : Request β B => r.head R m) :=
  nice_crop R m exp_lo.moderate exp_hi.moderate exp_lo.moderate exp_mass.moderate

lemma nice_tail : Nice R (fun r : Request β B => r.tail R m) :=
  nice_crop R m exp_cut.moderate exp_hi.moderate exp_lo.moderate exp_hi.moderate

lemma nice_inHead : Nice R (fun r : Request β B => r.inHead R m) :=
  nice_crop R m exp_lo.moderate exp_mass.moderate exp_lo.moderate exp_hi.moderate

lemma nice_outTail : Nice R (fun r : Request β B => r.outTail R m) :=
  nice_crop R m exp_lo.moderate exp_hi.moderate exp_cut.moderate exp_hi.moderate

end Request

/-- Solution of a sequence of requests, interpolating at a single prime. -/
structure Patch (P : Primary) (p : Nat.Primes) (β B : ℝ) where
  map (r : Request β B) (n : ℕ) : r.arch R P.obj.ι ⟶ r.arch R P.obj.ι
  tidy : R.plot.Tidy (.basic (rampFn Request.key)) (fun t => t.1.live R)
    (fun t => map t.1 t.2)
  pre (r) (n) : map r n ≫ r.head R _ = r.head R _
  tail (r : Request β B) (n) : r.tail R _ ≫ map r n = 0
  proj (r : Request β B) (n m) (le : m ≤ n) :
    Projects (r.V R P p m) ((R.eye p m).map (map r n))

def Interpolates (P : Primary) : Prop :=
  ∀ p, ∃ w, ∀ β : ℝ, w ≤ β → ∀ B, Nonempty (Patch R P p β B)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
