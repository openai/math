module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Red
import OAI.NumberTheory.Langlands.PrimeBasic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Off-pitch disjointness at any fixed duration and sufficiently large width. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand

variable {L : ℝ}

/-- Bands disjoint modulo any multiple of the pitch fit disjointly in one pitch,
after shifting the second band. -/
lemma shift_off {I J : FBand L} {s : ℝ} (pos : 0 < s)
    (off : ∀ j : ℤ, Disjoint (I.shift (j*s)).region J.region) :
    ∃ j : ℤ, I.hi ≤ (J.shift (j*s)).lo ∧ (J.shift (j*s)).hi ≤ I.lo + s := by
  obtain ⟨j,m⟩ := (existsUnique_add_zsmul_mem_Ioc pos J.hi I.lo).exists
  rw [zsmul_eq_mul] at m
  refine ⟨j, ?_, m.2⟩
  change I.hi ≤ J.lo + ↑j * s
  have d := (disjoint_region_iff ..).mp (off (-j))
  change I.hi + ↑(-j) * s ≤ _ ∨ J.hi ≤ I.lo + ↑(-j) * s at d
  rw [Int.cast_neg] at d
  rcases d with d|d <;> linarith [m.1]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

open Filter

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L} (ht : t.Valid)
  [LengthComplete R.G]

include ht

private lemma period_sup {p} (hp : p ∈ t.uses) (B C : Box L)
    (ord : B.band.hi ≤ C.band.lo) (fit : C.band.hi ≤ B.band.lo + logPrime p)
    (a b) :
    ∀ᶠ w in atTop, (t.evR p B w a b).ker ⊔ (t.evR p C w a b).ker = ⊤ := by
  let f : Profile Unit := B.profile
  let g : Profile Unit := C.profile
  have d : Disjoint f g :=
    Box.disjoint_profile _ _ ((FBand.disjoint_region_iff ..).mpr (Or.inl ord))
  let c := max B.age C.age
  have hc : 0 ≤ c := B.pos.le.trans (le_max_left ..)
  have slab : f ⊔ g ≤ Profile.slab B.band.lo C.band.hi c :=
    sup_le (slab_mono le_rfl (ord.trans C.band.lt.le) (le_max_left ..) B.pos.le)
      (slab_mono (B.band.lt.le.trans ord) le_rfl (le_max_right ..) C.pos.le)
  filter_upwards [eventually_ge_atTop (c * logPrime p)] with w wide
  have hw := (mul_nonneg hc (logPrime_pos _).le).trans wide
  have v := ht.trivial_at Unit hp (fun _ => 1)
  rw [← v.actual_profile hw, ← v.actual_profile hw]
  rw [← (v.actual_laws hw ..).inf_of_rank
    (v.actual_rank_slab (sub_le_iff_le_add'.mpr fit) hc wide slab a b),
    show f ⊓ g = 0 from d.eq_bot]
  exact (v.actual_laws hw ..).zero

omit ht [LengthComplete R.G] in
private lemma thick (p : Nat.Primes) (j : ℤ) (C : Box L) (d : ℝ) :
    ∃ D : Box L, D.band = C.band.shift (j * logPrime p) ∧
      ∀ {a b}, a ≤ b → b-a ≤ d → Cross p (-j) D C a b := by
  let J := C.band.shift (j * logPrime p)
  let r := logPrime p * min J.lower C.band.lower
  have rp : 0 < r := mul_pos (logPrime_pos _) (lt_min J.lower_pos C.band.lower_pos)
  obtain ⟨x,hx⟩ := exists_gt (max (d/r) 0)
  have xp := (le_max_right ..).trans_lt hx
  refine ⟨⟨J,C.age + x, add_pos C.pos xp⟩,rfl,?_⟩
  intro a b le bd
  refine ⟨?_, lt_add_of_pos_right _ xp, le, bd.trans ?_⟩
  · change _ = J.shift _
    simp [J, ← FBand.shift_add]
  · rw [crossDepth,mul_assoc]
    change d ≤ (C.age + x - C.age) * r
    rw [add_sub_cancel_left]
    exact (div_le_iff₀ rp).mp ((le_max_left ..).trans hx.le)

lemma off_ker {p} (hp : p ∈ t.uses) (B C : Box L)
    (off : ∀ j : ℤ, Disjoint (B.band.shift (j * logPrime p)).region C.band.region)
    {a b} (hab : a ≤ b) :
    ∀ᶠ w in atTop, (t.evR p B w a b).ker ⊔ (t.evR p C w a b).ker = ⊤ := by
  obtain ⟨j,ord,fit⟩ := FBand.shift_off (logPrime_pos p) off
  obtain ⟨D,e,cross⟩ := thick p j C (b-a)
  rw [← e] at ord fit
  filter_upwards [eventually_ge_atTop 0, ht.period_sup hp B D ord fit a b] with w hw h
  refine top_unique (h.ge.trans (sup_le_sup le_rfl ?_))
  unfold Tape.evR
  rw [← ht.ev_cross hp (cross hab le_rfl) hw,Mor.ker_seq, ← Mor.pull_bot]
  exact Mor.pull_mono _ bot_le

lemma off_sp {p} (hp : p ∈ t.uses) (B C : Box L)
    (off : ∀ j : ℤ, Disjoint (B.band.shift (j * logPrime p)).region C.band.region)
    {a b} (hab : a ≤ b) :
    ∀ᶠ w in atTop,
      P.sp p a b (t.T w) (t.evG B w).ker ⊔ P.sp p a b (t.T w) (t.evG C w).ker = ⊤ := by
  have ev (E : Box L) : ∀ᶠ w in atTop,
      P.sp p a b (t.T w) (t.evG E w).ker = (t.evR p E w a b).ker := by
    filter_upwards [eventually_ge_atTop (E.age * logPrime p)] with w hw
    have h := ht.places.sp_pull hp (A := t.T w) (B := t.S E w)
      (t.ev E w) (ht.evR_epic hp hw a b) ⊥
    rw [ht.places.sp_bot hp,Mor.pull_bot,Mor.pull_bot] at h
    exact h
  filter_upwards [ev B, ev C, ht.off_ker hp B C off hab] with w h k d
  rwa [h,k]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
