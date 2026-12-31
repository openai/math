module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Plot
public import Mathlib.Algebra.DualNumber
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyRel

/-!
# Series algebra

Functoriality, filtrations, diagonal changes and finiteness.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows

set_option autoImplicit false

open ER

variable {R S X : Type*}

@[simp] theorem coef_atPt (i : Tone) (x : X) (f : Rows (X → R)) :
    coef i (atPt x f) = coef i f x := rfl

theorem coef_mul_of_vanish {f : Rows R} {i : Tone} [CommRing R]
    (hf : ∀ j : Tone, j.tick < i.tick → coef j f = 0)
    (g : Rows R) :
    coef i (f*g) = coef i f * coef 0 g := by
  rw [coef_mul, Finset.sum_eq_single_of_mem (i, 0) (by simp)]
  rintro ⟨j, k⟩ hm hn
  have hk : k ≠ 0 := by
    rintro rfl
    simp only [Tone.mem_splits, Tone.mix_zero_right] at hm
    exact hn (hm ▸ rfl)
  rw [hf j ((Tone.mem_splits.mp hm).lt_left hk), zero_mul]

section Functor
variable [CommRing R] [CommRing S]

/-- Apply a ring hom coefficientwise. -/
def mapHom (F : R →+* S) : Rows R →+* Rows S where
  toFun := map F
  map_zero' := by ext; simp
  map_one' := by ext; simp [coef_one, apply_ite F]
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp [coef_mul]

theorem mapHom_apply (F : R →+* S) (f : Rows R) :
    mapHom F f = map F f := rfl

@[simp] theorem map_C (F : R →+* S) (a : R) :
    map F (C a) = C (F a) := by ext; simp [apply_ite F]

def atPtHom (x : X) : Rows (X → R) →+* Rows R :=
  mapHom (Pi.evalRingHom _ x)

theorem atPtHom_apply (x : X) (f : Rows (X → R)) :
    atPtHom x f = atPt x f := rfl

@[simp] theorem atPt_C (x : X) (f : X → R) :
    atPt x (C f) = C (f x) := by ext; simp [ite_apply]

@[simp] theorem coef_mapHom (i : Tone) (F : R →+* S) (f : Rows R) :
    coef i (mapHom F f) = F (coef i f) := rfl

@[simp] theorem coef_atPtHom (i : Tone) (x : X) (f : Rows (X → R)) :
    coef i (atPtHom x f) = coef i f x := rfl

@[simp] theorem atPt_mul (x : X) (f g : Rows (X → R)) :
    atPt x (f*g) = atPt x f * atPt x g := map_mul (atPtHom x) f g

@[simp] theorem coef_mul_zero (f g : Rows R) :
    coef 0 (f*g) = coef 0 f * coef 0 g :=
  coef_mul_of_vanish (fun _ h => (h.not_ge (Tick.zero_le _)).elim) _

/-- Constant coefficient. -/
def constantCoeff : Rows R →+* R where
  toFun := coef 0
  map_zero' := rfl
  map_one' := by simp [coef_one]
  map_add' _ _ := rfl
  map_mul' := coef_mul_zero

@[simp] theorem constantCoeff_apply (f : Rows R) : constantCoeff f = coef 0 f := rfl

end Functor

section Reality
variable [CommRing R] [StarRing R]

/-- Conjugation, swapping opposite tones. -/
def dagger : Rows R →+* Rows R where
  toFun f := ⟨fun i => star (coef i.opp f)⟩
  map_zero' := Rows.ext fun _ => star_zero _
  map_one' := by
    ext i
    have : i.opp = 0 ↔ i = 0 :=
      ⟨fun h => congrArg Tone.opp h, by rintro rfl; rfl⟩
    simp only [coef_mk, coef_one, this, apply_ite star, star_one, star_zero]
  map_add' _ _ := Rows.ext fun _ => star_add _ _
  map_mul' f g := by
    ext i
    simp only [coef_mk, coef_mul, star_sum, star_mul']
    exact Finset.sum_bij'
      (fun p _ => (p.1.opp, p.2.opp)) (fun p _ => (p.1.opp, p.2.opp))
      (fun _ h => Tone.mem_splits.mpr (Tone.mem_splits.mp h).opp)
      (fun _ h => Tone.mem_splits.mpr (Tone.mem_splits.mp h).opp)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem coef_dagger (i : Tone) (f : Rows R) :
    coef i (dagger f) = star (coef i.opp f) := rfl

@[simp] theorem dagger_dagger (f : Rows R) : dagger (dagger f) = f :=
  Rows.ext fun i => star_star (coef i f)

theorem reality_iff {f : Rows R} : Reality f ↔ dagger f = f := by
  refine ⟨fun h => Rows.ext fun i => ?_, fun h i => ?_⟩
  · rw [coef_dagger, h, star_star]
  · exact (congrArg (coef i.opp) h).symm

end Reality

/-! ### Truncation and congruence -/

variable {f g f' g' : Rows R} {t z : Tick}

@[simp] theorem coef_trunc [Zero R] (i : Tone) (t : Tick) (f : Rows R) :
    coef i (trunc t f) = if i.tick ≤ t then coef i f else 0 := rfl

theorem through_trunc [Zero R] (t : Tick) (f : Rows R) :
    EqThrough t (trunc t f) f :=
  fun _ hi => ite_eq_left hi

theorem trunc_eq_trunc [Zero R] :
    trunc t f = trunc t g ↔ EqThrough t f g := by
  refine ⟨fun h i hi => ?_, fun h => Rows.ext fun i => ?_⟩
  · rw [← through_trunc _ f i hi, ← through_trunc _ g i hi, h]
  · simp only [coef_trunc]; split; exact h i ‹_›; rfl

theorem EqThrough.before (h : EqThrough t f g) : EqBefore t f g :=
  fun i hi => h i hi.le

theorem EqBefore.through (h : EqBefore t f g) (hz : z < t) :
    EqThrough z f g := fun i hi => h i (hi.trans_lt hz)

theorem coef_mul_congr [CommRing R] (i : Tone)
    (hf : EqThrough i.tick f f') (hg : EqThrough i.tick g g') :
    coef i (f*g) = coef i (f'*g') := by
  simp only [coef_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have m := Tone.mem_splits.mp hp
  rw [hf p.1 m.le_left, hg p.2 m.le_right]

namespace EqThrough

theorem refl (t : Tick) (f : Rows R) : EqThrough t f f := fun _ _ => rfl

theorem symm (h : EqThrough t f g) : EqThrough t g f := fun i hi => (h i hi).symm

theorem trans (h : EqThrough t f g) (k : EqThrough t g g') :
    EqThrough t f g' := fun i hi => (h i hi).trans (k i hi)

theorem mono (h : EqThrough t f g) (hz : z ≤ t) : EqThrough z f g :=
  fun i hi => h i (hi.trans hz)

theorem add [AddCommGroup R] (h : EqThrough t f f') (k : EqThrough t g g') :
    EqThrough t (f+g) (f'+g') :=
  fun i hi => congrArg₂ (· + ·) (h i hi) (k i hi)

variable [CommRing R]

theorem mul (h : EqThrough t f f') (k : EqThrough t g g') :
    EqThrough t (f*g) (f'*g') :=
  fun i hi => coef_mul_congr i (h.mono hi) (k.mono hi)

/-- Congruence as a poly relation. -/
def poly [Algebra ℚ R] (t : Tick) : PolyRel Unit (Rows R) (Rows R) where
  rel _ x y := EqThrough t (x ()) y
  zero _ := refl _ _
  rat _ := refl _ _
  add := add
  mul := mul

end EqThrough

namespace EqBefore

theorem refl (t : Tick) (f : Rows R) : EqBefore t f f := fun _ _ => rfl

theorem symm (h : EqBefore t f g) : EqBefore t g f := fun i hi => (h i hi).symm

theorem trans (h : EqBefore t f g) (k : EqBefore t g g') :
    EqBefore t f g' := fun i hi => (h i hi).trans (k i hi)

theorem mono (h : EqBefore t f g) (hz : z ≤ t) : EqBefore z f g :=
  fun i hi => h i (hi.trans_le hz)

theorem add [AddCommGroup R] (h : EqBefore t f f') (k : EqBefore t g g') :
    EqBefore t (f+g) (f'+g') :=
  fun i hi => congrArg₂ (· + ·) (h i hi) (k i hi)

variable [CommRing R]

theorem mul (h : EqBefore t f f') (k : EqBefore t g g') :
    EqBefore t (f*g) (f'*g') :=
  fun i hi => coef_mul_congr i (h.through hi) (k.through hi)

/-- Congruence as a poly relation. -/
def poly [Algebra ℚ R] (t : Tick) : PolyRel Unit (Rows R) (Rows R) where
  rel _ x y := EqBefore t (x ()) y
  zero _ := refl _ _
  rat _ := refl _ _
  add := add
  mul := mul

end EqBefore

/-! ### The diagonal law

Two series agree strictly before the current tick. At a tone of that tick,
the change to any polynomial expression is given by its linearization at
the base (tone zero). Formulated as a PolyRel from pairs to dual numbers.
-/

section Diagonal
variable {i : Tone}

/-- Step change at one tone: `f` new, `g` old. -/
structure Step [AddCommGroup R] (i : Tone) (f g : Rows R) (a b : R) : Prop where
  before : EqBefore i.tick f g
  base : coef 0 f = a
  delta : coef i f - coef i g = b

variable [CommRing R]

namespace Step
variable {a b c d : R}

theorem old_base (h : Step i f f' a b) (hi : i ≠ 0) : coef 0 f' = a := by
  have hz : (0 : Tone).tick < i.tick :=
    (Tick.zero_le i.tick).lt_of_ne (Ne.symm (mt Tone.tick_eq_zero.mp hi))
  exact (h.before 0 hz).symm.trans h.base

theorem C (a : R) : Step i (Rows.C a) (Rows.C a) a 0 :=
  ⟨.refl _ _, by simp, sub_self _⟩

theorem add (h : Step i f f' a b) (k : Step i g g' c d) :
    Step i (f+g) (f'+g') (a+c) (b+d) :=
  ⟨h.before.add k.before, by simp [h.base, k.base],
    by rw [coef_add, coef_add, add_sub_add_comm, h.delta, k.delta]⟩

theorem mul (hi : i ≠ 0) (h : Step i f f' a b) (k : Step i g g' c d) :
    Step i (f*g) (f'*g') (a*c) (a*d+b*c) := by
  refine ⟨h.before.mul k.before, by simp [h.base, k.base], ?_⟩
  rw [← coef_sub, show f*g - f'*g' = (g-g')*f + (f-f')*g' by ring,
    coef_add, coef_mul_of_vanish (f := g-g'), coef_mul_of_vanish (f := f-f')]
  · rw [coef_sub, coef_sub, h.delta, k.delta, h.base, k.old_base hi, mul_comm d a]
  · exact fun j hj => sub_eq_zero.mpr (h.before j hj)
  · exact fun j hj => sub_eq_zero.mpr (k.before j hj)

open DualNumber

/-- Series step relation. True = new, false = old. -/
def poly [Algebra ℚ R] (hi : i ≠ 0) : PolyRel Bool (Rows R) R[ε] where
  rel _ x y := Step i (x true) (x false) y.fst y.snd
  zero _ := ⟨.refl _ _, rfl, sub_self _⟩
  rat q := C (algebraMap ℚ R q)
  add := add
  mul := mul hi

end Step

end Diagonal

/-! ### Monomials, finite series -/

section OneAt
variable [CommRing R] {i j k : Tone}

open Classical in
theorem coef_oneAt_mul_oneAt (i j k : Tone) (a b : R) :
    coef k (oneAt i a * oneAt j b) = if Tone.Mix i j k then a*b else 0 := by
  classical
  rw [coef_mul]
  simp only [coef_oneAt, ite_mul, zero_mul]
  simp only [mul_ite, mul_zero]
  have h (p : Tone × Tone) :
      (if p.1 = i then (if p.2 = j then a*b else 0) else 0) =
      if p = (i, j) then a*b else 0 := by
    simp [← ite_and, Prod.ext_iff]
  simp only [h, Finset.sum_ite_eq', Tone.mem_splits]

theorem oneAt_mul (h : Tone.Mix i j k) (a b : R) :
    oneAt i a * oneAt j b = oneAt k (a*b) := by
  ext t; rw [coef_oneAt_mul_oneAt, coef_oneAt]
  have : Tone.Mix i j t ↔ t = k :=
    ⟨fun m => m.joint_eq.symm.trans h.joint_eq, fun e => e.symm ▸ h⟩
  simp [this]

theorem oneAt_mul_eq_zero (hi : i.δ = true) (hj : j.δ = true) (a b : R) :
    oneAt i a * oneAt j b = 0 := by
  ext t
  have hm : ¬ Tone.Mix i j t := by
    intro h
    have := h.d
    rw [hi, hj] at this
    cases h : t.δ <;> simp [h] at this
  rw [coef_oneAt_mul_oneAt, ite_eq_right hm, coef_zero]

end OneAt

/-- Series supported through order N. -/
def DegreeLE [Zero R] (f : Rows R) (N : ℕ) : Prop :=
  ∀ i : Tone, N < i.n → coef i f = 0

variable {m n : ℕ}

namespace DegreeLE

theorem mono [Zero R] (hf : DegreeLE f m) (h : m ≤ n) :
    DegreeLE f n := fun i hi => hf i (h.trans_lt hi)

theorem finite [Zero R] (hf : DegreeLE f n) : Finite f :=
  (Tone.through n).finite_toSet.subset fun i hi =>
    Tone.mem_through.mpr (le_of_not_gt (fun h => hi (hf i h)))

theorem trunc [Zero R] (t : Tick) (f : Rows R) : DegreeLE (Rows.trunc t f) t.n :=
  fun _ hi => ite_eq_right fun h => hi.not_ge (Tick.le_iff.mp h).1

theorem oneAt [Zero R] (i : Tone) (a : R) :
    DegreeLE (Rows.oneAt i a) i.n :=
  fun _ hi => ite_eq_right (by rintro rfl; exact hi.false)

theorem zero [AddCommGroup R] (n : ℕ) : DegreeLE (0 : Rows R) n := fun _ _ => rfl

theorem add [AddCommGroup R] (hf : DegreeLE f n) (hg : DegreeLE g n) :
    DegreeLE (f+g) n :=
  fun i hi => by simp [hf i hi, hg i hi]

variable [CommRing R]

theorem C (a : R) : DegreeLE (Rows.C a) 0 := oneAt 0 a

theorem mul (hf : DegreeLE f m) (hg : DegreeLE g n) :
    DegreeLE (f*g) (m+n) := by
  intro i hi
  rw [coef_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have := (Tone.mem_splits.mp hp).n
  by_cases h : m < p.1.n
  · simp [hf _ h]
  · simp [hg p.2 (by omega)]

end DegreeLE

namespace Finite

theorem finite_support [Zero R] (h : Finite f) :
    (Function.support f.data).Finite := h

theorem degreeLE [Zero R] (h : Finite f) : ∃ n, DegreeLE f n :=
  ⟨h.finite_support.toFinset.sup Tone.n, fun i hi => by
    by_contra hc
    exact hi.not_ge (Finset.le_sup (f := Tone.n)
      (h.finite_support.mem_toFinset.mpr hc))⟩

theorem of_support [Zero R] (s : Finset Tone) (hs : ∀ i ∉ s, coef i f = 0) :
    Finite f :=
  s.finite_toSet.subset fun i hi => by
    by_contra hn; exact hi (hs i hn)

theorem of_imp [Zero R] [Zero S] (hf : Finite f) {g : Rows S}
    (h : ∀ i, coef i f = 0 → coef i g = 0) : Finite g :=
  hf.finite_support.subset fun i => mt (h i)

theorem map [Zero R] [Zero S] (hf : Finite f) (F : R → S) (hF : F 0 = 0) :
    Finite (Rows.map F f) :=
  hf.of_imp fun i hi => by simp [hi, hF]

theorem atPt [Zero R] {f : Rows (X → R)} (hf : Finite f) (x : X) :
    Finite (Rows.atPt x f) :=
  hf.map (· x) rfl

theorem trunc [Zero R] (t : Tick) (f : Rows R) :
    Finite (Rows.trunc t f) := (DegreeLE.trunc t f).finite

theorem oneAt [Zero R] (i : Tone) (a : R) : Finite (Rows.oneAt i a) :=
  (DegreeLE.oneAt i a).finite

section Add
variable [AddCommGroup R]

theorem zero : Finite (0 : Rows R) := (DegreeLE.zero 0).finite

theorem add (hf : Finite f) (hg : Finite g) : Finite (f+g) := by
  obtain ⟨m, hm⟩ := hf.degreeLE
  obtain ⟨n, hn⟩ := hg.degreeLE
  exact ((hm.mono (le_max_left m n)).add (hn.mono (le_max_right m n))).finite

theorem neg (hf : Finite f) : Finite (-f) :=
  hf.of_imp fun i hi => by simp [hi]

theorem sub (hf : Finite f) (hg : Finite g) : Finite (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem angDer [Module ℂ R] (hf : Finite f) : Finite (Rows.angDer f) :=
  hf.of_imp fun i hi => by simp [hi]

end Add

variable [CommRing R]

theorem C (a : R) : Finite (Rows.C a) := oneAt ..

theorem mul (hf : Finite f) (hg : Finite g) : Finite (f*g) := by
  obtain ⟨_, hm⟩ := hf.degreeLE
  obtain ⟨_, hn⟩ := hg.degreeLE
  exact (hm.mul hn).finite

/-- Finiteness as right predicate (ignores left family). Use e.g.
`Empty` indexing, same ring on left. -/
def poly [Algebra ℚ R] [CommRing S] [Algebra ℚ S] :
    PolyRel X S (Rows R) where
  rel _ _ y := Finite y
  zero _ := zero
  rat _ := C _
  add := add
  mul := mul

end Finite

theorem eq_sum_oneAt [AddCommGroup R]
    (s : Finset Tone) (h : ∀ i ∉ s, coef i f = 0) :
    f = ∑ i ∈ s, oneAt i (coef i f) := by
  ext i
  simp only [coef_sum, coef_oneAt, Finset.sum_ite_eq]
  split
  · rfl
  · exact h _ ‹_›

/-- Additive induction within the finite series. -/
theorem Finite.induction [AddCommGroup R] (hf : Finite f)
    (P : Rows R → Prop) (oneAt : ∀ i a, P (Rows.oneAt i a))
    (add : ∀ f g, Finite f → Finite g → P f → P g → P (f+g)) :
    P f := by
  obtain ⟨n, hn⟩ := hf.degreeLE
  suffices Finite f ∧ P f from this.2
  rw [eq_sum_oneAt (Tone.through n) (fun i hi => hn i (by simpa using hi))]
  refine Finset.sum_induction_nonempty _ (fun g => Finite g ∧ P g) ?_ ⟨0, by simp⟩
    (fun _ _ => ⟨.oneAt .., oneAt ..⟩)
  rintro f g ⟨hf, h⟩ ⟨hg, k⟩
  exact ⟨hf.add hg, add _ _ hf hg h k⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows
