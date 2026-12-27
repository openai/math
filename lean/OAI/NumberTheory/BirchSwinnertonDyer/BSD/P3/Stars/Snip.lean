module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thick
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Synchronous uniform cuts

Use smooth multipliers (a snip: two multipliers with separated
strict loci, each 1 wherever the other is <1). These cuts have
separation uniform *across* colours, and suffice for induction
on stars. Multiplication ensures compatibility with preexisting
cuts at the same leaf.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

omit [Group G]

open scoped ContDiff

/-- A smooth attenuation. -/
structure Veil where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  nonneg (t) : 0 ≤ f t
  le (t) : f t ≤ 1

namespace Veil
open Real

def ofFun (g : ℝ → ℝ) (h : ContDiff ℝ ∞ g) : Veil where
  f t := smoothTransition (g t)
  smooth := smoothTransition.contDiff.comp h
  nonneg _ := smoothTransition.nonneg _
  le _ := smoothTransition.le_one _

variable (a b : Veil)

def mul : Veil where
  f := a.f * b.f
  smooth := a.smooth.mul b.smooth
  nonneg _ := mul_nonneg (a.nonneg _) (b.nonneg _)
  le _ := (mul_le_of_le_one_right (a.nonneg _) (b.le _)).trans (a.le _)

def castOne (x : Window) : Window where
  toFun := a.f * x.toFun
  smooth' := a.smooth.mul x.smooth
  nonneg' _ := mul_nonneg (a.nonneg _) (x.nonneg _)
  compact' := x.compact.mul_left

def cast (x : G → Window) : G → Window := fun g => a.castOne (x g)

lemma cast_apply (x : G → Window) (g t) : a.cast x g t = a.f t * x g t := rfl

lemma cast_le (x : G → Window) : a.cast x ≤ x :=
  fun g _ => mul_le_of_le_one_left ((x g).nonneg _) (a.le _)

lemma good {x} {π : Palette G} (h : π.good x) : π.good (a.cast x) :=
  π.map h _

def star (A : Aster ι G) (i) := A.setWind i (a.cast (A.wind i))

lemma hab (hp : Habitat b' p) {A i} (ha : p A) (hi : A.Leaf i) : p (a.star A i) :=
  hp.down ha hi (a.good ((hp.valid _ ha).2 i)) (a.cast_le _)

end Veil

structure Snip where
  l : Veil
  r : Veil
  sep : ∃ d > (0:ℝ), ∀ t s, l.f t < 1 → r.f s < 1 → d ≤ |t - s|

/-- Strong cross-colour separation. -/
def BinaryCut.Uniform (c : BinaryCut ι G) : Prop :=
  ∃ d > (0:ℝ), ∀ t s g h, c.u g t < c.v g t → c.v h s < c.u h s → d ≤ |t - s|

namespace Snip

variable (a : Snip)

lemma one (t) : a.l.f t = 1 ∨ a.r.f t = 1 := by
  obtain e|x := (a.l.le t).eq_or_lt
  · exact .inl e
  obtain e|y := (a.r.le t).eq_or_lt
  · exact .inr e
  obtain ⟨d,h,k⟩ := a.sep
  exact (h.not_ge (by simpa using k t t x y)).elim


lemma sep_cast (x : G → Window) :
    ∃ d > (0:ℝ), ∀ t s g h, a.l.cast x g t < a.r.cast x g t →
      a.r.cast x h s < a.l.cast x h s → d ≤ |t - s| := by
  obtain ⟨d,h,k⟩ := a.sep
  refine ⟨d,h,fun t s g u ht hs => k t s ?_ ?_⟩
  · have y := ht.trans_le (a.r.cast_le _ g t)
    exact (a.l.le t).lt_of_ne (by intro e; simp [Veil.cast_apply, e] at y)
  · have y := hs.trans_le (a.l.cast_le _ u s)
    exact (a.r.le s).lt_of_ne (by intro e; simp [Veil.cast_apply, e] at y)

def m := a.l.mul a.r

def cut (A : Aster ι G) {i} (hi : A.Leaf i) : BinaryCut ι G where
  parent := A
  i := i
  leaf := hi
  u := a.l.cast (A.wind i)
  v := a.r.cast (A.wind i)
  both := a.m.cast (A.wind i)
  hi g t := by
    apply le_antisymm _ (max_le (a.l.cast_le _ g t) (a.r.cast_le _ g t))
    obtain e|e := a.one t
    · apply le_max_of_le_left
      rw [Veil.cast_apply, e, one_mul]
    · apply le_max_of_le_right
      rw [Veil.cast_apply, e, one_mul]
  lo g t := by
    obtain e|e := a.one t
    · simpa [Veil.cast_apply, m, Veil.mul, e] using a.r.cast_le (A.wind i) g t
    · simpa [Veil.cast_apply, m, Veil.mul, e] using a.l.cast_le (A.wind i) g t
  sep := by
    obtain ⟨_,h,k⟩ := a.sep_cast (A.wind i)
    exact ⟨_,h,fun _ _ _ => k _ _ _ _⟩

lemma uniform (A : Aster ι G) {i} (hi : A.Leaf i) : (a.cut A hi).Uniform :=
  a.sep_cast _

lemma within (hp : Habitat b p) {A i} (ha : p A) (hi : A.Leaf i) :
    (a.cut A hi).Within p :=
  ⟨ha,a.l.hab hp ha hi,a.r.hab hp ha hi,a.m.hab hp ha hi⟩

open Real

lemma at_point (x : ℝ) {d : ℝ} (pos : 0 < d) :
    ∃ v : Snip, (∀ t, x + d ≤ t → v.l.f t = 0) ∧ (∀ t, t ≤ x - d → v.r.f t = 0) := by
  let l := Veil.ofFun (fun t => 2*(x+d-t)/d)
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const d)
  let r := Veil.ofFun (fun t => 2*(t-(x-d))/d)
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const d)
  have sep t s (ht : l.f t < 1) (hs : r.f s < 1) : d ≤ |t - s| := by
    have a : 2*(x+d-t)/d < 1 := lt_of_not_ge (fun h => ht.ne (smoothTransition.one_of_one_le h))
    have b : 2*(s-(x-d))/d < 1 := lt_of_not_ge (fun h => hs.ne (smoothTransition.one_of_one_le h))
    rw [div_lt_iff₀ pos] at a b
    linarith [le_abs_self (t-s)]
  refine ⟨⟨l,r,d,pos,sep⟩, ?_, ?_⟩ <;>
    intro t h <;> exact smoothTransition.zero_of_nonpos ((div_le_iff₀ pos).mpr (by linarith))


/-- Width staircase. -/
def rung (d : ℝ) (n : ℕ) := d + n * (d/2)

lemma rung_zero (d : ℝ) : rung d 0 = d := by simp [rung]

lemma exists_rung {d : ℝ} (pos : 0 < d) (x : ℝ) : ∃ n, x ≤ rung d n := by
  obtain ⟨n,h⟩ := exists_nat_gt (x / (d/2))
  rw [div_lt_iff₀ (by positivity)] at h
  exact ⟨n, by unfold rung; linarith⟩

lemma halve {d : ℝ} (pos : 0 < d) {n : ℕ} {x y}
    (h : y - x < rung d (n+1)) :
    ∃ (v : Snip) (r s : ℝ), r - x < rung d n ∧ y - s < rung d n ∧
      (∀ t, r ≤ t → v.l.f t = 0) ∧ (∀ t, t ≤ s → v.r.f t = 0) := by
  obtain ⟨v,l,r⟩ := at_point ((x+y)/2) (by positivity : 0 < d/4)
  have k : 0 ≤ n * (d/2) := by positivity
  unfold rung at *
  push_cast at h
  exact ⟨v,_,_,by linarith,by linarith,l,r⟩


lemma bisect {A : Aster ι G} {i} (hi : A.Leaf i)
    {d : ℝ} (pos : 0 < d) {n : ℕ} (h : ShortWind (rung d (n+1)) (A.wind i)) :
    ∃ v : Snip, ShortWind (rung d n) (v.cut A hi).u ∧ ShortWind (rung d n) (v.cut A hi).v := by
  obtain ⟨x,y,s,k⟩ := h
  obtain ⟨v,r,t,s₁,s₂,h₁,h₂⟩ := halve pos s
  refine ⟨v,⟨x,r,s₁,?_⟩,t,y,s₂,?_⟩
  · intro g z hz
    refine ⟨(k g z (hz.trans_le ((v.cut A hi).u_le g z))).1, ?_⟩
    change 0 < v.l.f z * _ at hz
    exact le_of_not_gt fun h => by simp [h₁ z h.le] at hz
  · intro g z hz
    refine ⟨?_, (k g z (hz.trans_le ((v.cut A hi).v_le g z))).2⟩
    change 0 < v.r.f z * _ at hz
    exact le_of_not_gt fun h => by simp [h₂ z h.le] at hz

end Snip

namespace Habitat

/-- Induction step for one long leaf. -/
def Step (P : Subtype p → Prop) (i : ι) : Prop :=
  ∀ (A : Subtype p) (hi : A.val.Leaf i) (v : Snip) (h : (v.cut A.val hi).Within p),
    P ⟨_,h.left⟩ → P ⟨_,h.right⟩ → P ⟨_,h.meet⟩ → P A


open Snip

lemma one_leaf (hp : Habitat b p) {d : ℝ} (pos : 0 < d) (i)
    (P : Subtype p → Prop) (cut : Step P i)
    (base : ∀ A, (A.val.Leaf i → ShortWind d (A.val.wind i)) → P A) :
    ∀ A, P A := by
  suffices ∀ n, ∀ A, ShortWind (rung d n) (A.val.wind i) → P A by
    intro A
    obtain ⟨x,k⟩ := b.palette.exists_short ((hp.valid _ A.property).2 i)
    obtain ⟨n,t⟩ := exists_rung pos x
    exact this n A (k.mono t)
  intro n
  induction n with
  | zero =>
    intro A s
    rw [rung_zero] at s
    exact base A (fun _ => s)
  | succ n ih =>
    intro A s
    by_cases hi : A.val.Leaf i
    · obtain ⟨v,l,r⟩ := bisect hi pos s
      have m := l.of_le (v.cut A.val hi).both_u
      refine cut A hi v (v.within hp A.property hi) (ih _ ?_) (ih _ ?_) (ih _ ?_)
      · change ShortWind _ ((A.val.setWind i _).wind i)
        simpa
      · change ShortWind _ ((A.val.setWind i _).wind i)
        simpa
      · change ShortWind _ ((A.val.setWind i _).wind i)
        simpa
    · exact base A (fun h => (hi h).elim)

end Habitat

/-- Only windows in `s` are allowed to be long. -/
def Slack (d : ℝ) (s : Finset ι) (A : Aster ι G) : Prop :=
  ∀ i, A.Leaf i → i ∉ s → ShortWind d (A.wind i)


namespace Slack
variable {s : Finset ι} {d : ℝ} {A B : Aster ι G}

lemma trim (h : Slack d s A) (k : Trim A B) : Slack d s B :=
  fun i hi n =>
    let l := (k.leaf _).mpr hi
    (h i l n).of_le (k.wind i l)

lemma short (v : b.Valid A) (h : Slack d ∅ A) : b.Short d A :=
  ⟨v, fun i hi => h i hi (Finset.notMem_empty _)⟩

lemma all (d : ℝ) (A : Aster ι G) : Slack d A.face A :=
  fun _ hi n => (n hi.1).elim

lemma reduce [DecidableEq ι] {i} (h : Slack d (insert i s) A)
    (k : A.Leaf i → ShortWind d (A.wind i)) : Slack d s A := by
  intro j hj n
  obtain rfl|e := eq_or_ne j i
  · exact k hj
  exact h j hj (by simp [e,n])

end Slack

namespace BinaryCut
variable (c : BinaryCut ι G)

lemma trimLeft : Trim c.parent c.left := .setWind c.u_le
lemma trimRight : Trim c.parent c.right := .setWind c.v_le
lemma trimMeet : Trim c.parent c.meet := .setWind (c.both_u.trans c.u_le)

end BinaryCut


lemma Habitat.snip (hp : Habitat b p) {d : ℝ} (pos : 0 < d)
    (P : Subtype p → Prop) (short : ∀ A, b.Short d A.val → P A)
    (cut : ∀ i, Step P i) : ∀ A, P A := by
  classical
  suffices ∀ s, ∀ A, Slack d s A.val → P A from fun A => this _ A (.all _ _)
  intro s
  induction s using Finset.induction with
  | empty => exact fun A h => short A (h.short (hp.valid _ A.property))
  | @insert i s _ ih =>
    refine hp.one_leaf pos i _ ?_ (fun A k h => ih A (h.reduce k))
    intro A hi v a l r m h
    let c := v.cut A.val hi
    exact cut i A hi v a (l (h.trim c.trimLeft)) (r (h.trim c.trimRight))
      (m (h.trim c.trimMeet))

lemma Habitat.uniform (hp : Habitat b p) {d : ℝ} (pos : 0 < d)
    (P : Subtype p → Prop) (short : ∀ A, b.Short d A.val → P A)
    (cut : ∀ c : BinaryCut ι G, ∀ h : c.Within p, c.Uniform →
      P ⟨_,h.left⟩ → P ⟨_,h.right⟩ → P ⟨_,h.meet⟩ → P ⟨_,h.parent⟩) :
    ∀ A, P A :=
  hp.snip pos P short (fun _ _ hi v h => cut _ h (v.uniform _ hi))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
