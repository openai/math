module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Prices
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Jump

/-!
# Critical twists and rectangular bounds

A chart describes a rectangular twist: shifts bounded at scale W,
infinitesimal off T, zero at y (critical input for the jump).
We will also require batch flatness at some uses; separate file.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {I : Batch}

open HB

structure Chart (p : Panel G) (y : ℕ) (T : Finset ℕ) (W : HB I)
    (d : HD I G) : Prop where
  min : 1 ≤ W
  unary : d.2 = 0
  raw (i) : |(p.bed I).shift d i| ≪ₙ W
  tiny {i} : i ∉ T → |(p.bed I).shift d i| ≪ₚ 1
  blank : (p.bed I).shift d y = 0

variable {p : Panel G} {x y : ℕ} {T : Finset ℕ} {d d' : HD I G} {W : HB I}
local notation "t" => p.bed I

theorem bed_nn (ok : p.OK) (i : ℕ) : 0 ≤ (t).b i :=
  nonneg_const (ok i).le

theorem bed_small (p : Panel G) (i : ℕ) : (p.bed I).b i ≪ₙ 1 :=
  const_nano_one _

theorem bed_solid (ok : p.OK) (i : ℕ) : 1 ≪ₙ (t).b i := by
  rw [← map_one (HB.const I)]
  exact nano_const _ (ok i)

namespace Chart

theorem add (a : Chart p y T W d) (b : Chart p y T W d') :
    Chart p y T W (d+d') where
  min := a.min
  unary := by simp [a.unary,b.unary]
  raw i := by simpa using (a.raw i).add_abs (b.raw i)
  tiny h := by simpa using (a.tiny h).add_abs (b.tiny h)
  blank := by simp [a.blank,b.blank]

theorem neg (a : Chart p y T W d) :
    Chart p y T W (-d) where
  min := a.min
  unary := by simp [a.unary]
  raw i := by simpa using a.raw i
  tiny h := by simpa using a.tiny h
  blank := by simp [a.blank]

theorem sub (a : Chart p y T W d) (b : Chart p y T W d') :
    Chart p y T W (d-d') := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem bound (a : Chart p y T W d) (ok : p.OK) (i) : |(t).w d i| ≪ₙ W := by
  refine Nano.add_abs ?_ (a.raw i)
  rw [abs_of_nonneg (bed_nn ok i)]
  exact (bed_small p i).mono_right a.min

theorem width (a : Chart p y T W d) : (t).w d y = (t).b y := by
  rw [Bed.w, a.blank, add_zero]

theorem solid (a : Chart p y T W d) (ok : p.OK) {i} (h : i ∉ T) :
    1 ≪ₙ (t).w d i := by
  have neg := ((a.tiny h).neg.trans_nano (bed_solid ok i)).substantial
  rw [sub_neg_eq_add] at neg
  exact (bed_solid ok i).trans neg

theorem axis {q : HP I G} (ne : x ≠ y) (min : 1 ≤ W)
    (h : |q.width| ≪ₙ W) (k : x ∉ T → |q.width| ≪ₚ 1) :
    Chart p y T W (mark x q) where
  min := min
  unary := rfl
  raw i := by
    by_cases eq : x = i
    · rw [Bed.shift_mark, eq, Finsupp.single_eq_same]; exact h
    · simpa [eq] using Nano.of_nonpos le_rfl h.nonneg
  tiny {i} out := by
    by_cases eq : x = i
    · subst i
      rw [Bed.shift_mark, Finsupp.single_eq_same]; exact k out
    · simp [eq]; exact Pico.of_nonpos le_rfl zero_le_one
  blank := by simp [ne]

theorem pike_axis (S : Finset (Place ℚ)) {r : HB I} (ne : x ≠ y)
    (min : 1 ≤ W) (h : |r| ≪ₙ W) (k : x ∉ T → |r| ≪ₚ 1) :
    Chart p y T W (pike S x r) := by
  have b : |(S.card : HB I)| ≪ₙ 1 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact nano_nat _
  apply axis ne min
  · simpa using b.mul_abs h
  · intro out
    simpa using b.mul_abs_pico (k out)

theorem pike_in (S : Finset (Place ℚ)) {r : HB I} (ne : x ≠ y) (mem : x ∈ T)
    (min : 1 ≤ W) (h : |r| ≪ₙ W) :
    Chart p y T W (pike S x r) :=
  pike_axis S ne min h (fun o => (o mem).elim)

theorem pike_tiny (S : Finset (Place ℚ)) {r : HB I} (ne : x ≠ y)
    (min : 1 ≤ W) (h : |r| ≪ₚ 1) :
    Chart p y T W (pike S x r) :=
  pike_axis S ne min (h.nano.mono_right min) (fun _ => h)

end Chart

/-- Two distinct fixed places for the critical cut-and-pull. -/
def v₀ := (exists_pair_ne (Place ℚ)).choose
def v₁ := (exists_pair_ne (Place ℚ)).choose_spec.choose

def leap (p : Panel G) (y : ℕ) : Jump (HD I G) :=
  ⟨pike {v₀} y ((p.bed I).b y), pike {v₁} y ((p.bed I).b y)⟩

abbrev night (p : Panel G) (y : ℕ) : HD I G := (leap p y).price

theorem tall (ok : p.OK) (y : ℕ) : (leap p y).Tall (t) y ((t).b y) := by
  refine ⟨_,_,rfl,rfl,?_,by simp [Panel.bed],by simp [Panel.bed]⟩
  have ne : v₀ ≠ v₁ := (exists_pair_ne (Place ℚ)).choose_spec.choose_spec
  have nn : 0 ≤ (t).b y := bed_nn ok y
  simpa [HP.stamp] using HP.tag_inf_stamp (K := G) (fun _ _ => v₀) {v₁}
    (Filter.Eventually.of_forall fun _ _ => by simpa) nn nn

theorem Chart.bij {R : Type} [Ring R] [Fabric.ForestTheorem]
    (a : Chart p y T W d) (ok : p.OK) {F : Fabric R (HD I G)} (l : F.Loom (t) (hRoad I G))
    {K} (tree : LoomTree (hRoad I G) T K) (out : y ∉ T)
    (i : ℤ) :
    Path.Bij ((leap p y).lift F K i) d (d + night p y) :=
  (tall ok y).bij tree l l.bounds out rfl a.unary a.width
    (fun _ h _ => (a.solid ok h).nonneg) rfl i

theorem night_unary (p : Panel G) (y : ℕ) : (night p y : HD I G).2 = 0 := by
  simp [night, leap, Jump.price, pike]

theorem night_off {i} (h : i ≠ y) :
    (t).w (d + night p y) i = (t).w d i := by
  simp [night, leap, Jump.price, pike, Bed.w_add, h.symm]

theorem Chart.cool (a : Chart p y T W d) :
    (t).w (d + night p y) y = -(t).b y := by
  rw [Bed.w_add, a.width]
  simp [night, leap, Jump.price, pike, Panel.bed]

theorem Chart.cool_bound (a : Chart p y T W d) (ok : p.OK) (i) :
    |(t).w (d + night p y) i| ≪ₙ W := by
  by_cases h : i = y
  · rw [h,a.cool,abs_neg,← a.width]
    exact a.bound ok y
  rw [night_off h]
  exact a.bound ok i

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
