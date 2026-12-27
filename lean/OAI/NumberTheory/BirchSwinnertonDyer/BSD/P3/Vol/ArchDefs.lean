module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Archimedean matrix categories: bounds and precision

`Arch W I` bundles parameters used to control matrices over the Archimedean
coefficient ring `End W`, in a family indexed by `I`.

* `S`: support subring, default unrestricted.
* `u` and (optionally) `T`: for sizes and operator weights.
* `strict`: by default do not quotient; set this to `false` to work modulo
  a precision (`prec`).

See `Arch.ctrl`, `Arch.Cat`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log CategoryTheory

variable {C : Type*} [Category C] [Preadditive C]

structure Arch (W : C) (I : Type*) where
  u : I → ℝ
  S : I → Subring (End W) := fun _ => ⊤
  T : I → ℝ := fun _ => 0
  prec : I → ℝ := fun _ => 0
  strict : Bool := true

variable {W : C} {I J : Type*} {m n : I → Log.Shape}

/-- Joint weight bound on matrix entries. -/
abbrev ScaledMWeight [CostCat C] (u T w : I → ℝ) (a : MF (fun _ => End W) m n) : Prop :=
  ScaledWeight (fun i : Σ i, (m i) × (n i) => u i.1) (fun i => T i.1) (fun i => w i.1)
    (fun i => End.asHom (a i.1 i.2.1 i.2.2))

abbrev MWeight [CostCat C] (u w : I → ℝ) (a : MF (fun _ => End W) m n) : Prop :=
  ScaledMWeight u (fun _ => 0) w a

/-- Shape of scaled-moderate cardinality. -/
abbrev ScaledMSize (u T : I → ℝ) (s : I → Log.Shape) : Prop :=
  Poly u (fun i => ell (Fintype.card (s i)) / scale (T i))

abbrev MSize (u : I → ℝ) (s : I → Log.Shape) : Prop :=
  ScaledMSize u (fun _ => 0) s

namespace Arch

variable (A : Arch W I)

abbrev pull (f : J → I) : Arch W J where
  u j := A.u (f j)
  S j := A.S (f j)
  T j := A.T (f j)
  prec j := A.prec (f j)
  strict := A.strict

abbrev atPrec (p : I → ℝ) : Arch W I := { A with prec := p, strict := false }

abbrev exact : Arch W I := { A with prec := fun _ => 0, strict := true }


abbrev Size (s : I → Log.Shape) : Prop :=
  ScaledMSize A.u A.T s

variable [CostCat C]

/-- Conditions defining the allowable matrices. -/
structure GoodData (u T : I → ℝ) (S : I → Subring (End W))
    (a : MF (fun _ => End W) m n) : Prop where
  row : ScaledMSize u T m
  col : ScaledMSize u T n
  mem (i : I) (x : m i) (y : n i) : a i x y ∈ S i
  wt : ScaledMWeight u T (fun _ => 0) a

/-- Good matrices. Does not definitionally depend on precision. -/
abbrev Good (a : MF (fun _ => End W) m n) : Prop :=
  GoodData A.u A.T A.S a

structure Small (a : MF (fun _ => End W) m n) : Prop where
  good : A.Good a
  wt : ScaledMWeight A.u A.T (fun i => -(A.prec i)) a
  zero : A.strict = true → a = 0

end Arch

/-! ## Basic size and weight estimates -/

variable {u T w z : I → ℝ} {k : I → Log.Shape}

theorem scaledMSize_iff : ScaledMSize u T m ↔
    ∃ P : Growth, ∀ i, ell (Fintype.card (m i)) ≤ scale (T i) * P |u i| := by
  unfold ScaledMSize Poly
  refine exists_congr (fun _ => forall_congr' fun i => ?_)
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (scale_pos _), mul_comm]

theorem mSize_iff : MSize u m ↔ Moderate u (fun i => Fintype.card (m i)) := by
  simp only [MSize, ScaledMSize, scale_zero, div_one, Moderate]

namespace ScaledMSize

theorem const (s : Log.Shape) : ScaledMSize u T (fun _ => s) := by
  refine scaledMSize_iff.mpr ⟨Growth.const (ell (Fintype.card s)), fun i => ?_⟩
  rw [Growth.const_apply, abs_of_nonneg (ell_nonneg _)]
  exact le_mul_of_one_le_left (ell_nonneg _) (one_le_scale _)

theorem pull (hm : ScaledMSize u T m) (f : J → I) :
    ScaledMSize (fun j => u (f j)) (fun j => T (f j)) (fun j => m (f j)) := by
  obtain ⟨P, h⟩ := hm
  exact ⟨P, fun j => h (f j)⟩

theorem of_card_le (hn : ScaledMSize u T n)
    (h : ∀ i, Fintype.card (m i) ≤ Fintype.card (n i)) : ScaledMSize u T m := by
  obtain ⟨P, hP⟩ := scaledMSize_iff.mp hn
  refine scaledMSize_iff.mpr ⟨P, fun i => le_trans ?_ (hP i)⟩
  simpa using h i

theorem add (hm : ScaledMSize u T m) (hn : ScaledMSize u T n) :
    ScaledMSize u T (m + n) := by
  obtain ⟨P, hP⟩ := scaledMSize_iff.mp hm
  obtain ⟨Q, hQ⟩ := scaledMSize_iff.mp hn
  refine scaledMSize_iff.mpr ⟨P + Q, fun i => ?_⟩
  change ell (Fintype.card (m i ⊕ n i)) ≤ _
  rw [Fintype.card_sum, Nat.cast_add, Growth.add_apply, mul_add]
  exact (ell_add _ _).trans (add_le_add (hP i) (hQ i))

theorem mul (hm : ScaledMSize u T m) (hn : ScaledMSize u T n) :
    ScaledMSize u T (m * n) := by
  obtain ⟨P, hP⟩ := scaledMSize_iff.mp hm
  obtain ⟨Q, hQ⟩ := scaledMSize_iff.mp hn
  refine scaledMSize_iff.mpr ⟨P + Q, fun i => ?_⟩
  change ell (Fintype.card (m i × n i)) ≤ _
  rw [Fintype.card_prod, Nat.cast_mul, Growth.add_apply, mul_add]
  exact (ell_mul _ _).trans (add_le_add (hP i) (hQ i))

end ScaledMSize

variable [CostCat C]

namespace ScaledMWeight
variable {a b : MF (fun _ => End W) m n}

theorem entryAt (ha : ScaledMWeight u T w a) (f : J → I)
    (x : ∀ j, m (f j)) (y : ∀ j, n (f j)) :
    ScaledWeight (fun j => u (f j)) (fun j => T (f j)) (fun j => w (f j))
      (fun j => End.asHom (a (f j) (x j) (y j))) := by
  obtain ⟨P, h⟩ := ha
  exact ⟨P, fun j => h ⟨f j, x j, y j⟩⟩

theorem pull (ha : ScaledMWeight u T w a) (f : J → I) :
    ScaledMWeight (fun j => u (f j)) (fun j => T (f j)) (fun j => w (f j))
      (m := fun j => m (f j)) (n := fun j => n (f j))
      (fun j => a (f j)) :=
  ha.entryAt (fun i : Σ j, m (f j) × n (f j) => f i.1) (fun i => i.2.1) (fun i => i.2.2)

theorem zero : ScaledMWeight u T w (0 : MF (fun _ => End W) m n) :=
  ⟨0, fun i h _ => by
    change ocost (0 : W ⟶ W) _ ≤ _
    simp⟩

theorem bit (h : ∀ i x y, a i x y = 0 ∨ a i x y = 1) :
    ScaledMWeight u T (fun _ => 0) a := by
  refine ⟨0, fun ⟨i,x,y⟩ _ _ => ?_⟩
  dsimp only
  rcases h i x y with h | h <;> rw [h]
  · change ocost (0 : W ⟶ W) _ ≤ _
    rw [ocost_zero]
    exact bot_le
  · change ocost (𝟙 W) _ ≤ _
    rw [ocost_id]
    case ht => positivity
    exact bot_le

theorem sub (ha : ScaledMWeight u T w a) (hb : ScaledMWeight u T w b) :
    ScaledMWeight u T w (a - b) := by
  exact ScaledWeight.sub ha hb

variable {a : MF (fun _ => End W) m k} {b : MF (fun _ => End W) k n}

theorem mul (ha : ScaledMWeight u T w a) (hb : ScaledMWeight u T z b)
    (hk : ScaledMSize u T k) : ScaledMWeight u T (fun i => w i + z i) (a * b) := by
  let D := Σ i, m i × n i
  let K := Σ d : D, k d.1
  have sa := ha.entryAt (fun d : K => d.1.1) (fun d => d.1.2.1) Sigma.snd
  have sb := hb.entryAt (fun d : K => d.1.1) Sigma.snd (fun d => d.1.2.2)
  exact ScaledWeight.sum_scaled (F := fun (d : D) (j : k d.1) =>
      End.asHom (a d.1 d.2.1 j * b d.1 j d.2.2))
    (hk.pull Sigma.fst) (ScaledWeight.mul sa sb)

end ScaledMWeight

/-! ## Control and category -/

namespace Arch
variable (A : Arch W I)

theorem good_mul {a : MF (fun _ => End W) m k} {b : MF (fun _ => End W) k n}
    (ha : A.Good a) (hb : A.Good b) : A.Good (a * b) := by
  refine ⟨ha.row, hb.col, fun i x y => ?_, ?_⟩
  · exact (A.S i).sum_mem fun j _ => (A.S i).mul_mem (ha.mem i x j) (hb.mem i j y)
  · simpa only [add_zero] using ha.wt.mul hb.wt ha.col

theorem good_sub {a b : MF (fun _ => End W) m n} (ha : A.Good a)
    (hb : A.Good b) : A.Good (a - b) :=
  ⟨ha.row, ha.col, fun i x y => (A.S i).sub_mem (ha.mem i x y) (hb.mem i x y),
   ha.wt.sub hb.wt⟩

/-- Matrix bounds and precision ideal. -/
abbrev ctrl : Control (fun _ : I => End W) where
  Size := A.Size
  size_zero := ScaledMSize.const 0
  size_one := ScaledMSize.const 1
  size_add := ScaledMSize.add
  Good := A.Good
  size_of_good h := ⟨h.row, h.col⟩
  good_bit hm hn h := ⟨hm, hn, fun i x y => by
    rcases h i x y with h | h <;> rw [h]
    · exact (A.S i).zero_mem
    · exact (A.S i).one_mem, ScaledMWeight.bit h⟩
  good_sub := A.good_sub
  good_mul := A.good_mul
  Small := A.Small
  good_of_small := Small.good
  small_zero hm hn :=
    ⟨⟨hm, hn, fun i _ _ => (A.S i).zero_mem, .zero⟩, .zero, fun _ => rfl⟩
  small_sub ha hb := ⟨A.good_sub ha.good hb.good, ha.wt.sub hb.wt, fun h => by
    rw [ha.zero h, hb.zero h, sub_self]⟩
  small_mul ha hb := by
    refine ⟨A.good_mul ha.good hb, ?_, fun h => ?_⟩
    · simpa only [add_zero] using ha.wt.mul hb.wt hb.row
    · rw [ha.zero h]
      exact MF.ext (fun _ => Matrix.zero_mul _)
  mul_small ha hb := by
    refine ⟨A.good_mul ha hb.good, ?_, fun h => ?_⟩
    · simpa only [zero_add] using ha.wt.mul hb.wt ha.col
    · rw [hb.zero h]
      exact MF.ext (fun _ => Matrix.mul_zero _)
  strict := A.strict
  zero_of_strict hs h := h.zero hs

/-- Category of controlled projectives. -/
abbrev Cat := Log.Proj A.ctrl

end Arch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
