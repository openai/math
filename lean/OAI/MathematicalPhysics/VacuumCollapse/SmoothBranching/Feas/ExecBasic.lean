module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecDiscrete
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# FEAS: basic judgments

We set
up the scales and predicates (through `Comp`). We also give the exact
arithmetic API (`Safe`, `ExactRat`) and coordinate wrappers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped FilterAll

open Ultra
open scoped Matrix.Norms.Elementwise

/-- Like `Var`, but accepting a type that depends on the ultrapower index. -/
abbrev Vars (E : Hy Type) := [i : UIdx] → [Query i] → E

/-- Specifies scales including a precision level. -/
structure Plan extends Model where
  /-- Precision level: approximate errors must beat every power
  (`base^(-m)`) standard at this level. -/
  k : ℕ
  early : k < stage

instance : Coe Plan Model := ⟨Plan.toModel⟩

/-- Large but easily word-sized denominator. -/
def Model.D (M : Model) : Var ℕ := 2 ^ M.base

/-- Executable with safety margin for ordinary arithmetic. -/
def Safe (M : Model) (W : Work) (x : Var ℕ) : Prop :=
  Runs M W x ∧ ∃ m : Hy ℕ, Std M.stage m ∧ Here W (x ≤ M.D ^ m)

/-- Rational obtainable using safe naturals. -/
def ExactRat (M : Model) (W : Work) (x : Var ℝ) : Prop :=
  ∃ a b c : Var ℕ, Safe M W a ∧ Safe M W b ∧ Safe M W c ∧ Here W (0 < c) ∧
    Here W (x = ((a : ℝ) - b) / c)

/-- Polynomial growth on active rows. -/
def Modest (P : Plan) (W : Work) (x : Var ℝ) : Prop :=
  ∃ m : Hy ℕ, Std P.k m ∧ Here W (|x| ≤ (P.base : ℝ) ^ m)

/-- Negligible on active rows. -/
def Neglig (P : Plan) (W : Work) (x : Var ℝ) : Prop :=
  ∀ m : Hy ℕ, Std P.k m → Here W (|x| ≤ ((P.base : ℝ) ^ m)⁻¹)

/-- Meaning of `Comp` in the scalar case. -/
def Computed (P : Plan) (W : Work) (x : Var ℝ) : Prop :=
  Modest P W x ∧ ∃ y : Var ℝ, ExactRat P W y ∧ Neglig P W (x - y)

/-- Chosen coordinates (for computability). For the standard spaces used
here these will be linear coordinates with distortion at most 2; see
`CoordSpace`. -/
class Coords (E : Type) where
  Index : Type
  [finite : Finite Index]
  get : E → Index → ℝ

attribute [instance] Coords.finite

instance : Coords ℝ where
  Index := Unit
  get x _ := x

instance : Coords ℂ where
  Index := Bool
  get x := fun b => cond b x.im x.re

instance {E F : Type} [Coords E] [Coords F] : Coords (E × F) where
  Index := Sum (Coords.Index E) (Coords.Index F)
  get p := Sum.elim (Coords.get p.1) (Coords.get p.2)

instance {ι E : Type} [Finite ι] [Coords E] : Coords (ι → E) where
  Index := ι × Coords.Index E
  get x k := Coords.get (x k.1) k.2

instance {ι κ E : Type} [Finite ι] [Finite κ] [Coords E] :
    Coords (Matrix ι κ E) :=
  (inferInstance : Coords (ι → κ → E))

/-- Coordinate or zero. Padding with a zero coordinate lets us easily
quantify over indices even when dealing with varying dimensions that may
or may not be empty. -/
def coord0 {E : Type} [Coords E] (x : E) (i : Option (Coords.Index E)) : ℝ :=
  i.elim 0 (Coords.get x)

/-- Approximate computability up to negligible error, with respect to
given scales and a workload.

For reals: moderate size and some executable rational approximation
with negligible error. For vectors: same, for each coordinate. Coordinates
are per-workload, not per-row. -/
def Comp (P : Plan) (W : Work) {E : Hy Type} [∀ [UIdx], Coords E] (x : Vars E) : Prop :=
  ∀ i : ([UIdx] → Option (Coords.Index E)), Computed P W (coord0 x i)

/-! ## Coordinate spaces -/

/-- Well-behaved finite coordinates. -/
class CoordSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] : Prop where
  add (x y : E) (i) : Coords.get (x + y) i = Coords.get x i + Coords.get y i
  smul (r : ℝ) (x : E) (i) : Coords.get (r • x) i = r * Coords.get x i
  le (x : E) (i) : |Coords.get x i| ≤ ‖x‖
  bound (x : E) (r : ℝ) : 0 ≤ r → (∀ i, |Coords.get x i| ≤ r) → ‖x‖ ≤ 2 * r
  surj (y : Coords.Index E → ℝ) : ∃ x, ∀ i, Coords.get x i = y i

namespace CoordSpace

instance : CoordSpace ℝ where
  add _ _ _ := rfl
  smul _ _ _ := rfl
  le _ _ := le_rfl
  bound _ _ hr h := (h ()).trans (le_mul_of_one_le_left hr one_le_two)
  surj y := ⟨y (), fun _ => rfl⟩

instance : CoordSpace ℂ where
  add _ _ i := by cases i <;> rfl
  smul r x
    | false => Complex.smul_re r x
    | true => Complex.smul_im r x
  le x
    | false => Complex.abs_re_le_norm x
    | true => Complex.abs_im_le_norm x
  bound x _ _ h := x.norm_le_abs_re_add_abs_im.trans
    ((add_le_add (h false) (h true)).trans_eq (two_mul _).symm)
  surj y := ⟨⟨y false, y true⟩, by intro i; cases i <;> rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]

instance {ι : Type} [Fintype ι] : CoordSpace (ι → E) where
  add x y i := add (x i.1) (y i.1) i.2
  smul r x i := smul r (x i.1) i.2
  le x i := (le (x i.1) i.2).trans (norm_le_pi_norm x i.1)
  bound x _ hr h := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun i => bound (x i) _ hr (fun j => h (i, j))
  surj y :=
    let h (i : ι) := surj (E := E) fun j => y (i, j)
    ⟨fun i => (h i).choose, fun k => (h k.1).choose_spec k.2⟩

instance {ι κ : Type} [Fintype ι] [Fintype κ] : CoordSpace (Matrix ι κ E) :=
  (inferInstance : CoordSpace (ι → κ → E))

instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [CoordSpace F] :
    CoordSpace (E × F) where
  add x y
    | .inl i => add x.1 y.1 i
    | .inr i => add x.2 y.2 i
  smul r x
    | .inl i => smul r x.1 i
    | .inr i => smul r x.2 i
  le x
    | .inl i => (le x.1 i).trans (le_max_left _ _)
    | .inr i => (le x.2 i).trans (le_max_right _ _)
  bound x _ hr h := max_le
    (bound x.1 _ hr (fun i => h (.inl i)))
    (bound x.2 _ hr (fun i => h (.inr i)))
  surj y := by
    obtain ⟨x₁, h₁⟩ := surj (E := E) (fun i => y (.inl i))
    obtain ⟨x₂, h₂⟩ := surj (E := F) (fun i => y (.inr i))
    exact ⟨⟨x₁, x₂⟩, fun
      | .inl i => h₁ i
      | .inr i => h₂ i⟩

variable (x y : E) (i : Option (Coords.Index E))

theorem coord0_add : coord0 (x + y) i = coord0 x i + coord0 y i := by
  cases i with
  | none => exact (zero_add _).symm
  | some i => exact add ..

theorem coord0_smul (r : ℝ) : coord0 (r • x) i = r * coord0 x i := by
  cases i with
  | none => exact (mul_zero _).symm
  | some i => exact smul ..

theorem coord0_le : |coord0 x i| ≤ ‖x‖ := by
  cases i with
  | none => exact (abs_zero.trans_le (norm_nonneg _))
  | some i => exact le x i

/-- Coordinate as continuous linear map. -/
def coordL (i : Option (Coords.Index E)) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => coord0 x i
      map_add' := fun x y => coord0_add x y i
      map_smul' := fun r x => coord0_smul x i r }
    1 (fun x => (coord0_le x i).trans_eq (one_mul _).symm)

theorem coord0_sub : coord0 (x - y) i = coord0 x i - coord0 y i :=
  map_sub (coordL i) x y

theorem coord0_zero : coord0 (0 : E) i = 0 := map_zero (coordL i)

theorem exists_bound : ∃ i, ‖x‖ ≤ 2 * |coord0 x i| := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => |coord0 x i|)
  exact ⟨i, bound x _ (abs_nonneg _) (fun j => hi (some j))⟩

end CoordSpace

/-! ## Safe arithmetic -/

variable {M : Model} {P : Plan} {U W : Work}

namespace Model

variable (M)

theorem base_pos : Across (0 < M.base) :=
  filter_all _ => Nat.two_pow_pos _

theorem lt_base {m : Hy ℕ} (hm : Std M.stage m) : Across (m < M.base) :=
  filter_all _ => lt_trans (¡(M.late m hm)) Nat.lt_two_pow_self

private theorem sq_lt (n : ℕ) (hn : 5 ≤ n) : n * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have := Nat.mul_le_mul_left n hn
    rw [Nat.pow_succ, Nat.add_mul, Nat.mul_add]
    omega

theorem base_pow_lt_D {m : Hy ℕ} (hm : Std M.stage m) : Across (M.base ^ m < M.D) :=
  filter_all _ => by
    intro q
    dsimp only [base]
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (¡(M.late m hm)).le)
        (sq_lt _ (¡(M.late 5 (Std.const _))).le))

theorem D_pow_lt {m : Hy ℕ} (hm : Std M.stage m) : Across (M.D ^ m < M.cap) :=
  filter_all _ => by
    intro q
    dsimp only [D]
    rw [← Nat.pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have h := Nat.mul_lt_mul_of_pos_left (¡(M.lt_base hm)) ¡M.base_pos
    rw [← sq] at h
    exact h.trans_le (Nat.pow_le_pow_right ¡M.base_pos (by decide))

end Model

namespace Safe

variable {x y : Var ℕ}

theorem run (h : Safe M W x) : Runs M W x := h.1

theorem mono (h : Safe M W x) (e : U ⊒[M] W) : Safe M U x :=
  let ⟨r, m, hm, b⟩ := h
  ⟨r.mono e, m, hm, b.mono e⟩

theorem down (h : Safe M W x) (r : Runs M W y) (l : Here W (y ≤ x)) : Safe M W y :=
  let ⟨m, hm, b⟩ := h.2
  ⟨r, m, hm, here_all le_trans ¿l ¿b⟩

theorem congr (h : Safe M W x) (e : Here W (x = y)) : Safe M W y :=
  h.down (h.run.congr e) (here_all le_of_eq (Eq.symm ¿e))

theorem of_mod (r : Runs M W (x % M.cap)) {m : Hy ℕ} (hm : Std M.stage m)
    (b : Here W (x ≤ M.D ^ m)) : Safe M W x :=
  ⟨r.of_mod (here_all lt_of_le_of_lt ¿b ¡(M.D_pow_lt hm)), m, hm, b⟩

theorem D : Safe M W M.D :=
  of_mod ((Runs.const 2).pow_mod Runs.base) (.const 1) (here_all (pow_one _).ge)

theorem base : Safe M W M.base :=
  D.down Runs.base (here_all Nat.lt_two_pow_self.le)

theorem index : Safe M W M.index :=
  base.down Runs.index (here_all Nat.lt_two_pow_self.le)

theorem std {c : Hy ℕ} (hc : Std M.stage c) : Safe M W c :=
  base.down (Runs.std hc) (here_all le_of_lt ¡(M.lt_base hc))

theorem const (n : ℕ) : Safe M W n := std (.const _)

theorem zero : Safe M W 0 := const _

theorem one : Safe M W 1 := const _

private theorem both {V : Work} (hx : Safe M U x) (hy : Safe M V y) :
    ∃ m : Hy ℕ, Std M.stage m ∧ Here U (x ≤ M.D ^ m) ∧ Here V (y ≤ M.D ^ m) :=
  let ⟨m, hm, b⟩ := hx.2
  let ⟨n, hn, c⟩ := hy.2
  ⟨max m n, hm.map₂ hn _,
    here_all le_trans ¿b (Nat.pow_le_pow_right (Nat.two_pow_pos _) (le_max_left ..)),
    here_all le_trans ¿c (Nat.pow_le_pow_right (Nat.two_pow_pos _) (le_max_right ..))⟩

theorem branch {p : Var Prop} (h : Flag M W p)
    (t : Safe M (cut W p) x) (e : Safe M (cut W (¬p)) x) :
    Safe M W x :=
  let ⟨m, hm, b, c⟩ := t.both e
  ⟨h.branch t.run e.run, m, hm, here_all Classical.byCases ¿b.uncut ¿c.uncut⟩

theorem glue {p : Var Prop} [∀ [i : UIdx] [Query i], Decidable p] (h : Flag M W p)
    (t : Safe M (cut W p) x) (e : Safe M (cut W (¬p)) y) :
    Safe M W (if p then x else y) :=
  Safe.branch h
    (t.congr (here_all (ite_eq_left ¿(here_cut _)).symm))
    (e.congr (here_all (ite_eq_right ¿(here_cut _)).symm))

theorem ite {p : Var Prop} [∀ [i : UIdx] [Query i], Decidable p] (h : Flag M W p)
    (t : Safe M W x) (e : Safe M W y) :
    Safe M W (if p then x else y) :=
  glue h (t.mono (.cut _)) (e.mono (.cut _))

theorem mul (hx : Safe M W x) (hy : Safe M W y) : Safe M W (x * y) :=
  let ⟨_, hm, b, c⟩ := hx.both hy
  of_mod (hx.run.mul_mod hy.run) (hm.map (fun m => m + m))
    (here_all le_trans (Nat.mul_le_mul ¿b ¿c) (pow_add ..).ge)

theorem add (hx : Safe M W x) (hy : Safe M W y) : Safe M W (x + y) :=
  let ⟨m, hm, b, c⟩ := hx.both hy
  of_mod (hx.run.add_mod hy.run) (hm.map Nat.succ)
    (here_all calc
      x + y ≤ M.D ^ m + M.D ^ m := Nat.add_le_add ¿b ¿c
      _ = M.D ^ m * 2 := (mul_two _).symm
      _ ≤ M.D ^ m * M.D := Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (Nat.ne_zero_of_lt ¡M.base_pos))
      _ = _ := (pow_succ ..).symm)

theorem sub (hx : Safe M W x) (hy : Safe M W y) : Safe M W (x - y) :=
  hx.down (hx.run.sub hy.run) (here_all Nat.sub_le ..)

theorem div (hx : Safe M W x) (hy : Safe M W y) : Safe M W (x / y) :=
  hx.down (hx.run.div hy.run) (here_all Nat.div_le_self ..)

theorem mod (hx : Safe M W x) (hy : Safe M W y) : Safe M W (x % y) :=
  hx.down (hx.run.mod hy.run) (here_all Nat.mod_le ..)

theorem pow (hx : Safe M W x) {n : Hy ℕ} (hn : Std M.stage n) :
    Safe M W (x ^ n) :=
  let ⟨_, hm, b⟩ := hx.2
  of_mod (hx.run.pow_mod (Runs.std hn)) (hm.map₂ hn (· * ·))
    (here_all le_trans (Nat.pow_le_pow_left ¿b _) (pow_mul ..).ge)

end Safe

/-! ## Exact rationals -/

namespace ExactRat

variable {x y : Var ℝ}

theorem mono (h : ExactRat M W x) (e : U ⊒[M] W) : ExactRat M U x :=
  let ⟨a, b, c, ha, hb, hc, pos, r⟩ := h
  ⟨a, b, c, ha.mono e, hb.mono e, hc.mono e, pos.mono e, r.mono e⟩

theorem congr (h : ExactRat M W x) (e : Here W (x = y)) : ExactRat M W y :=
  let ⟨a, b, c, ha, hb, hc, pos, r⟩ := h
  ⟨a, b, c, ha, hb, hc, pos, here_all Eq.trans (Eq.symm ¿e) ¿r⟩

theorem nat {i : Var ℕ} (h : Safe M W i) : ExactRat M W i :=
  ⟨i, 0, 1, h, Safe.zero, Safe.one, here_all Nat.one_pos, here_all by simp⟩

theorem zero : ExactRat M W 0 :=
  (nat .zero).congr (here_all Nat.cast_zero)

theorem one : ExactRat M W 1 :=
  (nat .one).congr (here_all Nat.cast_one)

theorem branch {p : Var Prop} (h : Flag M W p)
    (t : ExactRat M (cut W p) x) (e : ExactRat M (cut W (¬p)) x) :
    ExactRat M W x := by
  classical
  obtain ⟨a, b, c, ha, hb, hc, pos, r⟩ := t
  obtain ⟨d, f, g, hd, hf, hg, pos', s⟩ := e
  refine ⟨_, _, _, Safe.glue h ha hd, Safe.glue h hb hf, Safe.glue h hc hg, ?_, ?_⟩
  · exact here_all by
      dsimp only
      split
      · exact (¿pos.uncut) ‹_›
      · exact (¿pos'.uncut) ‹_›
  · exact here_all by
      dsimp only
      split
      · exact (¿r.uncut) ‹_›
      · exact (¿s.uncut) ‹_›

theorem glue {p : Var Prop} [∀ [i : UIdx] [Query i], Decidable p] (h : Flag M W p)
    (t : ExactRat M (cut W p) x) (e : ExactRat M (cut W (¬p)) y) :
    ExactRat M W (if p then x else y) :=
  branch h
    (t.congr (here_all (ite_eq_left ¿(here_cut _)).symm))
    (e.congr (here_all (ite_eq_right ¿(here_cut _)).symm))

theorem ite {p : Var Prop} [∀ [i : UIdx] [Query i], Decidable p] (h : Flag M W p)
    (t : ExactRat M W x) (e : ExactRat M W y) :
    ExactRat M W (if p then x else y) :=
  glue h (t.mono (.cut _)) (e.mono (.cut _))

theorem neg (h : ExactRat M W x) : ExactRat M W (-x) := by
  obtain ⟨a, b, c, ha, hb, hc, pos, r⟩ := h
  exact ⟨b, a, c, hb, ha, hc, pos, here_all by
    dsimp only at *
    rw [¿r, ← neg_div, neg_sub]⟩

private theorem nz {c : ℕ} (p : 0 < c) : (c : ℝ) ≠ 0 :=
  (Nat.cast_pos.mpr p).ne'

theorem add (hx : ExactRat M W x) (hy : ExactRat M W y) :
    ExactRat M W (x + y) := by
  obtain ⟨a, b, c, ha, hb, hc, pos, r⟩ := hx
  obtain ⟨d, e, f, hd, he, hf, pos', s⟩ := hy
  refine ⟨_, _, _, (ha.mul hf).add (hd.mul hc), (hb.mul hf).add (he.mul hc),
    hc.mul hf, here_all Nat.mul_pos ¿pos ¿pos', ?_⟩
  exact here_all by
    dsimp only
    push_cast
    refine (congrArg₂ (· + ·) ¿r ¿s).trans ?_
    rw [div_add_div _ _ (nz ¿pos) (nz ¿pos')]
    congr 1
    ring

theorem sub (hx : ExactRat M W x) (hy : ExactRat M W y) :
    ExactRat M W (x - y) :=
  (hx.add hy.neg).congr (here_all (sub_eq_add_neg ..).symm)

theorem mul (hx : ExactRat M W x) (hy : ExactRat M W y) :
    ExactRat M W (x * y) := by
  obtain ⟨a, b, c, ha, hb, hc, pos, r⟩ := hx
  obtain ⟨d, e, f, hd, he, hf, pos', s⟩ := hy
  refine ⟨_, _, _, (ha.mul hd).add (hb.mul he), (ha.mul he).add (hb.mul hd),
    hc.mul hf, here_all Nat.mul_pos ¿pos ¿pos', ?_⟩
  exact here_all by
    dsimp only
    push_cast
    refine (congrArg₂ (· * ·) ¿r ¿s).trans ?_
    rw [div_mul_div_comm]
    congr 1
    ring

private theorem nonneg (hx : ExactRat M W x) : Flag M W (0 ≤ x) := by
  obtain ⟨a, b, c, ha, hb, _, pos, r⟩ := hx
  apply (hb.run.le ha.run).congr
  exact here_all by
    dsimp only at *
    rw [¿r, le_div_iff₀ (Nat.cast_pos.mpr ¿pos), zero_mul, sub_nonneg, Nat.cast_le]

theorem le (hx : ExactRat M W x) (hy : ExactRat M W y) :
    Flag M W (x ≤ y) :=
  (hy.sub hx).nonneg.congr (here_all sub_nonneg)

theorem lt (hx : ExactRat M W x) (hy : ExactRat M W y) :
    Flag M W (x < y) :=
  (hy.le hx).not.congr (here_all not_le)

theorem eq (hx : ExactRat M W x) (hy : ExactRat M W y) :
    Flag M W (x = y) :=
  ((hx.le hy).and (hy.le hx)).congr (here_all le_antisymm_iff.symm)

theorem min (hx : ExactRat M W x) (hy : ExactRat M W y) :
    ExactRat M W (min x y) :=
  (ite (hx.le hy) hx hy).congr (here_all (min_def ..).symm)

theorem max (hx : ExactRat M W x) (hy : ExactRat M W y) :
    ExactRat M W (max x y) :=
  (ite (hx.le hy) hy hx).congr (here_all (max_def ..).symm)

theorem abs (hx : ExactRat M W x) : ExactRat M W |x| :=
  hx.max hx.neg

theorem rep (hx : ExactRat M W x) (h : Here W (0 ≤ x)) :
    ∃ a b : Var ℕ, Safe M W a ∧ Safe M W b ∧ Here W (0 < b) ∧ Here W (x = (a : ℝ) / b) := by
  obtain ⟨a, b, c, ha, hb, hc, pos, r⟩ := hx
  refine ⟨_, _, ha.sub hb, hc, pos, ?_⟩
  exact here_all by
    dsimp only at *
    have hx0 := (¿h)
    rw [¿r, le_div_iff₀ (Nat.cast_pos.mpr ¿pos), zero_mul, sub_nonneg, Nat.cast_le] at hx0
    rw [¿r, Nat.cast_sub hx0]

theorem of_ratio {a b : Var ℕ} (ha : Safe M W a) (hb : Safe M W b) :
    ExactRat M W ((a : ℝ) / b) := by
  apply branch (hb.run.eq Runs.zero)
  · exact zero.congr (here_all by
      dsimp only at *
      have h : b = 0 := (¿(here_cut _))
      rw [h, Nat.cast_zero, div_zero])
  · exact ⟨a, 0, b, ha.mono (.cut _), Safe.zero, hb.mono (.cut _),
      here_all Nat.pos_of_ne_zero ¿(here_cut _), here_all by simp⟩

private theorem inv_nonneg' (hx : ExactRat M W x) (h : Here W (0 ≤ x)) :
    ExactRat M W (x⁻¹) := by
  obtain ⟨a, b, ha, hb, _, r⟩ := hx.rep h
  exact (of_ratio hb ha).congr (here_all by
    dsimp only at *
    rw [¿r, inv_div])

theorem inv (hx : ExactRat M W x) : ExactRat M W (x⁻¹) := by
  apply branch hx.nonneg
  · exact (hx.mono (.cut _)).inv_nonneg' (here_cut _)
  · have h := (hx.neg.mono (.cut (¬0 ≤ x))).inv_nonneg'
      (here_all neg_nonneg.mpr (le_of_not_ge ¿(here_cut _)))
    exact h.neg.congr (here_all by simp)

theorem div (hx : ExactRat M W x) (hy : ExactRat M W y) :
    ExactRat M W (x / y) :=
  (hx.mul hy.inv).congr (here_all (div_eq_mul_inv ..).symm)

theorem floor (hx : ExactRat M W x) : Safe M W ⌊x⌋₊ := by
  apply Safe.branch hx.nonneg
  · obtain ⟨a, b, ha, hb, _, r⟩ := (hx.mono (.cut _)).rep (here_cut _)
    exact (ha.div hb).congr (here_all by
      dsimp only at *
      rw [¿r, Nat.floor_div_eq_div])
  · exact Safe.zero.congr (here_all
      (Nat.floor_of_nonpos (le_of_not_ge ¿(here_cut _))).symm)

theorem int_std {i : Hy ℤ} (hi : Std M.stage i) : ExactRat M W i :=
  ((nat (.std (hi.map Int.toNat))).sub
    (nat (.std (hi.map (fun n => (-n).toNat))))).congr (here_all by
      dsimp only
      exact_mod_cast Int.toNat_sub_toNat_neg i)

theorem rat_std {q : Hy ℚ} (hq : Std M.stage q) : ExactRat M W q :=
  ((int_std (hq.map Rat.num)).div (nat (.std (hq.map Rat.den)))).congr
    (here_all (Rat.cast_def q).symm)

theorem rat (q : ℚ) : ExactRat M W q :=
  rat_std (.const _)

end ExactRat

/-! ## Basic predicate operations -/

section

variable {x y : Var ℝ}

theorem Modest.mono (h : Modest P W x) (e : U ⊒[P] W) : Modest P U x :=
  let ⟨m, hm, b⟩ := h
  ⟨m, hm, b.mono e⟩

theorem Modest.congr (h : Modest P W x) (eq : Here W (x = y)) : Modest P W y :=
  let ⟨m, hm, b⟩ := h
  ⟨m, hm, here_all le_trans (congrArg abs (Eq.symm ¿eq)).le ¿b⟩

theorem Modest.zero : Modest P W 0 :=
  ⟨0, .const 0, here_all by simp⟩

theorem Neglig.mono (h : Neglig P W x) (e : U ⊒[P] W) : Neglig P U x :=
  fun m hm => (h m hm).mono e

theorem Neglig.congr (h : Neglig P W x) (eq : Here W (x = y)) : Neglig P W y :=
  fun m hm => here_all le_trans (congrArg abs (Eq.symm ¿eq)).le ¿(h m hm)

theorem Neglig.zero : Neglig P W 0 :=
  fun _ _ => here_all abs_zero.trans_le (by positivity)

theorem Computed.mono (h : Computed P W x) (e : U ⊒[P] W) : Computed P U x :=
  let ⟨m, y, r, d⟩ := h
  ⟨m.mono e, y, r.mono e, d.mono e⟩

theorem Computed.congr (h : Computed P W x) (eq : Here W (x = y)) : Computed P W y :=
  let ⟨m, y, r, d⟩ := h
  ⟨m.congr eq, y, r, d.congr (here_all congrArg (· - y) ¿eq)⟩

theorem ExactRat.computed (r : ExactRat P W x) (m : Modest P W x) : Computed P W x :=
  ⟨m, x, r, Neglig.zero.congr (here_all (sub_self _).symm)⟩

theorem Computed.zero : Computed P W 0 := ExactRat.zero.computed Modest.zero

end

theorem exists_constant {ι : Type} [Finite ι] (i : Hy ι) : ∃ a : ι, Ev (i = a) :=
  std_zero_iff.mp ((Std.const Set.univ).of_mem_finite
    (.of_forall (Set.finite_univ)) (.of_forall (Set.mem_univ _)))

/-! ## Coordinate API -/

variable {E F : Hy Type} [∀ [UIdx], Coords E] [∀ [UIdx], Coords F]

namespace Comp

variable {x y : Vars E}

theorem mono (h : Comp P W x) (e : U ⊒[P] W) : Comp P U x :=
  fun i => (h i).mono e

theorem congr (h : Comp P W x) (eq : Here W (x = y)) : Comp P W y :=
  fun i => (h i).congr (here_all congrArg (coord0 · i) ¿eq)

private theorem get' (h : Comp P W x) (i : [UIdx] → Coords.Index E) :
    Computed P W (Coords.get x i) :=
  h (some i)

private theorem fixed' {A : Type} [Coords A] {a : Var A}
    (h : ∀ j : Coords.Index A, Computed P W (Coords.get a j)) :
    Comp P W a := by
  intro i
  obtain ⟨j, e⟩ := exists_constant i
  have s : Computed P W (coord0 a j) := by
    cases j with
    | none => exact .zero
    | some j => exact h j
  exact s.congr (here_all congrArg (coord0 a) (Eq.symm ¡e))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.comp_real {a : Var ℝ} :
    Comp P W a ↔ Computed P W a :=
  ⟨fun h => h.get' (), fun h => fixed' (fun _ => h)⟩

theorem coord (h : Comp P W x) (i : [UIdx] → Option (Coords.Index E)) :
    Comp P W (coord0 x i) :=
  comp_real.mpr (h i)

theorem get (h : Comp P W x) (i : [UIdx] → Coords.Index E) :
    Comp P W (Coords.get x i) :=
  comp_real.mpr (h.get' i)

/-- Prove a comp goal by fixed coordinates, for fixed type. -/
theorem fixed {A : Type} [Coords A] {a : Var A}
    (h : ∀ j : Coords.Index A, Comp P W (Coords.get a j)) :
    Comp P W a :=
  fixed' fun j => comp_real.mp (h j)

/-- Prove a comp goal by coordinates (works also with varying dimensions). -/
theorem of_coord (h : ∀ i : [UIdx] → Option (Coords.Index E), Comp P W (coord0 x i)) :
    Comp P W x :=
  fun i => comp_real.mp (h i)

theorem re {z : Var ℂ} (h : Comp P W z) : Comp P W z.re := h.get false

theorem im {z : Var ℂ} (h : Comp P W z) : Comp P W z.im := h.get true

theorem complex {z : Var ℂ} (hr : Comp P W z.re) (hi : Comp P W z.im) : Comp P W z :=
  fixed fun
    | false => hr
    | true => hi

theorem modest {a : Var ℝ} (h : Comp P W a) : Modest P W a := (comp_real.mp h).1

theorem approx {a : Var ℝ} (h : Comp P W a) :
    ∃ b : Var ℝ, ExactRat P W b ∧ Neglig P W (a - b) :=
  (comp_real.mp h).2

private theorem pull {y : Vars F} (h : Comp P W x)
    (f : [UIdx] → Coords.Index F → Coords.Index E)
    (hf : Here W (∀ i, Coords.get x (f i) = Coords.get y i)) :
    Comp P W y := by
  intro i
  apply (h (i.map f)).congr
  exact here_all by
    dsimp only
    cases i with
    | none => rfl
    | some j => exact (¿hf) j

theorem fst {t : Vars (E × F)} (h : Comp P W t) : Comp P W t.1 :=
  h.pull Sum.inl (here_all fun _ => rfl)

theorem snd {t : Vars (E × F)} (h : Comp P W t) : Comp P W t.2 :=
  h.pull Sum.inr (here_all fun _ => rfl)

theorem prod {t : Vars (E × F)} (hx : Comp P W t.1) (hy : Comp P W t.2) : Comp P W t := by
  intro i
  let j : [UIdx] → Option (Coords.Index E) := i.bind Sum.getLeft?
  let k : [UIdx] → Option (Coords.Index F) := i.bind Sum.getRight?
  have : Ev ((∀ a : E × F, coord0 a.1 j = coord0 a i) ∨
      (∀ a : E × F, coord0 a.2 k = coord0 a i)) := by
    apply Ev.of_forall
    intro _
    dsimp only [j, k]
    rcases i with _ | (l | r)
    · exact Or.inl fun _ => rfl
    · exact Or.inl fun _ => rfl
    · exact Or.inr fun _ => rfl
  rcases ev_or.mp this with h | h
  · exact (hx j).congr (here_all (¡h) t)
  · exact (hy k).congr (here_all (¡h) t)

theorem pair {y : Vars F} (hx : Comp P W x) (hy : Comp P W y) : Comp P W (x, y) :=
  prod hx hy

variable {ι : Hy Type} [∀ [UIdx], Finite ι] {f : Vars (ι → E)}

theorem app (h : Comp P W f) (i : [UIdx] → ι) : Comp P W (f i) :=
  h.pull (fun j => (i, j)) (here_all fun _ => rfl)

/-- For possibly-empty varying index type, test at partial indices,
using arbitrary computable fallback. -/
theorem pi_option {d : Vars E}
    (h : ∀ i : [UIdx] → Option ι, Comp P W (i.elim d f)) :
    Comp P W f := by
  intro i
  apply (h (i.map Prod.fst) (i.map Prod.snd)).congr
  exact here_all by dsimp only; cases i <;> rfl

theorem app_option (h : Comp P W f) (i : [UIdx] → Option ι) {d : Vars E} (hd : Comp P W d) :
    Comp P W (i.elim d f) :=
  (hd.pair h).pull (fun j => i.elim (.inl j) (fun i => .inr (i, j)))
    (here_all fun _ => by dsimp only; cases i <;> rfl)

/-- For varying index type nonempty in all fibers, test at hyperindices. -/
theorem pi [∀ [UIdx], Nonempty ι]
    (h : ∀ i : [UIdx] → ι, Comp P W (f i)) :
    Comp P W f := by
  intro k
  apply (h ((k.map Prod.fst).getD (Classical.ofNonempty)) (k.map Prod.snd)).congr
  exact here_all by dsimp only; cases k <;> rfl

/-- For fixed finite index type, test at fixed indices. -/
theorem pi_fixed {I : Type} [Finite I] {g : Vars (I → E)}
    (h : ∀ i : I, Comp P W (g i)) :
    Comp P W g := by
  rcases isEmpty_or_nonempty I with hempty | hne
  · intro k
    apply Computed.zero.congr
    exact here_all by
      dsimp only
      cases k with
      | none => rfl
      | some i => exact isEmptyElim i.1
  · apply pi
    intro i
    obtain ⟨j, e⟩ := exists_constant i
    exact (h j).congr (here_all congrArg g (Eq.symm ¡e))

variable {κ : Hy Type} [∀ [UIdx], Finite κ] {A : Vars (Matrix ι κ E)}

theorem rows (h : Comp P W A) : Comp P W (fun i j => A i j) := h

theorem of_rows (h : Comp P W (fun i j => A i j)) : Comp P W A := h

theorem entry (h : Comp P W A) (i : [UIdx] → ι) (j : [UIdx] → κ) :
    Comp P W (A i j) :=
  (h.rows.app i).app j

theorem matrix [∀ [UIdx], Nonempty ι] [∀ [UIdx], Nonempty κ]
    (h : ∀ (i : [UIdx] → ι) (j : [UIdx] → κ), Comp P W (A i j)) :
    Comp P W A :=
  of_rows (pi (fun i => pi (h i)))

theorem matrix_fixed {I K : Type} [Finite I] [Finite K] {A : Vars (Matrix I K E)}
    (h : ∀ (i : I) (j : K), Comp P W (A i j)) :
    Comp P W A :=
  of_rows (pi_fixed (fun i => pi_fixed (h i)))

theorem zero [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], CoordSpace E] : Comp P W (E := E) 0 :=
  fun i => Computed.zero.congr (here_all (CoordSpace.coord0_zero i).symm)

end Comp

theorem ExactRat.comp {x : Var ℝ} (r : ExactRat P W x) (m : Modest P W x) : Comp P W x :=
  comp_real.mpr (r.computed m)

theorem Comp.one : Comp P W (1 : Var ℝ) :=
  ExactRat.one.comp ⟨0, .const 0, here_all by simp⟩

/-! ## Branching -/

variable {p q : Var Prop}

theorem Ref.into_cut (e : U ⊒[M] W) (h : Here U p) : U ⊒[M] Feas.cut W p :=
  ⟨e.1.and h, e.2⟩

theorem Ref.cut_mono (h : Here W (p → q)) : Feas.cut W p ⊒[M] Feas.cut W q :=
  (Ref.cut p).into_cut (filter_all _ => fun hp => (¡h) hp.1 hp.2)

theorem Here.branch (t : Here (cut W p) q) (e : Here (cut W (¬p)) q) : Here W q :=
  here_all Classical.byCases ¿t.uncut ¿e.uncut

theorem Neglig.branch {x : Var ℝ}
    (t : Neglig P (cut W p) x) (e : Neglig P (cut W (¬p)) x) : Neglig P W x :=
  fun m hm => Here.branch (t m hm) (e m hm)

theorem Model.one_le_base (M : Model) : Across (1 ≤ (M.base : ℝ)) :=
  filter_all _ => (Nat.one_le_cast.mpr ¡M.base_pos)

theorem Modest.branch {x : Var ℝ}
    (t : Modest P (cut W p) x) (e : Modest P (cut W (¬p)) x) : Modest P W x := by
  obtain ⟨m, hm, b⟩ := t
  obtain ⟨n, hn, c⟩ := e
  exact ⟨max m n, hm.map₂ hn _, Here.branch
    (here_all le_trans ¿b (pow_le_pow_right₀ ¡P.one_le_base (le_max_left ..)))
    (here_all le_trans ¿c (pow_le_pow_right₀ ¡P.one_le_base (le_max_right ..)))⟩

theorem Computed.branch {x : Var ℝ} (h : Flag P W p)
    (t : Computed P (cut W p) x) (e : Computed P (cut W (¬p)) x) :
    Computed P W x := by
  classical
  obtain ⟨mt, _, rt, dt⟩ := t
  obtain ⟨me, _, re, de⟩ := e
  exact ⟨mt.branch me, _, ExactRat.glue h rt re,
    Neglig.branch
      (dt.congr (here_all congrArg (x - ·) (ite_eq_left ¿(here_cut _)).symm))
      (de.congr (here_all congrArg (x - ·) (ite_eq_right ¿(here_cut _)).symm))⟩

/-- Glue across an exact decision. -/
theorem Comp.branch {x : Vars E} (h : Flag P W p)
    (t : Comp P (cut W p) x) (e : Comp P (cut W (¬p)) x) :
    Comp P W x :=
  fun i => Computed.branch h (t i) (e i)

/-- If-then-else with an exact decision. -/
theorem Comp.ite {x y : Vars E} [∀ [i : UIdx] [Query i], Decidable p] (h : Flag P W p)
    (hx : Comp P W x) (hy : Comp P W y) : Comp P W (if p then x else y) :=
  branch h
    ((hx.mono (.cut _)).congr (here_all (ite_eq_left ¿(here_cut _)).symm))
    ((hy.mono (.cut _)).congr (here_all (ite_eq_right ¿(here_cut _)).symm))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
