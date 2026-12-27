module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Providers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack.Mixer.Mixer
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Coordinates and publicly exposed statistics

For each candidate shear, probe full groups. This lets us measure
base mass (for later depth decisions) and the square-sum score
(for shear selection).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack

open Finset
open scoped Classical

/-- Heavy threshold factor. -/
def factor (d r : ℕ) : ℕ := 2 ^ r * (2 * d + 1) ^ r

structure Spec where
  q : ℕ
  S : Shape q
  r : ℕ
  high : r ≤ S.h
  X : ℕ
  xpos : 0 < X
  bd : Board

namespace Spec
variable (p : Spec)

abbrev Input := ToPack p.S p.X p.bd
abbrev B := p.S.B
abbrev C := Fin p.S.d
abbrev Table := p.C × p.B
abbrev T := Binary p.r
abbrev H := Binary (p.S.h - p.r)
abbrev L := Binary p.q
abbrev Y := p.H × p.L
abbrev R := Fintype.card p.T
abbrev N := Fintype.card p.B
abbrev J := Fin (p.R * (p.q + p.S.h + 1))
abbrev Shear := p.T →ₗ[ZMod 2] p.Y

lemma lane_card :
    p.R * Fintype.card p.Y = 2 ^ p.S.h * 2 ^ p.q := by
  simp only [Y, H, L, R, T, Fintype.card_prod, Binary.card]
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le p.high]

lemma arc_card :
    p.S.a = p.S.d * (p.N * (p.R * Fintype.card p.Y)) := by
  rw [p.S.a_eq, p.S.n_eq, p.lane_card]

def first : p.J := ⟨0, Nat.mul_pos Fintype.card_pos (Nat.succ_pos _)⟩

lemma mixers : ∃ m : p.J → p.Shear, Mixer.Good m :=
  Mixer.exists_good _ (Nat.succ_pos _) (by
    rw [p.lane_card, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))

def mix : p.J → p.Shear := p.mixers.choose

lemma mix_good : Mixer.Good p.mix := p.mixers.choose_spec

/-! ### Coordinates -/

def highSplit : Binary p.S.h ≃ p.T × p.H :=
  let idx : Fin p.S.h ≃ (Fin p.r ⊕ Fin (p.S.h - p.r)) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le p.high])
  (idx.arrowCongr (Equiv.refl (ZMod 2))).trans (Equiv.sumArrowEquivProdArrow ..)

def split : p.S.Lane ≃+ p.T × p.Y where
  toEquiv := (p.highSplit.prodCongr (Equiv.refl p.L)).trans (Equiv.prodAssoc ..)
  map_add' _ _ := rfl

def word (l : p.S.Lane) : p.T := (p.split l).1

def rest (j : p.J) (l : p.S.Lane) : p.Y :=
  (p.split l).2 - p.mix j (p.word l)

def join (j : p.J) (t : p.T) (y : p.Y) : p.S.Lane :=
  p.split.symm (t, y + p.mix j t)

@[simp] lemma word_join (j : p.J) (t : p.T) (y : p.Y) :
    p.word (p.join j t y) = t := by simp [word, join]

@[simp] lemma rest_join (j : p.J) (t : p.T) (y : p.Y) :
    p.rest j (p.join j t y) = y := by simp [rest, word, join]

@[simp] lemma join_word_rest (j : p.J) (l : p.S.Lane) :
    p.join j (p.word l) (p.rest j l) = l := by simp [rest, join, word]

lemma lane_ext (j : p.J) {l l' : p.S.Lane} (hw : p.word l = p.word l')
    (hy : p.rest j l = p.rest j l') : l = l' := by
  simpa only [join_word_rest] using congrArg₂ (p.join j) hw hy

lemma word_add (l l' : p.S.Lane) : p.word (l+l') = p.word l + p.word l' := by
  rw [word, map_add]; rfl

lemma rest_add (j : p.J) (l l' : p.S.Lane) : p.rest j (l+l') = p.rest j l + p.rest j l' := by
  unfold rest
  rw [map_add, Prod.snd_add, word_add, map_add, add_sub_add_comm]

lemma word_shift (l : p.S.Lane) (u : p.L) : p.word (Rows.shift l u) = p.word l := rfl

lemma rest_shift (j : p.J) (l : p.S.Lane) (u : p.L) :
    p.rest j (Rows.shift l u) = Rows.shift (p.rest j l) u :=
  Prod.ext rfl (add_sub_right_comm _ _ _)

abbrev GroupIdx := p.Table × p.Y

def degroup (j : p.J) : (p.GroupIdx × p.T) ≃ p.S.Arc where
  toFun z := (z.1.1.1, z.1.1.2, p.join j z.2 z.1.2)
  invFun e := (((e.1,e.2.1), p.rest j e.2.2), p.word e.2.2)
  left_inv z := by simp
  right_inv e := by simp

/-! ### Probe -/

abbrev Queries := p.J × p.Table × p.H

def words : Fin p.R ≃ p.T := (Fintype.equivFin _).symm

-- query index is a high row of groups
abbrev probe : Probe p.S where
  I := p.Queries
  count := p.R
  arcs q k := p.degroup q.1 ((q.2.1, q.2.2, 0), p.words k)

lemma fits_probe (cap : ℕ) (h : p.R ≤ cap) : FitsProbe cap p.probe := by
  refine ⟨h, ?_⟩
  change Nat.card p.Queries ≤ _
  simp only [Nat.card_eq_fintype_card, Queries, J, Table, C, H, Fintype.card_prod,
    Fintype.card_fin, Binary.card, rowCount_eq]
  rw [mul_assoc p.S.d _ (2 ^ _)]
  gcongr
  · simpa [R, T] using h
  · exact Nat.sub_le ..

lemma laneTotal (i : p.Input) (j : p.J) (t : p.Table) (h : p.H) (u : p.L) :
    p.probe.laneTotal i.w (j,t,h) u = ∑ w, i.w (p.degroup j ((t,h,u),w)) := by
  conv => rhs; rw [← Equiv.sum_comp p.words]
  unfold Probe.laneTotal
  apply sum_congr rfl
  intro k _
  apply congrArg i.w
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change Rows.shift (p.join j (p.words k) (h,0)) u = p.join j (p.words k) (h,u)
  apply p.lane_ext j
  · rw [word_shift, word_join, word_join]
  · rw [rest_shift, rest_join, rest_join, Rows.shift_end]
    simp

variable (i : p.Input)

/-- Width tables in consumed-word + remaining-lane coordinates. -/
def load (t : p.Table) (w : p.T) (y : p.Y) : ℝ :=
  i.w (t.1,t.2,p.split.symm (w,y))

lemma block_eq (t : p.Table) (j : p.J) (y : p.Y) :
    Mixer.block (p.load i t) (p.mix j) y =
      ∑ w, (i.w (p.degroup j ((t,y),w)) : ℝ) := rfl

lemma load_energy :
    ∑ t, ∑ w, ∑ y, p.load i t w y ^ 2 = ∑ e, (i.w e : ℝ) ^ 2 := by
  let iso := ((Equiv.refl p.Table).prodCongr p.split.symm.toEquiv).trans
    (Equiv.prodAssoc ..)
  conv => rhs; rw [← Equiv.sum_comp iso, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  conv => rhs; rw [Fintype.sum_prod_type]
  rfl

/-- Mass of one table. -/
def mass (t : p.Table) : ℕ := ∑ l, i.w (t.1,t.2,l)

lemma center_eq (t : p.Table) :
    Mixer.center (p.load i t) = (p.mass i t : ℝ) / Fintype.card p.Y := by
  rw [mass, Nat.cast_sum, ← Equiv.sum_comp p.split.symm.toEquiv, Fintype.sum_prod_type]
  rfl

lemma mass_probe (j : p.J) (t : p.Table) :
    p.mass i t = ∑ h, p.probe.total i.w (j,t,h) := by
  let e : (p.Y × p.T) ≃ p.S.Lane := {
    toFun z := p.join j z.2 z.1
    invFun l := (p.rest j l, p.word l)
    left_inv z := by simp
    right_inv := p.join_word_rest j }
  rw [mass, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Probe.total, p.laneTotal]
  rfl

/-- Public score via probe. -/
def score (j : p.J) : ℕ := ∑ t : p.Table, ∑ h : p.H, p.probe.square i.w (j,t,h)

lemma score_eq (j : p.J) :
    (p.score i j : ℝ) = ∑ t, ∑ y, Mixer.block (p.load i t) (p.mix j) y ^ 2 := by
  simp only [score, Probe.square, Nat.cast_sum, Nat.cast_pow, laneTotal, block_eq]
  apply sum_congr rfl
  intro t _
  conv => rhs; rw [Fintype.sum_prod_type]

abbrev count := p.R * (p.q + p.S.h + 1)

/-- Tie-break. -/
def cost (j : p.J) : ℕ := j.val + p.count * p.score i j

lemma min_exists : ∃ j, ∀ k, p.cost i j ≤ p.cost i k := by
  obtain ⟨j, _, h⟩ := exists_min_image univ (p.cost i) ⟨p.first, mem_univ _⟩
  exact ⟨j, fun k => h k (mem_univ k)⟩

def best : p.J := (p.min_exists i).choose

lemma best_spec (k : p.J) : p.cost i (p.best i) ≤ p.cost i k :=
  (p.min_exists i).choose_spec k

lemma best_eq_iff (j : p.J) :
    p.best i = j ↔ ∀ k, p.cost i j ≤ p.cost i k := by
  refine ⟨fun h => h ▸ p.best_spec i, fun h => ?_⟩
  have he := congrArg (· % p.count) (le_antisymm (p.best_spec i j) (h _))
  simp only [cost, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (p.best i).isLt,
    Nat.mod_eq_of_lt j.isLt] at he
  exact Fin.ext he

lemma score_best (j : p.J) : p.score i (p.best i) ≤ p.score i j := by
  by_contra! h
  apply not_lt.mpr (p.best_spec i j)
  calc
    _ < p.count + p.count * p.score i j := Nat.add_lt_add_right j.isLt _
    _ = p.count * (1 + p.score i j) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ p.count * p.score i (p.best i) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.le_add_left ..

/-- Full-group load at best shear. -/
def total (g : p.GroupIdx) := Mixer.block (p.load i g.1) (p.mix (p.best i)) g.2

lemma variance_bound :
    ∑ g, (p.total i g - Mixer.center (p.load i g.1)) ^ 2 ≤
      3 * ∑ e, (i.w e : ℝ) ^ 2 := by
  rw [← load_energy, Fintype.sum_prod_type]
  apply p.mix_good (p.load i) (p.best i)
  intro j
  rw [← score_eq, ← score_eq]
  exact_mod_cast p.score_best i j

/-! ### Heavy bases -/

def baseMass (b : p.B) := ∑ c, p.mass i (c,b)

lemma sum_baseMass : ∑ b, p.baseMass i b ≤ p.X := by
  calc
    _ = ∑ e, i.w e := by
      unfold baseMass mass
      rw [sum_comm]
      conv => rhs; rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      conv => rhs; rw [Fintype.sum_prod_type]
    _ ≤ _ := by
      have h : (∑ e, (i.w e : ℝ)) ^ 2 ≤ (p.X : ℝ)^2 :=
        sq_sum_le_card_mul_sum_sq.trans (by rw [card_univ]; exact i.load)
      exact_mod_cast le_of_sq_le_sq h (Nat.cast_nonneg ..)

def heavy (b : p.B) : Bool :=
  decide (factor p.S.d p.r * p.X < p.N * p.baseMass i b)

lemma light_mass (t : p.Table) (h : p.heavy i t.2 = false) :
    p.N * p.mass i t ≤ factor p.S.d p.r * p.X := by
  simp only [heavy, decide_eq_false_iff_not, not_lt] at h
  refine (Nat.mul_le_mul_left _ ?_).trans h
  exact single_le_sum (f := fun c => p.mass i (c,t.2)) (fun _ _ => Nat.zero_le _) (mem_univ t.1)

lemma heavy_count :
    factor p.S.d p.r * ∑ b, (p.heavy i b).toNat ≤ p.N := by
  apply Nat.le_of_mul_le_mul_right _ p.xpos
  calc
    _ ≤ p.N * ∑ b, p.baseMass i b := by
      rw [mul_sum, sum_mul, mul_sum]
      apply sum_le_sum
      intro b _
      unfold heavy
      by_cases h : factor p.S.d p.r * p.X < p.N * p.baseMass i b
      · simpa only [decide_eq_true h, Bool.toNat_true, mul_one] using h.le
      · simp [h]
    _ ≤ _ := Nat.mul_le_mul_left _ (p.sum_baseMass i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack.Spec
