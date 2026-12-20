module

public import OAI.NumberTheory.BSD.AG.Widths.Basic
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Rounding widths

`roundWidth J W` is a retraction onto good widths supported in J,
equivariant for addition of such widths, projection and (on divided
axes) substitutions. Only used for strict functoriality on formal
evaluations at arbitrary matrices; on actual widths in scope it
is the identity.

First project to real widths, then apply a Hamel retraction onto ℚ
for divided entries; ordinary diagonal entries are rounded down to
even integers.
-/

noncomputable section
namespace OAI.NumberTheory.BSD
namespace WidthRound

def rat : ℝ →ₗ[ℚ] ℚ :=
  (Algebra.linearMap ℚ ℝ).leftInverse

@[simp] lemma rat_ratCast (x : ℚ) : rat ↑x = x :=
  LinearMap.leftInverse_apply_of_inj
    (f := Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective) x

lemma rat_mul (x : ℚ) (y : ℝ) : rat (↑x * y) = x * rat y :=
  rat.map_smul x y

/-- Hamel retraction to Gaussian rationals. -/
def hamel : ℂ →+ ℂ where
  toFun z := ⟨rat z.re, rat z.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' _ _ := by apply Complex.ext <;> simp

@[simp] lemma hamel_re (z : ℂ) : (hamel z).re = rat z.re := rfl

@[simp] lemma hamel_im (z : ℂ) : (hamel z).im = rat z.im := rfl

lemma hamel_mem (z : ℂ) : hamel z ∈ QI :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

lemma hamel_eq {z : ℂ} (hz : z ∈ QI) : hamel z = z := by
  obtain ⟨⟨_, hr⟩, ⟨_, hi⟩⟩ := hz
  apply Complex.ext <;> simp [hr, hi]

lemma hamel_star (z : ℂ) : hamel (star z) = star (hamel z) := by
  apply Complex.ext <;> simp

lemma hamel_mul_left {z : ℂ} (hz : z ∈ QI) (w : ℂ) :
    hamel (z * w) = z * hamel w := by
  obtain ⟨⟨_, hr⟩, ⟨_, hi⟩⟩ := hz
  apply Complex.ext <;> simp [hr, hi, rat_mul]

lemma hamel_mul_right (z : ℂ) {w : ℂ} (hw : w ∈ QI) :
    hamel (z * w) = hamel z * w := by
  rw [mul_comm z, hamel_mul_left hw, mul_comm]

/-- Round ordinary diagonal entry. -/
def ord (z : ℂ) : ℂ := 2 * ⌊z.re / 2⌋

@[simp] lemma ord_im (z : ℂ) : (ord z).im = 0 := by simp [ord]

lemma ord_even (z : ℂ) : ord z / 2 ∈ ZI := by
  rw [ord, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  exact intCast_mem ZI _

lemma ord_mem (z : ℂ) : ord z ∈ QI :=
  zi_le_qi (mem_ZI_of_half (ord_even _))

@[simp] lemma ord_zero : ord 0 = 0 := by simp [ord]

lemma ord_add (z : ℂ) {w : ℂ} (hw : w / 2 ∈ ZI) (hw' : w.im = 0) :
    ord (z + w) = ord z + w := by
  obtain ⟨n, hn⟩ := real_mem_ZI hw (by simp [hw'])
  have hre : w.re / 2 = n := by simpa using congrArg Complex.re hn
  have hwn : 2 * (n : ℂ) = w := by rw [← hn, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [ord, Complex.add_re, add_div, hre, Int.floor_add_intCast,
    Int.cast_add, mul_add, hwn]
  rfl

def entry (i j : Axis) (z : ℂ) : ℂ :=
  if i = j ∧ i.div = false then ord z else hamel z

@[simp] lemma entry_zero (i j : Axis) : entry i j 0 = 0 := by simp [entry]

lemma entry_star (i j : Axis) (z : ℂ) :
    star (entry j i z) = entry i j (star z) := by
  by_cases h : i = j
  · subst j
    unfold entry
    split
    · simp [ord]
    · exact (hamel_star z).symm
  rw [entry, entry, ite_eq_right (fun e => h e.1.symm), ite_eq_right (fun e => h e.1), hamel_star]

def entries (W : Width) : Width where
  mat := .of fun i j => entry i j (W i j)
  finite' := by
    obtain ⟨s, t, hs, ht⟩ := W.finite'
    exact ⟨s, t, fun i j hi => by simp [hs hi], fun i j hj => by simp [ht hj]⟩

lemma entries_apply (W : Width) (i j : Axis) :
    entries W i j = entry i j (W i j) := rfl

@[simp] lemma entries_zero : entries 0 = 0 :=
  FMat.ext fun i j => entry_zero i j

variable {W : Width}

lemma good_entries (h : RealWidth W) : GoodWidth (entries W) where
  cross := by intro i j e; rw [entries_apply, h.cross e, entry_zero]
  ordinary := by intro i j hi e; rw [entries_apply, h.ordinary hi e, entry_zero]
  herm := by
    ext1 i j
    change star (entries W j i) = entries W i j
    rw [entries_apply, entry_star, entries_apply]
    change entry i j (star W i j) = _
    rw [h.herm]
  real := by
    intro i j hi
    rw [entries_apply, entry]
    split
    · exact ord_im _
    · simp [h.real hi]
  rat := by
    intro i j
    rw [entries_apply, entry]
    split
    · exact ord_mem _
    · exact hamel_mem _
  even := by
    intro i hi
    rw [entries_apply, entry, ite_eq_left ⟨rfl, hi⟩]
    exact ord_even _

lemma entries_add_good (V : Width) (h : GoodWidth W) :
    entries (V + W) = entries V + W := by
  ext1 i j
  rw [entries_apply, FMat.add_apply, FMat.add_apply, entries_apply]
  unfold entry
  split
  · rename_i hi
    rcases hi with ⟨rfl, hd⟩
    exact ord_add _ (h.even hd) (h.diag_im i)
  · rw [map_add, hamel_eq (h.rat i j)]

end WidthRound

/-- Class of substitutions for which rounding commutes with width
pullback. Ordinary block at most a partial permutation and unit scaling. -/
public structure RoundSubst (A : Width) : Prop extends GoodSubst A where
  adj : RealSubst (star A)
  norm : ∀ ⦃k i : Axis⦄, i.div = false → A k i ≠ 0 → star (A k i) * A k i = 1

namespace RoundSubst

open WidthRound

variable {A : Width} (h : RoundSubst A)
include h

lemma ordCase {k i : Axis} (di : i.div = false) (hk : A k i ≠ 0) :
    k.div = false :=
  Bool.eq_false_iff.mpr fun dk => hk (h.lower dk di)

lemma ordUnique {k l i : Axis} (di : i.div = false) (hk : A k i ≠ 0)
    (hne : l ≠ k) : A l i = 0 := by
  have e : (star A) i l = 0 :=
    h.adj.ordinary (h.ordCase di hk) (Ne.symm hne) (by simpa using hk)
  simpa using e

lemma pullOrd {k i : Axis} (di : i.div = false) (hk : A k i ≠ 0) (W : Width) :
    pullW A W i i = W k k := by
  obtain ⟨s, hs⟩ := A.exists_rows
  have hk' : k ∈ s := by by_contra e; exact hk (hs e)
  rw [hs.pullW_apply, Finset.sum_eq_single_of_mem k hk']
  · rw [Finset.sum_eq_single_of_mem k hk']
    · rw [mul_right_comm, h.norm di hk, one_mul]
    · intro l _ ne
      rw [h.ordUnique di hk ne, mul_zero]
  · intro l _ ne
    rw [h.ordUnique di hk ne]
    simp

lemma hamelPull {k l i j : Axis} (hij : ¬ (i = j ∧ i.div = false)) (z : ℂ) :
    hamel (star (A k i) * z * A l j) = star (A k i) * entry k l z * A l j := by
  rw [hamel_mul_right _ (h.rat _ _), hamel_mul_left (star_mem_QI (h.rat _ _))]
  by_cases hk : A k i = 0
  · simp [hk]
  by_cases hl : A l j = 0
  · simp [hl]
  have hkl : ¬ (k = l ∧ k.div = false) := by
    rintro ⟨rfl, dk⟩
    have di : i.div = false := by
      refine Bool.eq_false_iff.mpr fun hi => hk ?_
      simpa using h.adj.lower hi dk
    exact hl (h.ordinary di (fun e => hij ⟨e, di⟩) hk)
  rw [entry, ite_eq_right hkl]

lemma entries_pullW (W : Width) : entries (pullW A W) = pullW A (entries W) := by
  ext1 i j
  obtain ⟨s, hs⟩ := A.exists_rows
  rw [entries_apply]
  by_cases hij : i = j ∧ i.div = false
  · rcases hij with ⟨rfl, di⟩
    by_cases hz : ∀ k, A k i = 0
    · simp [hs.pullW_apply, hz]
    obtain ⟨k, hk⟩ := not_forall.mp hz
    rw [h.pullOrd di hk, h.pullOrd di hk, entries_apply]
    simp [entry, di, h.ordCase di hk]
  rw [entry, ite_eq_right hij]
  simp only [hs.pullW_apply, map_sum, h.hamelPull hij, entries_apply]

end RoundSubst

open WidthRound

public section

variable {I J : Scope} {A W : Width}

lemma GoodSubst.roundSubst (ha : GoodSubst A) (di : AllDiv I) (hs : A.Rows I) :
    RoundSubst A where
  toGoodSubst := ha
  adj := di.realSubst ha.toBlock.star hs.adj
  norm := by
    intro k i hi hk
    have : k ∈ I := by by_contra e; exact hk (hs e)
    exact (hk (ha.lower (di this) hi)).elim

lemma Renames.roundSubst {f : Axis → Axis} (h : Renames I f) :
    RoundSubst (graphW I f) where
  toGoodSubst := h.goodSubst
  adj := by
    have hne : ∀ {i k}, star (graphW I f) i k ≠ 0 → k ∈ I ∧ f k = i := by
      intro i k hk
      by_contra e
      apply hk
      rw [FMat.star_apply, FMat.graph_apply, ite_eq_right e, star_zero]
    exact {
      toBlock := h.goodSubst.toBlock.star
      lower := by
        intro i k hi hk
        by_contra e
        obtain ⟨hk', rfl⟩ := hne e
        rw [h.div _ hk', hk] at hi
        contradiction
      ordinary := by
        intro i k l _ ne hk
        by_contra hl
        obtain ⟨hk', rfl⟩ := hne hk
        obtain ⟨hl', he⟩ := hne hl
        exact ne (h.inj hk' hl' he.symm) }
  norm := by
    intro k i _ hk
    rw [FMat.graph_apply] at hk ⊢
    split at hk <;> simp_all

lemma RoundSubst.proj : RoundSubst (projW I) :=
  (Renames.id I).roundSubst

/-- Rounding arbitrary matrices onto valid widths in scope. -/
def roundWidth (J : Scope) (W : Width) : Width :=
  pullW (projW J) (entries (projectWidth W))

lemma good_roundWidth (J : Scope) (W : Width) : GoodWidthIn J (roundWidth J W) := by
  rw [roundWidth, pullW_proj]
  exact ⟨(good_entries (realWidth_projectWidth W)).restrict _, .restrict⟩

@[simp] lemma roundWidth_zero (J : Scope) : roundWidth J 0 = 0 := by
  simp [roundWidth]

lemma roundWidth_add (V : Width) (h : GoodWidthIn J W) :
    roundWidth J (V + W) = roundWidth J V + W := by
  rw [roundWidth, roundWidth, map_add, h.1.projectWidth_eq, entries_add_good _ h.1,
    pullW_add, h.2.pullW_proj]

lemma GoodWidthIn.roundWidth_eq (h : GoodWidthIn J W) : roundWidth J W = W := by
  simpa using roundWidth_add 0 h

@[simp] lemma roundWidth_roundWidth (J : Scope) (W : Width) :
    roundWidth J (roundWidth J W) = roundWidth J W :=
  (good_roundWidth _ _).roundWidth_eq

lemma roundWidth_pullW (ha : RoundSubst A) (hs : A.On I J) (W : Width) :
    roundWidth J (pullW A W) = pullW A (roundWidth I W) := by
  rw [roundWidth, roundWidth, projectWidth_pullW ha.toRealSubst ha.adj,
    ha.entries_pullW, pullW_pullW, pullW_pullW, hs.1.proj_mul, hs.2.mul_proj]

end

end OAI.NumberTheory.BSD
