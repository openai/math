module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Laurent.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Powers

/-!
# Monomial seams by Laurent expansion
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

/-! ## Bounded inputs (optionally with a support constraint) -/

namespace Geometry

variable (D : Geometry I X)

/-- Bounded arrays supported on a zone. -/
def boundedIn (b : Zone I) : Laurent.Space I X where
  carrier := {x | D.Bdd x ∧ (D.cut b).act x = x}
  zero_mem' := ⟨D.bdd_zero, map_zero _⟩
  add_mem' h k := ⟨h.1.add k.1, by rw [map_add, h.2, k.2]⟩
  neg_mem' h := ⟨h.1.neg, by rw [map_neg, h.2]⟩

variable {D} {b : Zone I} {x : Series I X}

lemma boundedIn_top : x ∈ D.boundedIn ⊤ ↔ D.Bdd x :=
  ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩

lemma boundedIn_slab {f : Form I} {a s : ℝ} :
    x ∈ D.boundedIn (b ⊓ slab f a (a+s)) ↔ x ∈ D.boundedIn b ∧ D.Ribbon f a s x := by
  simp [boundedIn, Ribbon, ← D.zone, eventually_and, and_assoc]

lemma stable_boundedIn {M : LM I (End X)} (hm : D.Level M total)
    (hc : Commute M (D.cut b)) :
    Laurent.Stable (D.boundedIn b) M :=
  fun _ hx => ⟨hm.bdd hx.1, by rw [exchange hc.symm, hx.2]⟩

lemma stable_boundedIn_top {M : LM I (End X)} (hm : D.Level M total) :
    Laurent.Stable (D.boundedIn ⊤) M :=
  stable_boundedIn hm (by simp)

end Geometry

/-! ## Integer shifts -/

namespace Translation

variable {N : Net I X} {r s : ℝ} (m : Translation N r s)

def unit (e : Edge I) : (LM I (End X))ˣ where
  val := m.U e
  inv := m.U e.rev
  val_inv := m.flip e
  inv_val := m.flip' e

/-- Integer power at an edge. -/
def jump (e) (i : ℤ) := (m.power i).U e

lemma jump_zero (e) : m.jump e 0 = 1 := pow_zero _

lemma jump_one (e) : m.jump e 1 = m.U e := pow_one _

lemma jump_unit (e) (i : ℤ) : m.jump e i = ↑(m.unit e ^ i) := by
  cases i with
  | ofNat n =>
    change m.U e ^ n = ↑(m.unit e ^ (n:ℤ))
    simp [unit]
  | negSucc n =>
    rw [jump, power_negSucc, zpow_negSucc, ← inv_pow]
    simp [unit]

lemma jump_add (e i j) : m.jump e (i+j) = m.jump e i * m.jump e j := by
  simp [jump_unit, zpow_add]

lemma jump_commute {e M} (h : Commute (m.U e) M) (i) : Commute (m.jump e i) M := by
  rw [jump_unit]
  exact Commute.units_zpow_left h i

lemma jump_ribbon {e : Edge I} {a d x} (h : N.Ribbon (ax e.i) a d x) (i : ℤ) :
    N.Ribbon (ax e.i) (a+i*s) d ((m.jump e i).act x) :=
  ((m.power i).slides_i e).ribbon h

/-! ## Strip coordinates -/

/-- Shift back and cut to the initial strip. -/
def sample (e : Edge I) (a : ℝ) (i : ℤ) : LM I (End X) :=
  N.cut (slab (ax e.i) a (a+s)) * m.jump e (-i)

variable {e : Edge I} {x : Series I X} {a : ℝ}

private lemma sample_zero (hs : 0 < s) (i) :
    (m.sample e a i).act x = 0 ↔
      ∀ᶠ v in N.supp x, ⌊(v e.i - a)/s⌋ ≠ i := by
  rw [sample, LM.act_mul, ← N.outside, jump, transport, eventually_map]
  refine eventually_congr (Eventually.of_forall fun v => not_congr ?_)
  rw [mem_slab, ax_apply, Pi.add_apply, stride_i, Int.cast_neg,
    Set.mem_Ico, Int.floor_eq_iff, le_div_iff₀ hs, div_lt_iff₀ hs]
  apply and_congr <;> constructor <;> intro <;> linarith

lemma sample_finite_detect (hs : 0 < s) (hx : N.Bdd x) (e a) :
    {i | (m.sample e a i).act x ≠ 0}.Finite ∧
    ((∀ i, (m.sample e a i).act x = 0) → x = 0) := by
  obtain ⟨lo, hi, h⟩ := hx.tight (ax e.i)
  let S := Finset.Icc ⌊(lo-a)/s⌋ ⌊(hi-a)/s⌋
  have k : ∀ᶠ v in N.supp x, ⌊(v e.i - a)/s⌋ ∈ S := by
    filter_upwards [h] with v hv
    rw [ax_apply] at hv
    rcases hv with ⟨_,_⟩
    rw [Finset.mem_Icc]
    constructor <;> gcongr
  constructor
  · refine S.finite_toSet.subset ?_
    intro i nz
    by_contra hi
    exact nz ((m.sample_zero hs i).mpr (k.mono fun _ hk eq => hi (eq ▸ hk)))
  · intro z
    have l := (eventually_all_finset S).mpr fun i _ => (m.sample_zero hs i).mp (z i)
    exact N.eq_zero ((k.and l).mono fun _ hk => hk.2 _ hk.1 rfl)

lemma sample_range (hs : 0 < s) {d : ℕ} (hx : N.Ribbon (ax e.i) a (d*s) x) (i)
    (nz : (m.sample e a i).act x ≠ 0) :
    0 ≤ i ∧ i < d := by
  by_contra bad
  apply nz
  rw [sample_zero _ hs]
  filter_upwards [hx] with v hv
  rw [ax_apply] at hv
  intro eq
  apply bad
  rw [← eq, Int.le_floor, Int.floor_lt, Int.cast_zero, Int.cast_natCast,
    le_div_iff₀ hs, div_lt_iff₀ hs]
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

lemma sample_single (hs : 0 < s) (hx : N.Ribbon (ax e.i) a s x) (i j) :
    (m.sample e a i).act ((m.jump e j).act x) = if i = j then x else 0 := by
  rw [← LM.act_mul, sample, mul_assoc, ← jump_add]
  split
  · next eq => rw [eq, neg_add_cancel, jump_zero, mul_one, hx.proj]
  · rw [show -i+j = -(i-j) by omega, ← sample]
    by_contra nz
    have k := m.sample_range hs (d := 1) (by simpa using hx) _ nz
    omega

lemma sample_shift (e a i x) :
    (m.sample e a i).act ((m.diff e).act x) =
      (m.sample e a (i-1)).act x - (m.sample e a i).act x := by
  rw [diff, LM.act_sub, LM.act_one, map_sub, ← jump_one, ← LM.act_mul, sample,
    mul_assoc, ← jump_add, show -i+1=-(i-1) by omega]
  rfl

variable {b : Zone I}

lemma stable_jump (hb : Commute (m.U e) (N.cut b)) (i) :
    Laurent.Stable (N.boundedIn b) (m.jump e i) :=
  Geometry.stable_boundedIn ((m.power i).level_total e) (m.jump_commute hb i)

lemma stable_diff (hb : Commute (m.U e) (N.cut b)) :
    Laurent.Stable (N.boundedIn b) (m.diff e) :=
  Geometry.stable_boundedIn (m.diff_level_total e) (hb.sub_left (.one_left _))

/-- Laurent presentation of bounded inputs. -/
def strips (hs : 0 < s) (hb : Commute (m.U e) (N.cut b)) (a) :
    Laurent.Coordinates (N.boundedIn b)
      (N.boundedIn (b ⊓ slab (ax e.i) a (a+s))) (m.diff e) where
  coef := m.sample e a
  term := m.jump e
  zero := m.jump_zero e
  stable := m.stable_diff hb
  shift i _ _ := m.sample_shift ..
  finite hx := (m.sample_finite_detect hs hx.1 ..).1
  detect hx := (m.sample_finite_detect hs hx.1 ..).2
  mem_coef hx i := by
    rw [Geometry.boundedIn_slab, sample, LM.act_mul]
    exact ⟨Geometry.stable_boundedIn (N.level_cut _ _) (N.commute ..)
      (m.stable_jump hb _ hx), N.ribbon_cut ..⟩
  mem_term hx i := m.stable_jump hb i (Geometry.boundedIn_slab.mp hx).1
  single hx := m.sample_single hs (Geometry.boundedIn_slab.mp hx).2

/-- Expansion for an input on d consecutive strips. -/
lemma consecutive (hs : 0 < s) (hb : Commute (m.U e) (N.cut b))
    (hx : x ∈ N.boundedIn b) {d : ℕ} (hr : N.Ribbon (ax e.i) a (d*s) x) :
    ∃ g : Fin d → Series I X,
      (∀ i, g i ∈ N.boundedIn (b ⊓ slab (ax e.i) a (a+s))) ∧
      orbitSum (m.diff e) g = x :=
  (m.strips hs hb a).expand hx (m.sample_range hs hr)

lemma ribbon_orbit (hs : 0 ≤ s) {d : ℕ} {g : Fin d → Series I X}
    (hg : ∀ i, N.Ribbon (ax e.i) a s (g i)) :
    N.Ribbon (ax e.i) a (d*s) (orbitSum (m.diff e) g) := by
  refine Geometry.Ribbon.sum fun i _ => ((m.slides_i _).ribbon_diff hs (hg i) i).widen ?_
  have : (i.val : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
  linarith [mul_le_mul_of_nonneg_right this hs]

end Translation

/-! ## Monomial seam -/

namespace Translation

variable {N : Net I X} {s : ℝ} {m : Translation N s s} {e : Edge I}
    {x : Series I X}

/-- The seam kernel at width d s, on bounded arrays, is exactly
the image of (U-1)^d there. -/
lemma Thin.seam (h : m.Thin e) (hs : 0 < s) (d : ℕ) :
    N.Bdd x ∧ N.Same e (d*s) x 0 ↔
      ∃ y, N.Bdd y ∧ (m.diff e ^ d).act y = x := by
  have zero y : N.Same e (d*s) ((m.diff e ^ d).act y) 0 := by
    rw [Net.Same, ← LM.act_mul, h d, LM.act_zero, map_zero]
  constructor
  · rintro ⟨hx, k⟩
    obtain ⟨g, hg, y, hy, rfl⟩ :=
      (m.strips hs (e := e) (by simp) 0).division.expand (Geometry.boundedIn_top.mpr hx) d
    refine ⟨y, hy.1, ?_⟩
    have t := k.sub_zero (zero y)
    rw [add_sub_cancel_right] at t
    have r := m.ribbon_orbit hs.le (fun i => (Geometry.boundedIn_slab.mp (hg i)).2)
    rw [t.eq_zero r, zero_add]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨((m.diff_level_total e).pow d).bdd hy, zero y⟩

end Translation
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
