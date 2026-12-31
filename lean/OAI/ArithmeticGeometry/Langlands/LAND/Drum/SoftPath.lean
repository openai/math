module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Plate
import OAI.NumberTheory.Langlands.Tensor.Calc

/-! # Soft branch comparison -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {F S R D C C' I : Type} [Field F]
    [Finite R] [Finite D] [Finite C] [Finite C'] [Finite I]
    {g : Price S F} (law : g.ScoreLaw .trivial)
    {Y : Format S R} {d : Format S D} {z : S} {b : ℝ}
    (plate : Plate g z Y d b)

include law in
lemma path_shift (X : Tri F R D C) {a : ℝ} (h : path g z Y d X ≤ ↑a) (c : ℝ) :
    path g z Y d (X.shift c) ≤ ↑(a+c) := by
  rw [WithBot.coe_add]
  exact (law.mono (path_local z Y d X) c (fun _ _ ↦ le_rfl)).trans (add_le_add_left h _)

private def mask (X : Tri F R D C) (m : C → I) (i : I) : Tri F R D C where
  mat := Matrix.of fun p c ↦ if m c = i then X.mat p c else 0
  score := X.score

include law plate in
private lemma split (X : Tri F R D C) (m : C → I) :
    path g z Y d X ≤ soft b (fun i ↦ path g z Y d (mask X m i)) := by
  cases nonempty_fintype I
  rw [path, show X.entries = fun p ↦ ∑ᶠ i, (mask X m i).entries p from
    funext (by simp [mask, Tri.entries, finsum_eq_sum_of_fintype])]
  obtain ⟨s,hz,hY,hd,h⟩ := plate
  refine (law.sum_le s ⟨_,hz⟩ ?_ _ (path_local ..)).trans
    (soft_parameter (by simpa [show (Tariff.trivial (K := F)).side = 0 from rfl] using h) _)
  intro x hx i j
  have : x ≠ z := by rintro rfl; exact hx hz
  simp [hY hx, hd hx, this]

include law in
omit [Finite I] in
private lemma branch (X : Tri F R D C) (m : C → I) (i : I) (X' : Tri F R D C')
    (f : C' → C) (inj : Function.Injective f)
    (onto : ∀ c, c ∈ Set.range f ↔ m c = i)
    (coeff : ∀ p c, X.mat p (f c) = X'.mat p c)
    (price : ∀ c, X.score (f c) = X'.score c) :
    path g z Y d (mask X m i) = path g z Y d X' := by
  symm
  refine law.pad (fun p ↦ (p.1,p.2.1,f p.2.2)) ⟨?_,?_,?_⟩ (path_local ..) (path_local ..)
    (fun _ _ ↦ (price _).symm)
  · simp [inj.eq_iff]
  · simp [mask, Tri.entries, coeff, ← onto]
  · rintro ⟨r,t,c⟩ h
    have : m c ≠ i := by
      intro e
      obtain ⟨c',rfl⟩ := (onto _).mpr e
      exact h ⟨(r,t,c'),rfl⟩
    simp [mask, Tri.entries, this]

include law plate

lemma path_orbit (hb : 0 ≤ b) (X : Tri F R D C) (σ : I → Equiv.Perm R)
    {a : ℝ} (h : ∀ i, path g z Y d (X.move (σ i)) ≤ ↑a) :
    path g z Y d (X.orbit σ) ≤ ↑(a+b*lg I) := by
  rw [WithBot.coe_add]
  refine (split law plate _ Prod.fst).trans (soft_le hb (fun i ↦ ?_))
  rw [branch law _ _ _ (X.move (σ i)) (Prod.mk i)
    (by exact fun _ _ e ↦ congrArg Prod.snd e) (by simp [eq_comm]) (by intros; rfl) (by intros; rfl)]
  exact h i

lemma path_cat (hb : 0 < b)
    (X : Tri F R D C) (X' : Tri F R D C') {a a' : ℝ}
    (h : path g z Y d X ≤ ↑a) (h' : path g z Y d X' ≤ ↑a') :
    path g z Y d (X.cat X') ≤ ↑(a + b * Real.exp ((a'-a)/b)) := by
  refine (split law plate _ (Sum.elim (fun _ ↦ true) (fun _ ↦ false))).trans ?_
  rw [← (strictMono_mass hb).le_iff_le, mass_soft hb, finsum_eq_sum_of_fintype, Fintype.sum_bool,
    branch law _ _ true X Sum.inl Sum.inl_injective (by rintro (_|_) <;> simp)
      (by intros; rfl) (by intros; rfl),
    branch law _ _ false X' Sum.inr Sum.inr_injective (by rintro (_|_) <;> simp)
      (by intros; rfl) (by intros; rfl)]
  refine (add_le_add ((strictMono_mass hb).monotone h)
    ((strictMono_mass hb).monotone h')).trans ?_
  have m (t : ℝ) : mass b ↑t = Real.exp (t/b) := by
    rw [mass, ← WithBot.coe_mul, wexp_coe]; congr 1; ring
  rw [m,m,m, add_div, mul_div_cancel_left₀ _ hb.ne', Real.exp_add]
  have e := Real.add_one_le_exp (Real.exp ((a'-a)/b))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le)
  rw [mul_add, ← Real.exp_add, ← add_div, add_sub_cancel, mul_one]
  exact (add_comm ..).le

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
