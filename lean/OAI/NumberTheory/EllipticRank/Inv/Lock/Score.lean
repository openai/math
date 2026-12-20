module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Ready
public import OAI.NumberTheory.EllipticRank.Inv.Probe
public import OAI.NumberTheory.EllipticRank.Inv.Price.Marginal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace State

/-- A cheap step cannot much decrease a bounded score, after
possibly moving a little.
Otherwise could decrease F² times and stay within radius d. -/
theorem settle (x : State W) {d : ℝ} (hd : 0 ≤ d) (f : State W → ℝ)
    (bd : ∀ y, x.Below d y → |f y| ≤ (P.s.T : ℝ)^20) :
    ∃ y, x.Below (d/4) y ∧ ∀ z, y.Below (d / (P.s.F : ℝ)^3) z →
      f y ≤ f z + (P.s.F : ℝ)⁻¹ := by
  by_contra! bad
  have loop (n : ℕ) (hn : n ≤ P.s.F^2) :
      ∃ y, x.Below (n*d / (P.s.F : ℝ)^3) y ∧ f y ≤ f x - n / (P.s.F : ℝ) := by
    induction n with
    | zero => exact ⟨x,x.below_refl.mono (by pay),by pay⟩
    | succ n ih =>
      obtain ⟨y,c,u⟩ := ih (by omega)
      obtain ⟨z,c',u'⟩ := bad y (c.mono (by pay (products := 2) [hn,hd]))
      exact ⟨z,(c.trans c').mono (by pay), by pay [u,u']⟩
  obtain ⟨y,c,u⟩ := loop _ le_rfl
  pay [bd x (x.below_refl.mono hd),bd y (c.mono (by pay [hd])),u]

/-- Masked cold query value. -/
def value (x : State W) (μ : P.Mask) (A : P.QueryBlock) : ℝ :=
  x.w.cold (A.map μ.play)

end State

variable {C : P.Cabinet} {μ : P.Mask} {x y : State W} {d e : ℝ}

theorem Ready.small (r : Ready C μ x d) {l} (h : C.Small l) :
    x.w.Has (l.map μ.play.slot) :=
  r.has h.fits (by pay [h.size,r.deep])

theorem Ready.bound (r : Ready C μ x d) {A : P.QueryBlock} (h : C.Probe A) :
    |x.value μ A| ≤ (P.s.M : ℝ)^12 := by
  refine (x.sound.bound none (A.map μ.play) (r.small h.toSmall) (by pay)
    (h.clamp.map μ.play)).trans ?_
  rw [Block.slots_map]
  pay [r.total_le h.fits,h.size]

theorem Ready.decreases (r : Ready C μ x d) {A : P.QueryBlock} (h : C.Small A.slots)
    (cheap : x.Below e y) (low : e ≤ d/2) :
    y.value μ A ≤ x.value μ A :=
  (cheap.gap.preserves (s := d) (t := d/2) (by pay [low])).cold
    (r.rich h.fits) (by
      change (A.slots.size : ℝ) ≤ d/2
      pay [h.size,r.deep])

/-- Single mask ready throughout forward ball (including d-plenty throughout). -/
structure Tower (C : P.Cabinet) (μ : P.Mask) (x : State W) (d : ℝ) : Prop where
  nn : 0 ≤ d
  below {y : State W} : x.Below d y → Ready C μ y d

namespace Tower

theorem ready (t : Tower C μ x d) : Ready C μ x d :=
  t.below (x.below_refl.mono t.nn)

end Tower

/-- Stability inside a ball. -/
def Calm (μ : P.Mask) (x : State W) (d : ℝ) (A : P.QueryBlock) : Prop :=
  ∀ ⦃y z : State W⦄, x.Below d y → x.Below d z →
    y.value μ A ≤ z.value μ A + (P.s.F : ℝ)⁻¹

theorem Calm.sub {A : P.QueryBlock} (h : Calm μ x d A) (c : x.Below e y)
    {r : ℝ} (low : e+r ≤ d) : Calm μ y r A :=
  fun _ _ c₁ c₂ => h ((c.trans c₁).mono low) ((c.trans c₂).mono low)

/-- Within readiness radius, settle sum of given cold probe values.
Individual prices can't increase; so each stabilizes in the resulting ball. -/
theorem Tower.stabilize (t : Tower C μ x d) (scores : Finset P.QueryBlock)
    (card : scores.card ≤ P.s.T^10) (probe : ∀ A ∈ scores, C.Probe A) :
    ∃ y, x.Below (d/4) y ∧ ∀ A ∈ scores, Calm μ y (d / (P.s.F : ℝ)^3) A := by
  let f (z : State W) := ∑ A ∈ scores, z.value μ A
  have bd (z) (c : x.Below d z) : |f z| ≤ (P.s.T : ℝ)^20 := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ <|
      fun A a => (t.below c).bound (probe A a)).trans ?_)
    rw [nsmul_eq_mul]
    pay [card]
  obtain ⟨y,c,set⟩ := x.settle t.nn f bd
  have r := t.below (c.mono (by pay [t.nn]))

  refine ⟨y,c,?_⟩
  intro A a v z cv cz
  apply (r.decreases (probe A a).toSmall cv (by pay [t.nn])).trans
  rw [← sub_le_iff_le_add']
  refine (Finset.single_le_sum (f := fun B => y.value μ B - z.value μ B)
    (fun B b => sub_nonneg.mpr (r.decreases (probe B b).toSmall cz (by pay [t.nn]))) a).trans ?_
  rw [Finset.sum_sub_distrib]
  exact sub_le_iff_le_add'.mpr (set z cz)

end OAI.NumberTheory.EllipticRank.Inv.Palette
