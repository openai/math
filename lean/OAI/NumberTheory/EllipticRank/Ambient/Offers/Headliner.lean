module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Masks
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

def Flyer.single (z : Scenery) (s : Stamp) (x y : ℝ) (A : z.Col) :
    Flyer z where
  s := s
  x j := if j = 0 then x else 0
  y := y
  A _ := A

namespace Playhouse
variable (z : Playhouse) (s : Slot) (x y : ℝˢ) (A : z.Col)

@[internal,trop_unfold] def Spot :=
  s.t ≤ z.master ∧ s.b ≤ z.master ∧ s.a⁻¹ ≤ z.master

@[internal,trop_unfold] def Size (x : ℝˢ) :=
  0 ≤ x ∧ x ≤ z.master

@[internal,trop_unfold] def Handy := z.high.priceB A ≤ z.master

/-- One column repeated; among input positions, only position 0 active. -/
@[internal] def card : Advert z :=
  ℙᵖ(Flyer.single P.toScenery s x y A)

@[simp] theorem card_s : (z.card s x y A).s = s := by pstd; rfl
@[simp] theorem card_x : (z.card s x y A).x 0 = x := by pstd; simp [Flyer.single]
theorem card_x' {j} (h : j ≠ 0) : (z.card s x y A).x j = 0 := by pstd with h; exact ite_eq_right h
@[simp] theorem card_y : (z.card s x y A).y = y := by pstd; rfl
@[simp] theorem card_A (j) : (z.card s x y A).A j = A := by pstd; rfl

@[simp] theorem card_total : (z.card s x y A).total = x := by
  pstd; simp [Flyer.single]

@[simp] theorem card_earn : (z.card s x y A).earn = x + y - s.mu := by
  simp [Advert.earn]

theorem size_zero : z.Size 0 := ⟨le_rfl,sq_nonneg _⟩

theorem size_master : z.Size z.master := ⟨sq_nonneg _,le_rfl⟩

theorem master_min : 2 ≤ z.master := by trop [z.facts.1]

theorem handy_zero : z.Handy 0 := by
  rw [Handy,z.high.priceB_zero]; exact sq_nonneg _

theorem handy_one : z.Handy 1 := by
  rw [Handy,z.high.priceB_one]; exact sq_nonneg _

variable {s x y A}

theorem card_fit (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y) (ha : z.Handy A) :
    (z.card s x y A).Fit := by
  simp only [Advert.Fit,card_s,card_y,card_A]
  refine ⟨fun j => ?_,hy.1,hy.2,hs.1,hs.2.1,hs.2.2,fun _ => ha⟩
  by_cases h : j = 0
  · rw [h,card_x]; exact hx
  · rw [card_x' _ _ _ _ _ h]; exact z.size_zero

/-- Pristine cube layout: pad 0, no output, incidental stamp. -/
@[internal] def cube (x : ℝˢ) := z.card default x 0 0

theorem cube_fit (hx : z.Size x) : (z.cube x).Fit := by
  refine z.card_fit ?_ hx z.size_zero z.handy_zero
  have h := z.master_min
  pstd with h
  refine ⟨le_trans ?_ h,h,le_trans ?_ h⟩
  · change 1 ≤ _; norm_num
  · change (1:ℝ)⁻¹ ≤ _; norm_num

@[internal] def tab := z.master + 2*z.master

theorem card_ready (s) (hx : z.Size x) (hy : z.Size y) (ha : z.Handy A) :
    (z.card s x y A).Ready z.tab := by
  have p := z.np
  have m : 0 < z.master := by trop [z.master_min]
  pstd with hx hy ha p m
  set q := P.bar^2
  change _ ≤ q at ha
  have q0 : 0 < q := m
  obtain ⟨d,h⟩ := commonPrice_exists
    (show commonPrice A < 2*q*P.n by rw [← div_lt_iff₀ p]; exact ha.trans_lt (by linarith))
  refine ⟨⟨d,(h 1).whole⟩, ⟨?_,fun _ σ => (h σ).integral⟩,?_,?_,?_⟩
  · exact fun e => (h 1).ne (congrArg Subtype.val e)
  · change 0 ≤ P.n * (q + 2*q : ℝ)
    positivity
  · intro j σ
    have t : (if j = 0 then x else 0) ≤ q := by split; exact hx.2; exact q0.le
    refine le_trans (add_le_add le_rfl (h σ).row) ?_
    change P.n * ((if j = 0 then x else 0) - 2*P.fold) + _ ≤ P.n * (q + 2*q)
    have : 0 ≤ P.fold := by unfold Scenery.fold; positivity
    nlinarith
  · refine le_trans (add_le_add le_rfl (h 1).house) ?_
    change P.n * (y - 2*P.fold) + _ ≤ P.n * (q + 2*q)
    have : 0 ≤ P.fold := by unfold Scenery.fold; positivity
    have : y ≤ q := hy.2
    nlinarith

variable [PrismAPI] [z.OffBook]

theorem cube_stock (hx : z.Size x) : (z.cube x).Stock x 0 := by
  simpa only [cube,card_total] using Advert.free (z.cube_fit hx) (by pstd; rfl)

theorem opened : z.Open := (z.cube_stock z.size_zero).choose

theorem card_stock (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y) (ha : z.Handy A) :
    (z.card s x y A).Stock (x+y-s.mu) ((z.card s x y A).fare z.tab) := by
  rw [← z.card_earn s x y A]
  exact Advert.mask (z.card_fit hs hx hy ha) (z.card_ready s hx hy ha)
    (by unfold tab; trop only [z.facts.1])

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
