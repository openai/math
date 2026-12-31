module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Tariff.Stack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Stamp

/-! # Tariffs up to arch fees -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {S : Type} [AddCommGroup S] [Module ℝ S]
variable {F G : Shape D.B S} {s t : S} {i : ℕ} {f g : Film} {c d : D.U}

open Filter

/-- Tariff up to an arch fee. -/
def Can (F : Shape D.B S) (i : ℕ) (f : Film) (c : D.U) (s : S) :=
  ∀ᶠ k : ℝ in atTop, Tariff F i f (c + k • D.H i) s

theorem Can.get (h : Can F i f c s) : ∃ k : ℝ, 0 ≤ k ∧ Tariff F i f (c+k • D.H i) s :=
  ((eventually_ge_atTop 0).and h).exists

theorem Can.meet (h : Can F i f c s) (g : Can G i f c s) :
    Can (F.meet G) i f c s :=
  (h.and g).mono fun _ ⟨h,g⟩ => h.meet g

variable [Lattice S] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable (hf : F.Regular)
include hf

theorem Tariff.can_of {k : ℝ} (h : Tariff F i f (c+k • D.H i) s) :
    Can F i f c s :=
  (eventually_ge_atTop k).mono fun _ hk =>
    h.mono hf (add_le_add le_rfl (smul_le_smul_of_nonneg_right hk (D.H_nonneg _)))

theorem Tariff.can (h : Tariff F i f c s) : Can F i f c s :=
  can_of hf (k := 0) (by simpa)

theorem Tariff.neg (h : Tariff F i f c s) : Tariff F i (-f) c s :=
  ⟨h.int.neg, fun hr => (D.twin_neg i h.int hr).move hf (h.move hr)⟩

namespace Can

theorem weaken (h : Can F i f c s) (hc : c ≤ d) (hs : t ≤ s) : Can F i f d t :=
  Eventually.mono h fun _ h => h.weaken hf (add_le_add hc le_rfl) hs

theorem mono (h : Can F i f c s) (hc : c ≤ d) : Can F i f d s :=
  h.weaken hf hc le_rfl

theorem add (h : Can F i f c s) (g' : Can F i g c s) : Can F i (f+g) c s := by
  obtain ⟨k,h,g'⟩ := (h.and g').exists
  apply Tariff.can_of hf (k := k + drip f g)
  rw [add_smul k (drip f g) (D.H i),← add_assoc]
  exact h.add hf g'

theorem neg (h : Can F i f c s) : Can F i (-f) c s := Eventually.mono h fun _ h => h.neg hf

theorem sub (h : Can F i f c s) (g' : Can F i g c s) : Can F i (f-g) c s := by
  rw [sub_eq_add_neg]; exact h.add hf (g'.neg hf)

theorem mul (h : Can F i f c s) (g' : Can F i g d t) :
    Can F i (f*g) (c+d) (s+t) := by
  obtain ⟨k,h,g'⟩ := (h.and g').exists
  apply Tariff.can_of hf (k := k+k)
  rw [add_smul k k (D.H i),add_add_add_comm]
  exact h.mul hf g'

theorem one (i : ℕ) : Can F i 1 0 0 := (Tariff.one hf i).can hf

theorem zero (i : ℕ) (c : D.U) (s : S) : Can F i 0 c s := by
  refine Tariff.can hf ⟨integral_zero, ?_⟩
  intro r hr
  rcases hr.eq_or_lt with rfl|hr
  · rw [D.T_zero i integral_zero,zero_smul,zero_smul]
    exact move_one F
  · rw [show D.T i 0 r = 0 from (D.ink i).write_zero r hr]
    exact (moves F _ _).zero_mem

theorem sum {ι : Type} (w : Finset ι) (p : ι → Film)
    (h : ∀ x ∈ w, Can F i (p x) c s) : Can F i (∑ x ∈ w, p x) c s := by
  classical
  induction w using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero hf i c s
  | @insert x w hx ih =>
    rw [Finset.sum_insert hx]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add hf (ih h.2)

theorem pow (h : Can F i f c s) (n : ℕ) :
    Can F i (f^n) ((n:ℝ) • c) ((n:ℝ) • s) := by
  obtain ⟨k,_,h⟩ := h.get
  apply Tariff.can_of hf (k := n * k)
  rw [mul_smul, ← smul_add (n:ℝ) c (k • D.H i)]
  exact h.pow hf n

theorem base (i : ℕ) (hint : Integral f) : Can F i f (D.dress i f) 0 :=
  Tariff.can_of hf (k := rate f) (by rw [← D.bill_eq]; exact Tariff.base hf _ hint)

theorem marked (i x : ℕ) : Can F i (X x) (D.sh (i,x)) 0 := (Tariff.marked hf i x).can hf

theorem scalar (i : ℕ) {a : K} (ha : IsIntegral ℤ a) : Can F i (C a) 0 0 := by
  simpa [dress_C] using base hf i (integral_C ha)

theorem constant (i : ℕ) {a : K} (ha : IsIntegral ℤ a) :
    Can F i (C a) (poi i (D.pin (Pin.log a))) 0 := by
  by_cases h : a = 0
  · rw [h,map_zero]
    exact zero hf _ _ _
  exact (Tariff.constant hf i ha h).can hf

theorem divide (hint : Integral f) {a : K} (ha : IsIntegral ℤ a) (hne : a ≠ 0)
    (h : Can F i (C a * f) c s) :
    Can F i f (c - poi i (D.pin (Pin.log a))) s :=
  Eventually.mono h fun _ h => by
    rw [sub_add_eq_add_sub]
    exact h.remove hf (integral_C ha) hint (fun _ => D.T_constant i ha hne)

theorem mul_scalar (h : Can F i f c s) {a : K} (ha : IsIntegral ℤ a) :
    Can F i (C a * f) c s := by
  simpa using (scalar hf i ha).mul hf h

theorem pay {p : S → D.U} (hp : Shape.Rate p)
    (hs : 0 ≤ s) (h : Can F i f (c-p s) s) : Can (F.pay p) i f c s :=
  Eventually.mono h fun _ h => Tariff.pay hf hp hs (by rwa [← sub_add_eq_add_sub])

theorem change {S' : Type} [AddCommGroup S'] [Module ℝ S']
    [Lattice S'] [IsOrderedAddMonoid S'] [PosSMulMono ℝ S']
    {p : S' → S} (hp : Shape.Rate p)
    {s : S'} (hs : 0 ≤ s) (h : Can F i f c (p s)) :
    Can (F.change p) i f c s :=
  Eventually.mono h fun _ h => h.change hf hp hs

omit hf

theorem triangle {F G : Shape D.B ℝ} (hf : F.Regular) (hg : G.Regular) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : Can F i f c t) (k : Can G i f c u) :
    Can (F.triangle G) i f c (t+u) :=
  (h.and k).mono fun _ ⟨h,k⟩ => h.triangle hf hg ht hu k

theorem joint {F G : Shape D.B (S × ℝ)} (hf : F.Regular) (hg : G.Regular) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : Can F i f c (s,t)) (k : Can G i f c (s,u)) :
    Can (F.joint G) i f c (s,t+u) :=
  (h.and k).mono fun _ ⟨h,k⟩ => h.joint hf hg ht hu k

end Can

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
