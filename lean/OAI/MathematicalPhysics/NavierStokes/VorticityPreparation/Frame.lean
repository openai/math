module

public import OAI.Analysis.AsymptoticField.Hyperfinite.ScheduleSignatures
public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Sum

/-!
# Diagonalizing the stencil budget

In addition to the stencil, arrange filters:

* The local filter χ acts by identity on bad tests.
* When used at long depth N, χ can be replaced even for
  full tests by a short-depth filter ψ.

Here these properties are stated as polynomial relations modulo
the respective annihilators. Arrange everything within budget.
The diagonalization lemma allows adding further cost requirements
about word constructions.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Polynomial

namespace VorticityPreparation.Asymptotic.Hyper

/-! ## Estimates on hyper-polynomials -/

def varPow (n : Hyper ℕ) : Hyper ℝ[X] := ⌜X ^ ↧n⌝

def constPoly (x : Hyper ℝ) : Hyper ℝ[X] := ⌜C ↧x⌝

def linPoly (x : Hyper ℝ) : Hyper ℝ[X] := ⌜X - C ↧x⌝

variable {n : Hyper ℕ} {p q : Hyper ℝ[X]} {x : Hyper ℝ}

theorem deg_mul_le : (p * q).natDegree ≤ p.natDegree + q.natDegree := by
  transfer i; exact natDegree_mul_le

theorem deg_neg : (-p).natDegree = p.natDegree := by
  transfer i; simp

theorem deg_add_le : (p + q).natDegree ≤ p.natDegree + q.natDegree := by
  transfer i; exact natDegree_add_le_of_degree_le (by omega) (by omega)

@[simp] theorem deg_varPow : (varPow n).natDegree = n := by transfer i; simp
@[simp] theorem deg_constPoly : (constPoly x).natDegree = 0 := by transfer i; simp

variable [Scale]

/-- Degree and coefficients subpower. -/
@[mk_iff] structure Cheap (p : Hyper ℝ[X]) : Prop where
  small : p.natDegree.Small
  coeff : ∀ i, (p.coeffAt i).Slow

/-- Degree standard, coefficients subpower. -/
structure Short (p : Hyper ℝ[X]) : Prop where
  cheap : (Cheap p)
  finite : p.natDegree.FiniteN

theorem cheap_varPow (h : n.Small) : (Cheap (varPow n)) := by
  refine ⟨by simpa, fun i => ?_⟩
  have : (varPow n).coeffAt i = 0 ∨ (varPow n).coeffAt i = 1 := by
    transfer j; rw [coeff_X_pow]; split <;> simp
  rcases this with l | l
  · rw [l]; exact Hyper.slow_zero
  · rw [l]; exact Hyper.slow_one

theorem Cheap.neg (h : (Cheap p)) : (Cheap (-p)) := by
  refine ⟨by rw [deg_neg]; exact h.small, fun i => ?_⟩
  rw [show (-p).coeffAt i = -p.coeffAt i by transfer j; simp]
  exact (h.coeff i).neg

theorem Cheap.add (h : (Cheap p))
    (g : (Cheap q)) : (Cheap (p + q)) := by
  refine ⟨(h.small.add g.small).mono deg_add_le, fun i => ?_⟩
  rw [show (p + q).coeffAt i = p.coeffAt i + q.coeffAt i by transfer j; simp]
  exact (h.coeff i).add (g.coeff i)

theorem Cheap.mul (h : (Cheap p))
    (g : (Cheap q)) : (Cheap (p * q)) := by
  have sm := (h.small.add g.small).mono (deg_mul_le (p := p) (q := q))
  refine ⟨sm, fun i => ?_⟩
  rcases lt_or_ge (p * q).natDegree i with lo | hi
  · rw [show (p * q).coeffAt i = 0 by transfer j [lo]; exact coeff_eq_zero_of_natDegree_lt lo]
    exact Hyper.slow_zero
  let s := ⌜Finset.antidiagonal ↧i⌝
  let f := ⌜fun z : ℕ × ℕ => (↧p).coeff z.1 * (↧q).coeff z.2⌝
  rw [show (p * q).coeffAt i = ⌜(↧s).sum ↧f⌝ by transfer j; exact coeff_mul ..]
  apply Hyper.Small.slow_sum
  · rw [show s.card = i + 1 by transfer j; simp]
    exact (sm.mono hi).add Hyper.small_one
  · intro z _
    rw [show f z = p.coeffAt z.fst * q.coeffAt z.snd by transfer j; rfl]
    exact (h.coeff _).mul (g.coeff _)

theorem Short.neg (h : (Short p)) : (Short (-p)) :=
  ⟨h.cheap.neg, by rw [deg_neg]; exact h.finite⟩

theorem Short.add (h : (Short p))
    (g : (Short q)) : (Short (p + q)) :=
  ⟨h.cheap.add g.cheap, (h.finite.add g.finite).mono deg_add_le⟩

theorem Short.sub (h : (Short p))
    (g : (Short q)) : (Short (p - q)) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem Short.mul (h : (Short p))
    (g : (Short q)) : (Short (p * q)) :=
  ⟨h.cheap.mul g.cheap, (h.finite.add g.finite).mono deg_mul_le⟩

theorem short_constPoly (h : x.Slow) : (Short (constPoly x)) := by
  have d : (constPoly x).natDegree.FiniteN := by rw [deg_constPoly]; exact Hyper.finiteN_zero
  refine ⟨⟨d.small, fun i => ?_⟩, d⟩
  have : (constPoly x).coeffAt i = 0 ∨
    (constPoly x).coeffAt i = x := by
    transfer j; rw [coeff_C]; split <;> simp
  rcases this with l | l
  · rw [l]; exact Hyper.slow_zero
  · rwa [l]

theorem short_zero : Short 0 := by
  rw [show 0 = constPoly 0 by transfer i; simp]
  exact short_constPoly Hyper.slow_zero

theorem short_one : Short 1 := by
  rw [show 1 = constPoly 1 by transfer i; simp]
  exact short_constPoly Hyper.slow_one

theorem short_linPoly (h : x.Slow) : (Short (linPoly x)) := by
  rw [show (linPoly x) = varPow 1 -
    (constPoly x) by transfer i; simp]
  apply Short.sub _ (short_constPoly h)
  exact ⟨cheap_varPow Hyper.small_one, by rw [deg_varPow]; exact Hyper.finiteN_one⟩

/-! ## Slot cost -/

omit [Scale] in
private theorem exists_max (p : ℝ[X]) : ∃ i, ∀ j, ‖p.coeff j‖ ≤ ‖p.coeff i‖ := by
  obtain ⟨i, _, h⟩ := (Finset.Iic p.natDegree).exists_max_image
    (fun i => ‖p.coeff i‖) (by simp)
  refine ⟨i, fun j => ?_⟩
  rcases lt_or_ge p.natDegree j with l | l
  · simp [coeff_eq_zero_of_natDegree_lt l]
  · exact h j (by simpa)

open Excursion

theorem Short.slot (h : (Short p)) (m : p.Monic) (k : ℕ) (b : n.Big) :
    SlotBound (Hyper.std k) n p := by
  refine ⟨m, ?_, ?_⟩
  · have hk : (Hyper.std k).FiniteN := ⟨k, rfl⟩
    exact (hk.mul ((Hyper.finiteN_two.mul (h.finite.add Hyper.finiteN_one)).ipow hk)).le b
  · obtain ⟨i, hi⟩ : ∃ i, ∀ j, (p.coeffAt j).hnorm ≤ (p.coeffAt i).hnorm := by
      transfer t; exact exists_max _
    simp only [Hyper.hnorm_real] at hi
    refine ⟨|p.coeffAt i| + 1, le_add_of_nonneg_left (abs_nonneg _), ?_,
      fun j => (hi j).trans (le_add_of_nonneg_right zero_le_one)⟩
    rw [Hyper.ipow_std]
    exact ((h.cheap.coeff _).abs.add Hyper.slow_one).pow k

/-! ## Division at contracting roots -/

/-- Division of a long polynomial, with short remainder. -/
def DividesWell (q : Hyper ℝ[X]) : Prop :=
  ∀ ⦃p : Hyper ℝ[X]⦄, Cheap p →
    ∃ f r, p = q * f + r ∧ (Cheap f) ∧
      f.natDegree ≤ p.natDegree ∧ (Short r)

theorem dividesWell_one : DividesWell 1 :=
  fun {p} hp => ⟨p, 0, by simp, hp, le_rfl, short_zero⟩

theorem DividesWell.mul (hp : (DividesWell p))
    (hq : (DividesWell q)) (h : (Short p)) :
    (DividesWell (p * q)) := by
  intro a ha
  obtain ⟨f, r, e, c, d, s⟩ := hp ha
  obtain ⟨g, t, e', c', d', s'⟩ := hq c
  exact ⟨g, p * t + r, by rw [e, e']; ring, c', d'.trans d, (h.mul s').add s⟩

theorem dividesWell_linPoly (hx : x.hnorm ≤ 1) :
    (DividesWell (linPoly x)) := by
  intro p hp
  let f := ⌜↧p /ₘ (X - C ↧x)⌝
  have d : f.natDegree ≤ p.natDegree := by
    transfer i
    rw [natDegree_divByMonic _ (monic_X_sub_C _)]
    exact Nat.sub_le ..
  -- Even with long degree: quotient coefficients use powers of the root.
  have cheap : (Cheap f) := by
    refine ⟨hp.small.mono d, fun i => ?_⟩
    let s := ⌜Finset.Icc (↧i + 1) (↧p).natDegree⌝
    let g := ⌜fun j => ↧x ^ (j - (↧i + 1)) * (↧p).coeff j⌝
    rw [show f.coeffAt i = ⌜(↧s).sum ↧g⌝ by transfer k; exact coeff_divByMonic_X_sub_C ..]
    apply Hyper.Small.slow_sum
    · exact hp.small.mono (by transfer k; rw [Nat.card_Icc]; omega)
    intro j _
    rw [show g j = x.ipow (j - (i + 1)) * p.coeffAt j by transfer k; rfl]
    refine Hyper.Slow.mul ((Hyper.slow_one (K := ℝ)).of_hnorm_le ?_) (hp.coeff j)
    transfer k [hx]
    rw [norm_one, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  let r := ⌜↧p %ₘ (X - C ↧x)⌝
  have e : r + (linPoly x) * f = p := by
    transfer i; exact modByMonic_add_div ..
  refine ⟨f, r, by rw [add_comm, e], cheap, d, ?_, ⟨0, ?_⟩⟩
  · have xs := (Hyper.slow_one (K := ℝ)).of_hnorm_le (x := x) (by simpa using hx)
    rw [← eq_sub_iff_add_eq] at e
    rw [e, sub_eq_add_neg]
    exact hp.add ((short_linPoly xs).cheap.mul cheap).neg
  · transfer i
    rw [modByMonic_X_sub_C_eq_C_eval, natDegree_C]

end VorticityPreparation.Asymptotic.Hyper

namespace VorticityPreparation.LaunchDepth.Peel

open Analysis.AsymptoticField Asymptotic.Hyper

section

/-! ## Short Bézout combinations -/

variable [Scale]
variable {p q r : Hyper ℝ[X]} {x y : Hyper ℝ}

def Bez (p q : Hyper ℝ[X]) : Prop :=
  ∃ u v : Hyper ℝ[X], Short u ∧ (Short v) ∧ p * u + q * v = 1

theorem Bez.symm : Bez p q → Bez q p
  | ⟨u, v, a, b, e⟩ => ⟨v, u, b, a, (add_comm ..).trans e⟩

theorem bez_one : Bez 1 p :=
  ⟨1, 0, short_one, short_zero, by simp⟩

theorem Bez.mul (h : Bez p r) (g : Bez q r) (s : (Short p)) : Bez (p * q) r := by
  obtain ⟨u, v, a, b, e⟩ := h
  obtain ⟨u', v', a', b', e'⟩ := g
  refine ⟨u * u', v + p * u * v', a.mul a', b.add ((s.mul a).mul b'), ?_⟩
  calc
    _ = p * u * (q * u' + r * v') + r * v := by ring
    _ = 1 := by rw [e', mul_one, e]

omit [Scale] in
private theorem lin (x y : ℝ) (h : x ≠ y) :
    (X - C x) * C ((y - x)⁻¹) + (X - C y) * (-C ((y - x)⁻¹)) = 1 := by
  calc
    _ = (C y - C x) * C ((y - x)⁻¹) := by ring
    _ = 1 := by rw [← C_sub, ← C_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h.symm), C_1]

theorem bez_lin (h : x ≠ y) (g : ((y - x)⁻¹).Slow) :
    Bez (linPoly x) (linPoly y) := by
  refine ⟨_, _, short_constPoly g, (short_constPoly g).neg, ?_⟩
  transfer i [h]; exact lin _ _ h

/-- Ordinary finite products (so repetitions allowed). -/
inductive Generated (A : Set (Hyper ℝ)) : Hyper ℝ[X] → Prop
  | one : Generated A 1
  | lin {x : Hyper ℝ} : x ∈ A → x.Slow → Generated A (linPoly x)
  | mul {p q : Hyper ℝ[X]} : Generated A p → Generated A q → Generated A (p * q)

variable {A B : Set (Hyper ℝ)}

theorem Generated.short (h : Generated A p) : (Short p) := by
  induction h with
  | one => exact short_one
  | lin _ s => exact short_linPoly s
  | mul _ _ ih hj => exact ih.mul hj

theorem Generated.pow (h : Generated A p) (k : ℕ) : Generated A (p ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one
  | succ k ih => rw [pow_succ]; exact ih.mul h

omit [Scale] in
theorem monic_mul (hp : p.Monic) (hq : q.Monic) : (p * q).Monic := by
  transfer i [hp, hq]; exact hp.mul hq

theorem Generated.monic (h : Generated A p) : p.Monic := by
  induction h with
  | one => transfer i; exact monic_one
  | lin => transfer i; exact monic_X_sub_C _
  | mul _ _ ih hj => exact monic_mul ih hj

theorem Generated.bez (h : Generated A p) (h' : Generated B q) (hr : Excursion.SeparatedRoots A B) :
    Bez p q := by
  induction h with
  | one => exact bez_one
  | lin hx _ =>
    apply Bez.symm
    induction h' with
    | one => exact bez_one
    | lin hy _ => exact (bez_lin (hr.apart _ hx _ hy).1 (hr.apart _ hx _ hy).2).symm
    | mul h _ ih hj => exact ih.mul hj h.short
  | mul h _ ih hj => exact ih.mul hj h.short

theorem neg_bound (hr : Excursion.SeparatedRoots A B) (hx : x ∈ A) : x.hnorm ≤ 1 := by
  have := hr.weak _ hx
  rw [Hyper.hnorm_real]; linarith

theorem neg_slow (hr : Excursion.SeparatedRoots A B) : ∀ x ∈ A, x.Slow := by
  intro x hx
  exact (Hyper.slow_one (K := ℝ)).of_hnorm_le (by simpa using neg_bound hr hx)

theorem Generated.dividesWell (h : Generated A p) (hr : Excursion.SeparatedRoots A B) :
    (DividesWell p) := by
  induction h with
  | one => exact dividesWell_one
  | lin hx _ => exact dividesWell_linPoly (neg_bound hr hx)
  | mul h _ ih hj => exact ih.mul hj h.short

theorem gen_roots (h : ∀ x ∈ A, x.Slow) (s : Finset A) :
    ∃ p, Generated A p ∧ ∀ x ∈ s, p.evalAt x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, .one, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨p, hp, g⟩ := ih
    refine ⟨_, hp.mul (.lin a.property (h _ a.property)), fun x hx => ?_⟩
    rw [show (p * (linPoly a.val)).evalAt x =
      p.evalAt x * (x.val - a.val) by transfer i; simp]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · rw [g x hx, zero_mul]

end

/-! ## Local and short filters -/

structure Frame where
  s : Excursion.Stencil
  χ : Hyper ℝ[X]
  ψ : Hyper ℝ[X]

abbrev Frame.d (z : Frame) := z.s.slots

/-- Room to add shifts to base depths N (or j). -/
def room (j : Hyper ℕ) : Hyper ℕ := ⌜↧j / 2⌝

variable {j N : Hyper ℕ}

theorem room_big (h : j.Big) : (room j).Big := by
  intro k; have l := h (2 * k); transfer i [l]; omega

theorem room_le : room j + room j ≤ j := by transfer i; omega

variable [Scale]

/-- Budget to use a polynomial next to a base depth. -/
@[mk_iff] structure Light (j : Hyper ℕ) (p : Hyper ℝ[X]) : Prop where
  cheap : (Cheap p)
  deg : p.natDegree ≤ room j

/-- Affordable multiple of an annihilator q. -/
def Multiple (r : Hyper ℕ) (q p : Hyper ℝ[X]) : Prop :=
  ∃ u : Hyper ℝ[X], p = u * q ∧ (Cheap u) ∧ u.natDegree + q.natDegree ≤ r

@[mk_iff] structure Budget (j N : Hyper ℕ) (z : Frame) : Prop where
  small : z.d.Small
  neg : Excursion.SlotBound z.d j z.s.neg
  both : Excursion.SlotBound z.d j z.s.both
  local_filter : Light j z.χ
  short_filter : Light j z.ψ
  bad : Multiple (room j) z.s.badPower (z.χ - 1)
  full : Multiple ((N - j) + room j) z.s.fullPower (varPow (N - j) * z.χ - z.ψ)

structure FiniteFrame (z : Frame) : Prop where
  d : z.d.FiniteN
  local_filter : (Short z.χ)
  short_filter : (Short z.ψ)

variable {A B : Set (Hyper ℝ)}

/-- At standard cutoff, with factors generated by finitely many roots. -/
theorem finite_budget (hr : Excursion.SeparatedRoots A B)
    (hj : j.Big) (hN : N.Small)
    {a b} (ha : Generated A a) (hb : Generated B b) (k : ℕ) :
    ∃ z : Frame, z.s = ⟨a, b, Hyper.std k⟩ ∧ Budget j N z ∧ FiniteFrame z := by
  let p := a ^ k
  let q := b ^ k
  let s : Excursion.Stencil := ⟨a, b, Hyper.std k⟩
  have bad : s.badPower = p := Hyper.ipow_std ..
  have full : s.fullPower = p * q := (Hyper.ipow_std ..).trans (mul_pow a b k)
  have hp : Generated A p := ha.pow k
  have hq : Generated B q := hb.pow k
  have ps := hp.short
  have qs := hq.short

  -- Choose χ isolating p: short, multiple of q, one modulo p.
  -- Then ψ := r * χ for r ≡ L modulo p.
  let L := varPow (N - j)
  obtain ⟨u, v, us, vs, bez⟩ := hp.bez hq hr
  obtain ⟨f, r, div, fc, fd, rs⟩ := hp.dividesWell hr
    (show (Cheap L) from cheap_varPow (hN.sub j))
  let χ := q * v
  have c := qs.mul vs
  have w := rs.mul c
  have big := room_big hj
  refine ⟨⟨s, χ, r * χ⟩, rfl, ?_, ⟨⟨k, rfl⟩, c, w⟩⟩
  rw [budget_iff]
  dsimp only
  rw [bad, full]
  refine ⟨Hyper.small_std _,
    ha.short.slot ha.monic k hj,
    (ha.short.mul hb.short).slot (monic_mul ha.monic hb.monic) k hj,
    ⟨c.cheap, c.finite.le big⟩, ⟨w.cheap, w.finite.le big⟩,
    ⟨-u, ?_, us.neg.cheap, (us.neg.finite.add ps.finite).le big⟩,
    ⟨v * f, ?_, vs.cheap.mul fc, ?_⟩⟩
  · rw [← bez]
    dsimp only [χ]
    ring
  · change L * χ - _ = _
    rw [div]
    dsimp only [χ]
    ring
  · have fd' : f.natDegree ≤ N - j := fd.trans_eq deg_varPow
    calc
      _ ≤ (v.natDegree + f.natDegree) + (p * q).natDegree :=
        add_le_add deg_mul_le le_rfl
      _ = f.natDegree + (v.natDegree + (p * q).natDegree) := by ac_rfl
      _ ≤ _ := add_le_add fd' ((vs.finite.add (ps.mul qs).finite).le big)

/-! ## Countable diagonalization -/

/-- Pack for diagonalization. -/
structure Packed where
  neg : ℝ[X]
  pos : ℝ[X]
  slots : ℕ
  χ : ℝ[X]
  ψ : ℝ[X]

def unpack (z : Hyper Packed) : Frame :=
  ⟨⟨⌜(↧z).neg⌝, ⌜(↧z).pos⌝, ⌜(↧z).slots⌝⟩, ⌜(↧z).χ⌝, ⌜(↧z).ψ⌝⟩

omit [Scale] in
theorem unpack_surjective : Function.Surjective unpack := by
  rintro ⟨⟨a, b, d⟩, u, v⟩
  refine ⟨⌜Packed.mk ↧a ↧b ↧d ↧u ↧v⌝, ?_⟩
  simp only [unpack, Frame.mk.injEq, Excursion.Stencil.mk.injEq]
  transfer i; simp

mk_iff_of_inductive_prop OAI.Analysis.AsymptoticField.Hyperfinite.Excursion.SlotBound
  OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.slotBound_iff

theorem closed_budget : Hyper.Closed (fun z => Budget j N (unpack z)) := by
  simp only [budget_iff, light_iff, Multiple, cheap_iff, LaunchDepth.slotBound_iff, abs_le]
  hyper_closed

private def Constraint : ℕ ⊕ A ⊕ B → Excursion.Stencil → Prop
  | .inl n, s => Hyper.std n ≤ s.slots
  | .inr (.inl x), s => s.neg.evalAt x = 0
  | .inr (.inr x), s => s.pos.evalAt x = 0

/-- Choose a stencil with extra closed budget requirements. -/
theorem frame (hr : Excursion.SeparatedRoots A B) (hj : j.Big) (hN : N.Small)
    {P : Frame → Prop} (hc : Hyper.Closed (fun z => P (unpack z)))
    (hf : ∀ z, FiniteFrame z → P z) :
    ∃ z, Budget j N z ∧ z.s.Valid j A B ∧ P z := by
  classical
  let := hr.countable_neg.to_subtype
  let := hr.countable_pos.to_subtype
  let R (i : ℕ ⊕ A ⊕ B) (z : Frame) :=
    Budget j N z ∧ P z ∧ Constraint i z.s
  have cl (i) : Hyper.Closed (fun z => R i (unpack z)) := by
    refine closed_budget.and (hc.and ?_)
    rcases i with _ | _ | _ <;> simp only [Constraint] <;> hyper_closed
  have fin (s : Finset (ℕ ⊕ A ⊕ B)) :
      ∃ z, ∀ i ∈ s, R i (unpack z) := by
    obtain ⟨a, ha, ra⟩ := gen_roots (neg_slow hr) s.toRight.toLeft
    obtain ⟨b, hb, rb⟩ := gen_roots hr.slow s.toRight.toRight
    obtain ⟨z, hz, bud, f⟩ := finite_budget hr hj hN ha hb (s.toLeft.sup id)
    obtain ⟨z, rfl⟩ := unpack_surjective z
    refine ⟨z, fun i hi => ⟨bud, hf _ f, ?_⟩⟩
    rw [hz]
    rcases i with n | x | y
    · exact Hyper.std_nat_strictMono.monotone (Finset.le_sup (f := id) (Finset.mem_toLeft.mpr hi))
    · exact ra x (by simpa)
    · exact rb y (by simpa)
  obtain ⟨z, h⟩ := Hyper.diagonal cl fin
  obtain ⟨bud, p, _⟩ := h (.inl 0)
  refine ⟨_, bud, ⟨?_, ?_, ?_, bud.small, bud.neg, bud.both⟩, p⟩
  · exact fun x hx => (h (.inr (.inl ⟨x, hx⟩))).2.2
  · exact fun x hx => (h (.inr (.inr ⟨x, hx⟩))).2.2
  · exact fun k => (h (.inl k)).2.2

end VorticityPreparation.LaunchDepth.Peel

end

end OAI.MathematicalPhysics.NavierStokes
