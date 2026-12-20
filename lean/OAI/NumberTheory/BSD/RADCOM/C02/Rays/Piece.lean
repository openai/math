module
import Mathlib.MeasureTheory.Order.Group.Lattice
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Radial

/-!
# Radial row data

A `Piece` on a finite abelian p-group, and its `side` interaction with
another piece. We will work with row profiles on the half-open positive
shell, and nonnegative depths.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Dusk Fan OAI.NumberTheory.RankCircuits.Momentum MeasureTheory Set Filter Witt

/-- Radial folio. -/
abbrev Piece (p : Nat.Primes) (G : Type) [AddCommGroup G] := Folio p G ℝ

/-- Half-open radial range. -/
abbrev dial (p : Nat.Primes) := Ico 1 (p.val : ℝ)

lemma dial_pos (p : Nat.Primes) : dial p ⊆ Ioi 0 :=
  fun _ h => one_pos.trans_le h.1

lemma dial_finite (p : Nat.Primes) : dR (dial p) < ⊤ := dR_Ico_lt_top one_pos

lemma dial_integral (p : Nat.Primes) :
    (∫ r in dial p, r ∂dR) = Real.log p.val := by
  rw [integral_radius one_pos (by exact_mod_cast p.property.pos), div_one]

/-- Controlled on the positive shell. -/
structure Control (p : Nat.Primes) (C : ℝ) (h : ℝ → ℝ) : Prop where
  meas : Measurable h
  nonneg (r) : 0 ≤ h r
  le (r) : h r ≤ C
  zero (r) : r ∉ dial p → h r = 0

variable {p : Nat.Primes} {C C' : ℝ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

lemma dial_mem_cone {ι : Tilt} {q : Base} (h : radius ι q ∈ dial p) (ne : radius ι q ≠ 1) :
    q ∈ cone p 1 ι := by
  rw [cone, mem_ofPred, abs_of_pos (dial_pos _ h), mul_one]
  exact ⟨lt_of_le_of_ne h.1 (Ne.symm ne),h.2⟩

namespace Control
variable {h : ℝ → ℝ}

lemma mono (k : Control p C h) (b : C ≤ C') : Control p C' h :=
  { k with le := fun r => (k.le r).trans b }

lemma radial (k : Control p C h) : Radial h :=
  .of_bound measurableSet_Ico (dial_finite p) (dial_pos p) k.meas k.nonneg
    (fun r _ => k.le r) k.zero

lemma within [Density] (k : Control p C h) (ι : Tilt) :
    Within (cone p 1 ι) (up ι h) := by
  filter_upwards [ae_radius ι 1] with q hq hn
  exact (k.zero _ (fun h => hn (dial_mem_cone h hq))).le

end Control

namespace Piece
variable (l m : Piece p G)

/-- Radial vertical length integrand. -/
def ht (r : ℝ) : ℝ := (l.eval r).len

def offset : ℝ := -(∫ r, l.ht r ∂dR) / 2

def side : Side where
  h := m.ht
  g r x := (l.eval r).dir (m.eval r) (x * |r|)

abbrev raise (ι : Tilt) : Folio p G Base := l.pull (radius ι)

def Good (C : ℝ) (l : Piece p G) : Prop := ∀ r ∈ l, Control p C r.2

namespace Good
variable {l m}

lemma uniform (rs : List (Row p G)) {h} (k : Control p C h) :
    Good C (Folio.uniform rs h) := by
  intro _ hz; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz; exact k

lemma full {h} (k : Control p C h) : Good C (Folio.full p G h) :=
  uniform _ k

lemma mono (k : Good C l) (h : C ≤ C') : Good C' l := fun r hr => (k r hr).mono h

lemma append (k : Good C l) (k' : Good C m) : Good C (l ++ m) :=
  fun r hr => (List.mem_append.mp hr).elim (k r) (k' r)

lemma comp (k : Good C l) (f : G' →+ G) : Good C (l.comp f) := by
  intro _ hz; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz; exact k r hr

lemma ok [Density] (k : Good C l) (ι : Tilt) : (l.raise ι).OK := by
  intro _ hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact (k r hr).radial.licit _

lemma onCone [Density] (k : Good C l) (ι : Tilt) : (l.raise ι).On (cone p 1 ι) := by
  intro _ hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact (k r hr).within _

lemma eval_le (k : Good C l) (r : ℝ) : ∀ z ∈ l.eval r, z.2 ≤ C := by
  intro _ hz; obtain ⟨z,hx,rfl⟩ := List.mem_map.mp hz; exact (k z hx).le r

lemma eval_zero (k : Good C l) {r} (hr : r ∉ dial p) :
    ∀ z ∈ l.eval r, z.2 ≤ 0 := by
  intro _ hz; obtain ⟨z,hx,rfl⟩ := List.mem_map.mp hz; exact ((k z hx).zero r hr).le

variable [RowAPI]

lemma ht_meas (k : Good C l) : Measurable l.ht :=
  Folio.len_measurable (fun r hr => (k r hr).meas.posPart)

lemma ht_int (k : Good C l) : Integrable l.ht dR :=
  Folio.len_integrable (fun r hr => (k r hr).radial.int.pos_part)

lemma ht_zero (k : Good C l) {r} (hr : r ∉ dial p) : l.ht r = 0 :=
  Witt.Rows.len_of_nonpos (k.eval_zero hr)

lemma g_meas (k : Good C l) (k' : Good C' m) :
    Measurable (Function.uncurry (l.side m).g) := by
  let f : ℝ × ℝ → ℝ := fun v => v.2 * |v.1|
  let l' := l.pull (E':=ℝ × ℝ) Prod.fst
  let m' := (m.pull Prod.fst).shift f
  have hl : ∀ r ∈ l', Measurable r.2 := by
    intro _ hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    exact (k r hr).meas.comp measurable_fst
  have hm : ∀ r ∈ m', Measurable r.2 := by
    intro _ hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨_,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨r,hx,rfl⟩ := List.mem_map.mp hr
      exact ((k' r hx).meas.comp measurable_fst).add (show Measurable f by fun_prop)
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact show Measurable f by fun_prop
  have t := (Folio.len_measurable (l:=l' ++ m')
    (fun r hr => ((List.mem_append.mp hr).elim (hl r) (hm r)).posPart)).sub
      (Folio.len_measurable (fun r hr => (hm r hr).posPart))
  simp only [Folio.eval_append, l', m', Folio.eval_shift, Folio.eval_pull] at t
  exact t

variable [Finite G] (hG : Primary p G)
include hG

lemma g_zero (k : Good C l) {x} (hx : 0 ≤ x) {r} (hr : r ∉ dial p) :
    (l.side m).g r x = 0 :=
  Witt.Rows.dir_of_depth_le hG _ _ (fun z hz =>
    (k.eval_zero hr z hz).trans (mul_nonneg hx (abs_nonneg _)))

lemma total_zero (k : Good C l) {x} (hx : 0 ≤ x) (hb : C ≤ x) :
    (l.side m).total x = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun r => ?_)
  by_cases hr : r ∈ dial p
  · exact Witt.Rows.dir_of_depth_le hG _ _ fun z hz =>
      (k.eval_le _ z hz).trans (hb.trans
        (le_mul_of_one_le_right hx (hr.1.trans (le_abs_self _))))
  exact k.g_zero hG hx hr

lemma side (k : Good C l) (k' : Good C' m) : (l.side m).Good where
  h_meas := k'.ht_meas
  h_int := k'.ht_int
  g_meas := k.g_meas k'
  g_nn _ _ _ := Witt.Rows.dir_nonneg ..
  g_anti := fun _ _ hx _ _ h => sub_nonneg.mp (RowAPI.dir_step hG _ _
    (mul_nonneg hx (abs_nonneg _)) (mul_le_mul_of_nonneg_right h (abs_nonneg _))).1
  g_int x hx := by
    refine (Radial.of_bound measurableSet_Ico (dial_finite p) (dial_pos p)
      ((k.g_meas k').comp (measurable_id'.prodMk (measurable_const (a:=x))))
      (fun r => Witt.Rows.dir_nonneg ..) (c := weight p G * C⁺) ?_
      (fun _ => k.g_zero hG hx)).int
    intro r _
    have b₀ := (RowAPI.dir_step hG (l.eval r) (m.eval r) le_rfl
      (mul_nonneg hx (abs_nonneg r))).1
    have b := (RowAPI.dir_step hG (l.eval r) (m.eval r) le_rfl
      (posPart_nonneg C)).2
    rw [Witt.Rows.dir_of_depth_le hG _ _ (fun z hz =>
      (k.eval_le r z hz).trans (le_posPart C)), sub_zero, sub_zero] at b
    exact (sub_nonneg.mp b₀).trans b

end Good
end Piece
end OAI.NumberTheory.BSD.RADCOM.Rays
