module

public import OAI.NumberTheory.Langlands.BlochKato.Section.DivSys
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Hom.Order

/-!
# Family lattice interface

Paper 9, sw-slopes. Single-lattice approach: one fractional lattice F, lengths read at
variable widths. A principal cut acts on F itself by an order automorphism; we can
keep all intervals, including sections and jets, literally in F. `scalar d` means
`O(-d)`; the sign convention is for nonnegative d to give a **cut**.

Core structure: `Fam D`. For S4–7 we assume additionally `F.Valid`. To produce these,
see also `IntFam`, which requires only integral families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open scoped ENNReal

/-- Fractional family lattice with widths-varying length `ell`. -/
structure Fam (D : DivSys) where
  carrier : Type
  [lattice : CompleteLattice carrier]
  [modular : IsModularLattice carrier]
  [meetCont : MeetCont carrier]
  ell : Width → Gap carrier
  lower (w) : (ell w).Lower
  upper (w) : (ell w).Upper
  reflect {x y} (h : ∀ w, ell w x y = 0) : x ≤ y
  cut : D.pr → carrier ≃o carrier
  cut_zero (x) : cut 0 x = x
  cut_add (p q x) : cut (p + q) x = cut p (cut q x)
  cut_le {p} (hp : 0 ≤ p) (x) : cut p x ≤ x
  ell_cut (w p x y) : ell w (cut p x) (cut p y) = ell (w - D.deg p) x y
  scalar : D → carrier
  cut_scalar (p d) : cut p (scalar d) = scalar (p + d)
  scalar_sup (d e) : scalar (d ⊔ e) = scalar d ⊓ scalar e
  exhaust : ⨆ p : D.pr, scalar p = ⊤
  free_rank (w) : ell w (scalar 0) ⊥ = ENNReal.ofReal (vol w)

attribute [instance] Fam.lattice Fam.modular Fam.meetCont
attribute [simp] Fam.cut_zero Fam.cut_scalar

variable {D : DivSys}

instance : CoeSort (Fam D) Type := ⟨Fam.carrier⟩

section

variable {A : Type} [CompleteLattice A]

/-- A family generated at widths `u` has a spanning property at sufficiently
larger width: two axis shifts, from smaller width, span it. Here we require
existence of two such shifts for each eligible size; they need not be disjoint. -/
def SpansDir (ell : Width → Gap A) (cut : D.pr → A → A)
    (i : Bool) (c : ℝ) (n : A) : Prop :=
  ∀ (w : Width) {a : ℝ}, 0 < a → c + 2 * a < w i →
    ∃ p q : D.pr, 0 ≤ p ∧ 0 ≤ q ∧
      D.deg p = wp i a 0 ∧ D.deg q = wp i a 0 ∧
      ell w n (cut p n ⊔ cut q n) = 0

/-- Spanning in both axes. -/
def Spans (ell : Width → Gap A) (cut : D.pr → A → A) (u : Width) (n : A) : Prop :=
  ∀ i, SpansDir ell cut i (u i) n

/-- Integral conditions used to deduce the sections theorems (S4–7). -/
structure Admissible (scalar : D → A) (ell : Width → Gap A)
    (cut : D.pr → A → A) : Prop where
  /-- Cost of an effective scalar cut is as predicted up to bounded error. -/
  cost {d} (hd : 0 ≤ d) : ∃ C : ℝ, ∀ w,
    ENNReal.ofReal (vol (w - D.deg d) - C) ≤ ell w (scalar d) ⊥ ∧
    ell w (scalar d) ⊥ ≤ ENNReal.ofReal (vol (w - D.deg d))
  /-- Detection of failure of a scalar condition:
  the cost is not sublinear as one of the widths grows. -/
  detect {x d} (hx : x ≤ scalar 0) (hd : 0 ≤ d) (h : ¬ x ≤ scalar d) :
    ∃ (i : Bool) (a : ℝ) (c : ℝ), 0 < c ∧ ∀ B : ℝ, ∃ b ≥ B,
      ENNReal.ofReal (c * b) ≤ ell (wp i a b) x (scalar d)
  /-- Every integral family, at any widths, admits a generated subfamily
  with the same sections there. -/
  generate {x} (hx : x ≤ scalar 0) (u) :
    ∃ n ≤ x, ell u x n = 0 ∧ Spans ell cut u n

end

namespace Fam

variable (F : Fam D)

/-- Extra integral conditions for S4–7. -/
abbrev Valid : Prop := Admissible F.scalar F.ell (fun p => F.cut p)

@[simp] theorem cut_neg_cut (p : D.pr) (x) : F.cut (-p) (F.cut p x) = x := by
  rw [← F.cut_add, neg_add_cancel, F.cut_zero]

@[simp] theorem cut_cut_neg (p : D.pr) (x) : F.cut p (F.cut (-p) x) = x := by
  rw [← F.cut_add, add_neg_cancel, F.cut_zero]

theorem cut_comm (p q : D.pr) (x) : F.cut p (F.cut q x) = F.cut q (F.cut p x) := by
  rw [← F.cut_add, add_comm, F.cut_add]

@[simp] theorem cut_symm (p : D.pr) : (F.cut p).symm = F.cut (-p) := by
  ext x
  apply (F.cut p).injective
  rw [OrderIso.apply_symm_apply, F.cut_cut_neg]

theorem cut_le_iff (p : D.pr) (x y) : F.cut p x ≤ y ↔ x ≤ F.cut (-p) y := by
  rw [← F.cut_symm, OrderIso.le_symm_apply]

theorem le_cut_iff (p : D.pr) (x y) : x ≤ F.cut p y ↔ F.cut (-p) x ≤ y := by
  rw [F.cut_le_iff, neg_neg]

theorem cut_anti {p q : D.pr} (h : p ≤ q) (x) : F.cut q x ≤ F.cut p x := by
  have eq := F.cut_le (sub_nonneg.mpr h) (F.cut p x)
  rwa [← F.cut_add, sub_add_cancel] at eq

theorem scalar_anti : Antitone F.scalar := by
  intro d e h
  have eq := F.scalar_sup e d
  rw [sup_of_le_left h] at eq
  exact inf_eq_left.mp eq.symm

theorem pr_dir : Directed (· ≤ ·) (fun p : D.pr => F.scalar p) :=
  Antitone.directed_le fun _ _ h => F.scalar_anti h

theorem inf_pr_dir (x : F) : Directed (· ≤ ·) (fun p : D.pr => x ⊓ F.scalar p) :=
  Antitone.directed_le fun _ _ h => inf_le_inf le_rfl (F.scalar_anti h)

theorem exhaust_inf (x : F) : ⨆ p : D.pr, x ⊓ F.scalar p = x := by
  rw [← inf_iSup_dir F.pr_dir x, F.exhaust, inf_top_eq]

theorem ell_cut_add (w) (p : D.pr) (x y) :
    F.ell (w + D.deg p) (F.cut p x) (F.cut p y) = F.ell w x y := by
  rw [F.ell_cut, add_sub_cancel_right]

theorem ell_pr (w) (p : D.pr) :
    F.ell w (F.scalar p) ⊥ = ENNReal.ofReal (vol (w - D.deg p)) := by
  simpa only [OrderIso.map_bot, cut_scalar, add_zero, free_rank] using
    F.ell_cut w p (F.scalar 0) ⊥

/-- Bounded from above by a free twist. -/
def Small (x : F) : Prop := ∃ p : D.pr, x ≤ F.scalar p

/-- Contains a free twist. -/
def Large (x : F) : Prop := ∃ p : D.pr, F.scalar p ≤ x

theorem small_scalar (d : D) : F.Small (F.scalar d) := by
  obtain ⟨p, h⟩ := D.exists_le d
  exact ⟨p, F.scalar_anti h⟩

theorem large_scalar (d : D) : F.Large (F.scalar d) := by
  obtain ⟨p, h⟩ := D.exists_ge d
  exact ⟨p, F.scalar_anti h⟩

variable {F} {x y : F}

theorem Small.mono (hx : F.Small x) (h : y ≤ x) : F.Small y := by
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, h.trans hp⟩

theorem Large.mono (hx : F.Large x) (h : x ≤ y) : F.Large y := by
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, hp.trans h⟩

theorem Small.finite (hx : F.Small x) (w y) : F.ell w x y < ⊤ := by
  obtain ⟨p, hp⟩ := hx
  refine ((F.ell w).mono hp bot_le).trans_lt ?_
  rw [F.ell_pr]
  exact ENNReal.ofReal_lt_top

theorem Small.sup (hx : F.Small x) (hy : F.Small y) : F.Small (x ⊔ y) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  obtain ⟨r, a, b⟩ := F.pr_dir p q
  exact ⟨r, sup_le (hp.trans a) (hq.trans b)⟩

theorem Large.inf (hx : F.Large x) (hy : F.Large y) : F.Large (x ⊓ y) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  obtain ⟨r, a, b⟩ := exists_ge_ge p q
  exact ⟨r, le_inf ((F.scalar_anti a).trans hp) ((F.scalar_anti b).trans hq)⟩

theorem Small.cut (hx : F.Small x) (p : D.pr) : F.Small (F.cut p x) := by
  obtain ⟨q, hq⟩ := hx
  exact ⟨p + q, ((F.cut p).monotone hq).trans_eq (F.cut_scalar ..)⟩

theorem Large.cut (hx : F.Large x) (p : D.pr) : F.Large (F.cut p x) := by
  obtain ⟨q, hq⟩ := hx
  exact ⟨p + q, (F.cut_scalar ..).symm.trans_le ((F.cut p).monotone hq)⟩

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
