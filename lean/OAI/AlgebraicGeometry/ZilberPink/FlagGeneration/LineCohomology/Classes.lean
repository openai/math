module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LaurentReduction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LaurentWindow

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Cohomology classes in low coordinates

We use an explicit finite reduction.
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

lemma pack_plus (v : Idx n d → R) : Plus (pack 0 v) := pack_lo 0 v

lemma pack_low (v : Idx n d → R) :
    UpTo (pack 0 v) (d-1) := by simpa using pack_up 0 v

namespace LaurentComplex
variable (U : LaurentComplex R d n)
variable [Algebra ℚ R] [Algebra ℚ S]

/-- Cohomology class of a (plus) differential a. -/
def cl (a : Col n R) : Idx n d → R :=
  window 0 d (a - U.D (U.solve a))

lemma carry_cl (φ : R →+* S) (r : (U.map φ).Reg) (a) :
    carry φ (U.cl a) = (U.map φ).cl (carry (lmap φ) a) := by
  rw [cl, carry_window, map_sub, carry_D, U.carry_solve φ r, cl]

namespace Reg
variable {U} (r : U.Reg)
include r

def project : Col n R →ₗ[R] (Idx n d → R) :=
  (window 0 d).comp (LinearMap.id - U.D.comp r.solver)

lemma project_apply (a) : r.project a = U.cl a := rfl

lemma cl_zero : U.cl 0 = 0 := map_zero r.project

lemma cl_add (a b) : U.cl (a+b) = U.cl a + U.cl b := map_add r.project a b
lemma cl_neg (a) : U.cl (-a) = -U.cl a := map_neg r.project a
lemma cl_sub (a b) : U.cl (a-b) = U.cl a - U.cl b := map_sub r.project a b
lemma cl_smul (c : R) (a) : U.cl (c • a) = c • U.cl a := map_smul r.project c a

lemma cl_pack (v) : U.cl (pack 0 v) = v := by
  rw [cl, r.solve_low_zero (pack_low _), map_zero, sub_zero, window_pack]

lemma pack_cl {a} (ha : Plus a) : pack 0 (U.cl a) = a - U.D (U.solve a) :=
  pack_window (ha.sub (r.D_plus (U.solve_plus _))) (by rw [zero_add]; exact U.solve_low r _)

lemma cl_D {x} (hx : Plus x) : U.cl (U.D x) = 0 := by
  rw [cl, r.solve_D hx, sub_self, map_zero]

lemma cl_eq_zero {a} (ha : Plus a) :
    U.cl a = 0 ↔ ∃ x, Plus x ∧ a = U.D x := by
  constructor
  · intro h
    exact ⟨_, U.solve_plus a, sub_eq_zero.mp (by rw [← r.pack_cl ha, h, map_zero])⟩
  · rintro ⟨x,hx,rfl⟩
    exact r.cl_D hx

end Reg

/-- A primitive pole part for low columns. -/
def pole : (Idx n d → R) →ₗ[R] Col n R :=
  (U.scan Set.univ (amp U.δ)).comp (pack 0)

@[simp] lemma carry_pole (φ : R →+* S) (v) :
    carry (lmap φ) (U.pole v) = (U.map φ).pole (carry φ v) := by
  simp [pole]

/-- Cycle with differential a and pole part primitive f.
The third member of the cycle (b) is a-Df. -/
structure Cycle (a f : Col n R) : Prop where
  plus : Plus a
  minus : Wt U.δ (a - U.D f) d

variable {U}

namespace Cycle
omit [Algebra ℚ R]
variable {a f b g : Col n R}

lemma zero : U.Cycle 0 0 :=
  ⟨Caps.zero, by rw [map_zero, sub_zero]; exact Caps.zero⟩

lemma add (ha : U.Cycle a f) (hb : U.Cycle b g) :
    U.Cycle (a+b) (f+g) :=
  ⟨ha.plus.add hb.plus, by rw [map_add, add_sub_add_comm]; exact ha.minus.add hb.minus⟩

lemma neg (ha : U.Cycle a f) :
    U.Cycle (-a) (-f) :=
  ⟨ha.plus.neg, by rw [map_neg, ← neg_sub']; exact ha.minus.neg⟩

lemma sub (ha : U.Cycle a f) (hb : U.Cycle b g) :
    U.Cycle (a-b) (f-g) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact ha.add hb.neg

lemma smul (ha : U.Cycle a f) (c : R) :
    U.Cycle (c • a) (c • f) :=
  ⟨ha.plus.smul _, by rw [map_smul, ← smul_sub]; exact ha.minus.smul _⟩

end Cycle

namespace Reg
variable (r : U.Reg)
include r

lemma cycle_pack (v) : U.Cycle (pack 0 v) (U.pole v) :=
  ⟨pack_plus _, U.scan_minus r ((pack_low _).mono fun i => by
    have := amp_bound U.δ i; omega)⟩

lemma exists_cycle {a} (ha : Plus a) : ∃ f, U.Cycle a f :=
  ⟨_, ha, U.scan_minus r (j := ceiling U.δ a) ((wt_ceiling U.δ a).wt_mono (by omega))⟩

lemma cycle_D {x f} (hx : Plus x) (h : Wt U.δ (x-f) 0) :
    U.Cycle (U.D x) f :=
  ⟨r.D_plus hx, by rw [← map_sub]; exact r.D_minus.mpr h⟩

lemma cycle_boundary {x f} (h : U.Cycle (U.D x) f) :
    Wt U.δ (x-f) 0 :=
  r.D_minus.mp (by rw [map_sub]; exact h.minus)
