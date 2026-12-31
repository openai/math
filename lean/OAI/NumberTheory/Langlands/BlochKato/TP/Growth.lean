module

public import OAI.Analysis.Langlands.Growth.Tactic

/-!
# The large-scale parameter in the lower-bound argument

An (ultra)limit along N → ∞ and growth classes: polynomial, polylogarithmic,
quasipolynomial.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter

/-- The ultrafilter used in `Scale`. Use one local instance at a time; for
multi-ultrafilter arguments prefer explicitly specialized terms.

The `Unit` parameter is a section-variable device. E.g., with
`variable {epochIndex : Unit} [Epoch epochIndex]`, Lean needn't include
`Epoch` on *every* theorem in the section. It does *not* distinguish
instances. -/
class Epoch (tick : outParam Unit) where
  frame : UFrame ℕ
  le : frame.f ≤ atTop

/-- Recovers the earlier choice for `Scale.uf`. Not a global instance. -/
@[instance_reducible]
def Epoch.standard : Epoch () := ⟨UFrame.omega, UFrame.omega_le_atTop⟩

namespace Scale

open Analysis.Langlands

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

/-- The current epoch's frame. -/
def uf : UFrame ℕ := epoch.frame

abbrev HR := uf.H ℝ
abbrev HN := uf.H ℕ
abbrev HZ := uf.H ℤ

abbrev N : HR := uf.cls (fun i => (i : ℝ))

/-- Polynomial bound in N. -/
abbrev POL (x : HR) : Prop := Moderate N x

/-- Polylogarithmic bound in N. -/
abbrev PL (x : HR) : Prop := Moderate N.log x

/-- Quasipolynomial bound in N. -/
abbrev QP (x : HR) : Prop := PL ((max |x| 1).log)

abbrev POL' (x : ℕ → ℝ) : Prop := POL (uf.cls x)
abbrev PL' (x : ℕ → ℝ) : Prop := PL (uf.cls x)
abbrev QP' (x : ℕ → ℝ) : Prop := QP (uf.cls x)

theorem uf_le : uf.f ≤ atTop := by
  exact epoch.le

instance : uf.CI := ⟨id, tendsto_id'.mpr uf_le⟩

theorem huge_N : Huge N := by
  refine huge_iff.mpr fun k => ?_
  exact (uf.cls_lt ..).mpr (uf_le ((eventually_gt_atTop k).mono fun _ e => Nat.cast_lt.mpr e))

variable {x y : HR}

theorem qp_zero : QP 0 := by growth [huge_N]

theorem qp_one : QP 1 := by growth [huge_N]

theorem qp_std (c : ℝ) : QP (uf.std c) := by growth [huge_N]

theorem qp_N : QP N := by growth [huge_N]

theorem POL.qp (hx : POL x) : QP x := by growth [hx, huge_N]

theorem PL.pol (hx : PL x) : POL x := by growth [hx, huge_N]

namespace QP

theorem add (hx : QP x) (hy : QP y) : QP (x + y) := by growth [hx, hy, huge_N]

theorem mul (hx : QP x) (hy : QP y) : QP (x * y) := by growth [hx, hy, huge_N]

theorem neg (hx : QP x) : QP (-x) := by simpa only [QP, abs_neg] using hx

theorem sub (hx : QP x) (hy : QP y) : QP (x - y) := by
  simpa only [sub_eq_add_neg] using add hx (neg hy)

theorem pow (hx : QP x) (n : ℕ) : QP (x ^ n) := by
  induction n with
  | zero => simpa using qp_one
  | succ n ih =>
      rw [pow_succ]
      exact mul ih hx

theorem of_abs_le (hy : QP y) (h : |x| ≤ y) : QP x := by growth [hy, h, huge_N]

theorem mono (hy : QP y) (hl : 0 ≤ x) (hu : x ≤ y) : QP x :=
  of_abs_le hy ((abs_of_nonneg hl).le.trans hu)

end QP

end Scale
end OAI.NumberTheory.Langlands.BlochKato.TP
