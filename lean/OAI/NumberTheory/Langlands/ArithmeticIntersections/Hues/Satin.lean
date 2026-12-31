module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Page
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Lustre

/-!
# A palette of coefficients with global control

The `satin V` tag is used so we can reuse the row family language for
line-regular coefficients which are additionally uniformly continuous
(on classical points). NOT a Study for analytic variation; region set
empty. On a fixed affinoid (or its interior), integral perfected analytic
coefficients qualify. This is for the remark on sufficiently deep disks in
H1.6.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open BLine Study Filter Set Topology
open Digit

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}


/-- Every regular function on V is uniformly continuous on classical points. -/
def EvenTone (S : Study K) (V : Set (BLine K)) : Prop :=
  ∀ {f}, S.RegOn V f → UniformContinuousOn f (pt ⁻¹' V)

variable [IsAlgClosed (Tilt p (Cp p))]

theorem evenTone_line (hV : IsCompact V) : EvenTone (line K) V :=
  fun h => uc_line hV h

/-- Encode regular coefficients additionally bounded and uniformly continuous. -/
def satin (V : Set (BLine K)) : Study K where
  region := ∅
  isOpen_region := isOpen_empty
  germ x := (line K).germ x ⊓ lustre (pt ⁻¹' V)
  germ_congr h := h.elim
  eventually_germ h := h.elim
  germ_inv h := h.elim
  germ_root h := h.elim
  germ_tendsto_norm h := h.elim

theorem evenTone_satin : EvenTone (satin V) V := by
  intro f hf
  rcases V.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · rw [Metric.uniformContinuousOn_iff_le]
    exact fun _ _ => ⟨1,one_pos,fun _ hx => hx.elim⟩
  exact (hf x hx).2.1


theorem satin_wRegOn_iff {w : K → A} :
    (satin V).WRegOn V w ↔ (line K).WRegOn V w ∧
      ∀ n, UniformContinuousOn (fun z => ((w z).coeff n : K)) (pt ⁻¹' V) := by
  refine ⟨fun h => ⟨fun n x hx => (h n x hx).1, fun n => evenTone_satin (h n)⟩, ?_⟩
  rintro ⟨h,u⟩ n x hx
  exact ⟨h n x hx, u n, 1, fun z _ => ((w z).coeff n).property⟩

/-- Eligibility from perfected rational approximation globally on the open. -/
theorem satin_wRegOn (hv : IsOpen V) (hb : Bornology.IsBounded (pt ⁻¹' V))
    {w : K → A} (h : ∀ n, ApproxOn (poly K) (pt ⁻¹' V) (fun z => ((w z).coeff n : K))) :
    (satin V).WRegOn V w :=
  satin_wRegOn_iff.mpr ⟨fun n _ hx => mem_line_germ.mpr
    ⟨pt ⁻¹' V, ⟨V,hv.mem_nhds hx,Subset.rfl⟩, h n⟩, fun n => uc_approx hb (h n)⟩

/-- Forget the extra control for `MRegOn`. -/
theorem gloss {M : Type*} [AddCommGroup M] [Module A M] {f : K → M}
    (h : (satin V).MRegOn V f) : (line K).MRegOn V f := by
  induction h with
  | atom hw => exact .atom (satin_wRegOn_iff.mp hw).1 _
  | add _ _ i j => exact .add i j
  | congr _ he i => exact .congr i he

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

theorem Painted.satin_line {m : ℝ → K → DA p D →ₗ[A] DA p E}
    (h : Painted (satin V) V m) : Painted (line K) V m :=
  ⟨h.step,fun u hu x => gloss (h.ink u hu x)⟩

/-- Satin page inputs in particular qualify on the line. -/
theorem Printed.satin_line {U : K → DShell p D} {w e}
    (h : Printed (satin V) V U w e) : Printed (line K) V U w e := by
  cases h with
  | @rows _ _ P r =>
    exact .rows (P := P) ⟨r.shape, r.paint.satin_line, r.src_basis.satin_line,
      r.tar_basis.satin_line, r.src_depth, r.tar_depth⟩
  | @draws _ _ P r =>
    exact .draws (P := P) ⟨r.shape, r.paint.satin_line, r.src_basis.satin_line,
      r.tar_basis.satin_line, r.src_depth, r.tar_depth⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
