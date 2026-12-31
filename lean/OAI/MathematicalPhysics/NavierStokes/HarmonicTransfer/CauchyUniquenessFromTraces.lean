module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FieldAndPacketColumns
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Stack

/-!
# Cauchy uniqueness from traces on the reference

The potential and height flux on a patch at height zero determine their
full transverse jet, and also that of velocity. At each order, use
the tangential gradient equations and velocity formula for the height
flux. These recover velocity through that order. Then the divergence
equation gives the next jet of height flux, and the transverse gradient
equation the next jet of potential.

No estimates here; for collars admitting reconstruction from transverse
jets this gives exact uniqueness on the whole collar above the patch.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack

variable [Scale]

namespace FiberEquations.Column
section

variable {X B C E L : Type}
  [NormedCommRing B] [NormedAlgebra 𝓒 B] [NormedCommRing C] [NormedAlgebra 𝓒 C]
  [NormedCommRing E] [NormedCommRing L] [NormedAlgebra 𝓒 L]
  (c : Column X B C E) (p : Page X B L E) (s : Set X)

/-- Vanishing of the first `n` transverse Taylor coefficients on a patch. -/
def Flat (n : ℕ) (f : C) : Prop :=
  ∀ k < n, p.Base s (c.coeff k f) 0

variable {c p s} {n : ℕ} {f g : C}

namespace Flat

lemma base : c.Flat p s 0 f := fun _ hk => (Nat.not_lt_zero _ hk).elim

lemma zero : c.Flat p s n 0 := fun _ _ => .of_eq (map_zero _)

lemma add (h : c.Flat p s n f) (i : c.Flat p s n g) : c.Flat p s n (f + g) := by
  intro k hk
  rw [map_add]
  exact ((h k hk).add (i k hk)).right (add_zero _)

lemma sub (h : c.Flat p s n f) (i : c.Flat p s n g) : c.Flat p s n (f - g) := by
  intro k hk
  rw [map_sub]
  exact ((h k hk).sub (i k hk)).right (sub_self _)

lemma succ (h : p.Base s (c.tr f) 0) (i : c.Flat p s n (c.dh f)) :
    c.Flat p s (n + 1) f := by
  rintro (_ | k) hk
  · rwa [Tube.coeff_zero]
  · rw [Tube.coeff_succ]
    exact ((i k (Nat.lt_of_succ_lt_succ hk)).smul _).right (smul_zero _)

section
variable [c.toTube.Sound]

/-- Only the value of a multiplier matters for the leading coefficient. -/
lemma leading (h : c.Flat p s n f) (g : C) :
    p.Base s (c.coeff n (g * f)) (c.tr g * c.coeff n f) := by
  intro x hx
  rw [Tube.coeff_mul, map_sum, Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · rw [Tube.coeff_zero]
  rintro ⟨i, j⟩ he hne
  have e : i + j = n := Finset.mem_antidiagonal.mp he
  have hj : j < n := by
    contrapose! hne
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  dsimp
  rw [map_mul, h j hj x hx, map_zero, mul_zero]

lemma mul (h : c.Flat p s n f) (g : C) : c.Flat p s n (g * f) := by
  intro k hk
  exact (leading (fun j hj => h j (hj.trans hk)) g).trans
    ((Page.Base.refl.mul (h k hk)).right (mul_zero _))

lemma cancel (hf : IsUnit (c.tr f)) (h : c.Flat p s n (f * g)) : c.Flat p s n g := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have l := leading (fun j hj => ih j hj (hj.trans hk)) f
    intro x hx
    apply (hf.map (p.ev x)).mul_left_cancel
    rw [← map_mul, l.symm.trans (h k hk) x hx, map_zero, mul_zero]

/-- Recover a vector from meridian projection and determinant. -/
theorem solve {a b u v : C} (hr : IsUnit (c.tr (a ^ 2 + b ^ 2)))
    (h : c.Flat p s n (a * u + b * v)) (i : c.Flat p s n (b * u - a * v)) :
    c.Flat p s n u ∧ c.Flat p s n v := by
  constructor
  · apply cancel hr
    rw [show (a ^ 2 + b ^ 2) * u = a * (a * u + b * v) + b * (b * u - a * v) by ring]
    exact (h.mul a).add (i.mul b)
  · apply cancel hr
    rw [show (a ^ 2 + b ^ 2) * v = b * (a * u + b * v) - a * (b * u - a * v) by ring]
    exact (h.mul b).sub (i.mul a)

end

variable [TopologicalSpace X] [c.Works p]

lemma congr (h : c.Flat p s n f) (hs : p.Patch s) (e : c.Over s f g) : c.Flat p s n g :=
  fun k hk => (e.symm.coeff hs.sub k).trans (h k hk)

variable [NormedAlgebra 𝓒 E] [p.Sound] [c.Sound]

lemma D (h : c.Flat p s n f) (hs : p.Patch s) (i) : c.Flat p s n (c.D i f) := by
  intro k hk
  rw [← (c.pair p i).coeff]
  exact ((h k hk).dh hs i).right (map_zero _)

end Flat

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E]
  [p.Sound] [c.toTube.Sound] [c.Sound] [c.Works p]
  {w : Wall B} {a : Air C}

lemma Vacuum.flat (hv : c.Vacuum s w a) (hs : p.Patch s)
    (hr : IsUnit w.R) (hd : IsUnit (p.dx w.R ^ 2 + p.dx w.Z ^ 2))
    (hp : p.Base s (c.tr a.φ) 0) (hf : p.Base s (c.N w a.v) 0)
    (n : ℕ) : a.All (c.Flat p s n) := by
  induction n with
  | zero => exact ⟨.base, .base, .base, .base⟩
  | succ n ih =>
    have r := ih.v.r
    have z := ih.v.z
    -- Advance potential and height flux
    have φ : c.Flat p s (n + 1) a.φ :=
      .succ hp (((r.mul _).add (z.mul _)).congr hs hv.gh.symm)
    have j : c.Flat p s (n + 1) (c.fluxH w a.v) := by
      have x : c.Flat p s n (c.fluxX w a.v) := ((z.mul _).sub (r.mul _)).mul _
      have b : c.Flat p s n (c.fluxA w a.v) := ih.v.a.mul _
      have h := ((Flat.zero.congr hs hv.div.symm).sub (b.D hs .angle)).sub (x.D hs .space)
      change Flat _ _ _ _ (_ - c.da _ - c.dx _) at h
      rw [add_sub_cancel_right, add_sub_cancel_right] at h
      exact .succ hf h
    -- Recover velocity through this order
    have radius : IsUnit (c.tr ((c.wall w).r c.H)) := by rwa [tr_radius]
    have length : IsUnit (c.tr ((c.wall w).er c.dx c.H ^ 2 + (c.wall w).ez c.dx c.H ^ 2)) := by
      rw [map_add, sq, sq, Tube.tr_mul, Tube.tr_mul, c.tr_er p, c.tr_ez p, ← sq, ← sq]
      exact hd
    obtain ⟨r', z'⟩ := Flat.solve length ((φ.D hs .space).congr hs hv.gx) (Flat.cancel radius j)
    exact ⟨φ, r', z', Flat.cancel radius ((φ.D hs .angle).congr hs hv.ga)⟩

end

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {b : Tile X} (et ex ea : X) {s : Set X} (hs : s ⊆ b.dom)
include hs

local notation "c" => fld b et ex ea

theorem fld_unique (ho : IsOpen s) {w : Wall (TrigonometricField b)}
    (hr : IsUnit w.R)
      (hd : IsUnit (TrigonometricField.pd ex w.R ^ 2 + TrigonometricField.pd ex w.Z ^ 2))
    {f g} (hf : (c).Vacuum s w f) (hg : (c).Vacuum s w g)
    (hp : EqOn ((c).tr f.φ) ((c).tr g.φ) s)
    (hn : EqOn ((c).N w f.v) ((c).N w g.v) s) :
    (c).AirEq s f g := by
  let : CellCap b := ⟨_, qBand.radius_pos, qBand.radius_le⟩
  let p := FiberEquations.fld b et ex ea
  have := pagesTheory
  have φ : p.Base s ((c).tr (f.φ - g.φ)) 0 := by
    rw [map_sub]
    exact fun _ hx => sub_eq_zero.mpr (hp hx)
  have j : p.Base s ((c).N w (f.v - g.v)) 0 := by
    rw [N_map, map_sub]
    exact fun _ hx => sub_eq_zero.mpr (hn hx)
  have h := (hf.sub hg).flat (p := p) ⟨ho, hs⟩ hr hd φ j
  have agree {u v} (k : ∀ n, (c).Flat p s n (u - v)) : (c).Over s u v := by
    intro x hx y hy
    apply sub_eq_zero.mp
    rw [← map_sub, fld_ev]
    refine (fld_taylor et ex ea (hs hx) hy _).unique (hasSum_zero.congr_fun fun n => ?_)
    have e := k (n + 1) n (Nat.lt_succ_self _) x hx
    rw [map_zero] at e
    exact mul_eq_zero_of_right _ e
  exact ⟨agree (fun n => (h n).φ), agree (fun n => (h n).v.r),
         agree (fun n => (h n).v.z), agree (fun n => (h n).v.a)⟩

end FiberEquations.Column

namespace EmissionCurve

variable [Params] [EmissionCurve] [Props]

/-- Potential trace and flux trace on an open patch determine the vacuum
throughout the collar above that patch. -/
public theorem cauchy_unique {b} [Fits b] {s}
    {f g : Air (TrigonometricField b.sky)} : s ⊆ b.dom → IsOpen s →
    (columnF b).Vacuum s (surface b) f → (columnF b).Vacuum s (surface b) g →
    Set.EqOn ((columnF b).tr f.φ) ((columnF b).tr g.φ) s →
    Set.EqOn ((columnF b).N (surface b) f.v) ((columnF b).N (surface b) g.v) s →
    (columnF b).AirEq s f g := by
  intro hs ho
  refine Column.fld_unique _ _ _ hs ho ?_ ?_
  · exact .of_mul_eq_one _ (surface_R_mul_ri b)
  · exact (surface_arclength b).symm ▸ ((isUnit_iff_ne_zero.mpr c_ne).pow _).map _

end EmissionCurve
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
