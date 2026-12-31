module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Symbol

/-!
# Schwarzschild inverse: a priori theory

These are the spin-zero, real-background problems in the stationary
elliptic engine (ADS, regular-horizon and screen-starting
stationary inverses). For both the screen and the bolt, and for both
the covector and metric problems, we give:

* an interior estimate in stationary variables;
* the homogeneous kernel calculation (`KernelTheory`);
* compactness statements for the exhaustion argument;
* the global Schauder estimate, including a version with temporary
  outer Dirichlet boundary.

In particular the bolt estimate is uniform in the scale `h` of a
meridional source cluster.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ax Chart Engine Ultra Ell.Reg Filter

namespace Engine

variable {E : Type} [NormedAddCommGroup E]

def Fades (p : ℝ) (u : V 4 → E) : Prop :=
  ∃ C : ℝ, ∀ x, 5 ≤ srad x → ‖u x‖ ≤ C * srad x ^ (-p)

variable [NormedSpace ℝ E]

def Faded (p : ℝ) (u : V 4 → E) : Prop :=
  ∃ C : ℝ, ∀ x, 5 ≤ srad x →
    ‖u x‖ ≤ C * srad x ^ (-p) ∧
    ∀ i, ‖pd i u x‖ ≤ C * srad x ^ (-p-1)

/-- The exhaustion radius escapes to infinity (or is zero for the full problem). -/
def Exhaust (R : Hy ℝ) : Prop :=
  Ev (R = 0) ∨ Near atTop R

/-- Local convergence through two derivatives. -/
def NearState (s : Set (V 4)) (u : Hy (V 4 → E)) (v : V 4 → E) : Prop :=
  ∀ x : V 4, x ∈ s → ∀ y : Hy (V 4), Ev (y ∈ s) → Halo x y →
    Halo (jetTwo v x) (jetTwo u y)

/-- An ellipticity test suitable for stationary fields:
the inverse is SPD after changing its `00` entry. -/
def Static (G : Mat 4 4) : Prop :=
  G.det ≠ 0 ∧ ∃ P : Mat 4 4, SPD P ∧ ∀ i j, i ≠ 0 ∨ j ≠ 0 → P i j = G⁻¹ i j

end Engine

class InteriorTheory : Prop where
  static_bl {x} : 2 < srad x → Static (Kerr.bl 0 x)

  far_bg (m : ℕ) {x : Hy (V 4)} {α : ℝ} :
    α ∈ Set.Ioo 0 1 → Ev (3 ≤ srad x) →
    HAt α m 0 (fun y => Kerr.bl 0 (x + srad x • y)) ∧
    ∃ G : Mat 4 4, Static G ∧ Halo G (Kerr.bl 0 x)

  boost {k : Rank} {m : ℕ} {α : ℝ} {x : Hy (V 4)} {C : Hy ℝ}
      {G : Mat 4 4} {g : Hy (V 4 → Mat 4 4)} {u f : Hy (V 4 → k.R)} :
    α ∈ Set.Ioo 0 1 → Static G → Halo G (g x) → HAt α (m+2) x g →
    HC α m (Halo x) f C →
    (∃ D : Hy ℝ, HC α 2 (Halo x) u D) →
    (∀ y : Hy (V 4), Halo x y → ‖u y‖ ≲ C) →
    (∀ y : Hy (V 4), Halo x y → Ev (StationaryAt u y)) →
    (∀ y : Hy (V 4), Halo x y → Ev (L k g u y = f y)) →
    HC α (m+2) (Halo x) u C

/-- Triviality of the smooth kernel with decay.
The screen calculation also gives a nondegeneracy test involving
the four exceptional motions. -/
class KernelTheory : Prop where
  screen {k : Rank} {p : ℝ} {u : V 4 → k.R} {c : Face.Aux} :
    0 < p → SOK k 0 u → SEq k 0 u 0 → Faded p u → Face.bc k u c = 0 →
    Set.EqOn u 0 (screenDom 0) ∧ c = 0

  bolt {k : Rank} {p : ℝ} {u : Pair k} :
    0 < p → BOK k 0 u → BEq k 0 u 0 → Faded p u.1 →
    Set.EqOn u.1 0 (boltDom 0) ∧ Set.EqOn u.2 0 wickDom

  flux {p : ℝ} {u : V 4 → Rank.v.R} {c : V 4} :
    0 < p → SOK .v 0 u → SEq .v 0 u 0 → Faded p u →
    (∀ n, u (Face.pt n) = Face.post c n) →
    Face.dial ((2:ℝ) • DeT.symD (Kerr.bl 0) u) = 0 →
    c = 0

/-- Compactness for exhaustion. -/
class CompactTheory : Prop where
  screen {k : Rank} {α p C : ℝ} {R : Hy ℝ} {u : Hy (V 4 → k.R)} :
    Goodα α → GoodP p → Exhaust R →
    Ev (SWeak k R u) → Ev (SBdX α p R C u) →
    ∃ v : V 4 → k.R, SWeak k 0 v ∧ SBdX α p 0 C v ∧ NearState (screenDom 0) u v

  bolt {k : Rank} {α C : ℝ} {R : Hy ℝ} {u : Hy (Pair k)} :
    Goodα α → Exhaust R →
    Ev (BWeak k R u) → Ev (BBdX α 1 R C u) →
    ∃ v : Pair k, BWeak k 0 v ∧ BBdX α 1 0 C v ∧
      NearState (boltDom 0) (Prod.fst u) v.1 ∧ NearState wickDom (Prod.snd u) v.2

  bolt_smooth {k : Rank} {α C : ℝ} {u f : Pair k} :
    Goodα α → BWeak k 0 u → BBdX α 1 0 C u → BOK k 0 f → BEq k 0 u f → BOK k 0 u

/-- Global weighted Hölder estimate.
`R = 0` gives the full version. The truncated version is stated
only on half the radius (no outer-boundary Schauder needed). -/
class GlobalTheory : Prop where
  screen (k : Rank) {α p : ℝ} :
    Goodα α → GoodP p →
    ∃ M R₀ : ℝ, 0 < M ∧ 20 ≤ R₀ ∧
      ∀ {R C : ℝ} {u f : V 4 → k.R} {c : Face.Aux},
      (R = 0 ∨ R₀ ≤ R) → 0 ≤ C →
      SOK k R u → Outer R u → (R = 0 → Fades p u) →
      SEq k R u f → SBdY α p R C f → Face.Bound k α C (Face.bc k u c) →
      SBdX α p (R/2) (M*C) u ∧ ‖c‖ ≤ M*C

  bolt (k : Rank) {α : ℝ} :
    Goodα α →
    ∃ M R₀ : ℝ, 0 < M ∧ 20 ≤ R₀ ∧
      ∀ {R h C : ℝ} {u f : Pair k},
      (R = 0 ∨ R₀ ≤ R) → GoodH h → 0 ≤ C →
      BOK k R u → Outer R u.1 → (R = 0 → Fades 0.8 u.1) →
      BEq k R u f → BBdY α h R C f →
      BBdX α h (R/2) (M*C) u

namespace Engine

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α p h C : ℝ} {u : V 4 → E}

lemma Faded.fades (h : Faded p u) : Fades p u := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun x hx => (h x hx).1⟩

lemma Zone.BdX.faded {Z : Zone} (b : Z.BdX α C u)
    (hz : ∀ x, 5 ≤ srad x → x ∈ Z.set ∧ Z.r x = srad x) :
    Faded Z.p u := by
  refine ⟨C, fun x hx => ?_⟩
  have hr : 0 < srad x := lt_of_lt_of_le (by norm_num) hx
  have h' := b.bound x (hz x hx).1
  rw [Zone.xQty, Zone.scaled, Zone.w, (hz x hx).2, Prod.norm_def, Prod.norm_def,
    max_le_iff, max_le_iff] at h'
  dsimp only [jetTwo] at h'
  constructor
  · rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    simpa [norm_smul, abs_of_pos (Real.rpow_pos_of_pos hr Z.p)] using h'.1
  · intro i
    rw [← neg_add', Real.rpow_neg hr.le, ← div_eq_mul_inv, le_div_iff₀' (by positivity),
      Real.rpow_add hr, Real.rpow_one]
    have h'' := (norm_le_pi_norm _ i).trans h'.2.1
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h''
    exact h''

lemma SBdX.faded (b : SBdX α p 0 C u) : Faded p u :=
  Zone.BdX.faded b (fun _ hx => ⟨⟨le_trans (by norm_num) hx, Or.inl rfl⟩, rfl⟩)

lemma BBdX.faded {k : Rank} {v : Pair k} (b : BBdX α h 0 C v) :
    Faded 0.8 v.1 :=
  Zone.BdX.faded b.fst (fun _ hx => ⟨⟨le_trans (by norm_num) hx, Or.inl rfl⟩, rfl⟩)

end
end Engine

namespace GlobalTheory
variable [GlobalTheory] {α p : ℝ}

theorem screen_full (k : Rank) (ha : Goodα α) (hp : GoodP p) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {C : ℝ} {u f : V 4 → k.R} {c : Face.Aux},
      0 ≤ C →
      SOK k 0 u → Fades p u →
      SEq k 0 u f → SBdY α p 0 C f → Face.Bound k α C (Face.bc k u c) →
      SBdX α p 0 (M*C) u ∧ ‖c‖ ≤ M*C := by
  obtain ⟨M, _, hM, _, h⟩ := screen k ha hp
  refine ⟨M, hM, fun nn hu d e hf g => ?_⟩
  simpa only [zero_div] using
    h (.inl rfl) nn hu (fun n => False.elim (n rfl)) (fun _ => d) e hf g

theorem bolt_full (k : Rank) (ha : Goodα α) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {h C : ℝ} {u f : Pair k},
      GoodH h → 0 ≤ C →
      BOK k 0 u → Fades 0.8 u.1 →
      BEq k 0 u f → BBdY α h 0 C f →
      BBdX α h 0 (M*C) u := by
  obtain ⟨M, _, hM, _, h⟩ := bolt k ha
  refine ⟨M, hM, fun hh nn hu d e hf => ?_⟩
  simpa only [zero_div] using
    h (.inl rfl) hh nn hu (fun n => False.elim (n rfl)) (fun _ => d) e hf

end GlobalTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
