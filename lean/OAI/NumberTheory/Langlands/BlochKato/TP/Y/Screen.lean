module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Aura
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Table
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Nick

/-!
# Homogeneous reader of shapes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Shape

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable (A : Chart P) (w : Widths) (B : Budget R (Cost P)) (E : Point) [Module E.R R]
variable {G : Type} [AddCommGroup G] [Module E.R G]

structure Screen (W : Cost P → Submodule E.R G) (c : ℝ)
    (read : Shape B ℝ → Mark (Cost P) (Submodule E.R G)) : Prop extends Dock A w E W c where
  ex : Excellent A w B E
  valid {X} : Sound X E → Mark.Valid W (read X)
  flat : read (flat B ℝ) = fun d _ => W d
  unary {p : P} (x : ℕ) (hp : 0 ≤ p) : read (unary B (poi x p)) = nick W x p
  tri {X Y} : Sound X E → Sound Y E → read (X.triangle Y) = (read X).triM (read Y)

abbrev auraRead (I : Band) (X : Shape B ℝ) : Mark (Cost P) (Submodule E.R R) := X.aura E I

variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

abbrev slotRead (H : Type) [AddCommGroup H] (X : Shape B ℝ) :
    Mark (Cost P) (Submodule E.R (Pulse B H)) := X.slot E H

variable {A w B E} (h : Excellent A w B E)

include h

private lemma neat {I : Band} (hi : I.Pos) (d : Cost P) :
    E.Tidy (B.aura E I d).toAddSubgroup := by
  rw [← flat_aura E I d (0 : ℝ), (flat_sound h.radial).aura_add]
  exact (flat_sound h.radial).tidy_cone hi ..

lemma screen_aura {I : Band} (hi : I.Pos) :
    Screen A w B E (B.aura E I) (I.mass 0) (auraRead B E I) where
  ex := h
  stone := B.stone E
  meet d e := by
    ext
    simp only [Submodule.mem_inf, h.radial.mem_aura, B.ray_inf h.radial.closed,
      AddSubgroup.mem_inf]
  compact d := (neat h hi d).compact
  finite d := by rw [Point.length_submodule]; exact (neat h hi d).finite
  mass d := by
    rw [size, Point.length_submodule, ← h.dime_ray hi, ← h.radial.aura_add]
    rfl
  valid hx := {
    zero := hx.aura_zero E I
    le := hx.aura_le E I
    mono _ := fun _ _ hd => hx.aura_mono E hd le_rfl
    anti _ := fun _ _ hs => hx.aura_mono E le_rfl hs
  }
  flat := funext fun _ => funext fun _ => flat_aura ..
  unary x hp := by
    funext d s
    rw [auraRead, unary_aura E h.radial.closed (poi_nonneg.mpr hp), nick, map_smul]
    rfl
  tri hx hy := funext fun d => funext fun s => hx.triangle_aura hy I d s

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
