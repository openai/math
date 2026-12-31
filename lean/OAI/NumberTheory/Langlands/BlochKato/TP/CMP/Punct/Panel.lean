module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Row
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Dial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated

/-!
# The model criterion

This is how the sector, Radial and edge-ideal computation relates to the
virtual ray and slot calculation. One `Panel` suffices for both disk
and Laurent cohomology. All kernel conditions can be tested on the
Laurent mode.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct


open Studio Function
open scoped Classical

section
variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι}
  {J : Finset ℕ} (B : Board D J)

abbrev Board.form : Oven.Mode → Finset ℕ → Submodule E.R X
  | .disk, s => D.part (quad 0 ∩ B.seat s)
  | .laurent, s => B.row s

end

namespace Oven

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  (F : Oven K)

def noise (X : Test) (d : ℕ → Paint K) :=
  ⨆ c ∈ X.cut K, F.box X.face (d - fun _ => c)

/-- Lost to arm ideals at some finite stage. -/
def Hush (X : Test) (x : F.Y) : Prop :=
  ∃ a, 0 ≤ a ∧ x ∈ F.page X.face a ∧ x ∈ F.noise X (F.spray X.face a)

structure Rig (J : Finset ℕ) where
  ι : Type
  [finite : Fintype ι]
  X : Type
  [add : AddCommGroup X]
  [moduleX : Module F.target.R X]
  [loc : Loc F.target X]
  D : Radial F.target X ι
  B : Board D J
  incl : X →ₗ[F.target.R] F.Y
  inj : Injective incl
  photo : Module.End F.target.R F.Y

attribute [instance] Rig.finite Rig.add Rig.moduleX Rig.loc

structure Wheel (J : Finset ℕ) (C : Type) where
  sector (s : Finset ℕ) (a : ℕ → C) : Module.End F.target.R F.Y
  matchSector {s} {a b} : s ⊆ J → Match s a b → sector s a = sector s b
  select {s t} : s ⊆ t → t ⊆ J → ∀ a x, sector t a (sector s a x) = sector t a x
  ortho {s} {a b} : s ⊆ J → ¬ Match s a b → ∀ x, sector s a (sector s b x) = 0
  ext {s} {x y} : s ⊆ J → (∀ a, sector s a x = sector s a y) → x = y
  stable {s} (hs : s ⊆ J) (m a) ⦃x⦄ : x ∈ F.folio m s → sector s a x ∈ F.folio m s
  quiet {X x} : X.face ⊆ J → F.Hush X x → ∀ a, F.Hush X (sector X.face a x)

variable {C : Type} {h : ℝ}

structure Panel (J : Finset ℕ) (d : Dial C h) extends F.Wheel J C where
  contact {X : ShortFan h} (hs : X.val.face ⊆ J) (a x) :
    x ∈ F.folio .laurent X.val.face →
      ¬ F.Hush X.val.test (sector X.val.face a x) → d.Touch J a X.val
  art (u : Tape C) : F.Rig J
  through (u) {s} (hs : s ⊆ J) (x) :
    (art u).photo (sector s (baseColor u) x) = (art u).photo x
  sharp (u) {s} (hs : s ⊆ J) {x} :
    x ∈ F.folio .laurent s → (art u).photo x = 0 → sector s (baseColor u) x = 0
  shape (u) {s} (hs : s ⊆ J) (m) :
    (F.folio m s).map (art u).photo = ((art u).B.form m s).map (art u).incl
  fine (u) {s} (k : Face J s) (w : (art u).ι → ℝ) :
    ∃ n : ℕ, ∀ x, F.Hush (d.star k.ne u n).val.test x →
      (art u).photo x ∈ ((art u).B.kern w s).map (art u).incl
  coarse (u) {s} (k : Face J s) (n) :
    ∃ t : ℝ, ∀ i ∈ s, i ≠ s.min' k.ne → ∀ x ∈ F.folio .laurent s,
      (art u).photo x ∈ ((art u).D.K ((art u).B.mark i)
        ((art u).B.mark (s.min' k.ne)) t).map (art u).incl →
      F.Hush (d.star k.ne u n).val.test (sector s (baseColor u) x)

namespace Panel
variable {F} {J : Finset ℕ} {d : Dial C h} (P : F.Panel J d) {ℓ : ℕ}

/-- On contact choose a smaller tinted reading testing the sector. -/
def Dips (R : Tape C → Finset ℕ → Labels → Prop) : Prop :=
  ∀ u (X : ShortFan h), X.val.face ⊆ J → d.Hit J u X.val →
    ∃ Y, Y ≤ X.val.test ∧ Y.face = X.val.face ∧
      (∀ g ∈ Y.labels, R u X.val.face g) ∧
      ∀ x, F.Hush Y x → F.Hush X.val.test (P.sector X.val.face (baseColor u) x)

structure Spin (χ : AbsGal ℚ → (ZMod ℓ)ˣ) where
  spin : C × ℤ → (ZMod ℓ)ˣ
  dips : P.Dips fun u s g => ∀ i ∈ s, ∀ j ∈ s,
    χ (g i * (g j)⁻¹) = spin (u i) * (spin (u j))⁻¹

structure Timing (f : AbsGal ℚ → ZMod ℓ) where
  pulse : C × ℤ → ℤ
  turn (a n) : pulse (a,n+1) = pulse (a,n) + 1
  dips : P.Dips fun u s g => ∀ i ∈ s, ∀ j ∈ s,
    f (g i * (g j)⁻¹) = ↑(pulse (u i) - pulse (u j))

/-- Lanes seeing through noise at fixed pole cost. -/
def Laned (κ : AbsGal ℚ → ZMod ℓ) : Prop :=
  ∃ (i j : ℕ) (k : Face J {i,j}) (u : Tape C), i < j ∧
    ∀ (c : ℤ), c = 0 ∨ c = 1 → ∀ a, 0 ≤ a → ∀ x ∈ F.page {i,j} a,
      (∀ n Y, Y ≤ (d.star k.ne u n).val.test → Y.face = {i,j} →
        (∀ g ∈ Y.labels, κ (g i * (g j)⁻¹) = c) →
        x ∈ F.noise Y (F.spray Y.face a)) →
      P.sector {i,j} (baseColor u) x = 0

end Panel

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
