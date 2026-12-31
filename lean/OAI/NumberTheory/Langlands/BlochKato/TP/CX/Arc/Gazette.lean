module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Cable
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Parcel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tint
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Shape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level

/-!
# Gazette: scalar messages after transfer to ordinary stage palettes

Valid messages will mediate a comparison (demand via ticket and
supply via projection). Validity requires common edge witnesses
with every probe zero on both errors.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {p : ℕ}

structure Gazette (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] (E : Point) (p : ℕ) where
  W : Warp E.R (Paint K)
  S : Finset (Place ℚ)

namespace Gazette

variable (g : Gazette K E p)

/-- Addresses in the ordinary palette (no hyper fees here). -/
abbrev F (n : ℕ) := g.W.F (height p n)

abbrev base (x n : ℕ) : Paint K := slip g.S x n

abbrev vault (x y n : ℕ) : Paint K := hold g.S x y n

abbrev cost (x n : ℕ) : Paint K := toll g.S x n

abbrev line (x : ℕ) (d e : ℝ) : Paint K := slipway g.S x d e

abbrev pier (x : ℕ) (k : Set (Paint K)) (n : ℕ) :=
  (g.F n).slot k (g.base x n)

abbrev bag (x y : ℕ) (a : Seam K) (n : ℕ) :=
  (g.F n).slot {seam x y a} (g.vault x y n)

abbrev stop (x : ℕ) (k : Set (Paint K)) (d e : ℝ) (n : ℕ) :=
  (g.F n).slot k (g.line x d e)

/-- Medium of a roll: only post-card seams are used. -/
abbrev Medium (I : Type) := ∀ x y (a : Seam K) (n : ℕ), Matrix I I
    (Fabric.Op (g.F n) (g.F n) {seam x y a} (g.cost x n))

variable {I : Type}

def Tarnish [Fact p.Prime] (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) (v : g.Medium I) : Prop :=
  ∀ x y, x ≠ y → ∀ a, Postcard a →
    ∀ᶠ n in uf.f, Armor.Tinted (height p n) ρ (v x y a n)

def rise (x : ℕ) (k : Set (Paint K)) (d e : ℝ) :
    Cable (g.pier x k) (g.stop x k d e) :=
  fun _ => sendUp ..

def edge (x : ℕ) (k : Set (Paint K)) :
    Cable (g.pier x ∅) (g.pier x k) :=
  fun _ => Fabric.res _ (empty_subset _) _

def leaf (x y : ℕ) (a : Seam K) :
    Cable (g.bag x y a) (g.pier y {seam x y a}) :=
  fun _ => sendUp ..

def root (v : g.Medium I) (x y : ℕ) (a : Seam K) (i j : I) :
    Cable (g.bag x y a) (g.pier x {seam x y a}) :=
  fun n => dispatch (v x y a n i j) _ _

def via (t : g.Medium MonoT) (x z : ℕ) (k : Set (Paint K)) (d e : ℝ) (h : Seam K) :
    Cable (g.pier x k) (g.stop x (insert (seam x z h) k) d e) :=
  fun n => (dispatch ((t x z h n ((),()) ((),())).cut
    (singleton_subset_iff.mpr (mem_insert ..))) _ _).comp ((g.F n).cut k _ _)

variable (T : Zoom E)

def Faint (t : g.Medium MonoT) (x z : ℕ) (k : Set (Paint K)) (w : Wire T (g.pier x k)) : Prop :=
  ∀ d e, 0 < d → 0 < e →
    send T (g.rise x k d e) w = 0 ∧
    ∀ h, Postcard h → send T (g.via t x z k d e h) w = 0

abbrev Issue (I : Type) := ∀ x : ℕ, I → Wire T (g.pier x ∅)

def Valid [Fintype I] (J : Finset ℕ) (z : ℕ) (v : g.Medium I) (t : g.Medium MonoT)
    (σ : g.Issue T I) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ∀ a, Postcard a → ∃ w : I → Wire T (g.bag x y a), ∀ i,
    g.Faint T t x z {seam x y a} (send T (g.edge x _) (σ x i) -
      ∑ j, send T (g.root v x y a i j) (w j)) ∧
    g.Faint T t y z {seam x y a} (send T (g.edge y _) (σ y i) -
      send T (g.leaf x y a) (w i))

def intake (x : ℕ) (d e : ℝ) :
    g.Issue T I →ₗ[T.target.R] (I → Wire T (g.stop x ∅ d e)) :=
  LinearMap.pi fun i => ((send T (g.rise x ∅ d e)).comp (LinearMap.proj i)).comp
    (LinearMap.proj x)

theorem intake_apply (x : ℕ) (d e : ℝ) (σ : g.Issue T I) (i) :
    g.intake T x d e σ i = send T (g.rise x ∅ d e) (σ x i) := rfl

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
