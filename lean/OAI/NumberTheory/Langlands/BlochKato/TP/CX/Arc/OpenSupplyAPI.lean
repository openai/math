module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Haze
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.OpenSource
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Seated
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong

/-!
# Archive supply

Projection at a FIN test and recovery up to small loss.

Contrast Demand: there we only have the Gazette (nominal slot
signals). Here we build linear comparison into the **patched**
test, landing even in the output before shaving, yet the ambiguity
after shaving tends to length zero. We even prove this
estimate erasing everything coming from ambiguity of VC lifts.

`Authentic` shows what is to be proved along
with the comparison. It uses a broader source than needed just
for the rank estimate.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open FIN ENV

section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (T : Zoom A.E) (Q : Bench A p I)

/-- A comparison α that also arises through vertex-local projection. -/
structure Authentic (Δ : Type) {U W : Type}
    [AddCommGroup U] [Module T.target.R U] [AddCommGroup W] [Module T.target.R W]
    {ι : Type} {X : ι → Type} [∀ d, AddCommGroup (X d)] [∀ d, Module T.target.R (X d)]
    (read : ∀ d, W →ₗ[T.target.R] X d) (peek : ℕ → ℝ → U → Prop)
    (mute : ℕ → U → Prop)
    (coin : ℕ → ℕ → Seam K → U → Prop) (unit : W → U)
    (α : ParcelMap T Q Δ W) : Prop where
  compares :
    Compares T.target Δ read
      (fun D => T.submodule fun n => (deeper Q D).rawTest.goal (height p n))
      (fun D => T.lin fun n => (deeper Q D).shave (height p n))
      (fun D D' h => T.lin fun n => backCut (deeper Q D) D' h (height p n)) α
  incidence (e : FIN.Edge Q.J) : Postcard (Q.b.ribbon K e) ∧
    ∀ w, coin e.x.val e.y.val (Q.b.ribbon K e) (unit w)
  inlaid : Nonempty <| Inlay T Q (fun i => peek i.val) (fun i => mute i.val)
    (fun e => coin e.x.val e.y.val (Q.b.ribbon K e)) unit α
  resolves (M) (h : Adequate Q M) : ∀ δ (ε : ℝ≥0∞), 0 < ε → ∀ᶠ D in atTop,
    T.target.length (((amp Δ (detect T (deeper Q D) M)).comp (α D)).ker.map (read δ)) ≤ ε

def Gazette.OpenRedeems (g : Gazette K A.E p)
    (ok : ℕ → Prop) (z : ℕ)
    (v : g.Medium I) (t : g.Medium MonoT) : Prop :=
  ∀ {Δ U : Type} [Finite Δ] [AddCommGroup U] [Module T.target.R U]
    {ι : Type} {X : ι → Type} [∀ d, AddCommGroup (X d)] [∀ d, Module T.target.R (X d)]
    {pick : ι → ℕ} {read : ∀ d, U →ₗ[T.target.R] X d}
    {peek : ℕ → ℝ → U → Prop}
    {mute : ℕ → U → Prop} {coin : ℕ → ℕ → Seam K → U → Prop},
    (∀ δ, ok (pick δ)) →
    g.OpenSource T Q.J pick z v t Δ read peek mute coin →
    ∀ {W : Type} [AddCommGroup W] [Module T.target.R W]
      (unit : W →ₗ[T.target.R] U),
      (∀ x ∈ Q.J, ∀ y ∈ Q.J, x ≠ y → ∀ a, Postcard a → ∀ w, coin x y a (unit w)) →
      ∃ α, Authentic T Q Δ (fun δ => (read δ).comp unit) peek mute coin unit α

end

class OpenSupplyAPI : Prop where
  supply
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K}
    {p : ℕ} [Fact p.Prime]
    {S : Finset (Place ℚ)}
    (T : Zoom A.E)
    {g : Gleam p (A.spools.warp p) (tack K)}
    {I : Type} [Fintype I] [DecidableEq I] {dye : Shader p I}
    {k : ℕ}
    {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
    {χ τ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]}
    {rope : ENV.Staff (A.spools.warp p) I}
    {positive negative : ENV.Staff (A.spools.warp p) Unit}
    {ropeCoat : Coat dye rope}
    {plus : Coat (Shader.plus p k) positive}
    {minus : Coat (Shader.minus p k) negative}
    {rib : Rib negative rope}
    {J : Finset ℕ} :
    A.Primed → (∀ U, (A.F U).Chord) → Armor.Strong A →
    (rat p).toPlace ∈ S → archPin ∈ S →
    Aglow A g →
    ropeCoat.Crew ρ S →
    plus.Seated χ S g → minus.Seated τ S g →
    Armor.Sound χ S →
    0 < k → rib.Injected minus ropeCoat →
    J.card = 4 →
    ∀ᶠ b in boards,
      let gaz : Gazette K A.E p := ⟨A.spools.warp p,S⟩
      let Q (D : NNReal) : Bench A p I := ⟨⟨J,S,b,D⟩,rope⟩
      ∀ z, z ∉ J →
      ∀ (v : gaz.Medium I) (t : gaz.Medium MonoT),
      gaz.Tarnish ρ v →
      gaz.Tarnish χ (fun i j a n _ _ => t i j a n ((),()) ((),())) →
      gaz.OpenRedeems T (Q 0) (fun x => x ∈ J ∧ ∃ y ∈ J, x ≠ y ∧ A.b y = 1) z v t

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
