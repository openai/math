module

public import OAI.Geometry.PlaneColoring.Carrier
public import OAI.Geometry.PlaneColoring.Post.Surgery
public import OAI.Geometry.PlaneColoring.Pants.Angle

/-!
# Active tokens, influence request and frontier spec

Shared interfaces for the lift and frontier contradiction.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring

open Set Filter _root_.Topology Pants

namespace Post
variable (P : Post)

/-- Active for side `U`: token color belongs to `U` without a flip. -/
def Active (U : Finset Color) (t : P.Token) : Prop :=
  P.color t ∈ U ∧ ¬P.Witness t Uᶜ

theorem clopen_active (U : Finset Color) : IsClopen {t | P.Active U t} := by
  have h : IsClopen {t | P.color t ∈ U} := (isClopen_discrete _).preimage P.lc_color.continuous
  have k : IsClopen {t | P.Witness t Uᶜ} :=
    ⟨⟨P.lc_witness {f | ¬f Uᶜ}⟩, P.lc_witness {f | f Uᶜ}⟩
  exact h.inter k.compl

end Post

namespace Carrier
variable {P : Post} (C : Carrier P)

def ActEntry (U : Finset Color) (x : ℂ) (t : P.Token) : Prop :=
  t ∈ C.pal x ∧ P.Active U t

def active (U : Finset Color) : Set ℂ := {x | ∃ t, C.ActEntry U x t}

theorem closed_actEntry (U) : IsClosed {p : ℂ × P.Token | C.ActEntry U p.1 p.2} :=
  C.closed.inter ((P.clopen_active U).isClosed.preimage continuous_snd)

theorem closed_active (U) : IsClosed (C.active U) :=
  P.isClosed_exists C.proper.continuous (C.closed_actEntry U)
    (fun _ _ h => C.position h.1)

/-- Trace Rule at the pair x,y. -/
def Trace (U : Finset Color) {τ : ℝ} (B : P.Comparison τ) (Γ : Set ℂ) (x y : ℂ) : Prop :=
  ∀ t t', C.ActEntry U x t → C.ActEntry U y t' → P.color t = P.color t' →
    (∀ f, P.Firm f → P.nu t f = P.nu t' f) →
    ∀ j ∈ U, j ≠ P.color t →
      ∃ z ∈ Γ, ∃ s r, C.ActEntry U z s ∧ C.ActEntry U z r ∧
        P.color s = P.color t ∧ P.color r = j ∧ B.b s t ≠ B.b s t'

/-- Influence request in the hard case. -/
structure LiftReq (U : Finset Color) (X Γ : Set ℂ) (h g : ℂ → UnitAddCircle) (η δ : ℝ) :
    Prop where
  card : U.card = 3
  closed : IsClosed X
  compact : IsCompact Γ
  subset : Γ ⊆ C.active U ∩ X
  disjoint : Disjoint Γ C.dust
  home : IsConnected (halfCover h Γ)
  other : RealLift g Γ
  continuous_h : ContinuousOn h X
  continuous_g : ContinuousOn g X
  eta_pos : 0 < η
  close : C.Close δ
  sep : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1+3*δ →
    dist (h x) (h y) ≤ 1/2-η ∧ dist (g x) (g y) ≤ 1/2-η
  center_sep : (∃ t, P.Center t) → ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1+3*δ →
    dist (h x) (h y) < 1/3 ∧ dist (g x) (g y) < 1/3
  poor : ∀ x ∈ Γ, ∀ t, C.ActEntry U x t → P.Center t →
    ∀ u v, P.Edge t u → P.Edge t v → P.color u ∈ U → P.color v ∈ U → P.color u = P.color v

/-- Hard case Influence Lemma's conclusion. -/
def Influence (U : Finset Color) (X Γ : Set ℂ) (h g : ℂ → UnitAddCircle) (η τ : ℝ) :
    Prop :=
  ∃ B : P.Comparison τ, ∃ Ω : Set ℂ,
    Γ ⊆ Ω ∧ IsCompact Ω ∧ Ω ⊆ C.active U ∩ X ∧ IsClosed ((C.active U ∩ X) \ Ω) ∧ RealLift g Ω ∧
    ∀ x ∈ Ω, ∀ y ∈ X \ Ω, dist (h x) (h y) < η → dist (g x) (g y) < η → C.Trace U B Γ x y

/-- Observers from both halves accumulating on a common nonempty frontier. The
trace property near each limit point is uniform in the observer. -/
structure Frontier where
  U : Bool → Finset Color
  K : Set ℂ
  Γ : Bool → ℕ → Set ℂ
  τ : Bool → ℕ → ℝ
  cmp : ∀ b n, P.Comparison (τ b n)
  D : ℝ

  card (b) : (U b).card = 3
  compl (b) : U (!b) = (U b)ᶜ
  nonempty : K.Nonempty
  compact (b n) : IsCompact (Γ b n)
  connected (b n) : IsConnected (Γ b n)
  active (b n) : Γ b n ⊆ C.active (U b)
  pos : 0 < D
  diam (b n) : D ≤ Metric.diam (C.proj '' Γ b n)
  tendsto (b) : Tendsto (τ b) atTop (𝓝 0)
  upper (b) : ∀ x ∉ K, ∃ A ∈ 𝓝 x, ∀ᶠ n in atTop, Disjoint (Γ b n) A
  lower (b) : ∀ x ∈ K, ∀ A ∈ 𝓝 x, ∀ᶠ n in atTop, (Γ b n ∩ A).Nonempty
  trace (b) : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ n, y ∈ Γ b n → C.Trace (U b) (cmp b n) (Γ b n) y x

end Carrier

end OAI.Geometry.PlaneColoring
