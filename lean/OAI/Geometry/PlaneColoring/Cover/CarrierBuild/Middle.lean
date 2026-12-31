module

public import OAI.Geometry.PlaneColoring.Carrier
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Ground

/-!
# The carrier before inserting disks

`Middle` packages the earlier stages (arc collars and wall blow-up).
Off corners it distinguishes plain (exterior) sites, retaining sets of
colors necessarily live, from the thin-palette sites over shapes where
only special edges arise.
-/

@[expose] public section
open Set Filter _root_.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

variable {H : Cover} {P : Post}

structure PlainSite (H : Cover) (P : Post) (z : ℂ) (s : Set P.Token) : Prop where
  exterior : z ∈ H.ground
  has_occ ⦃t⦄ : t ∈ s → P.Occ t z
  bound : s.encard ≤ 3
  live ⦃I⦄ : P.HasColors s I → H.Live z I

structure ThinSite (G : H.Surgery P) (z : ℂ) (s : Set P.Token) : Prop where
  bound : s.encard ≤ 2
  special ⦃t u⦄ : t ∈ s → u ∈ s → t ≠ u → G.Special t u
  not_full : (P.exPal z).card ≠ 4

structure Middle (G : H.Surgery P) (ε : ℝ) where
  proj : ℂ → ℂ
  continuous : Continuous proj
  close (x) : dist x (proj x) < ε
  corner_fixed ⦃x⦄ : x ∈ corners H → proj x = x

  pal : ℂ → Set P.Token
  closed : IsClosed {p : ℂ × P.Token | p.2 ∈ pal p.1}
  nonempty (x) : (pal x).Nonempty
  position ⦃x t⦄ : t ∈ pal x → P.Pos t (proj x)

  plain : Set ℂ
  closed_plain : IsClosed plain
  ordinary ⦃x⦄ : x ∈ plain → x ∉ corners H → PlainSite H P (proj x) (pal x)
  thin ⦃x⦄ : x ∉ plain → x ∉ corners H → ThinSite G (proj x) (pal x)
  fresh ⦃x⦄ : x ∈ plain → x ∉ corners H → ∀ᶠ y in 𝓝 x, InjOn P.color (pal y)
  unique ⦃a b x y z⦄ : x ∈ plain → y ∈ plain → proj x = proj y →
    G.Exceptional a b (proj x) z →
    P.HasColors (pal x) {a,b} → P.HasColors (pal y) {a,b} → x = y

  boss_connected (W : Wheel H) : IsConnected {x | G.boss W ∈ pal x}
  boss_image (W : Wheel H) : proj '' {x | G.boss W ∈ pal x} = W.K
  boss_corner (W : Wheel H) ⦃x⦄ : x ∈ corners H → (G.boss W ∈ pal x ↔ x ∈ W.K)

  rim_limit ⦃v t⦄ {l : Filter ℕ} ⦃x u s⦄ :
    v ∈ corners H → Tendsto x l (beam v t) → Tendsto u l (𝓝 s) →
    (∃ᶠ n in l, u n ∈ pal (x n)) →
    ∃ a ∈ H.M v, H.Hull v a t ∧ s = G.corner v a

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
