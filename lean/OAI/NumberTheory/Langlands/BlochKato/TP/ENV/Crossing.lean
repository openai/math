module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Tag
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.TechWide

/-!
# Peek-coordinate crossing on local tags

On a seam the Hop relation is given étale-wise via integer labels,
after projecting to a tag (badges and color piece). We transport this
relation into peek coordinates, using a field broad enough to determine
each stencil value from the badge. The formula allows a prescribed
integer print valid at every label over the tag; if no label or no
such badge occurs, that prescription is vacuous.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local BKF DC Filter Studio

variable {R : Type} [Ring R] {X Y : DC R} {I J : Type} [Fintype I]

/-- Matrix action by the canonical scalar ring. -/
abbrev zglide (A : Matrix J I ℤ) (u : I → X) :=
  glide (Int.castRingHom (End X)) A u

theorem across_zglide (f : X ⟶d Y) (A : Matrix J I ℤ) (u : I → X) :
    across f (zglide A u) = zglide A (across f u) := by
  funext i
  rw [across_apply, zglide, glide_int, map_sum, zglide, glide_int]
  exact Finset.sum_congr rfl fun _ _ => map_zsmul ..

theorem glide_of_int {B : Type*} [CommRing B] (φ : B →+* End X)
    (A : Matrix J I ℤ) (u : I → X) :
    glide φ (A.map (Int.castRingHom _)) u = zglide A u := by
  have e : ((A.map (Int.castRingHom _)).map φ) = A.map (Int.castRingHom _) :=
    Matrix.ext fun _ _ => map_intCast φ _
  rw [glide,e]
  rfl


variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : GField} {r s : F.G}

/-- Field broad enough to detect the stencil at a badge. -/
def Spread (ρ : AbsGal ℚ → Matrix I J ℤ_[p]) (m : ℕ) (F : GField) : Prop :=
  ∀ x y : Face p, F.proj x.side = F.proj y.side →
    stencil ρ m x = stencil ρ m y

omit [Fintype I] in
theorem eventually_spread (ρ : AbsGal ℚ → Matrix I J ℤ_[p]) (m : ℕ) :
    ∀ᶠ F in atTop, Spread ρ m F :=
  (eventually_stencil ρ m).mono fun _ k x y e =>
    k x y (by rw [← x.proj_side,← y.proj_side,e])

theorem Spread.badge_glide {ρ : AbsGal ℚ → Matrix J I ℤ_[p]}
    (h : Spread ρ m F) {x : Face p} (hx : F.proj x.side = r)
    (φ : Light p →+* End X) (b : End X) (u : I → X) :
    across (b * φ (badge p F r).ind) (glide φ (sheen ρ m) u) =
      zglide (stencil ρ m x) (across (b * φ (badge p F r).ind) u) := by
  rw [← across_zglide,← glide_of_int φ]
  have e :
      across (φ (badge p F r).ind) (glide φ (sheen ρ m) u) =
      across (φ (badge p F r).ind)
        (glide φ ((stencil ρ m x).map (Int.castRingHom _)) u) := by
    rw [← glide_smul, ← glide_smul, sheen_piece (U := badge p F r)
      (fun y hy => h y.face x ((mem_badge.mp hy).trans hx.symm))]
  exact congrArg (across b) e


theorem zglide_mul [Fintype J] {K : Type} (A : Matrix K J ℤ) (B : Matrix J I ℤ) (u : I → X) :
    zglide (A * B) u = zglide A (zglide B u) :=
  glide_mul ..

private theorem badge_bot (h : ¬ ∃ x : Face p, F.proj x.side = r) :
    badge p F r = ⊥ :=
  le_bot_iff.mp fun y hy => (h ⟨y.face,hy⟩).elim

namespace Shader

variable [DecidableEq I]
  {S : Shader p I} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {σ : F.G} {Z : Matrix I I ℤ}
  (hc : Continuous ρ)

local notation "rev" => (fun h => ρ (h⁻¹))

def PrintsTag (S : Shader p I) (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) (m : ℕ)
    (F : GField) (σ r s : F.G) (Z : Matrix I I ℤ) : Prop :=
  ∀ x y : Face p, F.proj x.side = r → F.proj y.side = s →
    ∀ z, label p F r s z = σ →
      Prints m Z (S.crossing ρ x.side y.side z)

include hc

private theorem PrintsTag.localize (ok : S.PrintsTag ρ m F σ r s Z)
    {x y : Face p} (hx : F.proj x.side = r) (hy : F.proj y.side = s)
    (z) (hz : label p F r s z = σ) :
    Prints m (stencil rev m x * Z * stencil ρ m y) (S.ρ z) := by
  have hx' := prints_stencil (ρ := rev) (hc.comp continuous_inv) m x
  have h := (hx'.mul (ok x y hx hy z hz)).mul (prints_stencil hc m y)
  have cancel (g) : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  rwa [crossing,← mul_assoc,← mul_assoc,cancel,one_mul,mul_assoc (S.ρ z),cancel,mul_one] at h

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {W : Warp R (Paint K)} {V : Venue p W}
  (g : V.PairGood) (nn : 0 ≤ V.e)
  {d d' t : Paint K}

local notation "left" => Venue.capL V m t
local notation "right" => Venue.PairGood.Ract g m t
local notation "badges" => Venue.PairGood.badges g F r s m t
local notation "tag" => Venue.PairGood.tag g nn F σ r s m t

private theorem twist
    (kill : right ((p : Light p)^m) = 0)
    (sx : Spread rev m F) (sy : Spread ρ m F)
    {x y : Face p} (hx : F.proj x.side = r) (hy : F.proj y.side = s)
    (Z : Matrix I I ℤ) (a : ℝ) (w : I → V.cap m t) :
    across badges (glide left (S.steep ρ a m) (zglide Z w)) =
      across badges (glide left (S.P a)
        (zglide (stencil rev m x * Z * stencil ρ m y) (glide right (sheen rev m) w))) := by
  have e (u : I → V.cap m t) :
      across badges (glide left (S.P a) u) = glide left (S.P a) (across badges u) :=
    (glide_across left left badges (fun _ => (g.badges_comm_left ..).symm.eq) _ _).symm
  have ex (u) : across badges (glide left (sheen rev m) u) =
      zglide (stencil rev m x) (across badges u) := by
    have b : badges = right (badge p F s).ind * left (badge p F r).ind :=
      (g.cap_comm ..).eq
    rw [b]
    exact sx.badge_glide hx left _ _
  have ey (u) : across badges (glide right (sheen ρ m) u) =
      zglide (stencil ρ m y) (across badges u) :=
    sy.badge_glide hy right _ _
  have cancel (σ) : ρ σ * ρ σ⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [steep,glide_mul,e,e,ex,across_zglide,across_zglide,zglide_mul,zglide_mul,
    ← ey,← glide_mul,glide_congr _ (sheen_inverse (τ := rev) hc
      (hc.comp continuous_inv) cancel m) kill,glide_one]


omit hc [Fintype I] [DecidableEq I] in
private theorem of_sides (u w : I → V.cap m t)
    (h : ∀ x y : Face p, F.proj x.side = r → F.proj y.side = s →
      across tag u = across tag w) :
    across tag u = across tag w := by
  by_cases b : badges = 0
  · have eq : across badges u = across badges w := by rw [b]; rfl
    exact congrArg (across (V.pieceMap nn F σ m t)) eq
  have bx : ∃ x : Face p, F.proj x.side = r := by
    by_contra k
    apply b
    rw [Venue.PairGood.badges,badge_bot k,Sector.ind_bot,map_zero,zero_mul]
  have by' : ∃ y : Face p, F.proj y.side = s := by
    by_contra k
    apply b
    rw [Venue.PairGood.badges,badge_bot k,Sector.ind_bot,map_zero,mul_zero]
  obtain ⟨x,hx⟩ := bx
  obtain ⟨y,hy⟩ := by'
  exact h x y hx hy

/-- Peek input column `w` reads decoded `v`. Under the tag map, column
`Z w` reads the hop of `v` (both equations tested in common width `t`),
assuming `Z` prints crossings over this tag. -/
theorem Hop.tag_cross {ax cx ay cy H} (h : S.Hop V ax cx ay cy (d := d) (d' := d') H)
    (kill : right ((p : Light p)^m) = 0)
    (sx : Spread rev m F) (sy : Spread ρ m F)
    (ok : S.PrintsTag ρ m F σ r s Z)
    (hi : d' ≤ t) {v w}
    (tech : S.Tech ρ ay cy m right (across (V.up m (h.le.trans hi)) v) w) :
    across tag (glide left (S.steep ρ ax m) (zglide Z w)) =
      across tag (across (left (S.Q cx)) (across (V.up m hi) (matVec (H.map (·.f m)) v))) := by
  apply of_sides g nn
  intro x y hx hy
  exact (congrArg (across (V.pieceMap nn F σ m t))
    (twist (S := S) hc g kill sx sy hx hy Z ax w)).trans (by
      rw [Tech,steep,glide_mul] at tech
      exact funext (h.ethical g nn m hi F σ r s _
        (fun z hz => (ok.localize hc hx hy z hz).padic)
        (glide right (sheen rev m) w) v (congrFun tech)))

end Shader
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
