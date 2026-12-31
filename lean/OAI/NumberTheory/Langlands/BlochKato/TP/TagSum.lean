module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.LiftTag
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.PairGood.PairRed

/-!
# Summing out the right badge

Consequences of the tag calculation. For possibly local representations,
read columns through the crossing at all sufficiently broad fields, under
a color and left badge. For global representations, the color alone suffices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Local ENV BKF Filter DC Studio

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type}
  {W : Warp R (Paint K)} {V : Venue p W} (g : V.PairGood) (nn : 0 ≤ V.e)
  {F : GField} {σ r : F.G}
  {m : ℕ} {t : Paint K}

namespace Local.Venue

variable (V) in
abbrev leftTag (nn : 0 ≤ V.e) (F : GField) (σ r : F.G) (m t) :=
  (V.pieceMap nn F σ m t).comp (V.capL m t (badge p F r).ind)

theorem leftTag_comm (a) :
    ((V.part F σ).capL m t a).comp (V.leftTag nn F σ r m t) =
    (V.leftTag nn F σ r m t).comp (V.capL m t a) := by
  apply Hom.ext_apply
  intro z
  simp only [leftTag,Hom.comp_f,LinearMap.comp_apply]
  rw [← V.piece_left]
  have k := ((Commute.all a (badge p F r).ind).map (V.capL m t)).eq
  exact congrArg (fun b => (V.pieceMap nn F σ m t).f (b.f z)) k


namespace PairGood

theorem sum_right (z) :
    ∑ s, (g.tag nn F σ r s m t).f z = (V.leftTag nn F σ r m t).f z := by
  simp only [tag,leftTag,badges,Hom.comp_f,LinearMap.comp_apply,← map_sum]
  rw [← LinearMap.sum_apply,← Hom.sum_f,← Finset.mul_sum,← map_sum,sum_badge,map_one,mul_one]

theorem leftTag_eq {u v : I → V.cap m t}
    (eq : ∀ s, across (g.tag nn F σ r s m t) u = across (g.tag nn F σ r s m t) v) :
    across (V.leftTag nn F σ r m t) u = across (V.leftTag nn F σ r m t) v := by
  funext i
  rw [across_apply,across_apply,← g.sum_right,← g.sum_right]
  exact Finset.sum_congr rfl fun s _ => congrFun (eq s) i

theorem across_piece_eq {u v : I → V.cap m t}
    (eq : ∀ r s, across (g.tag nn F σ r s m t) u = across (g.tag nn F σ r s m t) v) :
    across (V.pieceMap nn F σ m t) u = across (V.pieceMap nn F σ m t) v := by
  funext i
  rw [across_apply,across_apply,← g.sum_tag,← g.sum_tag]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => congrFun (eq r s) i

include g

theorem cap_kills (φ : Light p →+* End (V.cap m t)) :
    φ ((p : Light p)^m) = 0 := by rw [map_pow,map_natCast,g.cap_kill]

end PairGood
end Local.Venue


namespace ENV.Shader.Hop

open scoped LiftChain

variable [Fintype I] [DecidableEq I]
  {S : Shader p I} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  (hc : Continuous ρ)
  {d d' : Paint K} {ax cx ay cy : ℝ}
  {H : Matrix I I (V.towerCap d ⟶l V.towerCap d')}
  (h : S.Hop V ax cx ay cy H) (hi : d' ≤ t)
  {v : I → V.cap m d} {w : I → V.cap m t}
  (k : S.Tech ρ ay cy m (g.Ract m t) (across (V.up m (h.le.trans hi)) v) w)

local notation "L" => Venue.capL V m t
local notation "steepX" => glide L (steep S ρ ax m)

include hc k

/-- For global extensions: piece crossing for all σ and representatives. -/
theorem global_piece (res : ∀ z, ρ ((base p).galMap z) = S.ρ z) :
    ∀ᶠ E : GField in atTop, ∀ z {A}, Prints m A (ρ z) →
      across (V.pieceMap nn E (E.proj z) m t) (steepX (zglide A w)) =
        across (V.pieceMap nn E (E.proj z) m t) (across (L (S.Q cx)) (across (V.up m hi) (matVec (H.map (·.f m)) v))) := by
  filter_upwards [eventually_all_tags m hc (map_mul ρ) res,
    eventually_spread (fun z => ρ (z⁻¹)) m, eventually_spread ρ m]
    with E ok sx sy z A pz
  exact g.across_piece_eq nn fun r s =>
    h.tag_cross hc g nn (g.cap_kills _) sx sy (ok z pz r s) hi k

/-- For local extensions: given an output read, identify it across a
left tag. We use that each piece enjoys pair regularity too. -/
theorem left_tag (pieces : ∀ E z, (V.part E z).PairGood) (good : S.Good)
    {u} (tx : S.Tech ρ ax cx m L (across (V.up m hi) (matVec (H.map (·.f m)) v)) u)
    (x y : AbsGal ℚ) {Z}
    (pr : Prints m Z (S.crossing ρ (side p x) (side p y)
      (speaker p x * (speaker p y)⁻¹))) :
    ∀ᶠ E : GField in atTop,
      across (V.leftTag nn E (E.proj (x * y⁻¹)) (E.proj (side p x)) m t) u =
      across (V.leftTag nn E (E.proj (x * y⁻¹)) (E.proj (side p x)) m t) (zglide Z w) := by
  filter_upwards [eventually_left m hc good.continuous,
    eventually_spread (fun z => ρ (z⁻¹)) m, eventually_spread ρ m]
    with E ok sx sy
  have b := ok (Face.orbit p x) (Face.orbit p y) _ pr
  rw [label_speaker] at b
  have s := g.leftTag_eq nn fun j =>
    h.tag_cross hc g nn (g.cap_kills _) sx sy (b j) hi k
  have cancel (z) : ρ z * ρ z⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  let pg := pieces E (E.proj (x * y⁻¹))
  apply good.glide_steep_inj hc cancel (pg.cap_kills _) (pg.red_L (S.red_B_ne_zero ax) m t)
  rw [glide_across L _ _ (Venue.leftTag_comm nn), glide_across L _ _ (Venue.leftTag_comm nn),tx]
  exact s.symm

end ENV.Shader.Hop
end OAI.NumberTheory.Langlands.BlochKato.TP
