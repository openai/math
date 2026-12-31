module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Vertex
public import OAI.NumberTheory.Langlands.BlochKato.TP.TagSum

/-!
# Wing law

For Wing coefficients we have a local extension, so we cannot apply a
global crossing rule. Instead we apply the left-tag crossing rule, reading
the diagonal blocks by the global subrepresentation and the identity,
and the extension block by the p-adic curl.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local BKF DC Filter Studio Shader

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I J : Type}

theorem Prints.upper [DecidableEq J] {m : ℕ} {A : Matrix I I ℤ} {B : Matrix I J ℤ} {a b}
    (ha : Prints (p := p) m A a) (hb : Prints (p := p) m B b) :
    Prints m (Matrix.fromBlocks A B 0 (1 : Matrix J J ℤ)) (Matrix.fromBlocks a b 0 1) := by
  -- The lower block-row height is J.
  rw [iff_map, Matrix.fromBlocks_map, Matrix.fromBlocks_map,
    mmap_one,mmap_one,mmap_zero,mmap_zero,iff_map.mp ha,iff_map.mp hb]

theorem across_left {X Y : DC R} (q : X ⟶d Y) (u : I → X) :
    across q (Sum.elim u (0 : J → X)) = Sum.elim (across q u) 0 := by
  funext i
  rcases i with (i|j)
  · rfl
  · exact map_zero _

variable {X : Warp R (Paint K)} {V : Venue p X}

theorem across_up {m : ℕ} {d f t : Paint K} (j : d ≤ f) (k : f ≤ t) (w : I → V.cap m d) :
    across (V.up m k) (across (V.up m j) w) = across (V.up m (j.trans k)) w :=
  funext fun i => V.up_trans m j k (w i)

variable [Fintype I] [DecidableEq I]
  {k : Kit p I} {W : k.Wing} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  (w : W.Sound.{0})
  (hc : Continuous ρ)
  (res : ∀ z, ρ ((base p).galMap z) = k.ρ z)

local notation "over" => ofKit W.over

include w hc res

theorem wing_edge (pieces : ∀ E z, (V.part E z).PairGood)
    (good : (over).Good) : EqEth W ρ V := by
  intro g nn r s a c step f le H hop m uX uY v eq t hi tX tY tV tx ty tv gx gy A Z kA kZ
  have tx' := tx.step good (g.red_L ((over).red_Q_ne_zero _) _ _) step
  have tv' := tv.wing w hc (g.cap_kills _)
  have u : (over).Tech (pad k ρ) a c m (V.capL m t)
      (across (V.up m hi) (matVec (H.map (·.f m)) uY)) (Sum.elim tV 0 + tX) := by
    rw [sub_eq_iff_eq_add.mp eq,across_add,across_left,across_up,
      ← glide_across (V.capL m 0) (V.capL m t) _
        (fun l => (Hom.ext_apply (V.up_left m (le.trans hi) l)).symm)]
    exact tv'.add tx'
  have pr : Prints m (Matrix.fromBlocks A Z 0 1)
      ((over).crossing (pad k ρ) (side p gx) (side p gy)
        (speaker p gx * (speaker p gy)⁻¹)) := by
    rw [wing_curl w (map_mul ρ) res]
    exact kA.upper kZ
  have pc : Continuous (padHom k ρ) := continuous_pad k hc
  filter_upwards [hop.left_tag g nn pc hi ty pieces good u gx gy pr] with F e
  refine ⟨badgeSpot p F (F.proj (side p gx)), rfl, fun i => ?_⟩
  exact ty.wing_expression w hc (g.cap_kills _)
    (g.red_R ((ofKit k).red_Q_ne_zero _) _ _) tV tX A Z
    (V.leftTag nn F (F.proj (gx * gy⁻¹)) (F.proj (side p gx)) m t) e i


theorem warren {g : Gleam p X (tack K)} {D : Finset (Place ℚ)}
    {T : Staff X I} {O : Coat (ofKit k) T}
    (vg : g.Vicinal) (flat : X.Flat p) (good : (over).Good)
    (large : (over).budget ≤ O.c) (table : (over).Table D O.c g) :
    O.Warren ρ D g W where
  table := table
  pull _ _ := exists_vertex _ w ⟨good,continuous_pad k hc,flat⟩ hc _ large
  eqEth {x y E _l _h _b} ne sash b :=
    wing_edge (V := g.venue x y E) w hc res (fun F σ => (vg.fit ne (sash.piece F σ) b).toPairGood) good

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
