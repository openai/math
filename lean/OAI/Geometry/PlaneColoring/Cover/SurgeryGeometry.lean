module

public import OAI.Geometry.PlaneColoring.Cover.WheelsAndPods
public import OAI.Geometry.PlaneColoring.Post.Surgery

/-!
# Geometry interface after surgery

The surgery data describe the corners, wheel incidences, and comparisons used to
construct a carrier. Outside crowns, the corners record the fills for erased colors.
Entries indexed by a common legal palette may coexist.

A family of closed subsets of ℂ × ℂ, one for each ordered pair of colors, controls
the comparisons. Each subset must avoid the exceptional joints for that pair.
-/

open OAI.GeometricTopology.Continuum

@[expose] public section
noncomputable section
open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

/-- Outside all kept shape interiors. -/
def ground (H : Cover) : Set ℂ :=
  {x | ∀ S : Shape H, S.Kept → x ∉ interior S.K}

lemma isClosed_ground (H : Cover) : IsClosed H.ground := by
  unfold ground
  rw [ofPred_forall]
  refine isClosed_iInter fun S => ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isOpen_interior.isClosed_compl

/-- Color remains after erasing kept center colors along their boundaries. -/
structure Exterior (H : Cover) (x : ℂ) (a : Color) : Prop where
  ground : x ∈ H.ground
  mem : a ∈ H.M x
  ne : ∀ S : Shape H, S.Kept → x ∈ S.K → a ≠ S.center

/-- A pre-edge realized by exterior occurrences and live at the point. -/
structure LiveEdge (H : Cover) (P : Post) (x : ℂ) (s t : P.Token) : Prop where
  left : P.Occ s x
  right : P.Occ t x
  ne : P.color s ≠ P.color t
  live : H.Live x {P.color s, P.color t}

/-- Conflict between edges with matching labels. -/
structure Clash {P : Post} {δ : ℝ} (B : P.Comparison δ)
    (s t u v : P.Token) : Prop where
  diff : P.color s ≠ P.color t
  eq_left : P.color s = P.color u
  eq_right : P.color t = P.color v
  conflict : B.b s u ≠ B.b t v

structure Surgery (H : Cover) (P : Post) where
  /- Exterior and corner geometry -/
  fill : Shape H → P.Token
  side : Knot H → P.Token
  corner : ℂ → Color → P.Token
  Special : P.Token → P.Token → Prop
  raw : P.raw = H.M
  outside : P.Outside = H.ground
  exterior : ∀ ⦃t x⦄, P.Occ t x → H.Exterior x (P.color t)
  exists_occ : ∀ ⦃x a⦄, H.Exterior x a → ∃ t, P.Occ t x ∧ P.color t = a
  ground_occ : ∀ ⦃x⦄, x ∈ H.ground → ∃ t, P.Occ t x
  center_not_occ : ∀ ⦃c x⦄, P.Center c → ¬P.Occ c x
  live_edge : ∀ ⦃x s t⦄, H.LiveEdge P x s t → P.Edge s t
  special_edge : ∀ ⦃s t⦄, Special s t → P.Edge s t
  special_symm : ∀ ⦃s t⦄, Special s t → Special t s
  edge_split : ∀ ⦃s t⦄, P.Edge s t → Special s t ∨ ∃ x, H.LiveEdge P x s t

  fill_pos : ∀ ⦃S : Shape H⦄, S.Kept → ∀ x ∈ S.K, P.Pos (fill S) x
  side_color : ∀ ⦃S : Shape H⦄ ⦃k⦄, S.Kept → k ∈ S.sides →
    H.narrow k.x = {S.center, P.color (side k)}
  side_occ : ∀ ⦃S : Shape H⦄ ⦃k⦄, S.Kept → k ∈ S.sides →
    ∀ x ∈ k.trace, P.Occ (side k) x
  side_special : ∀ ⦃S : Shape H⦄ ⦃k⦄, S.Kept → k ∈ S.sides →
    fill S ≠ side k → Special (fill S) (side k)

  corner_occ : ∀ ⦃x t⦄, H.Crown x → P.Occ t x → corner x (P.color t) = t
  corner_fill : ∀ ⦃x⦄, H.Crown x → x ∈ H.ground → ∀ ⦃S : Shape H⦄,
    S.Kept → x ∈ S.K → corner x S.center = fill S
  corner_pos : ∀ ⦃x⦄, H.Crown x → x ∈ H.ground → ∀ a ∈ H.M x, P.Pos (corner x a) x
  corner_special : ∀ ⦃x⦄, H.Crown x → x ∈ H.ground → ∀ ⦃a b⦄, H.Legal x {a,b} →
    corner x a ≠ corner x b → Special (corner x a) (corner x b)
  corner_aa : ∀ ⦃x⦄, H.Crown x → x ∈ H.ground → ∀ ⦃a b c⦄, H.Legal x {a,b,c} →
    corner x a ≠ corner x b → P.color (corner x a) = P.color (corner x b) →
    P.color (corner x a) ≠ P.color (corner x c) →
    ∃ J, P.AA (corner x a) (corner x b) J ∧ P.color (corner x c) ∈ J
  corner_tri : ∀ ⦃x⦄, H.Crown x → x ∈ H.ground → ∀ ⦃q⦄, H.Legal x q →
    (q.image (P.color ∘ corner x)).card = 3 →
    H.Legal x (q.image (P.color ∘ corner x)) ∧
      (P.Tame → ∀ a ∈ q, P.Occ (corner x a) x)

  /- Wheel description -/
  boss : Wheel H → P.Token
  jump : Wheel H → ℤ → P.Token
  arc : Wheel H → ℤ → P.Token
  wheel_fill (W) : fill (.wheel W) = boss W
  boss_color (W) : P.color (boss W) = W.center
  boss_pos (W) {x} : P.Pos (boss W) x ↔ x ∈ W.K
  boss_fill (W) {S : Shape H} : S.Kept → fill S = boss W → S = .wheel W
  boss_center (W) : P.Center (boss W)
  center_range {c} : P.Center c → c ∈ range boss
  edge_boss (W) {t} : P.Edge (boss W) t ↔ t ∈ range (jump W) ∨ t ∈ range (arc W)
  jump_color (W i) : P.color (jump W i) = W.label i
  arc_color (W i) : P.color (arc W i) = W.label i
  jump_eq (W) {i j} : jump W i = jump W j ↔ i ≡ j [ZMOD W.n]
  arc_eq (W) {i j} : arc W i = arc W j ↔ i ≡ j [ZMOD W.n]
  jump_ne_arc (W i j) : jump W i ≠ arc W j
  opposite (W i) : P.nu (jump W i) (arc W i) = false
  arc_side (W : Wheel H) (i) : side (W.vert i) = arc W i
  wheel_corner (W : Wheel H) (i) :
    corner (W.vert i).x W.center = boss W ∧
    corner (W.vert i).x (W.label i) = jump W i ∧
    corner (W.vert i).x (W.label (i+1)) = arc W (i+1) ∧
    corner (W.vert i).x (W.label (i-1)) = arc W (i-1)
  test (W : Wheel H) (i) : ∃ x p, dist x p = 1 ∧ P.Pos (boss W) x ∧ P.Pos (boss W) p ∧
    ∀ᶠ y in 𝓝 x, ∀ t, P.Pos t y → P.color t = W.center ∨ P.color t = W.label i
  shield (W : Wheel H) (i j) {y t} : W.period = 5 → y ∈ H.ground →
    H.Legal y (W.triple i) → H.Exposed y (W.triple i) → P.Pos t y →
    P.nu (arc W j) t = false

  /- Synchronization and dust -/
  Exceptional : Color → Color → ℂ → ℂ → Prop
  dust (a b) : Dust {x | ∃ y, Exceptional a b x y}
  closed (a b) : IsClosed {x | ∃ y, Exceptional a b x y}
  exceptional_symm {a b x y} : Exceptional a b x y → Exceptional a b y x
  exceptional_nonCrown {a b x y} : Exceptional a b x y → ¬H.Crown x
  exceptional_hits {a b x y q} : Exceptional a b x y → H.Blocker x q → a ∈ q ∨ b ∈ q
  exceptional_tri {a b x y} {q : Palette} : Exceptional a b x y → q.card = 3 → H.Live x q → ¬H.Live y q
  sync (F : Color → Color → Set (ℂ × ℂ)) (δ : ℝ) :
    0 < δ → (∀ a b, IsClosed (F a b)) →
    (∀ ⦃a b x y⦄, Exceptional a b x y → (x, y) ∉ F a b) →
    ∃ B : P.Comparison δ,
      (∀ ⦃s t u v⦄, Special s t → P.Edge u v → Clash B s t u v →
        (P.Center s ∧ s = u) ∨ (P.Center t ∧ t = v)) ∧
      (∀ ⦃x y s t u v⦄, H.LiveEdge P x s t → H.LiveEdge P y u v → Clash B s t u v →
        (x,y) ∉ F (P.color s) (P.color t))

  /- Pocket alternatives in the absence of wheel-5 -/
  cases_no_five : (∀ W : Wheel H, W.period ≠ 5) →
    P.Tame ∨ P.WheelCase ∨ P.DoubleCase

end OAI.Geometry.PlaneColoring.Cover
