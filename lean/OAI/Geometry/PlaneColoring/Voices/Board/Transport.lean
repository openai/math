module

public import OAI.Geometry.PlaneColoring.Voices.Board.Clear

/-!
Transport results for the orbit argument:

* A clear voice can be transported across an edge or by turns, preserving clarity
  (`Clear.across`, `Clear.right`, `Clear.left`). This is invertible
  (`Voice.invol`, `R_L`, `L_R`).
* Agreement across an edge holds for every test pair (`Voice.agree`).
* Transport around a hexagon is the identity (`Clear.hex`).
* Center-supported voices are clear (`Voice.clear`).
* The signed mixed moments are invariant (below).

No separate assertion of linearity, or coherence of all vertices, is needed.
-/

public section
namespace OAI.Geometry.PlaneColoring.Voices.Board

open Function Side

variable {P : Type*} {b : Board P} {t : ℚ} {x y z : Signal P} {g : Gate} {s : Side}

theorem Voice.unmarked (hx : b.Voice t x) {p} (hp : x.f p ≠ 0) (T)
    (h : x.g.Bad T) : ¬ b.mark p T :=
  fun hm => hx.clean T ⟨h, p, hp, hm⟩

private theorem Voice.zero_if (hx : b.Voice t x) {p}
    (h : b.m x.g plus p ≠ b.m x.g minus p) : x.f p = 0 := by
  by_contra hp
  exact h (b.m_coh (hx.ok hp) fun T hb hm => (hx.unmarked hp T hb hm).elim)

variable {H : ℚ → ℚ → ℚ → ℚ}

private theorem Clear.moment_minus (hx : b.Clear t x) (hy : b.Clear t y) (hz : b.Clear t z)
    (ey : y.g = x.g) (ez : z.g = x.g) (hH : H 0 0 0 = 0) :
    b.moment H x y z = ∑ᶠ p, b.m x.g minus p * H (x.f p) (y.f p) (z.f p) := by
  refine finsum_congr fun p => ?_
  by_cases hm : b.m x.g plus p = b.m x.g minus p
  · rw [hm]
  · rw [hx.zero_if hm, hy.zero_if (by rwa [ey]), hz.zero_if (by rwa [ez]), hH]
    simp

theorem Clear.moment_R (hx : b.Clear t x) (hy : b.Clear t y) (hz : b.Clear t z)
    (ey : y.g = x.g) (ez : z.g = x.g) (hH : H 0 0 0 = 0) :
    b.moment H (b.R x) (b.R y) (b.R z) = b.moment H x y z := by
  rw [hx.right.moment_minus hy.right hz.right
    (congrArg Gate.R ey) (congrArg Gate.R ez) hH,
    ← finsum_comp_equiv (b.rot x.g)]
  refine finsum_congr fun p => ?_
  have ry := b.R_rot y p
  have rz := b.R_rot z p
  rw [ey] at ry
  rw [ez] at rz
  rw [R_rot, ry, rz, R_g, m_rot]

private theorem total {f h : P → ℚ} (hf : (support f).Finite)
    (e : ∀ p q, b.w g plus p q ≠ 0 → f p = h q) :
    ∑ᶠ p, b.m g plus p * f p = ∑ᶠ q, b.m g.A minus q * h q := by
  have e₁ := green (b := b) (g := g) (s := plus) (h := fun _ => 1) (k := fun _ => 1)
    hf (fun _ _ _ => rfl)
  simp only [one_mul] at e₁
  exact e₁.trans (finsum_congr (push_eq e))

theorem Clear.moment_A (hx : b.Clear t x) (hy : b.Clear t y) (hz : b.Clear t z)
    (ey : y.g = x.g) (ez : z.g = x.g) (hH : H 0 0 0 = 0) :
    b.moment H (b.A t x) (b.A t y) (b.A t z) = b.moment H x y z := by
  rw [hx.across.moment_minus hy.across hz.across
    (congrArg Gate.A ey) (congrArg Gate.A ez) hH]
  refine (total ?_ ?_).symm
  · refine (hx.finite.union (hy.finite.union hz.finite)).subset fun p hp => ?_
    by_contra hf
    simp at hf
    exact hp (by simp [hf, hH])
  · intro p q hp
    have ht := b.w_test hp
    rw [hx.agree ht, hy.agree (by rwa [ey]), hz.agree (by rwa [ez])]

end OAI.Geometry.PlaneColoring.Voices.Board
