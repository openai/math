module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Breeze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Permit

/-!
# Width charges for two-axis turns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Slot Filter

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {w : Widths}

structure Duet (w : Widths) (g : Turn V) : Prop where
  x : w.b g.x = 1
  y : w.b g.y = 1
  z : w.b g.z = 1

variable {g : Turn V} {D : Costs K} {h : V → ℝ}

theorem Duet.rest (du : Duet w g) (onD : Decked g.x g.y D) :
    (sky K).rest w g.axes D = 1 := by
  refine unit_rest (On.mono onD ?_) ?_
  · simp [Turn.axes]
  · simpa [Turn.axes] using And.intro du.x (And.intro du.y du.z)

theorem Duet.charge {m : ℕ} [NeZero m] (du : Duet w g)
    (hit : Paint h m g.w) (onD : Decked g.x g.y D)
    (i j v : Place ℚ) (τ b : ℝ) {r s : ℝ}
    (hs : 0 < s) (le : s ≤ 1+r) :
    ∀ᶠ t : ℝ in atTop, ∀ f,
      let d := D+r • tack K g.z v+t • breeze K g.x g.y i j
      let k := g.rim (sky K) w h f d
      Permit k (Fintype.card (J m)) τ b (1+r) s ∧ k.f = f := by
  let D₀ := D+r • tack K g.z v
  let d (t : ℝ) := D₀+t • breeze K g.x g.y i j

  have x : Tendsto (fun t => spanAt w g.x (d t) - b) atTop atTop := by
    refine (tendsto_atTop_add_const_right _ (spanAt w g.x D₀-b) tendsto_id).congr ?_
    intro t
    unfold d
    rw [breeze_x g.xy]
    simp only [id_eq]
    ring
  have y : Tendsto (fun t => spanAt w g.y (d t)) atTop atTop := by
    simp only [d,breeze_y g.xy]
    exact tendsto_atTop_add_const_left _ _ tendsto_id
  have rearrange (t) : d t = (D+t • breeze K g.x g.y i j)+r • tack K g.z v :=
    add_right_comm ..
  have z (t) : spanAt w g.z (d t) = 1+r := by
    rw [rearrange,spanAt,Chart.wide_add,map_smul,gw_tack,ite_eq_left rfl,smul_eq_mul,mul_one]
    exact congrArg (· + r) (((onD.raise i j t).clear g.xz g.yz).trans du.z)
  have ev := permits (τ := τ) (A := sky K) (w := w) (c := d) (g := g)
    hs le hit.count hit.weight (.inl x) (.inl y) (Eventually.of_forall z)
  filter_upwards [ev] with t ht f
  refine ⟨ht f,?_⟩
  change (sky K).rest w g.axes (d t) * f = _
  rw [rearrange,
    Chart.rest_add _ _ ((on_tack K (by simp [Turn.axes]) v).smul r),
    du.rest (onD.raise i j t),one_mul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
