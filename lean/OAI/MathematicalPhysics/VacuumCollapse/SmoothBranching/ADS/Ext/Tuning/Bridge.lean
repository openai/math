module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Conditions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BWidthPrice

/-!
# Verifying the movement colors of faster packets

The tone compiler asks these colors to be `Smooth`: among other things
their velocities should be nearly null (for the nominal metric), so
that timelike carriers have no stationary encounter.

`smooth` verifies this for terrain palettes. In a pen the fact comes from
the metric in Rosen coordinates at offset zero. The last column of the
Rosen frame is unchanged from the Jacobian, and at offset zero the
position used for the Jacobian is the core chart position, with no
offset motion in this direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc DSL Stave Counter
open scoped Matrix

section
variable [Zoom] [ChartTheory]

theorem wing_null {r : Gear} {g} {f : Wing K}
    (hf : f.Rich r g) {a} (ha : Visible (f.chart.light a)) :
    let v := difZ f.chart.pos a (0, 1)
    v ⬝ᵥ (g (f.chart.pos a) *ᵥ v) = 0 := by
  intro v
  have hp : (0 : K) ∈ r.band (-1) 1 := by
    unfold Gear.band
    split
    · exact ⟨0, IntK.zero, by simp [hf.valid.port_pos.le]⟩
    · exact Set.mem_univ _
  have P := hf.posed hp (ChartTheory.visible_iff.mp ha)
  have H (a) : f.hit 0 a = f.chart.pos a := by rw [Wing.hit, hf.diagram.enter_zero]
  have J (i) : f.frame 0 0 a i 3 = v i := by
    rw [P.frame_last, Wing.jac, Matrix.of_apply]
    refine congrFun (difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)) _
    have unit : Wing.unit 3 = (0, 1) := by
      unfold Wing.unit
      refine Prod.ext (funext fun i => ite_eq_right ?_) rfl
      fin_cases i <;> decide
    simp only [Wing.direction, unit, difZ_dir_zero, Prod.fst_add, Prod.smul_fst, smul_zero,
      add_zero, H, Prod.snd_add, Prod.smul_snd]
  have E := P.rosen 3
  simp only [Wing.metric, H, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply,
    J] at E
  exact E

end

variable [Request] [Design] [Forecast]
variable {d : Page}

theorem glide [Zoom] [ChartTheory] {w η : ℝ} {c : Chart K} {s : Scene} {g : K4 → Wing.M4}
    (hc : c.Rich w η) (hη : η ≤ d.s 100)
    (near_nom : ∀ a, Visible (c.light a) →
      Price (d.s 20000) (s.nom (c.pos a) - g (c.pos a)))
    (null : ∀ a, Visible (c.light a) →
      let v := difZ c.pos a (0, 1)
      Price (d.s 20000) (v ⬝ᵥ (g (c.pos a) *ᵥ v))) :
    Glide d s c := by
  intro a ha v
  have hv : Price (-η) v := hc.dif_pos ha.pos (by zprice [])
  rw [← sub_add_cancel (s.nom (c.pos a)) (g (c.pos a)), Matrix.add_mulVec, dotProduct_add]
  have hn : Price (d.s 20000) (v ⬝ᵥ (g (c.pos a) *ᵥ v)) := null a ha
  widthprice [hv, hn, hη, near_nom a ha]

variable {p : Crown.Plan} {t : Toll} {u : ℝ}

private structure Budget (d : Page) (t : Toll) : Prop where
  charge : t.charge ≤ d.s 100
  fee : t.fee ≤ d.s 100
  guest : t.hGuest ∈ Set.Icc 0 (d.s 100)
  pen {p : Crown.Plan} (i : p.Leaf) : i.band t ∈ Set.Icc 0 (d.s 100)

private theorem budget (h : t.Valid d.y u) : Budget d t := by
  have bf : t.fee ≤ d.y.x := h.fee_max.trans <| by
    rw [h.η]
    apply div_le_self d.y.pos.le
    exact_mod_cast (d.y.menu.pos (q := 244.9) (by decide +kernel))
  have hs : d.y.B0 ≤ d.s 100 := (d.y.width_bounds ..).1
  refine ⟨h.charge_max.trans ?_, bf.trans ?_, ⟨?_, ?_⟩, ?_⟩
  · price [d.y.pos, hs]
  · price [d.y.pos, hs]
  · price [h.fee_nonneg]
  · price [d.y.pos, hs, bf]
  · intro p i
    unfold Crown.Plan.Leaf.band Toll.hSlow Toll.hFast
    split <;> constructor <;> price [d.y.pos, hs, bf, h.fee_nonneg, i.cell.index_lt]

variable {β ρ : Type} [Zoom] [Finite ρ] [ChartTheory] [Stave.Theory]
variable {m : Mileage} {A : Ground β ρ → Prop} {e : Crown.Terrain p β ρ}
variable {scene : (ρ → K) → Scene} {relax : Bool}

/-- Verifies all palette conditions on (possibly relaxed) terrain.
For each pen, compare the two nominals. For guests, check `Glide` directly. -/
theorem smooth
    (hf : e.Firm m t A) (hy : t.Valid d.y u)
    (common : ∀ c b b', ((e.relax relax).palette t c).rule b =
      ((e.relax relax).palette t c).rule b')
    (near_nom : ∀ i b v x, Price (d.s 20000) ((scene v).nom x - (e.soil i).base (b, v) x))
    (guest : ∀ j b v, Glide d (scene v) (e.guest j b v).chart)
    (c) :
    Smooth d scene ((e.relax relax).palette t c) := by
  specialize common c
  have B := budget hy
  cases c using p.colorCases with
  | guest j =>
    rw [Crown.Terrain.palette_guest] at common ⊢
    have q := (hf.guest j).quality
    refine ⟨⟨_, _, _, B.charge, B.charge, B.fee, ?_⟩, B.guest.2, common, guest j⟩
    exact ⟨B.guest.1, q.nonneg, q.fee, q.cost_nonneg, q.chart, q.warp⟩
  | pen i wing =>
    rw [Crown.Terrain.palette_pen] at common ⊢
    have q := hf.soil i
    have stave (b) : Stave.Quality (e.gear m t i) ((e.soil i).bases b)
        (((e.relax relax).soil i).staves b) := by
      cases relax
      · exact q.stave b
      · exact (q.stave b).free
    have ch : 0 ≤ t.charge := q.valid.η_nonneg.trans q.valid.η_le
    refine ⟨⟨_, _, _, B.charge, B.charge, B.fee, ?_⟩, (B.pen i).2, common, ?_⟩
    · exact ⟨(B.pen i).1, ch, ch, hy.fee_nonneg,
        fun b => ((stave b).wing wing).chart, fun b => ((stave b).wing wing).warp⟩
    intro b v
    have hc := (ChartTheory.chartVision ((stave b).wing wing).chart ch ch).rich v
    apply glide hc B.charge (g := (e.soil i).bases b v) (fun _ _ => near_nom i b v _)
    intro a ha
    dsimp only
    rw [wing_null (((stave b).rich v).pen wing) ha]
    exact Price.zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning
