module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunBook
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeatherAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClimate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Tube -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

-- internal

/-!
# Geometry of atom tubes

Compute locations for the seam waves of `Run.Book`: tube inherits
mesh localization around the ray of the tile center (`tube_ray`).
Hence tube-to-center bounds on a step (`tube_dist`) and on the cutting
interval (`tube_short`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance Price

theorem Fourth.WKB.Good.label_near {R K : Scale} {l : ℋ Fourth.WKB.Lot} {σ : ℝ}
    (h : Fourth.WKB.Good R K l σ) {y : ℋ (X 3)} (hy : Ev (y ∈ l.D)) :
    Seam.Near l.b y := /-impl-/ by
  refine ⟨1/4, by norm_num, ?_⟩
  evt [hy, h.inside] with hy hi
  price only [Metric.mem_closedBall.mp (hi hy)]

variable [Epoch]

open Ep (K)

theorem Region.grid_mag (R : Region) (i : Fin 3) :
    Ep.K.Mag R.mesh (Nat.cast (R := ℝ) (R.grid.N i)) := /-impl-/ by
  have hu : Ev (R.h⁻¹ ≤ (R.grid.N i : ℝ)) :=
    .all (Grid.of_N_ge (fun _ => _) i)
  have hl : Ev ((R.grid.N i : ℝ) ≤ max 4 (R.h⁻¹ + 1)) :=
    .all (Grid.of_N_le (fun _ => _) i)
  have hn : Ev (0 ≤ (R.grid.N i : ℝ)) := .all (Nat.cast_nonneg _)
  unfold Region.h at hu hl
  dominance [R.mesh_pos]

theorem Region.box_cost (R : Region) {x y : ℋ (X 3)}
    (h : Ev (y ∈ R.grid.box x 1)) :
    K.Bd (-R.mesh) (y - x) := /-impl-/ by
  refine Scale.Bd.of_dom (Gauge.Dom.pi fun i => ?_)
  have he : Ev ((R.grid.N i : ℝ) * |(y - x) i| ≤ 2*Real.pi*1) :=
    h.mono fun h => h i
  have hn : Ev (0 ≤ (R.grid.N i : ℝ)) := .all (Nat.cast_nonneg _)
  dominance [R.grid_mag i]

namespace Fourth.Clock.Good
open Run

variable {c : Clock} {R : Region} {k : Shape}
variable (h : c.Good R) {a : ℋ (Atom R k)}
    (ha : Ev (R.safeAt (0.5*c.δ) a.pt)) (hp : Ev (0 < a.M))
include h ha hp

theorem lot : WKB.Good c.S K (a.lot c.d) R.soft := /-impl-/ by
  refine ⟨h.rich ha, R.soft_pos.le, .all isOpen_Ioo, ?_, ?_,
    .all (fun [_] => Grid.isCompact_box _ _ _), ?_⟩
  · refine .all fun [_] => ?_
    change a.s ∈ Set.Ioo (a.s-10*c.d) (a.s+10*c.d)
    constructor <;> price only [c.pos]
  · change c.S.Mag 0 a.p
    have u : Ev (len a.p = 1) := by
      evt [hp]
      rw [Atom.p, len_smul, abs_of_pos (inv_pos.mpr hp)]
      exact inv_mul_cancel₀ hp.ne'
    exact .of_len (by dominance only [u])
  · refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
    change Ev (dist y (X.tail a.pt) ≤ √c.d / 4)
    simp only [Atom.pt, X.tail_cons, dist_eq_norm]
    dominance only [R.box_cost (x := a.z.1) hy, R.mesh_pos, h.d_mag, c.eventual]

variable {x : ℋ (X 4)}

omit h ha hp in
theorem lot_center : Ev (a.z.1 ∈ (a.lot c.d).D) := /-impl-/
  .all (Grid.box_self _ _ (by norm_num : (0 : ℝ) ≤ 1))

theorem normalized {t : ℋ ℝ} (ht : Ev (t ∈ (a.lot c.d).b.I)) :
    Ev (Seam.endpt (ER.tensor R.host) a.s a.z t =
      Seam.endpt (ER.tensor R.host) a.s (a.z.1, a.p) t) := /-impl-/ by
  have g := h.lot ha hp
  have flow : Ev (Ray.Flows (ER.tensor R.host) 0 a.s t (a.z.1, a.p)) :=
    (g.segment g.seam ht (z := (a.z.1, a.p)) (g.label_near lot_center) g.p_ne).mono fun h => h.1
  evt [flow, hp]
  have dz : Ray.dil a.M (a.z.1, a.p) = a.z := by
    rw [Ray.dil, Atom.p]
    simp only [smul_inv_smul₀ hp.ne']
  have he := flow.flow_dil hp
  rw [dz] at he
  unfold Seam.endpt
  rw [he]
  rfl

-- begin internal

omit [Epoch] h ha hp in
private theorem join {K : Scale} {q : ℝ} {s t : ℋ ℝ} {y z : ℋ (X 3)}
    (ht : K.Bd q (s - t)) (hy : K.Bd q (y - z)) :
    K.Bd q (X.cons s y - X.cons t z) := by
  simp only [← X.cons_sub]
  exact ht.cons hy

-- end internal

theorem tube_ray (hx : Ev (x ∈ (a.lot c.d).tube)) :
    K.Bd (-R.mesh) (x - Seam.endpt (ER.tensor R.host) a.s a.z (x 0)) := /-impl-/ by
  have g := h.lot ha hp
  obtain ⟨ht, hx⟩ := Ev.and_iff.mp hx
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp hx
  obtain ⟨hy, he⟩ := Ev.and_iff.mp hy
  suffices h' : K.Bd (-R.mesh)
      (Seam.endpt (ER.tensor R.host) a.s (y, a.p) (x 0) -
        Seam.endpt (ER.tensor R.host) a.s (a.z.1, a.p) (x 0)) from
    h'.congr (by
      evt [he, h.normalized ha hp ht] with he eq
      exact congrArg₂ (· - ·) he eq.symm)
  have d := g.flow_lip g.r_le_k (q := (a.s, x 0, y, a.p)) (q' := (a.s, x 0, a.z.1, a.p))
    ⟨g.seam, ht, g.label_near hy, g.p_mag⟩ ⟨g.seam, ht, g.label_near lot_center, g.p_mag⟩
  simp only [Prod.mk_sub_mk, sub_self] at d
  have b : K.g.Dom ((0 : ℝ), (0 : ℝ), y-a.z.1, (0 : X 3)) (K.val ^ (-R.mesh)) :=
    Gauge.Dom.prodMk .zero (.prodMk .zero ((R.box_cost hy).dom.prodMk .zero))
  exact join (by simp only [sub_self]; exact .zero) (.of_dom (d.trans b.norm).fst)

-- begin internal

private theorem to_center (hx : Ev (x ∈ (a.lot c.d).tube))
    {L : Scale} {q : ℝ} (lift : c.S.Lift L)
    (ht : L.Bd q (x 0 - a.s)) :
    L.Bd q (Seam.endpt (ER.tensor R.host) a.s a.z (x 0) - a.pt) := by
  have g := h.lot ha hp
  have hz : Ev (a.z.2 ≠ 0) := hp.mono fun h => len_pos.mp h
  have time := (g.core_tube hx).1
  exact join ht (.of_dom
    ((lift.dom (g.flow_move g.seam time (g.label_near lot_center) hz).1).trans ht.dom))

-- end internal

theorem tube_dist (hx : Ev (x ∈ (a.lot c.d).tube)) :
    c.D.Bd (-1) (x - a.pt) := /-impl-/ by
  have t : Ev (|x 0 - a.s| ≤ 10*c.d) := by
    evt [hx]
    obtain ⟨lo, hi⟩ : x 0 ∈ Set.Ioo (a.s - 10*c.d) (a.s + 10*c.d) := hx.1
    price only [lo, hi]
  have ht : c.D.Bd (-1) (x 0 - a.s) := by dominance only [t, c.mag]
  have b : c.D.Bd (-1) (x - Seam.endpt (ER.tensor R.host) a.s a.z (x 0)) := by
    refine .of_le ?_
    simp only [Real.rpow_neg_one]
    change Ev (_ ≤ c.d)
    dominance only [h.d_mag, c.eventual, h.tube_ray ha hp hx, R.mesh_pos]
  simpa only [sub_add_sub_cancel] using b.add (h.to_center ha hp hx h.sd ht)

theorem tube_short (hx : Ev (x ∈ (a.lot c.d).tube)) (ht : K.Bd (-R.mesh) (x 0 - a.s)) :
    K.Bd (-R.mesh) (x - a.pt) := /-impl-/ by
  simpa only [sub_add_sub_cancel] using
    (h.tube_ray ha hp hx).add (h.to_center ha hp hx h.sk ht)

end Fourth.Clock.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
