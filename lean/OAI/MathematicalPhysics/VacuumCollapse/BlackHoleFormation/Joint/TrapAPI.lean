module

public import OAI.MathematicalPhysics.VacuumCollapse.VIJointInsertDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Trapped spheres in the §21 surgery
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

namespace Trap

/-- Expansion of a coordinate sphere centered at `c`, evaluated at `x ≠ c`, in null
normal direction `time * future + side * outward` (signs each ±1, normals unit).

Indeed, put `f` half the squared coordinate distance from `c`. Its Euclidean gradient
is `x - c` and its metric gradient is `v` of length `s`; outward unit normal `n = v/s`.
The Hessian of `f` restricted to the tangent plane and divided by `s` is the outward
second form; the future-unit-normal second form is the restriction of `d.k`, both
using positive half Lie derivative (`Launch.Data`). Contracting with
`g - n⊗n` gives the tangential trace, where `g` denotes inverse metric. -/
def expansion (d : Data) (time side : ℝ) (c x : V 3) : ℝ :=
  let g := (d.h x)⁻¹
  let y := x - c
  let v := g *ᵥ y
  let s := √(y ⬝ᵥ v)
  let n := s⁻¹ • v
  ∑ i, ∑ j, (g i j - n i * n j) *
    (time * d.k x i j +
     side * ((1 : Mat 3 3) i j - ∑ k, y k * Coord.christ d.h x k i j) / s)

end Trap

/-- The boundary coordinate sphere of `B` is strictly trapped, future (`time = 1`)
or past (`time = -1`). As usual, for smooth positive definite metric. -/
def trapped (d : Data) (time : ℝ) (B : Ball) : Prop :=
  ∀ x, rad (x - B.c) = B.r →
    Trap.expansion d time 1 B.c x < 0 ∧ Trap.expansion d time (-1) B.c x < 0

theorem trapped.congr {d d' : Data} {time : ℝ} {B : Ball} (hd : trapped d time B)
    {U : Set (V 3)} (hU : IsOpen U) (hB : B.closed ⊆ U) (he : EqOn d' d U) :
    trapped d' time B := by
  intro x hx
  have h : d' =ᶠ[𝓝 x] d := (hU.eventually_mem (hB (show x ∈ B.closed from hx.le))).mono he
  have hh : d'.h =ᶠ[𝓝 x] d.h := h.mono fun _ h => congrArg Prod.fst h
  have hk : d'.k x = d.k x := congrArg Prod.snd h.eq_of_nhds
  simpa only [Trap.expansion, hh.eq_of_nhds, hk, Coord.christ_congr hh] using hd x hx

namespace Trap

class API : Prop where
  donor {B : Ball} (hr : 4 * B.r < 1) (n : ℕ) {ε time : ℝ}
    (he : 0 < ε) (ht : time = 1 ∨ time = -1) :
    ∃ (d : Data) (B' : Ball), Insert.Donor B n ε d ∧ B'.closed ⊆ B.disk ∧ trapped d time B'

theorem expansion_tendsto {I : Type*} {l : Filter I} {v : I → Data} {d : Data}
    {time side : ℝ} {c x : V 3} (hx : x - c ≠ 0)
    (hp : (d.h x).PosDef) (h : TendsCAt 1 l v d x) :
    Tendsto (fun z => expansion (v z.1) time side c z.2) (l ×ˢ 𝓝 x)
      (𝓝 (expansion d time side c x)) := by
  have hn : √((x - c) ⬝ᵥ (d.h x)⁻¹ *ᵥ (x - c)) ≠ 0 :=
    (Real.sqrt_pos.2 (by simpa using hp.inv.dotProduct_mulVec_pos hx)).ne'
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit).ne_zero
  have hg := h.andThen contDiffAt_fst.tendsCAt
  have hk := h.andThen contDiffAt_snd.tendsCAt
  have hi := hg.andThen (contDiffAt_id.matrix_inv hd).tendsCAt
  have hc := (hg.christ (k := 0) (by simp) hd).tendsto
  have hy := tendsto_pi_nhds.mp
    (show Tendsto (fun z => z.2 - c) (l ×ˢ 𝓝 x) (𝓝 (x - c)) from
      tendsto_snd.sub tendsto_const_nhds)
  have hv i : Tendsto (fun z => (((v z.1).h z.2)⁻¹ *ᵥ (z.2 - c)) i) (l ×ˢ 𝓝 x)
      (𝓝 (((d.h x)⁻¹ *ᵥ (x - c)) i)) :=
    tendsto_finsetSum Finset.univ fun j _ => (hi.matrix_elem i j).tendsto.mul (hy j)
  have hs := (tendsto_finsetSum Finset.univ fun i _ => (hy i).mul (hv i)).sqrt
  have hb i := (hs.inv₀ hn).mul (hv i)
  unfold expansion
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((hi.matrix_elem i j).tendsto.sub ((hb i).mul (hb j))).mul
      ((tendsto_const_nhds.mul (hk.matrix_elem i j).tendsto).add ?_)
  exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ =>
    (hy k).mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc k) i) j)))).div hs hn

end Trap

theorem trapped.stable_local {d : Data} {time : ℝ} {B : Ball} (hd : trapped d time B)
    {I : Type*} {l : Filter I} {v : I → Data}
    (hp : ∀ x ∈ B.closed, (d.h x).PosDef) (ht : TendsCOn 1 l v d B.closed) :
    ∀ᶠ i in l, trapped (v i) time B := by
  have hK : IsCompact {x | rad (x - B.c) = B.r} :=
    B.compact_closed.of_isClosed_subset
      (isClosed_eq (continuous_rad.comp (continuous_id.sub continuous_const)) continuous_const)
      fun _ hx => le_of_eq hx
  refine hK.eventually_all fun x (hx : rad (x - B.c) = B.r) => ?_
  have hn : x - B.c ≠ 0 := fun hz => B.pos.ne (by simpa [hz] using hx)
  exact ((Trap.expansion_tendsto hn (hp x hx.le) (ht x hx.le)).eventually
    (gt_mem_nhds (hd x hx).1)).and ((Trap.expansion_tendsto hn (hp x hx.le)
    (ht x hx.le)).eventually (gt_mem_nhds (hd x hx).2))

theorem trapped.stable {d : Data} {time : ℝ} {B : Ball} (hd : trapped d time B)
    {I : Type*} {l : Filter I} {v : I → Data}
    (hp : d.SmoothVac) (ht : TendsCOn ∞ l v d univ) :
    ∀ᶠ i in l, trapped (v i) time B :=
  hd.stable_local (fun x _ => (hp.vac x).pos) fun x _ => (ht x trivial).of_le (by simp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
