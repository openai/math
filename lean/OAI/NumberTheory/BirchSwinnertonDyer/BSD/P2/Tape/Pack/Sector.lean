module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Regular

/-!
# Local savings at a sector

Pass through all mesh refinements; a single width and duration work.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual Filter Topology MeasureTheory

namespace BSD.P2.Tape.Pack
open SharedCat H Film

variable {ι : Type} [Fintype ι] {F : Level} {A : Arith}

/-- One oriented contact bill for the whole family, still at one sector. -/
def bill (v : FPlace F) (g : Profile) : ℝ :=
  F.mass (.finite v) * logPeriod v.p * ∑' j, overlap (lift v) j g g

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]
  {p : ι → Profile} {v : FPlace F} {t : ι → Set ℝ}

/-- Joint savings and independence on any jointly clear subfamily. -/
lemma sector (hp : ∀ i, (p i).Phase F)
    (sp : Spaced p (logPeriod v.p) t) (hu : F.Unram v.p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ w in atTop,
      (∀ i, Rational (T.kernel w (p i))) →
      let d := A.shiftAt F (.finite v) D
      let y i := toDual (d.spec (T.kernel w (p i)))
      bill v (∑ i, p i) ≤ saving y ∧
      ∀ r, Clear (logPeriod v.p) t r →
        ∑ i ∈ r, (p i).mu * d.cost ≤ size (r.sup y) := by
  have pos : 0 < (lift v).t := by rw [lift_t]; exact logPeriod_pos _
  obtain ⟨S⟩ := sheets _ pos hp
  choose g gl gF gle ge using fun j => (S.phase j).exists_lower
  let q n j := (gl j).toBasic.inner F (Mesh.test n)
  have le n j : (q n j).prof ≤ S.f j :=
    ((gl j).toBasic.inner_le _ _).trans (gle j)
  have rise j : (g j).Rises (fun n => (q n j).prof) :=
    (gl j).rises_inner (gF j) Mesh.tendsto_test
  have pair i j :
      Tendsto (fun n => ((q n i).pair (q n j)).lower)
        atTop (𝓝 ((S.f i).pair (S.f j)).nu) := by
    have eq : ((g i).pair (g j)).nu = ((S.f i).pair (S.f j)).nu :=
      Edges.nu_congr ((ge i).mul (ge j))
    rw [← eq]
    refine Step.tendsto_lower Mesh.tendsto_test _ ?_
    simp_rw [Step.pair_prof]
    exact ((rise i).pair (rise j)).nu
  obtain ⟨D,hD,h⟩ := step_bound S T sp hu
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with w hw
  intro rat d y
  constructor
  · refine le_of_tendsto (x := atTop) ?_ (Eventually.of_forall (fun n => (hw rat _ (le n)).1))
    rw [bill, (S.score pos).tsum_eq]
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => ?_)
    by_cases lt : S.k i < S.k j
    · simpa only [_root_.ite_eq_left lt] using (pair i j).const_mul ((lift v ^ S.k i).R)
    · simp [lt]
  · intro r fr
    refine le_of_tendsto (x := atTop) ?_ (Eventually.of_forall (fun n => (hw rat _ (le n)).2 r fr))
    refine tendsto_finsetSum _ fun i _ => ?_
    rw [S.mu, Finset.sum_mul]
    refine tendsto_finsetSum _ fun k _ => ?_
    rw [← Edges.mu_congr (ge _)]
    exact (rise _).mu.mul_const _

end BSD.P2.Tape.Pack

end OAI.NumberTheory.BirchSwinnertonDyer
