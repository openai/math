module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

/-! Interval calls agree between integral d test and delta, by clamping. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open Sheet C11EC Energy OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab] {V : C.Ob}
  {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)

local notation "D" => Deg.test (g.d A) (Beta.sq 1 (fun i ↦ x i))
local notation "δ" => g.delta A x

variable [DeltaQuad]

lemma deg_eq_delta {Z} (hz : (g.d A).Reg Z) :
    (D).deg Z = (δ).deg Z :=
  (Beta.sq_dot ..).trans (DeltaQuad.quad hz x)

lemma interval_eq_delta [Clamp] [DeltaCalls] [CodeFacts]
    {X Y} (le : X ≤ Y) (hx : (D).Reg X) (hy : (D).Reg Y) :
    ((D).interval X Y).H = ((δ).interval X Y).H := by
  funext t
  have full := g.delta_fullOn A x
  have bs z := g.delta_fullOn A z
  have bot : (D).Reg ⊥ := fun z ↦ (bs z).bot
  have law : (D).Law :=
    { bot := bot
      deg_bot := (deg_eq_delta g A x bot).trans full.deg_bot
      sup := fun ha hb z ↦ (bs z).sup (ha z) (hb z)
      inf := fun ha hb z ↦ (bs z).inf (ha z) (hb z)
      supermod := fun ha hb ↦ by
        rw [deg_eq_delta g A x ha, deg_eq_delta g A x hb,
          deg_eq_delta g A x (fun z ↦ (bs z).inf (ha z) (hb z)),
          deg_eq_delta g A x (fun z ↦ (bs z).sup (ha z) (hb z))]
        exact full.supermod (ha x) (hb x) }
  have h := Clamp.limit law full (fun _ hz ↦ ⟨hz x,(deg_eq_delta g A x hz).symm⟩) le hx hy t
  have k := Clamp.limit_full full le (hx x) (hy x) t
  rw [Deg.score, deg_eq_delta g A x hx] at h
  refine add_right_cancel (tendsto_nhds_unique_of_eventuallyEq h k ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  rw [Deg.penalizeSeg, Deg.penalizeSeg, Deg.H_shift, Deg.H_shift,
    DeltaCalls.calls g A x _ _ (by rintro (_ | _); exact hx; exact hy) (fun _ ↦ hr)]

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
