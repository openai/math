module

public import OAI.NumberTheory.BSD.C05.Grid.Select.API
public import OAI.NumberTheory.BSD.C05.Grid.Sect.API
import OAI.NumberTheory.BSD.C05.Grid.Select.Assembly
import OAI.NumberTheory.BSD.C05.Grid.Probe.Proof

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select


open ShaFiniteness Stage

variable {C : Stage} {M : MarkAlg} {k : C.Scalars Kalg}
variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]

lemma Calibrated.freeze {P : Bool → OpenProb} {m} {g} {d : ∀ b, (P b).Ω → GDiag M σ C}
    (hd : Calibrated k m P g d) (e : DEquiv (DSum ι κ) σ) {u : DFace κ} (hu : u.Point) :
    Calibrated k (m * e.toIso.factor u) P (fun b x => (g b x).res e.toInc.left)
      (fun b x => (d b x).freeze e.toIso hu 0) := by
  have eq (t : DTest ι) W b x :
      t.vol ((d b x).freeze e.toIso hu 0) (W + (g b x).res e.toInc.left) =
        (t.freeze e.toIso hu).vol (d b x) (e.toIso.joinWidth W 0 + g b x) := by
    apply t.vol_freeze_eq (hd.grid b x)
    have add (x y : DWidth σ) (i : DInc ι σ) : (x+y).res i = x.res i + y.res i := rfl
    rw [Probe.leftWidth_eq_res, add, ← Probe.leftWidth_eq_res,
        DIso.leftWidth_joinWidth]
  refine ⟨fun b x => Probe.frame_grid _ (hd.grid b x) hu 0 _, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a,ha,hx⟩ := hd.lane x
    refine ⟨_, Probe.frame_grid _ ha hu 0 (fun _ _ => trivial), ?_⟩
    rw [← hx]
    rfl
  · intro t W; simp_rw [eq]; exact hd.compare ..
  · intro t W b; simp_rw [eq]; exact hd.continuous ..

lemma bounds [SectionAPI] [C.Full] : Bounds M k ι where
  le hd := hd.vol_le
  full hd := hd.fullAt
  mono hd := hd.vol_monotone ⊥
  deficit hd := hd.deficit_monotone ⊥
  tower m f := by
    refine ⟨f.tower.test, m * f.tower.c, f.tower.deg, fun d hd W =>
      ⟨f.tower.tendsto_vol hd W, fun n => (f.tower.bound hd n W).trans_eq (mul_assoc ..).symm⟩,
      fun R => ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)]
      with n hn d hd W hw
    exact f.tower.le_test hd (hw.trans hn)

lemma inputs [SectionAPI] [C.Full] : Inputs M k where
  bounds _ := bounds
  freeze e _ hu _ _ _ _ hd := hd.freeze e hu
  pos u := mul_pos Probe.split.scale_pos u.b_pos
  unit ι _ := by
    let := fun b => Fintype.ofFinite (ι b)
    refine ⟨.coord (fun _ _ => 1), DFace.point_coord.mpr (fun _ _ => zero_lt_one), ?_⟩
    rw [DFace.b_coord_pos (fun _ _ => zero_lt_one)]
    simp
  trial _ h := ⟨_, Probe.trial_spec h⟩

public theorem fill [SectionAPI] : SelectionAPI where
  select e := select inputs e

end OAI.NumberTheory.BSD.C05.Select
