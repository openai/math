module

public import OAI.NumberTheory.BSD.C05.Grid.Sect.API
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Tangent
public import OAI.NumberTheory.BSD.C05.Grid.Sect.Hinge
public import OAI.NumberTheory.BSD.C05.Var.Profile
public import OAI.NumberTheory.BSD.C05.Grid.Sect.TestTransfer

/-!
# Volume and tangent monotonicity

For grids:
* Compatible volume and any test volume are profiles: continuous, monotone,
  convex on PSD lines. For section volume both deficit and ratio relative
  to capacity are monotone as well.
* On a face, volumes depend monotonically on only the tangent block.
  Likewise for tests whose source faces contain a fixed support.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Set

namespace OAI.NumberTheory.BSD.C05

variable {ι : Bool → Type} [∀ i, Finite (ι i)]

namespace DFace

theorem eff_single (f : DFace ι) (i) (A) :
    f.eff (DWidth.single i A) = DWidth.single i ((f i).eff A) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem hinge_cap (f : DFace ι) : DHinge f.cap := by
  intro U i v
  let := Fintype.ofFinite (ι i)
  simp only [cap_eq_delta, eff_add, eff_smul, eff_single, Face.eff_outer]
  exact (DWidth.hinge_delta (f.eff U) i _).mul_left f.coeff_pos.le

end DFace

variable {f : DFace ι} {U V : DWidth ι}

namespace DWidth.Profile

variable {F : DWidth ι → ℝ}

theorem convex_outer (h : Profile F) (U : DWidth ι) (i) (v) :
    ConvexOn ℝ univ (fun t : ℝ => F (U + t • single (ι := ι) i (Herm.outer v))) :=
  h.convex U (single_nonneg (Herm.outer_nonneg v))

theorem dmid (h : Profile F) : DMid F :=
  fun W w => Mid.of_convex (h.convex W w.cost_nonneg)

theorem le_of_eff_le (h : Profile F)
    (hb : ∀ W, BddAbove (range (fun t : ℝ => F (W + t • f.cost))))
    (hle : f.eff U ≤ f.eff V) :
    F U ≤ F V := by
  refine DFace.le_of_eff_le h.mono h.continuous.continuousAt ?_ hle
  intro W t
  simpa using (Mid.of_convex (h.convex W f.cost_nonneg)).constant (hb W) t 0

theorem le_of_eff_le_of_cap {m : ℝ} (h : Profile F)
    (hb : ∀ W, F W ≤ m * f.cap W)
    (hle : f.eff U ≤ f.eff V) :
    F U ≤ F V := by
  refine h.le_of_eff_le (fun W => ⟨m * f.cap W, ?_⟩) hle
  rintro _ ⟨t,rfl⟩
  exact (hb _).trans_eq (congrArg (m * ·) (DFace.cap_congr (f.eff_add_cost W t)))

end DWidth.Profile

variable {M : MarkAlg} {C : Stage} {k : C.Scalars Kalg} {m : ℝ}
variable {d : GDiag M ι C}

namespace Rep

theorem Pencils.vol_profile (hd : d.Pencils) (f) : DWidth.Profile (d.vol f) :=
  hd.sections.profile ⟨f,trivial⟩

namespace Grid

variable (hd : d.Grid k m)
include hd

theorem vol_profile (f) : DWidth.Profile (d.vol f) :=
  hd.pencil.vol_profile f

theorem vol_monotone (f) : Monotone (d.vol f) := (hd.vol_profile f).mono

theorem vol_continuous (f) : Continuous (d.vol f) := (hd.vol_profile f).continuous

theorem deficit_continuous (f) : Continuous (d.deficit m f) :=
  (continuous_const.mul f.continuous_cap).sub (hd.vol_continuous f)

theorem rvol_continuousAt (h : f.cap U ≠ 0) : ContinuousAt (d.rvol f) U :=
  (hd.vol_continuous f).continuousAt.div f.continuous_cap.continuousAt h

variable [SectionAPI] [C.Full]

theorem deficit_monotone (f) : Monotone (d.deficit m f) :=
  f.hinge_cap.deficit (hd.vol_profile f).convex_outer (d.vol_nonneg f) (hd.vol_le f)

theorem rvol_monotone (f) : Monotone (d.rvol f) :=
  f.hinge_cap.ratio (hd.vol_profile f).convex_outer (d.vol_nonneg f) (hd.vol_le f)

theorem vol_mono_eff (h : f.eff U ≤ f.eff V) :
    d.vol f U ≤ d.vol f V :=
  (hd.vol_profile _).le_of_eff_le_of_cap (hd.vol_le f) h

theorem vol_congr (h : f.eff U = f.eff V) :
    d.vol f U = d.vol f V :=
  le_antisymm (hd.vol_mono_eff h.le) (hd.vol_mono_eff h.ge)

theorem deficit_congr (h : f.eff U = f.eff V) :
    d.deficit m f U = d.deficit m f V := by
  rw [Rep.deficit, Rep.deficit, DFace.cap_congr h, hd.vol_congr h]

theorem rvol_congr (h : f.eff U = f.eff V) :
    d.rvol f U = d.rvol f V := by
  rw [Rep.rvol, Rep.rvol, DFace.cap_congr h, hd.vol_congr h]

theorem deficit_mono_eff (h : f.eff U ≤ f.eff V) :
    d.deficit m f U ≤ d.deficit m f V :=
  DFace.le_of_eff_le (hd.deficit_monotone f) (hd.deficit_continuous f).continuousAt
    (fun W t => hd.deficit_congr (f.eff_add_cost W t)) h

theorem rvol_mono_eff (h : f.eff U ≤ f.eff V) :
    d.rvol f U ≤ d.rvol f V := by
  by_cases hz : f.cap V = 0
  · have hz' := (f.cap_nonneg U).antisymm ((DFace.cap_mono_eff h).trans_eq hz)
    rw [Rep.rvol, ← hz', div_zero]; exact d.rvol_nonneg _ _
  · exact DFace.le_of_eff_le (hd.rvol_monotone f) (hd.rvol_continuousAt hz)
      (fun W t => hd.rvol_congr (f.eff_add_cost W t)) h

/-- Volume difference bounded by capacity difference. -/
theorem vol_sub_le_eff (h : f.eff U ≤ f.eff V) :
    d.vol f V - d.vol f U ≤ m * (f.cap V - f.cap U) := by
  rw [mul_sub, le_sub_iff_add_le, add_comm, ← add_sub_assoc, add_comm,
    add_sub_assoc, add_comm, ← le_sub_iff_add_le]
  exact hd.deficit_mono_eff h

theorem vol_sub_le (f : DFace ι) (h : U ≤ V) :
    d.vol f V - d.vol f U ≤ m * (f.cap V - f.cap U) :=
  hd.vol_sub_le_eff (f.eff_mono h)

theorem fullAt_of_cofinal
    (h : ∀ U, ∃ V, f.eff U ≤ f.eff V ∧ d.vol f V = m * f.cap V) :
    d.FullAt m f := by
  rw [fullAt_iff_deficit]
  intro U
  obtain ⟨V,hle,he⟩ := h U
  exact le_antisymm ((hd.deficit_mono_eff hle).trans_eq
    (sub_eq_zero.mpr he.symm)) (hd.deficit_nonneg f U)

end Grid
end Rep

namespace DTest

variable (t : DTest ι)

theorem vol_profile (hd : d.Pencils) : DWidth.Profile (t.vol d) :=
  DWidth.profile_vol (t.op d) (t.deg_op d) (t.op_commute d) (t.pencil hd)

theorem vol_grid_le (hd : d.Grid k m) [Fintype t.Col] (W) :
    t.vol d W ≤ m * ∑ c, (t.src c).val.cap W := by
  refine (t.vol_le_sum d W).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => hd.vol ..

theorem vol_mono_eff_of_zero (hd : d.Grid k m)
    (hf : ∀ c, (t.src c).val.eff f.cost = 0)
    (hle : f.eff U ≤ f.eff V) :
    t.vol d U ≤ t.vol d V := by
  let := Fintype.ofFinite t.Col
  refine (t.vol_profile hd.pencil).le_of_eff_le
    (fun W => ⟨m * ∑ c, (t.src c).val.cap W, ?_⟩) hle
  rintro _ ⟨a,rfl⟩
  refine (t.vol_grid_le hd _).trans_eq (congrArg (m * ·)
    (Finset.sum_congr rfl fun c _ => DFace.cap_congr ?_))
  rw [DFace.eff_add, DFace.eff_smul, hf, smul_zero, add_zero]

theorem vol_mono_eff (hd : d.Grid k m)
    (hf : ∀ c, f.support ⊆ (t.src c).val.support)
    (hle : f.eff U ≤ f.eff V) :
    t.vol d U ≤ t.vol d V :=
  t.vol_mono_eff_of_zero hd (fun c => DFace.eff_cost_of_subset (hf c)) hle

theorem vol_congr (hd : d.Grid k m)
    (hf : ∀ c, f.support ⊆ (t.src c).val.support)
    (he : f.eff U = f.eff V) :
    t.vol d U = t.vol d V :=
  le_antisymm (t.vol_mono_eff hd hf he.le) (t.vol_mono_eff hd hf he.ge)

variable {κ σ : Bool → Type} [∀ i, Finite (κ i)] [∀ i, Finite (σ i)]
variable {D : GDiag M σ C} (hD : D.Grid k m)
variable (s : DSplit ι κ σ) {p : DFace κ} (hp : p.Point)
include hD

/-- A frozen test only sees the active block, even at non-split widths. -/
theorem vol_freeze_congr {X Y} (h : s.leftWidth X = s.leftWidth Y) :
    (t.freeze s hp).vol D X = (t.freeze s hp).vol D Y :=
  (t.freeze s hp).vol_congr hD
    (fun _ => DFace.support_subset (s.joinFace_mono bot_le le_rfl))
    (s.eff_eq_join_left ⊥ hp h)

/-- Read a test on a frozen diagram as a global test at any width
with the prescribed left block. -/
theorem vol_freeze_eq (V) {U X} (h : s.leftWidth X = U) :
    t.vol (D.freeze s hp V) U = (t.freeze s hp).vol D X := by
  rw [vol_freeze]
  exact t.vol_freeze_congr hD s hp ((s.leftWidth_joinWidth ..).trans h.symm)

end DTest
end OAI.NumberTheory.BSD.C05
