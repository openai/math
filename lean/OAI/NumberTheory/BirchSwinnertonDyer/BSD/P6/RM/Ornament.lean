module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Aim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open RMat Chart Depth

namespace RM

variable {X Y Z : RList}

/-- Series in w. -/
def ornament (f : RM W X Y) : RMat W X Y :=
  fun i j => Chart.subst 1 (f i j)

private def embroider (W : C) :
    Series W W →+ Series W W where
  toFun := Chart.subst 1
  map_zero' := by apply Formal.ext; intro n; simp [Chart.subst_eq]
  map_add' := by intros; apply Formal.ext; intro n; simp [Chart.subst_eq,Finset.sum_add_distrib]

private theorem continuous_embroider (W : C) : Continuous (embroider W) := by
  refine Formal.continuous_iff.mpr fun n => ?_
  simp only [embroider, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Chart.subst_eq]
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.smul (Formal.continuous_iff.mp continuous_id n)

/-- Product compatibility, including summability in cost. -/
theorem ornament_hasSum (f : RM W Y Z) (g : RM W X Y) (i j) :
    HasSum (fun k => f.ornament i k * g.ornament k j) ((f*g).ornament i j) :=
  ((f.hasSum g i j).map (embroider W) (continuous_embroider W)).congr_fun fun _ =>
    (Chart.subst_comp ..).symm

theorem ornament_mul (f : RM W Y Z) (g : RM W X Y) :
    (f*g).ornament = f.ornament * g.ornament :=
  RMat.ext fun i j => (ornament_hasSum f g i j).tsum_eq.symm

theorem ornament_diag (a : End W) (ha : Tame a) :
    (diag X a ha).ornament = RMat.diag X a := by
  classical
  refine RMat.ext fun i j => ?_
  rw [ornament, diag_apply, RMat.diag_apply]
  split
  · exact Chart.subst_const ..
  · exact map_zero (embroider W)

theorem ornament_one : (1 : RM W X X).ornament = 1 :=
  ornament_diag 1 (.id _)

section
omit [CostLinear ℝ C]

theorem ornament_zero : (0 : RM W X Y).ornament = 0 :=
  RMat.ext fun _ _ => map_zero (embroider W)

theorem ornament_add (f g : RM W X Y) :
    (f + g).ornament = f.ornament + g.ornament :=
  RMat.ext fun _ _ => map_add (embroider W) _ _

theorem ornament_sub (f g : RM W X Y) :
    (f - g).ornament = f.ornament - g.ornament :=
  RMat.ext fun _ _ => map_sub (embroider W) _ _

theorem ornament_L (f : RM W X Y) :
    (f.L Z).ornament = f.ornament.L Z := by
  classical
  refine RMat.ext fun i j => ?_
  rw [ornament, L_apply, RMat.L_apply]
  split
  · rfl
  · exact map_zero (embroider W)

theorem ornament_R (f : RM W X Y) :
    (f.R Z).ornament = f.ornament.R Z := by
  classical
  refine RMat.ext fun i j => ?_
  rw [ornament, R_apply, RMat.R_apply]
  split
  · rfl
  · exact map_zero (embroider W)

theorem ornament_LUnit (f : RM W 1 Y) :
    (f.LUnit Z).ornament = f.ornament.LUnit Z := by
  classical
  refine RMat.ext fun i j => ?_
  rw [ornament, LUnit_apply, RMat.LUnit_apply]
  split
  · rfl
  · exact map_zero (embroider W)

variable {f : RM W X Y}

theorem ornament_support {A : Subalgebra ℝ (End W)}
    (h : f.Supported A) (i j n) : f.ornament i j n ∈ A := by
  rw [ornament, Chart.subst_eq]
  exact A.sum_mem fun _ _ => A.smul_mem (h i j _) _

theorem ornament_inCorner {p : End W} (h : f.InCorner p) (i j n) :
    p ≫ f.ornament i j n = f.ornament i j n ∧ f.ornament i j n ≫ p = f.ornament i j n := by
  rw [ornament, Chart.subst_eq]
  constructor
  · rw [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Linear.comp_smul, show p ≫ f i j k = _ from (h i j k).1]
  · rw [Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun k _ => by rw [Linear.smul_comp, show f i j k ≫ p = _ from (h i j k).2]

end

/-! ## Estimates -/

variable {f : RM W X Y}

/-- Weight after substitution:
`-n^(1/6) - c * gain`. -/
def Braided (g : Y → X → ℝ) (f : RM W X Y) : Prop :=
  ∃ c > 0, sixth.Test (size X Y) (fun i => -c * g i.1 i.2) (fun i => f.ornament i.1 i.2)

/-- Flatness after substitution: the Taylor jets at 1 are zero. -/
def Touched (f : RM W X Y) : Prop :=
  ∀ i j n, HasSum (fun m => Formal.bin (1 : ℝ) 1 m n • (f.ornament i j m)) 0

theorem del_ornament {g : Y → X → ℝ} {a : ℝ} (ha : 0 < a)
    (h : f.mat.Decay a g) : Braided g f ∧ Touched f := by
  obtain ⟨b,c,_,hc,h⟩ := h
  have d := h c hc.le le_rfl
  refine ⟨⟨c,hc,pm_subst d a 1 ha zero_lt_one (fun _ => le_rfl) (.const ..)⟩, ?_⟩
  have s := pm_tilt d (a/2) (a/2) (half_pos ha)
    (fun _ => (add_halves a).le) (.const ..)
  intro i j n
  obtain ⟨w,e⟩ := Chart.flat _ (half_pos ha) (s.single (i,j))
  have r := w.hasSum_center sixth_room (show ‖(1 : ℝ)‖ ≤ Real.exp 0 by simp) n
  rw [e] at r
  exact r

omit [CostLinear ℝ C] in
theorem Static.ornament (h : Static f) : f.ornament = f.mat := by
  refine RMat.ext fun i j => ?_
  have e : f.mat i j = Formal.const (f i j 0) := by
    apply Formal.ext
    intro n
    cases n with
    | zero => rfl
    | succ n => exact h i j n
  rw [RM.ornament,e,Chart.subst_const]

theorem mixed_ornament {g : Y → X → ℝ}
    (h : ∃ a b : RM W X Y, a.Static ∧ a.mat.Decay 0 g ∧
      (∃ t > 0, b.mat.Decay t g) ∧ a + b = f) : Braided g f := by
  obtain ⟨a,b,h,⟨_,c,_,hc,w⟩,⟨t,ht,_,d,_,hd,v⟩,rfl⟩ := h
  have p := lt_min hc hd
  refine ⟨_, p, ?_⟩
  rw [ornament_add, h.ornament]
  exact (Damping.Test.of_entire
    ((w _ p.le (min_le_left ..)).entire (.const ..) (.const ..))).add
      (pm_subst (v _ p.le (min_le_right ..)) t 1 ht zero_lt_one (fun _ => le_rfl) (.const ..))

def ChartRapid (f : RM W X Y) : Prop :=
  ∃ c > 0, Weight (fun x : (Y × X) × ℕ => ell ((Y.d x.1.1 : ℝ) + X.d x.1.2 + x.2))
    (fun x => -c * (1 + (Y.d x.1.1 : ℝ) + X.d x.1.2 + x.2) ^ (1/6 : ℝ))
    (fun x => f.ornament x.1.1 x.1.2 x.2)

private theorem sixth_le (X : RList) (i : X) :
    (X.d i : ℝ) ^ (1/6 : ℝ) ≤ Real.sqrt (X.r i) + 1 := by
  calc
    _ ≤ (((X.r i : ℝ) + 1) ^ 2) ^ (1/6 : ℝ) := by
      gcongr
      exact_mod_cast (X.lt_sq_r i).le
    _ ≤ Real.sqrt ((X.r i : ℝ) + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity)]
      gcongr
      · exact le_add_of_nonneg_left (by positivity)
      · norm_num
    _ ≤ _ := by
      simp only [Real.sqrt_eq_rpow]
      simpa using Real.rpow_add_le_add_rpow
        (show (0 : ℝ) ≤ X.r i by positivity) zero_le_one
        (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)

omit [CostLinear ℝ C] in
theorem Braided.rapid {g} (h : Braided g f) (hg : ∀ i j, fourth X Y i j ≤ g i j) :
    f.ChartRapid := by
  obtain ⟨c,hc,h⟩ := h
  have hk : 0 < min c 1 := lt_min hc zero_lt_one
  refine ⟨_, hk, (h.weight.mono ?_).of_le_add (p := fun _ => 3 * min c 1) (.const ..)
    (fun x => ?_)⟩
  · let v (x : (Y × X) × ℕ) := (Y.d x.1.1 : ℝ) + X.d x.1.2 + x.2
    have m : Moderate (fun x => ell (v x)) v := by growth_bound
    refine Poly.add (Poly.abs (Poly.add (m.of_le' ?_).ell (m.of_le' ?_).ell))
      (m.of_le' ?_).ell
    · rintro ⟨⟨i,j⟩,n⟩
      dsimp only [v]; rw [Nat.abs_cast]
      norm_cast; have := Y.r_le i; omega
    · rintro ⟨⟨i,j⟩,n⟩
      dsimp only [v]; rw [Nat.abs_cast]
      norm_cast; have := X.r_le j; omega
    · intro x
      rw [Nat.abs_cast]; exact le_add_of_nonneg_left (by positivity)
  · rcases x with ⟨⟨i,j⟩,n⟩
    have en : 0 ≤ sixth.d n := by unfold sixth; dsimp; positivity
    have h0 : 0 ≤ g i j := le_trans (by unfold fourth; positivity) (hg i j)
    dsimp only
    have b : (1 + (Y.d i : ℝ) + X.d j + n) ^ (1/6 : ℝ) ≤ g i j + 3 + sixth.d n := by
      have m {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :=
        Real.rpow_add_le_add_rpow hx hy (show (0 : ℝ) ≤ 1/6 by norm_num) (by norm_num)
      refine (m (by positivity) (by positivity)).trans (add_le_add ?_ le_rfl)
      refine (m (by positivity) (by positivity)).trans ?_
      refine (add_le_add (m (by positivity) (by positivity)) le_rfl).trans ?_
      have := hg i j
      rw [Real.one_rpow]
      unfold fourth at this
      linarith [sixth_le X j,sixth_le Y i]
    linarith [mul_le_mul_of_nonneg_left b hk.le,
      mul_le_mul_of_nonneg_right (min_le_left c 1) h0,
      mul_le_mul_of_nonneg_right (min_le_right c 1) en]

theorem fourth_gain (i j) : fourth X Y i j ≤ gain X Y i j := by
  have m (n : ℕ) : Real.sqrt n ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    norm_cast
    constructor
    · omega
    · cases n <;> nlinarith
  exact add_le_add (m _) (m _)

theorem Shining.ornament (h : Shining f) : Braided (gain X Y) f :=
  mixed_ornament h

theorem Flat.ornament (h : Flat f) : Braided (gain X Y) f ∧ Touched f :=
  let ⟨_,ha,hd⟩ := h
  del_ornament ha hd

theorem Shining.chart (h : Shining f) : ChartRapid f :=
  h.ornament.rapid fourth_gain

theorem Flat.chart (h : Flat f) : ChartRapid f ∧ Touched f :=
  ⟨h.ornament.1.rapid fourth_gain, h.ornament.2⟩

theorem Singing.chart (h : Singing f) : ChartRapid f :=
  (mixed_ornament h).rapid (fun _ _ => le_rfl)


end RM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
