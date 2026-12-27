module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Disk
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DecayComp
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Ball.Pointwise


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol BSD.P3.Germ Filter Topology

namespace BSD.Depth.Lv

/-- A holomorphic map of disks. -/
structure Travel (D E : Disk) where
  fn : ℂ → ℂ
  anal : AnalyticOnNhd ℂ fn D.set
  maps : Set.MapsTo fn D.set E.set

variable {D E K : Disk}
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℂ C] [CostLinear ℂ C]

namespace Travel

instance : CoeFun (Travel D E) (fun _ => ℂ → ℂ) := ⟨fn⟩

def restrict (h : D ≤ E) : Travel D E :=
  ⟨id, analyticOnNhd_id, Disk.le_iff_subset.mp h⟩

def comp (g : Travel E K) (h : Travel D E) : Travel D K :=
  ⟨g ∘ h, g.anal.comp h.anal h.maps, g.maps.comp h.maps⟩

variable (g : Travel D E)

/-- Structure coefficients. -/
def zeta (k n : ℕ) : ℂ :=
  iteratedDeriv n (fun z => (g z - E.c)^k) D.c / n.factorial

/-- Substituted series. -/
def pull {A B : C} (f : Series A B) : Series A B :=
  fun n => ∑' k, g.zeta k n • f k

open Metric

private theorem cauchy {b : ℝ} (hb : E.r < Real.exp b) :
    ∃ a, D.r < Real.exp a ∧
      (∀ k n, ‖g.zeta k n‖ ≤ Real.exp (b*k - a*n)) ∧
      ∀ k z, ‖z - D.c‖ < Real.exp a →
        HasSum (fun n => (z - D.c)^n * g.zeta k n) ((g z - E.c)^k) := by
  let U := {z | AnalyticAt ℂ g.fn z ∧ ‖g z - E.c‖ ≤ Real.exp b}
  have hU : D.set ⊆ interior U := by
    intro z hz
    rw [mem_interior_iff_mem_nhds]
    have hg := g.anal z hz
    have hr := Disk.mem.mp (g.maps hz)
    rw [dist_eq_norm] at hr
    exact hg.eventually_analyticAt.and
      ((hg.continuousAt.sub continuousAt_const).norm (ge_mem_nhds (hr.trans_lt hb)))
  obtain ⟨d,hd,h⟩ := D.compact.exists_cthickening_subset_open isOpen_interior hU
  rw [Disk.set, cthickening_closedBall hd.le D.nonneg] at h
  let a := Real.log (d + D.r)
  have e : Real.exp a = d + D.r := Real.exp_log (add_pos_of_pos_of_nonneg hd D.nonneg)
  rw [← e] at h
  replace h := h.trans interior_subset
  have hf (k : ℕ) : DifferentiableOn ℂ (fun z => (g z - E.c)^k)
      (closedBall D.c (Real.exp a)) := AnalyticOnNhd.differentiableOn
        (fun _ hz => ((h hz).1.sub analyticAt_const).pow _)
  refine ⟨a,by linarith,?_,?_⟩
  · intro k n
    rw [zeta,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),
      Real.exp_sub,mul_comm b, mul_comm a,Real.exp_nat_mul,Real.exp_nat_mul,div_mul_eq_mul_div,
      mul_comm _ (n.factorial : ℝ)]
    apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (Real.exp_pos _)
      ((hf k).diffContOnCl_ball (Set.Subset.refl _))
    intro z hz
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h (sphere_subset_closedBall hz)).2 k
  · intro k z hz
    have hz' : z ∈ ball D.c (Real.exp a) := by rwa [mem_ball,dist_eq_norm]
    simpa only [zeta,smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
      Complex.hasSum_taylorSeries_on_ball ((hf k).mono ball_subset_closedBall) hz'

end Travel

variable {I : Type*} {u w : I → ℝ} {X Y : I → C}
  {F : ∀ i, Series (X i) (Y i)}

private theorem tune (u : I → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ G : Grading u (fun _ => ℕ), ∀ i k, (G.deg i k : ℝ) ≤ c * k := by
  refine ⟨(DecayRate.const u hc).powGrading (Grading.nat u) one_pos, fun i k => ?_⟩
  rw [DecayRate.powGrading_deg,Grading.nat_deg,Real.rpow_one]
  exact Nat.floor_le (by positivity)

private theorem substitution (hf : LWeight E.r u w F) (g : Travel D E) :
    LWeight D.r u w (fun i => g.pull (F i)) ∧
    (∀ i n, HasSum (fun k => g.zeta k n • F i k) (g.pull (F i) n)) ∧
    ∀ z ∈ D.set, ∀ᶠ y in 𝓝 z, ∀ i,
      Formal.eval (g.pull (F i)) (y-D.c) = Formal.eval (F i) (g y-E.c) := by
  obtain ⟨s,hs,h⟩ := hf.coeffs
  obtain ⟨b,hb,hbs⟩ := shrink hs
  obtain ⟨a,ha,C,T⟩ := g.cauchy hb
  have d := sub_pos.mpr hbs
  obtain ⟨G,hG⟩ := tune (fun p : I × ℕ => u p.1) d
  let A (p : I × ℕ) (k : ℕ) := g.zeta k p.2 • F p.1 k
  let v (p : I × ℕ) := w p.1 - a*p.2
  have hA : Weight G.param (G.decay v) (fun p => A p.1 p.2) := by
    refine (((h.reindex fun p : Σ _ : I × ℕ, ℕ => (p.1.1,p.2)).mono G.poly_base).smul
      (fun p => C p.2 p.1.2)).of_le fun p => ?_
    unfold Grading.decay v
    linarith only [hG p.1 p.2]
  have hs (i) (n) := Weight.summable (F := A) G hA (i,n)
  refine ⟨LWeight.of_coeffs ha (Weight.tsum (F := A) G hA),
    fun i n => (hs i n).hasSum, fun z hz => ?_⟩
  obtain ⟨c,hc,hca⟩ := shrink ha
  have hz' := (Disk.mem.mp hz).trans_lt hc
  rw [dist_eq_norm] at hz'
  filter_upwards [((continuousAt_id.sub continuousAt_const).norm (ge_mem_nhds hz'))] with y hy
  change ‖y-D.c‖ ≤ Real.exp c at hy
  let B (i : I) (p : ℕ × ℕ) := ((y-D.c)^p.2 * g.zeta p.1 p.2) • F i p.1
  obtain ⟨G₁,h₁⟩ := tune u d
  obtain ⟨G₂,h₂⟩ := tune u (sub_pos.mpr hca)
  have ht : ∀ i, Summable (B i) := by
    refine Weight.summable (w := w) (G₁.prod G₂) ?_
    have e (k n : ℕ) : ‖(y-D.c)^n * g.zeta k n‖ ≤ Real.exp (n*c + (b*k - a*n)) := by
      rw [norm_mul,norm_pow,Real.exp_add,Real.exp_nat_mul]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy _) (C k n)
        (norm_nonneg _) (by positivity)
    refine (((h.reindex fun p : Σ _ : I, ℕ × ℕ => (p.1,p.2.1)).mono (G₁.prod G₂).poly_base).smul
      (fun p => e p.2.1 p.2.2)).of_le fun p => ?_
    rw [Grading.decay,Grading.prod_deg,Nat.cast_add]
    linarith only [h₁ p.1 p.2.1,h₂ p.1 p.2.2]
  intro i
  calc
    _ = ∑' n, ∑' k, B i (k,n) := by
      refine tsum_congr fun n => ?_
      unfold B
      simp only [mul_smul]
      exact (((hs i n).hasSum).const_smul _).tsum_eq.symm
    _ = ∑' k, ∑' n, B i (k,n) := Summable.tsum_comm (ht i)
    _ = _ := tsum_congr fun k =>
      ((T k y (hy.trans_lt (Real.exp_lt_exp.mpr hca))).smul_const (F i k)).tsum_eq

theorem LWeight.pull (hf : LWeight E.r u w F) (g : Travel D E) :
    LWeight D.r u w (fun i => g.pull (F i)) := (substitution hf g).1

variable {A B B' : C} {f f' : Series A B}

/-- Evaluation on disk. -/
def run (D : Disk) (f : Series A B) (z : ℂ) :=
  Formal.eval f (z-D.c)

theorem IsLocal.run_ext (h : IsLocal D.r f) (h' : IsLocal D.r f')
    (e : run D f =ᶠ[𝓝 D.c] run D f') : f = f' := by
  apply h.ext (𝕜 := ℂ) h'
  have t : Tendsto (fun z => z + D.c) (𝓝 0) (𝓝 D.c) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).add_const D.c
  filter_upwards [t.eventually e] with z ez
  simpa [run] using ez

namespace IsLocal

theorem pull (h : IsLocal E.r f) (g : Travel D E) :
    IsLocal D.r (g.pull f) := LWeight.pull h g

theorem hasSum_pull (h : IsLocal E.r f) (g : Travel D E) (n : ℕ) :
    HasSum (fun k => g.zeta k n • f k) (g.pull f n) :=
  (substitution h g).2.1 () n

theorem run_pull (h : IsLocal E.r f) (g : Travel D E) {z} (hz : z ∈ D.set) :
    ∀ᶠ y in 𝓝 z, run D (g.pull f) y = run E f (g y) :=
  ((substitution h g).2.2 z hz).mono fun _ e => e ()

theorem pull_pull (h : IsLocal K.r f) (g : Travel E K) (j : Travel D E) :
    j.pull (g.pull f) = (g.comp j).pull f := by
  apply ((h.pull g).pull j).run_ext (h.pull _)
  filter_upwards [(h.pull g).run_pull j D.center_mem, h.run_pull (g.comp j) D.center_mem,
    (j.anal _ D.center_mem).continuousAt.eventually
      (h.run_pull g (j.maps D.center_mem))] with y e e' e''
  exact e.trans (e''.trans e'.symm)

theorem pull_self (h : IsLocal D.r f) : (Travel.restrict (le_refl D)).pull f = f :=
  (h.pull _).run_ext h (h.run_pull (Travel.restrict (le_refl D)) D.center_mem)

theorem pull_add (h : IsLocal E.r f) (h' : IsLocal E.r f') (g : Travel D E) :
    g.pull (f+f') = g.pull f + g.pull f' := by
  apply Formal.ext
  intro n
  apply ((h.add h').hasSum_pull g n).unique
  simpa [smul_add] using (h.hasSum_pull g n).add (h'.hasSum_pull g n)

omit [Linear ℂ C] [CostLinear ℂ C] in
theorem eventually_disk (h : IsLocal D.r f) {z} (hz : z ∈ D.set) :
    ∀ᶠ y in 𝓝 z, IsLocal ‖y-D.c‖ f :=
  (continuousAt_id.sub continuousAt_const).eventually
    (h.eventually (by simpa [dist_eq_norm] using Disk.mem.mp hz))

theorem run_comp {f' : Series B B'} (h : IsLocal D.r f) (h' : IsLocal D.r f')
    {z} (hz : z ∈ D.set) :
    ∀ᶠ y in 𝓝 z, run D (f ≫ f') y = run D f y ≫ run D f' y := by
  filter_upwards [h.eventually_disk hz,h'.eventually_disk hz] with y h h'
  exact h.eval_comp h' le_rfl

theorem pull_comp {f' : Series B B'} (h : IsLocal E.r f) (h' : IsLocal E.r f')
    (g : Travel D E) :
    g.pull (f ≫ f') = g.pull f ≫ g.pull f' := by
  apply ((h.comp h').pull g).run_ext ((h.pull _).comp (h'.pull _))
  have hz := D.center_mem
  filter_upwards [(h.comp h').run_pull g hz,h.run_pull g hz,h'.run_pull g hz,
    (g.anal _ hz).continuousAt.eventually (h.run_comp h' (g.maps hz)),
    (h.pull g).run_comp (h'.pull g) hz] with y h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₄,h₅,h₂,h₃]

end IsLocal

omit [CostLinear ℂ C] in
@[simp] theorem Travel.pull_const (g : Travel D E) (f : A ⟶ B) :
    g.pull (Formal.const f) = Formal.const f := by
  apply Formal.ext
  intro n
  cases n <;> simp [Travel.pull, Formal.const_apply, smul_ite, Travel.zeta, iteratedDeriv_const]

omit [CostLinear ℂ C] in
@[simp] theorem Travel.pull_zero (g : Travel D E) :
    g.pull (0 : Series A B) = 0 := by
  apply Formal.ext; simp [Travel.pull]

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
