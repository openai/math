module
public import OAI.NumberTheory.BirchSwinnertonDyer.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gauges

/-!
# Scaled log-cost for operators

`Cost f s` is an upper bound on λ log ||f|| in ultralimit (also allows
limit −∞). `Tame` if some cost suffices. `coin s` the corresponding
scalar.

`jac` is a *total* scaled log Jacobian sequence; for invertibles
λ log |det|.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H.Row Mat Filter Topology
open scoped Classical

variable (p : Place) {A B C : Slot}

def jac (f : Op A B) (i : ℕ) : ℝ := p.lam i * Real.log (f i).rdet

def budget (s : ℝ) (i : ℕ) : ℝ := Real.exp (s / p.lam i)

def coin (s : ℝ) (i : ℕ) : ℂ := p.budget s i

theorem budget_pos (s i) : 0 < p.budget s i := Real.exp_pos _

theorem budget_mono {s t} (h : s ≤ t) (i) : p.budget s i ≤ p.budget t i :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h (p.pos i).le)

@[simp] theorem budget_zero (i) : p.budget 0 i = 1 := by simp [budget]

theorem budget_add (s t i) : p.budget (s + t) i = p.budget s i * p.budget t i := by
  simp [budget, add_div, Real.exp_add]

@[simp] theorem norm_coin (s i) : ‖p.coin s i‖ = p.budget s i := by
  simp [coin, (p.budget_pos s i).le]

@[simp] theorem coin_zero : p.coin 0 = 1 := by funext; simp [coin]

theorem coin_add (s t) : p.coin (s + t) = p.coin s * p.coin t := by
  funext; simp [coin, budget_add]

/-- Shift of register by a scalar. -/
@[simps] def lift (A : Slot) (s : ℝ) : BasisChange A A where
  mat := p.coin s • 1
  inv := p.coin (-s) • 1
  mi := by rw [smul_mm, one_mm, smul_smul, ← coin_add]; simp
  im := by rw [smul_mm, one_mm, smul_smul, ← coin_add]; simp

theorem lift_add (A s t) : p.lift A (s + t) = (p.lift A s).mul (p.lift A t) := by
  apply BasisChange.ext; simp [coin_add, smul_smul, mul_comm]

@[simp] theorem lift_zero (A) : p.lift A 0 = .refl A := by
  apply BasisChange.ext; simp

theorem lift_neg (A s) : p.lift A (-s) = (p.lift A s).symm := BasisChange.ext rfl

def Pays (f : ℕ → ℝ) (s : ℝ) := ∀ t : ℝ, s < t → ∀ᶠ i in p.u, f i ≤ p.budget t i

def Cost (f : Op A B) (s : ℝ) := p.Pays (fun i => (f i).opNorm) s

def Tame (f : Op A B) := ∃ s, p.Cost f s

variable {p} {s t : ℝ}

theorem budget_tendsto (p : Place) (hs : 0 < s) : Tendsto (p.budget s) p.u atTop := by
  apply Real.tendsto_exp_atTop.comp (f:=fun i => s / p.lam i)
  refine tendsto_atTop.2 fun b => ?_
  have lim : Tendsto (fun i => b * p.lam i) p.u (𝓝 0) := by
    simpa using tendsto_const_nhds (x:=b) |>.mul p.tendsto
  filter_upwards [lim.eventually (gt_mem_nhds hs)] with i hi
  exact (le_div_iff₀ (p.pos i)).mpr hi.le

namespace Pays

variable {f g : ℕ → ℝ}

theorem smaller (h : p.Pays f s) (k : ∀ᶠ i in p.u, g i ≤ f i) : p.Pays g s :=
  fun _ ht => (k.and (h _ ht)).mono fun _ e => e.1.trans e.2

theorem mono (h : p.Pays f s) (hst : s ≤ t) : p.Pays f t :=
  fun _ ht => h _ (hst.trans_lt ht)

theorem budget : p.Pays (p.budget s) s :=
  fun _ ht => Eventually.of_forall (p.budget_mono ht.le)

theorem const (c : ℝ) : p.Pays (fun _ => c) 0 :=
  fun _ ht => (p.budget_tendsto ht).eventually (eventually_ge_atTop c)

theorem mul (hf : p.Pays f s) (hg : p.Pays g t) (ng : ∀ i, 0 ≤ g i) :
    p.Pays (fun i => f i * g i) (s + t) := by
  intro u hu
  obtain ⟨v, hv, hvu⟩ := exists_between ((lt_sub_iff_add_lt).mpr hu)
  filter_upwards [hf _ hv, hg (u-v) (by linarith)] with i hi ki
  calc
    _ ≤ _ := mul_le_mul hi ki (ng i) (p.budget_pos ..).le
    _ = _ := by rw [← budget_add]; simp

theorem add (hf : p.Pays f s) (hg : p.Pays g s) :
    p.Pays (fun i => f i + g i) s := by
  intro u hu
  obtain ⟨t, ht, htu⟩ := exists_between hu
  filter_upwards [hf _ ht, hg _ ht, const (p:=p) 2 _ (sub_pos.mpr htu)] with i hi ki di
  rw [← sub_add_cancel u t, budget_add]
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_right di (p.budget_pos ..).le)

theorem coin : p.Pays (fun i => ‖p.coin s i‖) s := by simpa using budget (p:=p) (s:=s)

end Pays

variable {f g : Op A B}

namespace Cost

theorem mono (h : p.Cost f s) (hst : s ≤ t) : p.Cost f t := Pays.mono h hst

theorem tame (h : p.Cost f s) : p.Tame f := ⟨_, h⟩

theorem zero : p.Cost (0 : Op A B) s :=
  fun _ _ => Eventually.of_forall fun i => by simpa using (p.budget_pos _ i).le

theorem one : p.Cost (1 : Op A A) 0 :=
  (Pays.const 1).smaller (Eventually.of_forall fun _ => Matrix.opNorm_one_le)

theorem add (hf : p.Cost f s) (hg : p.Cost g s) : p.Cost (f + g) s :=
  (Pays.add hf hg).smaller (Eventually.of_forall fun _ => Matrix.opNorm_add_le ..)

theorem mm (hf : p.Cost f s) {g : Op B C} (hg : p.Cost g t) :
    p.Cost (f ◆ g) (s + t) :=
  (Pays.mul hf hg (fun _ => Matrix.opNorm_nonneg _)).smaller
    (Eventually.of_forall fun _ => Matrix.opNorm_mul_le ..)

theorem smul (hf : p.Cost f s) {r : ℕ → ℂ} (hr : p.Pays (fun i => ‖r i‖) t) :
    p.Cost (r • f) (t + s) := by
  simpa [Cost] using hr.mul hf (fun _ => Matrix.opNorm_nonneg _)

theorem lift : p.Cost (p.lift A s).mat s := by
  simpa using (one (A:=A)).smul (Pays.coin (p:=p) (s:=s))

theorem neg (hf : p.Cost f s) : p.Cost (-f) s := by simpa [Cost] using hf
theorem adj (hf : p.Cost f s) : p.Cost f.adj s := by simpa [Cost] using hf
theorem tr (hf : p.Cost f s) : p.Cost f.tr s := by simpa [Cost, Mat.tr] using hf

end Cost

namespace Tame

theorem zero : p.Tame (0 : Op A B) := (Cost.zero (s:=0)).tame
theorem one : p.Tame (1 : Op A A) := Cost.one.tame

theorem mm (hf : p.Tame f) {g : Op B C} (hg : p.Tame g) : p.Tame (f ◆ g) :=
  (hf.choose_spec.mm hg.choose_spec).tame

theorem neg (hf : p.Tame f) : p.Tame (-f) := hf.choose_spec.neg.tame
theorem adj (hf : p.Tame f) : p.Tame f.adj := hf.choose_spec.adj.tame
theorem tr (hf : p.Tame f) : p.Tame f.tr := hf.choose_spec.tr.tame

theorem add (hf : p.Tame f) (hg : p.Tame g) : p.Tame (f + g) :=
  ((hf.choose_spec.mono (le_max_left ..)).add (hg.choose_spec.mono (le_max_right ..))).tame

end Tame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place
