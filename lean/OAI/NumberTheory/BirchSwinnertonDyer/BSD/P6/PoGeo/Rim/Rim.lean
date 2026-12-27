module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageCalc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneAnalytic
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Plate Blade

/-!
Euler contraction calculus, pointwise (Rim).
-/

namespace Rim

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {d : ℕ}


def rim (x : Fin (d+1) → ℂ) (l : Fin (d+1) → Cov E) : Blade E :=
  ∑ i, ((-1)^i.val * x i) • wedge d (fun j => l (i.succAbove j))

theorem deg_rim (x : Fin (d+1) → ℂ) (l : Fin (d+1) → Cov E) :
    Deg d (rim x l) :=
  total.deg_sum fun _ _ => (deg_wedge _).smul _

theorem pull_wedge (f : E →ₗ[ℝ] F) (l : Fin d → Cov F) :
    pull f (wedge d l) = wedge d (fun i => (l i).comp f) := by
  rw [wedge_apply,wedge_apply,map_list_prod,List.map_ofFn]
  simp [Function.comp_def,pull_of]

theorem pull_rim (f : E →ₗ[ℝ] F) (x : Fin (d+1) → ℂ) (l : Fin (d+1) → Cov F) :
    pull f (rim x l) = rim x (fun i => (l i).comp f) := by
  simp [rim,pull_wedge]

def tableau (x : Fin (d+1) → ℂ) (l : Fin (d+1) → Cov E) (v : Fin d → E) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℂ :=
  Matrix.of fun i => Fin.cons (x i) (fun j => l i (v j))

theorem eval_rim (x : Fin (d+1) → ℂ) (l : Fin (d+1) → Cov E) (v : Fin d → E) :
    eval (List.ofFn v) (rim x l) = (tableau x l v).det := by
  rw [rim,map_sum,Matrix.det_succ_column_zero]
  simp only [map_smul,eval_wedge,smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  congr 1

theorem rim_scale [FiniteDimensional ℝ E]
    (x : Fin (d+1) → ℂ) (l : Fin (d+1) → Cov E)
    {a : ℂ} (ha : a ≠ 0) (da : Cov E) :
    rim (a • x) (fun i => a • l i + x i • da) = a^(d+1) • rim x l := by
  refine Eq.trans (deg_rim _ _).eq.symm (Eq.trans (part_eq_iff.mpr ?_) ((deg_rim _ _).smul _).eq)
  intro v
  rw [alt_apply,alt_apply,map_smul,eval_rim,eval_rim,smul_eq_mul,
    show a^(d+1) = a^Fintype.card (Fin (d+1)) by simp]
  rw [← Matrix.det_smul, ← Matrix.det_transpose, ← Matrix.det_transpose (_ • _)]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const
    (Fin.cons 0 (fun j => da (v j) / a)) 0 rfl ?_
  intro i j
  cases i using Fin.cases
  · simp [tableau]
  · simp [tableau]
    field_simp

theorem rim_chart (i : Fin (d+1)) {x : Fin (d+1) → ℂ} (hx : x i = 1)
    {l : Fin (d+1) → Cov E} (hl : l i = 0) :
    rim x l = ((-1:ℂ)^i.val) • wedge d (fun j => l (i.succAbove j)) := by
  rw [rim,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hx,mul_one]
  intro j _ ne
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne.symm
  rw [(wedge d).map_coord_zero k hl,smul_zero]

theorem wedge_rel {l : Fin d → Cov E} {q : Fin d → ℂ} {r : ℂ} {s : Cov E}
    (h : r • s = ∑ i, q i • l i) (j : Fin d) :
    r • wedge d (Function.update l j s) = q j • wedge d l := by
  rw [← (wedge d).map_update_smul,h,(wedge d).map_update_sum,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _),(wedge d).map_update_smul,
    Function.update_eq_self]
  intro i _ ne
  rw [(wedge d).map_update_smul,(wedge d).map_eq_zero_of_eq _ _ ne,smul_zero]
  simp [ne]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
open Filter Topology

section
variable (M : Stage X)

def ds (f : X → Fin d → ℂ) (x : X) (i : Fin d) : Cov (M.Tx x) :=
  M.dv (fun y => f y i) x

/-- $df_1\wedge ... \wedge df_d$. -/
def vol (f : X → Fin d → ℂ) (x : X) : Blade (M.Tx x) :=
  wedge d (ds M f x)

/-- Contraction with Euler vector field. -/
def halo (f : X → Fin (d+1) → ℂ) (x : X) : Blade (M.Tx x) :=
  rim (f x) (ds M f x)

theorem deg_vol (f : X → Fin d → ℂ) (x : X) : Deg d (vol M f x) :=
  deg_wedge _

theorem deg_halo (f : X → Fin (d+1) → ℂ) (x : X) : Deg d (halo M f x) :=
  deg_rim ..

variable {x : X}

theorem ds_congr {f g : X → Fin d → ℂ} (e : f =ᶠ[𝓝 x] g) :
    ds M f x = ds M g x := by
  funext i
  apply M.dv_congr
  filter_upwards [e] with y hy using congrFun hy i

theorem vol_congr {f g : X → Fin d → ℂ} (e : f =ᶠ[𝓝 x] g) :
    vol M f x = vol M g x := congrArg (wedge d) (ds_congr M e)

theorem halo_congr {f g : X → Fin (d+1) → ℂ} (e : f =ᶠ[𝓝 x] g) :
    halo M f x = halo M g x := by
  rw [halo,halo,ds_congr M e,e.eq_of_nhds]

theorem halo_chart (i : Fin (d+1)) (f : X → Fin d → ℂ) (x : X) :
    halo M (fun y => i.insertNth 1 (f y)) x = ((-1:ℂ)^i.val) • vol M f x := by
  rw [halo,rim_chart i (by simp),vol]
  · simp only [ds,Fin.insertNth_apply_succAbove]
    rfl
  · simp [ds,M.dv_const]

theorem halo_cons (f : X → Fin d → ℂ) (x : X) :
    halo M (fun y => Fin.cons 1 (f y)) x = vol M f x := by
  simpa [Fin.insertNth_zero] using halo_chart M 0 f x

variable {M} {N : Stage Y} {f : X → Y}

theorem pull_vol (hf : M.SmoothAt N f x)
    {g : Y → Fin d → ℂ} (hg : N.SmoothAt (Room _) g (f x)) :
    pull (M.D N f x) (vol N g (f x)) = vol M (fun y => g (f y)) x := by
  rw [vol,pull_wedge,vol]
  congr 1; funext i
  exact (hf.dv_trans (hg.apply i)).symm

theorem pull_halo (hf : M.SmoothAt N f x)
    {g : Y → Fin (d+1) → ℂ} (hg : N.SmoothAt (Room _) g (f x)) :
    pull (M.D N f x) (halo N g (f x)) = halo M (fun y => g (f y)) x := by
  rw [halo,pull_rim,halo]
  congr 1; funext i
  exact (hf.dv_trans (hg.apply i)).symm

theorem dv_mul {a b : X → ℂ}
    (ha : M.SmoothAt (Room _) a x) (hb : M.SmoothAt (Room _) b x) :
    M.dv (fun y => a y * b y) x = a x • M.dv b x + b x • M.dv a x := by
  ext v : 1
  rw [ha.dv_mul hb]
  simp [mul_comm,add_comm]

theorem halo_scale {a : X → ℂ} {g : X → Fin (d+1) → ℂ}
    (ha : M.SmoothAt (Room _) a x) (hna : a x ≠ 0) (hg : M.SmoothAt (Room _) g x) :
    halo M (fun y => a y • g y) x = a x^(d+1) • halo M g x := by
  rw [halo,halo,← rim_scale _ _ hna (M.dv a x)]
  congr 1; funext i
  exact dv_mul ha (hg.apply i)

theorem ds_update (M : Stage X) (g : X → Fin d → ℂ) (j : Fin d) (w : X → ℂ) :
    ds M (fun y => Function.update (g y) j (w y)) x =
      Function.update (ds M g x) j (M.dv w x) := by
  funext i
  by_cases h : i = j
  · simp [ds,h]
  · simp [ds,h]

open MvPolynomial

theorem smooth_poly {g : X → Fin d → ℂ} (hg : M.SmoothAt (Room _) g x)
    (q : MvPolynomial (Fin d) ℂ) :
    M.SmoothAt (Room ℂ) (fun y => eval (g y) q) x := by
  induction q using MvPolynomial.induction_on with
  | C => simp; exact M.smoothAt_const _
  | add _ _ h k => simp; exact h.add k
  | mul_X _ i h => simp; exact h.mul (hg.apply i)

theorem dv_poly {g : X → Fin d → ℂ} (hg : M.SmoothAt (Room _) g x)
    (q : MvPolynomial (Fin d) ℂ) :
    M.dv (fun y => eval (g y) q) x =
      ∑ i, eval (g x) (pderiv i q) • ds M g x i := by
  induction q using MvPolynomial.induction_on with
  | C => simp [M.dv_const]
  | add q r h k =>
      simp only [map_add,(smooth_poly hg q).dv_add (smooth_poly hg r),h,k,add_smul,
        Finset.sum_add_distrib]
  | mul_X q j h =>
      simp only [map_mul,eval_X,dv_mul (smooth_poly hg q) (hg.apply j),h,
        pderiv_mul,map_add,add_smul,Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · simp [Finset.smul_sum,smul_smul,mul_comm]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [ds]
      · intro i _ ne; simp [pderiv_X,ne.symm]

theorem vol_rel {g : X → Fin d → ℂ} {w : X → ℂ} {q : MvPolynomial (Fin d) ℂ}
    (hg : M.SmoothAt (Room _) g x) (hw : M.SmoothAt (Room _) w x)
    (eq : (fun y => w y ^ 2) =ᶠ[𝓝 x] (fun y => eval (g y) q)) (j : Fin d) :
    (2*w x) • vol M (fun y => Function.update (g y) j (w y)) x =
      eval (g x) (pderiv j q) • vol M g x := by
  rw [vol,vol,ds_update]
  apply wedge_rel (q := fun i => eval (g x) (pderiv i q))
  rw [two_mul,add_smul,← dv_mul hw hw,← dv_poly hg]
  exact M.dv_congr (by simpa [pow_two] using eq)
end

variable {M : Scene X} {x : X}

theorem coframe {g : X → Fin d → ℂ}
    (hg : M.HolAt (Salon _) g x) (hb : Function.Bijective (M.dv g x)) :
    (M.J x).Coframe (ds M.toStage g x) := by
  convert (Turn.coframe_pi (Fin d)).comp (f := M.dv g x) hg.respects hb using 1
  funext i; ext v : 1
  exact hg.smooth.dv_apply i v

theorem vol_ne {g : X → Fin d → ℂ}
    (hg : M.HolAt (Salon _) g x) (hb : Function.Bijective (M.dv g x)) :
    vol M.toStage g x ≠ 0 := (coframe hg hb).wedge_ne_zero

theorem hol_poly {g : X → Fin d → ℂ} (hg : M.HolAt (Salon _) g x)
    (q : MvPolynomial (Fin d) ℂ) :
    M.HolAt (Salon ℂ) (fun y => MvPolynomial.eval (g y) q) x := by
  induction q using MvPolynomial.induction_on with
  | C => simp; exact M.holAt_const _
  | add _ _ h k => simp; exact h.add k
  | mul_X _ i h => simp; exact h.mul (hg.apply i)

end Rim
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
