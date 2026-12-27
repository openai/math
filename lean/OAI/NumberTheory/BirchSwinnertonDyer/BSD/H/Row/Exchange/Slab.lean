module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Replication
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Path
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Binary stack derivatives and slice calibration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Real MeasureTheory Filter Set
open scoped Topology

/-- false for the numerator, true for the base. -/
def flag (c : ℝ) : Bool → ℝ
  | false => 1
  | true => c

def slate (c u v : ℝ) : Bool × Bool → ℝ
  | (false,false) => 1
  | (false,true) => u
  | (true,false) => v
  | (true,true) => c

theorem Stack.add {I : Type} [Fintype I] {f : (I → ℝ) → ℝ}
    (h : Stack f) (x y) : f (x+y) ≤ f x + f y := by
  have a : (0:ℝ) ≤ 1/2 := by norm_num
  have k := h.convex.2 (mem_univ x) (mem_univ y) a a (by norm_num)
  rw [← smul_add,h.hom _ a,smul_eq_mul,smul_eq_mul] at k
  linarith

theorem Stack.profile {f : (Bool → ℝ) → ℝ} (h : Stack f)
    (unit : f (Pi.single true 1) = 1) : Profile (f ∘ flag) where
  convex := by
    convert! h.linear (flag 0) (Pi.single true 1) using 1
    ext
    dsimp only [Function.comp_apply]
    congr 1
    ext i; cases i <;> simp [flag]
  mono := fun _ _ k => h.mono (by intro i; cases i; exact le_rfl; exact k)
  clipped := by
    intro c hc
    dsimp
    rw [← h.clip]
    congr 1
    ext i; cases i <;> simp [flag,hc]
  excess := by
    intro x y k
    have l := h.add (flag x) ((y-x) • Pi.single true 1)
    rw [h.hom _ (sub_nonneg.mpr k), unit, show flag x + (y-x) • Pi.single true 1 = flag y by
      ext i; cases i <;> simp [flag]] at l
    dsimp; linarith
  bound c := by
    rcases le_total c 0 with hc|hc
    · exact hc.trans (h.nonneg _)
    have k : c • (Pi.single true 1 : Bool → ℝ) ≤ flag c := by
      intro i; cases i <;> simp [flag]
    simpa only [h.hom _ hc,unit,mul_one,Function.comp_apply] using h.mono k

private theorem recenter {f g : (Bool → ℝ) → ℝ}
    (hf : Stack f) (hg : Stack g) (pf : Profile (f ∘ flag))
    {v a : ℝ} (hv : 0 < v) (df : HasDerivAt (f ∘ flag) a v)
    (eg : ∀ x, g x = f (flag v * x)) :
    Regular g ∧
      fderiv ℝ g 1 (Pi.single false 1) = f (flag v) - v*a ∧
      fderiv ℝ g 1 (Pi.single true 1) = v*a := by
  have p : HasDerivAt (fun t : ℝ => g (1+t • Pi.single false 1)) (f (flag v) - v*a) 0 := by
    have id := (hasDerivAt_id' (0:ℝ)).const_add 1
    have h := id.mul (df.comp_of_eq 0 ((hasDerivAt_const (0:ℝ) v).fun_div id (by simp)) (by simp))
    simp only [Function.comp_apply,add_zero,div_one,one_mul,one_pow,mul_one,
      zero_sub,mul_neg] at h
    rw [sub_eq_add_neg,mul_comm v]
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht
    have hp : 0 < 1+t := by linarith
    dsimp
    rw [eg, ← hf.hom _ hp.le]
    congr 1
    ext i; cases i <;> simp [flag]
    field_simp
  have q : HasDerivAt (fun t : ℝ => g (1+t • Pi.single true 1)) (v*a) 0 := by
    have h := df.comp_of_eq 0 (((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul v) (by simp)
    simp only [mul_one] at h
    rw [mul_comm]
    apply h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    dsimp
    rw [eg]
    congr 1
    ext i; cases i <;> simp [flag]
  have r : Regular g := by
    refine ⟨hg, ?_, hg.diff ?_⟩
    · rw [eg,mul_one]; exact hv.trans_le (pf.bound _)
    · rintro (_|_)
      · exact p.differentiableAt
      · exact q.differentiableAt
  rw [← r.mul, ← r.mul]
  exact ⟨r,(r.line _).unique p,(r.line _).unique q⟩

private theorem uncenter {H : ℝ → ℝ} {v a : ℝ} (hv : 0 < v)
    (d : HasDerivAt (fun t => H (v*(1+t))) (v*a) 0) :
    HasDerivAt H a v := by
  have k := d.comp_of_eq v (((hasDerivAt_id' v).div_const v).sub_const 1)
    (by simp [hv.ne'])
  simpa [Function.comp_def, show ∀ x, v*(x/v)=x by intro; field_simp, show v*a*v⁻¹ = a by field_simp] using k

theorem flag_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ flag u := by
  intro i; cases i; exact zero_le_one; exact hu

theorem Bourse.slice (M : Bourse) (X Y : M.Panel Bool)
    (pX : Profile (M.price X ∘ flag)) (pY : Profile (M.price Y ∘ flag))
    (scale : ∀ (a b : Bool → ℝ), 0 ≤ a → 0 ≤ b →
      ∃ X' Y', (∀ x, M.price X' x = M.price X (a * x)) ∧
        (∀ x, M.price Y' x = M.price Y (b * x)) ∧
        ∀ x, M.price (M.pair X' Y') x = M.price (M.pair X Y)
          (fun k => a k.1 * b k.2 * x k))
    (c : ℝ) :
    Slice (M.price X ∘ flag) (M.price Y ∘ flag) c
      (fun u v => M.price (M.pair X Y) (slate c u v)) := by
  have h := M.stack (M.pair X Y)
  constructor
  · intro v
    convert! h.linear (slate c 0 v) (Pi.single (false,true) 1) using 1
    ext u; congr 1; ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate]
  · intro u
    convert! h.linear (slate c u 0) (Pi.single (true,false) 1) using 1
    ext v; congr 1; ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate]
  · intro u u' v v' a b
    have join : slate c u' v ⊔ slate c u v' = slate c u' v' := by
      ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,a,b]
    have meet : slate c u' v ⊓ slate c u v' = slate c u v := by
      ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,a,b]
    rw [← join, ← meet]
    exact h.submod ..
  · rintro u v hu _ rfl
    refine Eq.trans ?_ (M.factor X Y (flag v) (flag_nonneg hu.le))
    congr 1
    ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,flag,mul_comm]
  · rintro u v a b hu hv rfl ha hb
    obtain ⟨X',Y',ex,ey,eq⟩ := scale _ _ (flag_nonneg hv.le) (flag_nonneg hu.le)
    obtain ⟨hx,dx,dx'⟩ := recenter (M.stack _) (M.stack _) pX hv ha ex
    obtain ⟨hy,dy,dy'⟩ := recenter (M.stack _) (M.stack _) pY hu hb ey
    have d i j := (M.joint hx hy).line (Pi.single (i,j) 1)
    simp only [(M.joint hx hy).mul,M.partial_derivative hx hy] at d
    constructor
    · apply uncenter hu
      dsimp
      rw [mul_left_comm, ← dy', ← dx]
      exact (d false true).congr_of_eventuallyEq (.of_forall fun t => by
        dsimp; rw [eq]; congr 1
        ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,flag,mul_comm])
    · apply uncenter hv
      dsimp
      rw [mul_left_comm, mul_comm _ (v*a), ← dx', ← dy]
      exact (d true false).congr_of_eventuallyEq (.of_forall fun t => by
        dsimp; rw [eq]; congr 1
        ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,flag,mul_comm])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
