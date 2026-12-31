module

public import OAI.NumberTheory.Langlands.DG.Grading

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open DirectSum

namespace Gr

variable {ι : Type}

open Classical in
def coproduct (G : ι → Gr) : Gr where
  carrier := ⨁ i, (G i)
  wt := DirectSum.toModule _ _ _ fun i => DirectSum.lof _ _ _ i ∘ₗ (G i).wt
  ind P hp ha x := by
    induction x using DirectSum.induction_on with
    | zero => exact hp 0 _ (by rw [map_zero,smul_zero])
    | of i x =>
      rw [← DirectSum.lof_eq_of ℚ]
      induction x using Gr.induction with
      | pure n x hx =>
        exact hp n _ (by rw [DirectSum.toModule_lof, LinearMap.comp_apply,hx,map_smul])
      | add _ _ h k => rw [map_add]; exact ha _ _ h k
    | add _ _ h k => exact ha _ _ h k

open Classical in
def inj (G : ι → Gr) (i) : G i →ₗ[ℚ] coproduct G :=
  DirectSum.lof ℚ ι (fun i => G i) i

@[elab_as_elim] theorem coproduct_induction {G : ι → Gr} {motive : coproduct G → Prop}
    (x : coproduct G) (zero : motive 0)
    (inj : ∀ i y, motive (Gr.inj G i y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  classical
  exact DirectSum.induction_on (motive := motive) x zero (fun i y => inj i y) add

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

open Classical in
def desc {G : ι → Gr} (f : ∀ i, G i →ₗ[ℚ] V) : coproduct G →ₗ[ℚ] V :=
  DirectSum.toModule _ _ _ f

@[simp] theorem desc_inj {G : ι → Gr} (f : ∀ i, G i →ₗ[ℚ] V) (i x) :
    desc f (inj G i x) = f i x := by
  classical
  exact DirectSum.toModule_lof (φ := f) ℚ i x

@[simp] theorem wt_inj (G : ι → Gr) (i x) :
    (coproduct G).wt (inj G i x) = inj G i ((G i).wt x) :=
  desc_inj (fun j => inj G j ∘ₗ (G j).wt) i x

theorem inj_deg (G : ι → Gr) (i) {n} {x : G i} (hx : Deg n x) : Deg n (inj G i x) := by
  rw [Deg,wt_inj,hx,map_smul]

theorem desc_ofDeg {G : ι → Gr} {H : Gr} {n} {f : ∀ i, G i →ₗ[ℚ] H}
    (h : ∀ i, OfDeg n (f i)) : OfDeg n (desc f) := by
  rw [ofDeg_iff]
  intro x
  induction x using coproduct_induction with
  | zero => simp
  | inj i x => simpa using ofDeg_iff.mp (h i) x
  | add _ _ h k =>
    rw [map_add,map_add,map_add,map_add,h,k,smul_add]; abel

end Gr

namespace Ch

variable {ι : Type}

abbrev coproduct (A : ι → Ch) : Ch where
  toGr := Gr.coproduct fun i => A i
  d := Gr.desc fun i => Gr.inj _ i ∘ₗ (A i).d
  d_deg := by
    intro n x hx
    rw [add_comm]
    refine Gr.desc_ofDeg ?_ hx
    intro i j y hy
    rw [add_comm (1:ℤ) j]
    exact Gr.inj_deg _ i hy.d
  dd x := by
    induction x using Gr.coproduct_induction with
    | zero => simp
    | inj => simp
    | add _ _ h k => rw [map_add,map_add,h,k,add_zero]

@[simp] theorem d_inj (A : ι → Ch) (i x) :
    (coproduct A).d (Gr.inj _ i x) = Gr.inj _ i ((A i).d x) :=
  Gr.desc_inj (fun j => Gr.inj _ j ∘ₗ (A j).d) i x

end Ch
end OAI.NumberTheory.Langlands.DG
