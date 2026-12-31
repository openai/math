module

public import OAI.NumberTheory.Langlands.DG.Tensor
public import OAI.NumberTheory.Langlands.DG.Sum

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Gr

variable {ι : Type} {A B : ι → Gr}

abbrev duo (A B : ι → Gr) : Gr :=
  coproduct fun i => (A i).tensor (B i)

def joinDuo (A B : ι → Gr) (i : ι) : A i →ₗ[ℚ] B i →ₗ[ℚ] duo A B :=
  LinearMap.compr₂ pair (inj (fun i => (A i).tensor (B i)) i)

def foldDuo {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : ∀ i, A i →ₗ[ℚ] B i →ₗ[ℚ] V) : duo A B →ₗ[ℚ] V :=
  desc fun i => combine (f i)

@[simp] theorem fold_joinDuo {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : ∀ i, A i →ₗ[ℚ] B i →ₗ[ℚ] V) (i x y) :
    foldDuo f (joinDuo A B i x y) = f i x y := by
  change desc (fun i => combine (f i)) (inj _ i (pair x y)) = _
  rw [desc_inj,combine_pair]

theorem deg_joinDuo (i : ι) {x : A i} {y : B i} {m n} (hx : Deg m x) (hy : Deg n y) :
    Deg (m+n) (joinDuo A B i x y) :=
  inj_deg (fun i => (A i).tensor (B i)) i (hx.pair hy)

theorem foldDuo_ofDeg {V : Gr} {f : ∀ i, A i →ₗ[ℚ] B i →ₗ[ℚ] V} {d}
    (h : ∀ i m x, Deg m x → ∀ n y, Deg n y → Deg (d+(m+n)) (f i x y)) :
    OfDeg d (foldDuo f) := by
  apply desc_ofDeg
  intro i
  apply tensor_ofDeg
  intro m x hx n y hy
  rw [combine_pair]
  exact h i _ _ hx _ _ hy

@[elab_as_elim] theorem duo_induction {motive : duo A B → Prop} (x : duo A B)
    (zero : motive 0)
    (join : ∀ i m x, Deg m x → ∀ n y, Deg n y → motive (joinDuo A B i x y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  refine coproduct_induction x zero ?_ add
  intro i v
  induction v using tensor_induction with
  | pair m x hx n y hy => exact join i _ _ hx _ _ hy
  | add _ _ h k => rw [map_add]; exact add _ _ h k

def duoMap {κ : Type} {C D : κ → Gr} (φ : ι → κ)
    (f : ∀ i, A i →ₗ[ℚ] C (φ i)) (g : ∀ i, B i →ₗ[ℚ] D (φ i)) :
    duo A B →ₗ[ℚ] duo C D :=
  foldDuo fun i => (joinDuo C D (φ i)).compl₁₂ (f i) (g i)

@[simp] theorem duoMap_join {κ : Type} {C D : κ → Gr} (φ : ι → κ)
    (f : ∀ i, A i →ₗ[ℚ] C (φ i)) (g : ∀ i, B i →ₗ[ℚ] D (φ i)) (i x y) :
    duoMap φ f g (joinDuo A B i x y) = joinDuo C D (φ i) (f i x) (g i y) := by
  rw [duoMap,fold_joinDuo]; rfl

end Gr

namespace Ch

variable {ι : Type}

abbrev duo (A B : ι → Ch) : Ch :=
  coproduct fun i => (A i).tensor (B i)

abbrev joinDuo (A B : ι → Ch) (i : ι) : A i →ₗ[ℚ] B i →ₗ[ℚ] duo A B :=
  Gr.joinDuo (fun i => A i) (fun i => B i) i

theorem d_joinDuo (A B : ι → Ch) (i : ι) {m} {x : A i} (hx : Deg m x) (y : B i) :
    (duo A B).d (joinDuo A B i x y) =
      joinDuo A B i ((A i).d x) y + sign m • joinDuo A B i x ((B i).d y) := by
  simpa only [d_pair _ _ hx,map_add,map_smul] using!
    d_inj (fun i => (A i).tensor (B i)) i (Gr.pair x y)

end Ch
end OAI.NumberTheory.Langlands.DG
