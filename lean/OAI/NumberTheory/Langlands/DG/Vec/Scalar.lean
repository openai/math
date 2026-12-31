module

public import OAI.NumberTheory.Langlands.DG.Vec.Sums
public import OAI.NumberTheory.Langlands.DG.Vec.Shift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open _root_.CategoryTheory Limits

variable {X Y Z : vec.Obj}

open Arity

/-- Pure one-dimensional object; degree indexed rather than shift indexed. -/
def S (n : ℤ) : vec.Obj := Ch.pure n ℚ

def ofQ (n : ℤ) : ℚ ≃ₗ[ℚ] S n := LinearEquiv.refl _ _

def unitZ (n : ℤ) : (S n).cycles n :=
  ⟨ofQ n 1, rfl, rfl⟩

def unit (n : ℤ) : (S n).H n := (S n).π n (unitZ n)

theorem unit_span (n) (x : (S n).H n) : ∃ q : ℚ, x = q • unit n := by
  obtain ⟨z,rfl⟩ := hsur (S n) n x
  obtain ⟨q,e⟩ := (ofQ n).surjective z.1
  have v : z = q • unitZ n := by
    apply Subtype.ext
    change _ = q • ofQ n 1
    rw [← map_smul,smul_eq_mul,mul_one,e]
  exact ⟨q,by rw [v,map_smul];rfl⟩

theorem off {m n} (h : m ≠ n) (x : (S n).H m) : x = 0 := by
  obtain ⟨z,rfl⟩ := hsur (S n) m x
  have : z = 0 := Subtype.ext <| by_contra fun nz =>
    h (Deg.unique z.2.1 (show Deg n z.1 from rfl) nz)
  rw [this,map_zero]

/-- Cohomology class of an arrow from a pure scalar. -/
def probe (n) (X : vec.Obj) : (S n ⟶ X) →ₗ[ℚ] X.H n :=
  LinearMap.flip (H n) (unit n)

theorem probe_cycle {n} (f : Chain (S n) X) :
    probe n X (vec.π (cycle f)) = X.π n (f.cycles n (unitZ n)) := rfl

theorem send (n) (x : X.cycles n) :
    ∃ f : Chain (S n) X, f (unitZ n).1 = x.1 := by
  let l := LinearMap.toSpanSingleton ℚ X x.1 ∘ₗ (ofQ n).symm.toLinearMap
  have e y : l y = (ofQ n).symm y • x.1 := rfl
  refine ⟨⟨l,?_,?_⟩,?_⟩
  · intro m y d
    by_cases z : y = 0
    · rw [z,map_zero]; exact Deg.zero ..
    · cases d.unique (show Deg n y from rfl) z
      rw [e]; exact Deg.smul x.2.1 _
  · intro y
    rw [e,map_smul,x.2.2,smul_zero,show (S n).d y = 0 from rfl,map_zero]
  · change l (ofQ n 1) = x.1
    rw [e,LinearEquiv.symm_apply_apply,one_smul]

theorem probe_bijective (n) (X : vec.Obj) : Function.Bijective (probe n X) := by
  constructor
  · intro f g h
    apply hom_ext
    intro m
    refine LinearMap.ext (fun x => ?_)
    by_cases e : m=n
    · subst m
      obtain ⟨q,rfl⟩ := unit_span n x
      rw [map_smul,map_smul]; exact congrArg (q • ·) h
    · rw [off e x,map_zero,map_zero]
  intro x
  obtain ⟨x,rfl⟩ := hsur X n x
  obtain ⟨f,e⟩ := send n x
  exact ⟨vec.π (cycle f),congrArg (X.π n) (show f.cycles n (unitZ n) = x from Subtype.ext e)⟩

theorem probe_comp (n) (f : S n ⟶ X) (g : X ⟶ Y) :
    probe n Y (f ≫ g) = H n g (probe n X f) := by
  change H n (f ≫ g) _ = _
  rw [H_comp]; rfl

theorem compact (n) : FinSupp (S n) := by
  intro I x Y j s P z add inc f
  suffices t : ∃ g, P g ∧ probe n Y g = probe n Y f by
    obtain ⟨g,h,e⟩ := t
    rwa [← (probe_bijective n Y).injective e]
  refine sum_ind s n (fun y => ∃ g, P g ∧ probe n Y g = y) ⟨0,z,map_zero _⟩ ?_ ?_ _
  · rintro _ _ ⟨g,a,rfl⟩ ⟨h,b,rfl⟩
    exact ⟨_,add g h a b,map_add _ _ _⟩
  · intro i a
    obtain ⟨g,rfl⟩ := (probe_bijective n (x i)).surjective a
    exact ⟨_,inc i g,probe_comp ..⟩

theorem isZero (X : vec.Obj) (h : ∀ n, Subsingleton (S n ⟶ X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  apply zero
  intro n
  rw [H_id]
  refine LinearMap.ext fun x => ?_
  obtain ⟨f,rfl⟩ := (probe_bijective n X).surjective x
  rw [Subsingleton.elim f 0,map_zero]; rfl

private def retag (m n) : S m →ₗ[ℚ] S n :=
  (ofQ n).toLinearMap ∘ₗ (ofQ m).symm.toLinearMap

private theorem retag_deg (m n k) (e : k+m=n) : OfDeg k (retag m n) := by
  intro t x d
  by_cases h : x = 0
  · rw [h,map_zero]; exact Deg.zero ..
  cases d.unique (show Deg m x from rfl) h
  rw [e]
  rfl

theorem S_shift (m n k) (e : m-k=n) :
    ∃ s : vec.Shift (S m) k, s.obj = S n ∧ act s.to_ (unitZ m).1 ≍ (unitZ n).1 := by
  refine ⟨⟨S n,lift _ _ (retag_deg m n (-k) (by omega)),lift _ _ (retag_deg n m k (by omega)),
    lift_deg ..,lift_deg ..,ext ?_,rfl,rfl⟩,rfl,.refl _⟩
  intro x
  rw [act_d (lift_deg ..),show (S m).d x = 0 from rfl,map_zero,smul_zero,sub_zero,map_zero]
  rfl

end Vec
end OAI.NumberTheory.Langlands.DG
