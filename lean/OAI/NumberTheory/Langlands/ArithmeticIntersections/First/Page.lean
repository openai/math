module

public import OAI.ArithmeticGeometry.Langlands.AinfOrder.Order
public import OAI.NumberTheory.Langlands.Digit.DA
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod

/-!
# Coordinates of the integral digit module

For tape modulus l, a surjection from copies of AinfOrder with kernel
l times the source. Used to describe digit lattices by equations
over AinfOrder directly.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

open NumberField Digit

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

local notation "A" => AinfC p
local notation "T" => AinfOrder p K

def orderDA : DA p (𝓞 K) ≃ₗ[A] T :=
  (DA.tensorEquiv _ _).trans (Algebra.IsPushout.equiv ..).toLinearEquiv

@[simp] theorem orderDA_ι (x : 𝓞 K) :
    orderDA p K (DA.ι p x) = algebraMap (𝓞 K) T x := by
  simp [orderDA, DA.tensorEquiv_ι, Algebra.IsPushout.equiv_tmul]

@[simp] theorem orderDA_symm (x : 𝓞 K) :
    (orderDA p K).symm (algebraMap (𝓞 K) T x) = DA.ι p x :=
  (orderDA p K).symm_apply_eq.mpr (orderDA_ι _ _ _).symm

variable {p K} in
@[elab_as_elim]
theorem order_induction {P : T → Prop} (x : T)
    (coe : ∀ x, P (algebraMap (𝓞 K) T x))
    (smul : ∀ (a : A) x, P x → P (a • x))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨x,rfl⟩ := (orderDA p K).surjective x
  induction x using DA.induction_on with
  | smul => rw [map_smul, orderDA_ι]; exact smul _ _ (coe _)
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›

variable (ι : Type) [Fintype ι] (l : ℕ+)
open scoped Classical

local notation "D" => (ι → OKMod K l)

/-- Insert a coordinate at a given digit position. -/
def jot (i : ι) : T →ₗ[A] DA p D :=
  (DA.map p ((AddMonoidHom.single _ i).comp (OKMod.mk K l))).comp
    (orderDA p K).symm.toLinearMap

omit [Fintype ι] in
theorem jot_coe (i : ι) (x : 𝓞 K) :
    jot p K ι l i (algebraMap (𝓞 K) T x) =
      DA.ι p (Pi.single i (OKMod.mk K l x)) := by
  rw [jot, LinearMap.comp_apply, LinearEquiv.coe_coe, orderDA_symm, DA.map_ι]
  rfl

/-- Present digits by coordinate expressions over AinfOrder. -/
def page : (ι → T) →ₗ[A] DA p D :=
  ∑ i, (jot p K ι l i).comp (LinearMap.proj i)

theorem page_eq (x : ι → T) :
    page p K ι l x = ∑ i, jot p K ι l i (x i) := by
  rw [page, LinearMap.sum_apply]
  rfl

theorem page_coe (x : ι → 𝓞 K) :
    page p K ι l (algebraMap (𝓞 K) T ∘ x) = DA.ι p (OKMod.mk K l ∘ x) := by
  simp only [page_eq, Function.comp_apply, jot_coe, ← map_sum]
  congr 1
  ext i
  simp [Pi.single_apply]

theorem page_surjective : Function.Surjective (page p K ι l) := by
  intro x
  change x ∈ LinearMap.range (page p K ι l)
  induction x using DA.induction_on with
  | smul a d =>
    apply Submodule.smul_mem
    choose x hx using fun i => OKMod.surjective_mk K l (d i)
    exact ⟨_, (page_coe p K ι l x).trans (congrArg _ (funext hx))⟩
  | add _ _ h h' => exact Submodule.add_mem _ h h'

variable {p K ι} in
@[elab_as_elim]
theorem orderPage_induction {P : (ι → T) → Prop} (x : ι → T)
    (coe : ∀ x, P (algebraMap (𝓞 K) T ∘ x))
    (smul : ∀ (a : A) x, P x → P (a • x))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  have e : ∑ i, (Pi.single i (x i) : ι → T) = x := by ext; simp [Pi.single_apply]
  rw [← e]
  refine Finset.sum_induction _ _ (fun _ _ => add _ _) ?_ ?_
  · convert coe 0
    ext; simp
  intro i _
  induction x i using order_induction with
  | coe x =>
    convert coe (Pi.single i x)
    ext j; by_cases h : j = i <;> simp [h]
  | smul a y hy =>
    convert smul a _ hy
    ext; simp [Pi.single_apply, smul_ite]
  | add a b ha hb =>
    rw [Pi.single_add]
    exact add _ _ ha hb

omit [Fintype ι] in
theorem kill_page (x : DA p D) : (l:ℕ) • x = 0 :=
  DA.nsmul_eq_zero p (by intro d; ext; simp [nsmul_eq_mul]) x

/-- Project to one coordinate modulo any ideal containing the modulus. -/
def pageMap (I : Ideal T) (hI : ((l:ℕ):T) ∈ I) (i : ι) :
    DA p D →ₗ[A] T ⧸ I :=
  DA.extend p ((OKMod.lift K l ((Ideal.Quotient.mk I).comp (algebraMap (𝓞 K) T))
      (by rw [← map_natCast (Ideal.Quotient.mk I)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hI)
    ).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i))

theorem pageMap_page (I : Ideal T) (hI : ((l:ℕ):T) ∈ I) (i : ι) (x : ι → T) :
    pageMap p K ι l I hI i (page p K ι l x) = Ideal.Quotient.mk I (x i) := by
  induction x using orderPage_induction with
  | coe =>
    rw [page_coe, pageMap, DA.extend_ι]
    rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb, Pi.add_apply, map_add]
  | smul a x hx =>
    rw [map_smul, map_smul, hx, Pi.smul_apply]
    exact (map_smul (Ideal.Quotient.mkₐ A I) _ _).symm

theorem page_eq_zero (x : ι → T) :
    page p K ι l x = 0 ↔ ∀ i, ((l:ℕ):T) ∣ x i := by
  constructor
  · intro h i
    let I : Ideal T := Ideal.span {((l:ℕ):T)}
    have e := pageMap_page p K ι l I (Ideal.subset_span rfl) i x
    rw [h, map_zero] at e
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e.symm)
  · intro h
    choose y hy using h
    have he : x = (l:ℕ) • y := by ext; rw [Pi.smul_apply, nsmul_eq_mul]; exact hy _
    rw [he, map_nsmul]
    exact kill_page ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
