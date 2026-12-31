module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Mold.Cast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Page

/-!
# One-letter reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open First Digit _root_.NumberField

namespace Paper

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (l : ℕ+)

local notation "A" => AinfC p
local notation "T" => AinfOrder p K
local notation "D" => OKMod K l

def mark : T →ₗ[A] DA p D :=
  (DA.map p (OKMod.mk K l).toAddMonoidHom).comp (orderDA p K).symm.toLinearMap

lemma mark_coe (x : 𝓞 K) :
    mark p K l (algebraMap (𝓞 K) T x) = DA.ι p (OKMod.mk K l x) := by
  rw [mark,LinearMap.comp_apply,LinearEquiv.coe_coe,orderDA_symm,DA.map_ι]; rfl

lemma surj : Function.Surjective (mark p K l) := by
  intro x
  change x ∈ (mark p K l).range
  induction x using DA.induction_on with
  | smul a d =>
    obtain ⟨x,rfl⟩ := OKMod.surjective_mk K l d
    exact Submodule.smul_mem _ a ⟨_,mark_coe p K l x⟩
  | add _ _ h k => exact Submodule.add_mem _ h k

lemma const (x : T) :
    DA.map p (AddMonoidHom.pi fun _ : Unit => AddMonoidHom.id D) (mark p K l x) =
      page p K Unit l (fun _ => x) := by
  induction x using order_induction with
  | coe x =>
    rw [mark_coe,DA.map_ι]; exact (page_coe p K Unit l (fun _ => x)).symm
  | add x y h k =>
    rw [map_add,map_add,h,k,← map_add]; rfl
  | smul a x h =>
    rw [map_smul,map_smul,h,← map_smul]; rfl

lemma ker (x : T) : mark p K l x = 0 ↔ ((l:ℕ) : T) ∣ x := by
  constructor
  · intro h
    have hc := (const p K l x).symm
    rw [h,map_zero] at hc
    exact ((page_eq_zero ..).mp hc) ()
  · rintro ⟨y,rfl⟩
    rw [← nsmul_eq_mul, map_nsmul]
    exact DA.nsmul_eq_zero p (fun d => by simp [nsmul_eq_mul]) _

lemma base {k} (hk : (l:ℕ) = p^k) (I : Type) (e : (I → A) ≃ₗ[A] T) :
    Mold.Casting ((mark p K l).comp e.toLinearMap) k where
  onto := (surj p K l).comp e.surjective
  ker z := by
    change mark p K l (e z) = 0 ↔ _
    rw [ker]
    have h : (p : A)^k = (l:ℕ) := by rw [hk,Nat.cast_pow]
    rw [h]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨e.symm x,e.injective (by rw [hx,map_smul,e.apply_symm_apply,
        Nat.cast_smul_eq_nsmul,nsmul_eq_mul])⟩
    · rintro ⟨z,rfl⟩
      rw [map_smul,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
      exact dvd_mul_right _ _

variable [NumberField K]

lemma coordinates :
    ∃ (I : Type), Finite I ∧ Nonempty ((I → A) ≃ₗ[A] T) :=
  ⟨Module.Free.ChooseBasisIndex ℤ (𝓞 K), inferInstance,
    ⟨((Module.Free.chooseBasis ℤ (𝓞 K)).baseChange A).equivFun.symm.trans
      (Algebra.IsPushout.equiv ..).toLinearEquiv⟩⟩

open Measurements Measurements.Reading

local notation "cut" => Measurements.Reading.slice p

theorem branchRail [ProfileAPI] (σ : K →+* Cp p) (q : ℕ)
    {k} (hk : (l:ℕ) = p^k) {a : ℚ}
    (h : ((l:ℕ) : T) ∈ cut (AinfOrder.branch p σ 0 ^ q) (a * Real.log p)) :
    ∃ rs : List (Row p D), ∀ x d, d ≤ a * Real.log p →
      (inc p _ (mark p K l x) ∈ imageAt rs d ↔
        x ∈ cut (AinfOrder.branch p σ 0 ^ q) d) := by
  classical
  obtain ⟨I,_,⟨e⟩⟩ := coordinates p K
  let y (i : I) := e (Pi.single i 1)
  have eq (z d) : z ∈ (branch σ q y).ball d ↔
      e z ∈ cut (AinfOrder.branch p σ 0 ^ q) d := by
    change combine p y z ∈ cut (AinfOrder.branch p σ 0 ^ q) d ↔ _
    rw [show combine p y = e.toLinearMap from combine_of_linear e.toLinearMap]
    exact Iff.rfl
  have hk' (z : I → A) (hz : mark p K l (e z) = 0) :
      z ∈ (branch σ q y).ball (a * Real.log p) :=
    (eq ..).mpr (Ideal.mem_of_dvd _ ((ker p K l _).mp hz) h)
  obtain ⟨rs,hr⟩ := Mold.castModel (base p K l hk I e) (valid_branch σ q y) hk'
  exact ⟨rs,fun x d hd => by
    obtain ⟨z,rfl⟩ := e.surjective x
    exact (hr z d hd).trans (eq z d)⟩

end Paper
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
