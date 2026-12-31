module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.ArithmeticGeometry.Langlands.LabelPower
import OAI.GroupTheory.Langlands.GC.Character

/-!
# Algebraic Hecke characters with coefficients

We absorb archimedean signs into the smooth part, and use **geometric** normalization
on ideles throughout this module: the arithmetic avatar at a local Weil element should
correspond to this smooth part on its *geometric* local class. Similarly a Galois avatar
corresponds to the corrected p-adic character under *geometric* reciprocity.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open Topology Filter

/-- The data of an algebraic Hecke character. -/
structure AlgHeckeChar (F A : Type) [Field F] [NumberField F] [Field A] [CharZero A] where
  label : (F →+* A) → ℤ
  φ : Idele F →* Aˣ
  smooth : ∀ᶠ x in 𝓝 1, φ x = 1
  principal : ∀ x : Fˣ, φ (Idele.principal F x) = (labelPower label x)⁻¹

namespace AlgHeckeChar

open GroupTheory.Langlands

variable {F A B : Type} [Field F] [NumberField F] [Field A] [CharZero A] [Field B] [CharZero B]
  (χ : AlgHeckeChar F A)

/-- Change coefficients. -/
def map [IsAlgClosed A] (ι : A →+* B) : AlgHeckeChar F B where
  label := χ.label ∘ (embComp F ι).symm
  φ := (Units.map ι).comp χ.φ
  smooth := by
    filter_upwards [χ.smooth] with x hx
    simp [hx]
  principal x := by
    rw [MonoidHom.comp_apply, χ.principal, map_inv, labelPower_map]


@[simp] lemma label_map_embComp [IsAlgClosed A] (ι : A →+* B) (τ : F →+* A) :
    (χ.map ι).label (ι.comp τ) = χ.label τ :=
  congrArg χ.label ((embComp F ι).symm_apply_apply τ)

@[simp] lemma val_map_φ [IsAlgClosed A] (ι : A →+* B) (x : Idele F) :
    ((χ.map ι).φ x : B) = ι (χ.φ x) := rfl

section Correct
variable [TopologicalSpace A] [IsTopologicalRing A]

lemma continuous : Continuous χ.φ := by
  apply continuous_of_continuousAt_one χ.φ
  have : χ.φ =ᶠ[𝓝 1] (fun _ => 1) := χ.smooth
  exact continuousAt_const.congr this.symm

variable (a : Idele F →ₜ* Aˣ)
  (h : ∀ x, a (Idele.principal F x) = labelPower χ.label x)

/-- The idele class character obtained given correction character `a`. -/
def correct (a : Idele F →ₜ* Aˣ) (h : ∀ x, a (Idele.principal F x) = labelPower χ.label x) :
    IdeleClass F →ₜ* Aˣ :=
  IdeleClass.lift (⟨χ.φ * a.toMonoidHom, χ.continuous.mul a.continuous⟩)
    fun x => show χ.φ _ * a _ = _ by rw [χ.principal, h, inv_mul_cancel]

lemma correct_mk (x : Idele F) :
    χ.correct a h (IdeleClass.mk F x) = χ.φ x * a x := by
  rw [correct, IdeleClass.lift_mk]
  rfl

end Correct

theorem exists_of_open [IsAlgClosed A] (k : (F →+* A) → ℤ)
    (H : Subgroup (Idele F)) (hH : (H : Set (Idele F)) ∈ 𝓝 1)
    (hk : ∀ x, Idele.principal F x ∈ H → labelPower k x = 1) :
    ∃ χ : AlgHeckeChar F A, χ.label = k ∧ ∀ x ∈ H, χ.φ x = 1 := by
  have d : GC.Divisible (Additive Aˣ) := by
    intro n hn x
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : A) (Nat.pos_of_ne_zero hn)
    have hne : z ≠ 0 := by rintro rfl; rw [zero_pow hn] at hz; exact Units.ne_zero _ hz.symm
    exact ⟨.ofMul (.mk0 z hne), Additive.toMul.injective (Units.ext hz)⟩
  let q := QuotientGroup.mk' H
  let f : Additive Fˣ →+ Additive (Idele F ⧸ H) :=
    MonoidHom.toAdditive (q.comp (Idele.principal F))
  let t := MonoidHom.toAdditive (labelPower k)
  have he : ∀ x, f x = 0 → t x = 0 :=
    fun x hx => hk x.toMul ((QuotientGroup.eq_one_iff _).mp hx)
  obtain ⟨u, hu⟩ := d.extend (B := Additive (Idele F ⧸ H)) f t he
  let φ := (MonoidHom.toAdditive.symm u).comp q
  have h (x) (hx : x ∈ H) : (φ⁻¹) x = 1 := by
    have : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    simp [φ, this]
  refine ⟨⟨k, φ⁻¹, eventually_of_mem hH h, ?_⟩, rfl, h⟩
  intro x
  exact congrArg (fun y => y.toMul⁻¹) (hu (.ofMul x))

end AlgHeckeChar
end OAI.ArithmeticGeometry.Langlands
