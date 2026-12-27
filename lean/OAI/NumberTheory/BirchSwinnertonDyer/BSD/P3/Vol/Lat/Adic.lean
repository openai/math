module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Lattice


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} (p : Nat.Primes)


attribute [local irreducible] Adic.Hat Frac.functor

namespace Lat

open Filter
open scoped Topology

variable (X : Lat P)

/-- The integral chart in `X.adic p`. -/
abbrev unit := Adic.Hat p X.disc

/-- The adic realization, obtained by inverting p in `X.unit p`. -/
abbrev adic := Frac.obj (some p.val) (X.unit p)

@[simp] lemma completion_form : X.form.completion p = X.unit p := rfl
@[simp] lemma completion_toQ : X.toQ.completion p = X.unit p := rfl
@[simp] lemma adic_toQ : X.toQ.adic p = X.adic p := rfl

lemma tf_disc (m : ℕ) (hm : 0 < m) : Adic.TF m X.disc := by
  apply Adic.TF.of_mono _ X.incl
  have : IsIso (m • 𝟙 X.arch.obj) := (Frac.isLocal_none_iff _).mp X.toQ.local_arch m hm
  exact inferInstanceAs (Mono (m • 𝟙 X.arch.obj))

private lemma image_div_le {Z : P.RAb} (g : Z ⟶ X.disc) (m : ℕ) (hm : 0 < m)
    (hg : g ≫ Adic.mk m X.disc = 0) :
    (Part.image ⊤ (g ≫ X.incl)).image (X.arch.scalar (m : ℝ)⁻¹) ≤ X.L := by
  have e : ExactPair (m • 𝟙 X.disc) (Adic.mk m X.disc) := .cokernel _
  have := (X.tf_disc m hm).mono
  have h : (m • 𝟙 X.disc) ≫ X.incl ≫ X.arch.scalar (m : ℝ)⁻¹ = X.incl := by
    calc
      _ = X.incl ≫ X.arch.scalar m ≫ X.arch.scalar (m : ℝ)⁻¹ := by
        simp [Scalars.natCast]
      _ = X.incl := by rw [← Scalars.mul, inv_mul_cancel₀ (by positivity), Scalars.one, Category.comp_id]
  rw [← Part.image_comp, ← e.lift_f g hg, Category.assoc, Category.assoc, h, Part.image_comp]
  exact Part.image_mono _ le_top

variable [P.Saturated]

/-- Qualitative discreteness. -/
lemma dcost_limit : Tendsto (fun r => h (X.L ⊓ X.arch.ball r) 0) (𝓝[>] 0) (𝓝 0) := by
  -- arch lattice discreteness
  exact X.discrete_limit

/-- A subset whose shrunk copies lie in the lattice is zero. -/
lemma le_zero_of_shrink {A : X.arch.obj.Part} (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (ha' : Tendsto a atTop (𝓝 0))
    (hA : ∀ n, A.image (X.arch.scalar (a n)) ≤ X.L) : A ≤ 0 := by
  have H (r : ℝ) (hr : 0 < r) : A ⊓ X.arch.ball r ≤ 0 := by
    rw [← h_eq_zero, ← nonpos_iff_eq_zero]
    have e : Tendsto (fun n => a n * r) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ha'.mul_const r, Eventually.of_forall fun n => mul_pos (ha n) hr⟩
    apply ge_of_tendsto' (X.dcost_limit.comp e)
    intro n
    have := X.arch.scalar.isIso (isUnit_iff_ne_zero.mpr (ha n).ne')
    rw [← h_image_zero _ (X.arch.scalar (a n))]
    refine h_mono (le_inf ((Part.image_mono _ inf_le_left).trans (hA n)) ?_) le_rfl
    refine (Part.image_mono _ inf_le_right).trans ?_
    rw [X.arch.gauge.image_ball_scalar, Real.norm_of_nonneg (ha n).le]
  intro U x hx
  rw [Part.zero_apply]
  apply X.arch.obj.sheaf.sep
  refine (X.arch.gauge.loc x).mono ?_
  rintro V g ⟨r, hr, h⟩
  simpa using H r hr (show (A ⊓ X.arch.ball r) (X.arch.obj.res g x) from ⟨A.res g hx, h⟩)

lemma separated : Adic.Separated p X.disc := by
  apply Preadditive.mono_of_cancel_zero
  intro Z g hg
  rw [← cancel_mono X.incl, zero_comp]
  let A := Part.image ⊤ (g ≫ X.incl)
  have pp : 1 < (p : ℕ) := p.prop.one_lt
  have h : A ≤ 0 := by
    apply X.le_zero_of_shrink (fun n => (((p : ℕ) ^ n : ℕ) : ℝ)⁻¹)
    · exact fun n => inv_pos.mpr (by positivity)
    · simp only [Nat.cast_pow]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast pp)).inv_tendsto_atTop
    · intro n
      exact X.image_div_le _ _ (pow_pos (by omega) n)
        (by rw [← Adic.Hat.ι_π, ← Category.assoc, hg, zero_comp])
  ext U x
  exact h (Part.mem_image _ (Part.top_apply x))

lemma tf_unit (n : ℕ) (hn : 0 < n) : Adic.TF n (X.unit p) := by
  have : Mono (n • 𝟙 X.form) := by
    rw [Form.mono_iff, Form.srcMap_nsmul, Form.srcMap_id]
    exact (X.tf_disc n hn).mono
  have : Mono ((Form.completionFunctor P p).map (n • 𝟙 X.form)) := by infer_instance
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at this
  exact this

/-- Embedding of the chart. -/
abbrev unitι : X.unit p ⟶ X.adic p := Frac.ι _ _

instance : Mono (X.unitι p) :=
  Frac.mono_ι (fun _ => (X.tf_unit p _ p.prop.pos).mono)

instance : Mono (Adic.ι p.val X.disc) := X.separated p

def toAdic : X.generic ⟶ X.adic p := X.toQ.toAdic p

@[simp] lemma toAdic_toQ : X.toQ.toAdic p = X.toAdic p := rfl

@[reassoc] lemma ι_toAdic :
    Frac.ι none X.disc ≫ X.toAdic p = Adic.ι p.val X.disc ≫ X.unitι p :=
  X.toQ.ι_toAdic p

instance : Mono (X.toAdic p) := by
  have e : X.toAdic p ≫ Frac.ι none _ =
      (Frac.functor none).map (Adic.ι p.val X.disc ≫ X.unitι p) := by
    apply Frac.hom_ext (Frac.isLocal_obj _ _)
    rw [Frac.ι_map, ι_toAdic_assoc, Category.assoc]
  exact mono_of_mono_fac e

instance : Mono (X.toQ.toAdic p) := inferInstanceAs (Mono (X.toAdic p))

variable {X} {Y Z : Lat P}

open QForm

def Hom.adic (f : X ⟶ Y) : X.adic p ⟶ Y.adic p := adicMap (X := X.toQ) (Y := Y.toQ) p f.toQ

@[simp] lemma adicMap_toQ (f : X ⟶ Y) : adicMap p f.toQ = f.adic p := rfl

lemma adic_injective : Function.Injective (fun f : X ⟶ Y => f.adic p) :=
  fun _ _ h => toQ_injective (adicMap_injective p h)

lemma adic_integral (f : X ⟶ Y) (hf : f.Integral) :
    f.adic p = (Frac.functor (some p.val)).map (Adic.Hat.map p (f.disc hf)) := by
  rw [← adicMap_toQ, ← homQ_form f hf, adicMap_homQ, form_srcMap]

@[reassoc] lemma unitι_adic (f : X ⟶ Y) (hf : f.Integral) :
    X.unitι p ≫ f.adic p = Adic.Hat.map p (f.disc hf) ≫ Y.unitι p := by
  rw [adic_integral p f hf]
  exact Frac.ι_map ..

@[reassoc] lemma toAdic_naturality (f : X ⟶ Y) :
    f.generic ≫ Y.toAdic p = X.toAdic p ≫ f.adic p :=
  QForm.toAdic_naturality p f.toQ

variable (P) in
@[instance_reducible] def adicFunctor : Lat P ⥤ P.RAb :=
  { toQFunctor P ⋙ QForm.adicFunctor P p with
    obj := Lat.adic p
    map := Hom.adic p }

instance : (adicFunctor P p).Additive :=
  inferInstanceAs ((toQFunctor P ⋙ QForm.adicFunctor P p).Additive)

instance : (adicFunctor P p).Faithful where
  map_injective h := adic_injective p h

@[simp] theorem adicFunctor_obj : (adicFunctor P p).obj X = (X.adic p) := rfl

@[simp] theorem adicFunctor_map (f : X ⟶ Y) : (adicFunctor P p).map f = Hom.adic p f := rfl

@[simp] theorem id_adic :
    Hom.adic p (𝟙 X) = 𝟙 (X.adic p) :=
  (adicFunctor P p).map_id ..

@[simp] theorem comp_adic (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.adic p (f ≫ g) = Hom.adic p f ≫ Hom.adic p g :=
  (adicFunctor P p).map_comp ..

@[simp] theorem zero_adic :
    Hom.adic p (0 : X ⟶ Y) = 0 :=
  (adicFunctor P p).map_zero ..

@[simp] theorem add_adic (f g : X ⟶ Y) :
    Hom.adic p (f + g) = Hom.adic p f + Hom.adic p g :=
  (adicFunctor P p).map_add ..

@[simp] theorem neg_adic (f : X ⟶ Y) :
    Hom.adic p (-f) = -Hom.adic p f :=
  (adicFunctor P p).map_neg ..

@[simp] theorem sub_adic (f g : X ⟶ Y) :
    Hom.adic p (f - g) = Hom.adic p f - Hom.adic p g :=
  (adicFunctor P p).map_sub ..

@[simp] theorem nsmul_adic (f : X ⟶ Y) (n : ℕ) :
    Hom.adic p (n • f) = n • Hom.adic p f :=
  (adicFunctor P p).map_nsmul ..

@[simp] theorem zsmul_adic (f : X ⟶ Y) (n : ℤ) :
    Hom.adic p (n • f) = n • Hom.adic p f :=
  (adicFunctor P p).map_zsmul ..

@[simp] theorem sum_adic {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    Hom.adic p (∑ i ∈ s, f i) = ∑ i ∈ s, Hom.adic p (f i) :=
  (adicFunctor P p).map_sum ..

instance (f : X ⟶ Y) [IsIso f] : IsIso (Hom.adic p f) :=
  inferInstanceAs (IsIso ((adicFunctor P p).map f))

@[simp] theorem inv_adic (f : X ⟶ Y) [IsIso f] :
    Hom.adic p (inv f) = inv (Hom.adic p f) :=
  (adicFunctor P p).map_inv ..

def adicIso (e : X ≅ Y) : (X.adic p) ≅ (Y.adic p) :=
  (adicFunctor P p).mapIso e

@[simp] theorem adicIso_hom (e : X ≅ Y) :
    (adicIso p e).hom = Hom.adic p e.hom := rfl

@[simp] theorem adicIso_inv (e : X ≅ Y) :
    (adicIso p e).inv = Hom.adic p e.inv := rfl

@[reassoc] lemma left_unitι_adic (f : X ⟶ Y) :
    Adic.Hat.map p f.left ≫ X.unitι p ≫ f.adic p = Adic.Hat.map p f.right ≫ Y.unitι p := by
  have h := congrArg (fun g : f.domLat ⟶ Y => f.domLat.unitι p ≫ g.adic p) f.domLeft_comp
  rw [comp_adic, unitι_adic_assoc p _ f.integral_domLeft, unitι_adic p _ f.integral_domRight,
      f.domLeft_disc, f.domRight_disc] at h
  exact h

end Lat

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
