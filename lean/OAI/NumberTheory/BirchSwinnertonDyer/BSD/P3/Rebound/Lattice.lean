module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound.Systems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.LengthImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Controlled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.ImageControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Controlled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalFull
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Rebound
open SharedCat Log P2 Vol

variable {R : Realization} {X Y Z : Raw R.A}

lemma finite_eye (X : Raw R.A) (p : Nat.Primes) (n : ℕ) :
    elen ((R.eye p n).obj X) ≠ ∞ := by
  unfold Realization.eye
  rw [R.elen_cyc_impl _ (pow_pos p.2.pos _)]
  exact ENNReal.ofReal_ne_top

lemma finite_family (U : Family X) (p : Nat.Primes) (n : ℕ) : esize (U p n) ≠ ∞ :=
  ne_top_of_le_ne_top (finite_eye X p n) (elen_le_of_mono (U p n).arrow)

structure LengthFormula (U : Family X) (q : ℝ) (T T' : R.sat.RAb) : Prop where
  nonneg : 0 ≤ q
  finite : elen T ≠ ∞
  finite' : elen T' ≠ ∞
  formula (p : Nat.Primes) (n : ℕ) :
    (esize (U p n)).toReal =
      q * Real.log (p.val ^ n : ℕ) + torsLen T (p.val ^ n) - torsLen T' (p.val ^ n)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

lemma ker_length (f : Y ⟶ Z) (p : Nat.Primes) (n : ℕ) :
    (esize (ker f p n)).toReal =
      (elen ((R.eye p n).obj Y)).toReal -
        (R.rankA.raw f * Real.log (p.val ^ n : ℕ) - torsLen (R.backlash f) (p.val ^ n)) := by
  have hn : erk ((R.eye p n).map f) ≠ ∞ :=
    ne_top_of_le_ne_top (finite_eye Y p n) (erk_le_elen_source _)
  rw [eq_sub_iff_add_eq, ← R.reduction_length _ (pow_pos p.2.pos n),
    ← ENNReal.toReal_add (finite_family _ _ _) hn, ker, esize_kernel_add_erk]

lemma length_formula_push (f : Y ⟶ Z) (g : Y ⟶ X) :
    LengthFormula (push g (ker f)) (R.rankA.raw (biprod.lift f g) - R.rankA.raw f)
      (R.backlash f) (R.backlash (biprod.lift f g)) := by
  have h := R.rankA.raw_comp_le_left (biprod.lift f g) biprod.fst
  rw [biprod.lift_fst] at h
  refine ⟨sub_nonneg.mpr h, R.backlash_finite _, R.backlash_finite _, fun p n ↦ ?_⟩
  have er : esize (ker (biprod.lift f g) p n) + esize (push g (ker f) p n) = esize (ker f p n) := by
    rw [ker_lift]
    exact esize_inf_add_esize_push _ _
  apply_fun ENNReal.toReal at er
  rw [ENNReal.toReal_add (finite_family _ _ _) (finite_family _ _ _), ker_length, ker_length] at er
  linear_combination er

theorem PP.length_formula {U : Family X} (h : PP U) : ∃ q T T', LengthFormula U q T T' :=
  let ⟨_, _, f, g, e⟩ := h
  e.symm ▸ ⟨_, _, _, length_formula_push f g⟩

def remainder (U : Family X) (q : ℝ) (p : Nat.Primes) (n : ℕ) : ℝ :=
  (esize (U p n)).toReal - q * Real.log (p.val ^ n : ℕ)

theorem LengthFormula.variation {U : Family X} {q : ℝ} {T T' : R.sat.RAb}
    (F : LengthFormula U q T T') (s : Finset Nat.Primes) (n : ℕ) :
    ∑ p ∈ s, ∑ i ∈ Finset.range n, |remainder U q p (i+1) - remainder U q p i| ≤
      (elen T).toReal + (elen T').toReal := by
  refine le_trans ?_ (add_le_add (torsLen_variation F.finite s n) (torsLen_variation F.finite' s n))
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun i _ => le_trans ?_ (abs_sub _ _)
  unfold remainder
  rw [F.formula, F.formula]
  exact (congrArg abs (by ring)).le

/-! ## Saturation -/

abbrev ambient (X : Raw R.A) : Form R.sat := (R.evalLat.obj X).form

/-- Transport to the actual reduction. -/
abbrev realized (U : Family X) (p : Nat.Primes) (n : ℕ) :
    Subobject (Adic.Red (p.val ^ n) (ambient X).src) :=
  (U p n).pull (R.redIso _ X).hom

/-- `J` is a saturated sublattice (quotient is a lattice), inducing this family of subobjects. -/
structure Saturates (U : Family X) (J : Subobject (ambient X)) : Prop where
  saturated : Mono (cokernel J.arrow).hom
  reduction (p : Nat.Primes) (n : ℕ) : realized U p n =
    imageSubobject (Adic.Red.map (p.val ^ n) (Form.srcMap J.arrow))

variable {U : Family X} {V : Family Y}
  {J : Subobject (ambient X)} {K : Subobject (ambient Y)}

open Adic

private def quotientLattice (h : Saturates U J) : Lat R.sat :=
  let C := cokernel J.arrow
  ⟨C.src, C.isForm.tgt.ban, C.hom, ⟨C.isForm, h.saturated⟩⟩

theorem Saturates.mono_red (h : Saturates U J) (m : ℕ) (hm : 0 < m) :
    Mono (Red.map m (Form.srcMap J.arrow)) := by
  have e : IsSES (Form.srcMap J.arrow) (Form.srcMap (cokernel.π J.arrow)) :=
    (IsSES.cokernel J.arrow).map (Form.srcFunctor _)
  obtain ⟨δ,-,ex⟩ := reduction_snake e m ((R.evalLat.obj X).tf_disc m hm)
  have : Mono (m • 𝟙 (cokernel J.arrow).src) := (quotientLattice h).tf_disc m hm
  exact ex.mono_iff.mpr ((isZero_kernel_of_mono _).eq_of_src δ _)

theorem Saturates.rigid (h : Saturates U J) (k : Saturates V K)
    (f : ambient X ⟶ ambient Y) (p : Nat.Primes)
    (hf : ∀ n, Subobject.MapsTo (Red.map (p.val ^ n) (Form.srcMap f))
      (realized U p n) (realized V p n)) : Subobject.MapsTo f J K := by
  rw [Subobject.MapsTo, Subobject.push_le_iff]
  apply Form.srcMap_injective
  change Form.srcMap (_ ≫ _ ≫ cokernel.π K.arrow) = _
  have : Mono (ι p.val (cokernel K.arrow).src) := (quotientLattice k).separated p
  rw [Form.srcMap_zero, ← cancel_mono (ι p.val _), zero_comp]
  refine Hat.hom_ext fun n => ?_
  rw [Category.assoc, Hat.ι_π, ← Red.mk_map, Form.srcMap_comp, Form.srcMap_comp,
    Red.map_comp, Red.map_comp, zero_comp]
  specialize hf n
  rw [Subobject.MapsTo, h.reduction, k.reduction, ← Subobject.push_top,
    ← Subobject.push_comp, Subobject.push_top] at hf
  have z := (Subobject.image_le_kernel_iff (g := Red.map (p.val ^ n)
    (Form.srcMap (cokernel.π K.arrow)))).mp (hf.trans (Subobject.image_le_kernel_iff.mpr (by
      rw [← Red.map_comp, ← Form.srcMap_comp, cokernel.condition, Form.srcMap_zero]
      exact (Red.functor (C := R.sat.RAb) (p.val ^ n)).map_zero _ _)))
  rw [Category.assoc] at z
  rw [z, comp_zero]

private lemma le {K : Subobject (ambient X)}
    (h : Saturates U J) (k : Saturates U K) : J ≤ K := by
  simpa [Subobject.MapsTo] using h.rigid k (𝟙 _) ⟨2, Nat.prime_two⟩
    (fun n ↦ by simp [Subobject.MapsTo])

theorem Saturates.unique {K : Subobject (ambient X)}
    (h : Saturates U J) (k : Saturates U K) : J = K :=
  (le h k).antisymm (le k h)

private lemma epi_image {A : Type*} [Category* A] [Abelian A] {S T U' : A}
    (a : S ⟶ T) [Epi a] (b : T ⟶ U') :
    imageSubobject (a ≫ b) = imageSubobject b := by
  rw [← Subobject.push_top, Subobject.push_comp, Subobject.push_top,
    Subobject.image_eq_top_iff.mpr inferInstance, Subobject.push_top]

private lemma sat_image (e : ambient X ⟶ ambient X) (he : e ≫ e = e) :
    Mono (cokernel (imageSubobject e).arrow).hom := by
  let i := (imageSubobject e).arrow
  have h : i ≫ (𝟙 _ - e) = 0 := by
    rw [← cancel_epi (factorThruImageSubobject e), ← Category.assoc,
      imageSubobject_arrow_comp, Preadditive.comp_sub, Category.comp_id, he, sub_self, comp_zero]
  let a := cokernel.desc i _ h
  have eq : e ≫ cokernel.π i = 0 :=
    Subobject.image_le_kernel_iff.mp ((imageSubobject e).kernel_proj.symm.le)
  have : Mono a := mono_of_mono_fac (show a ≫ cokernel.π i = 𝟙 _ by
    rw [← cancel_epi (cokernel.π i), cokernel.π_desc_assoc, Preadditive.sub_comp,
      Category.id_comp, eq, sub_zero, Category.comp_id])
  have : Mono (ambient X).hom := (R.evalLat.obj X).isLatticeMap.mono
  exact mono_of_mono_fac (Form.comm a)

private lemma realized_range (e : X ⟶ X) (p : Nat.Primes) (n : ℕ) :
    realized (range e) p n = imageSubobject (Red.map (p.val ^ n)
      (Form.srcMap ((R.evalLat.map e).form (R.integral_evalLat e)))) := by
  unfold realized range Realization.eye
  rw [← epi_image (R.redIso _ X).hom, ← R.redIso_natural, ← Subobject.push_top,
    Subobject.push_comp, Subobject.pull_push_of_mono, Subobject.push_top]
  rfl

lemma saturates_range (e : X ⟶ X) (he : e ≫ e = e) :
    Saturates (range e) (imageSubobject ((R.evalLat.map e).form (R.integral_evalLat e))) := by
  refine ⟨sat_image _ ?_, fun p n ↦ ?_⟩
  · rw [← Lat.comp_form]
    simp only [← R.evalLat.map_comp, he]
  · rw [realized_range]
    generalize (R.evalLat.map e).form (R.integral_evalLat e) = g
    rw [← epi_image (Red.map _ (Form.srcMap (factorThruImageSubobject g)))
      (Red.map _ (Form.srcMap (imageSubobject g).arrow)), ← Red.map_comp, ← Form.srcMap_comp,
      imageSubobject_arrow_comp]

theorem Split.saturates (h : Split U) : ∃! J, Saturates U J :=
  let ⟨e,he,g⟩ := h
  g ▸ ⟨_, saturates_range e he, fun _ k => k.unique (saturates_range e he)⟩

lemma controlled_ambient (X : Raw R.A) : (R.evalLat.obj X).IsControlled :=
  Lat.isControlled_evalRaw R.W.isTame_actA R.W_isControlled X

lemma tame_map (f : X ⟶ Y) : (R.evalLat.map f).IsTame := R.W.isTame_evalA f

/-- The saturation is exhibited by a controlled image lattice (with induced gauge)
of a tame, even integral, idempotent. -/
theorem Split.controlled (h : Split U) (k : Saturates U J) :
    ∃ (f : R.evalLat.obj X ⟶ R.evalLat.obj X) (I : Lat.Image f),
      f ≫ f = f ∧ f.Integral ∧ f.IsTame ∧ I.lat.IsControlled ∧
      ∃ _ : Mono (I.incl.form I.integral_incl), Subobject.mk (I.incl.form I.integral_incl) = J := by
  obtain ⟨e,he,rfl⟩ := h
  let I := (R.evalLat.map e).image
  have hi := R.integral_evalLat e
  have m : Mono (I.incl.form I.integral_incl) := by rw [Form.mono_iff, Lat.form_srcMap]; infer_instance
  refine ⟨_, I, by rw [← R.evalLat.map_comp, he], hi, tame_map e, ?_, m, ?_⟩
  · exact Lat.Controlled.image (controlled_ambient X) (controlled_ambient X)
      (tame_map e) (fun _ => I)
  · have ip := I.integral_proj.mpr hi
    have : Epi (I.proj.form ip) := by rw [Form.epi_iff, Lat.form_srcMap]; infer_instance
    rw [k.unique (saturates_range e he), ← imageSubobject_mono, ← epi_image (I.proj.form ip),
      ← Lat.comp_form]
    simp only [I.fac]

end BSD.P3.Rebound

end OAI.NumberTheory.BirchSwinnertonDyer
