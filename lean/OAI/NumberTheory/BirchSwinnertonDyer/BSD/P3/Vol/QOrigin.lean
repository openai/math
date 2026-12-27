module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]

attribute [local irreducible] Adic.Hat Frac.functor

variable (p : Nat.Primes) (v : Place ℚ)

theorem QForm.adm_completion (X : QForm P) : Adm p (X.completion p) :=
  ⟨(X.model.pc_completion p).tiny, X.lc_adic p⟩

theorem Form.adm_completion (L : Form P) : Adm p (L.completion p) :=
  L.toQ.adm_completion p

namespace Lat

variable (X : Lat P)

theorem adm_unit : Adm p (X.unit p) :=
  X.form.adm_completion p

theorem pdim_adic : pdim p (X.adic p) = X.arch.dim := by
  apply mul_right_cancel₀ (log_prime_pos p).ne'
  rw [pdim_log, (X.chart p).logDet_nat,neg_neg]
  have e : (Adic.Red p (X.unit p)).entropy = (Adic.Red p X.disc).entropy := by
    simpa only [pow_one] using entropy_iso (Adic.Hat.redIso p X.disc 1)
  rw [e]
  erw [X.isLatticeMap.entropy_cokernel_nat p p.2.pos,
    ENNReal.toReal_ofReal (mul_nonneg X.toQ.dim_arch_nonneg (log_prime_pos p).le)]
  rfl

end Lat

namespace QForm

variable (X Y : QForm P)

theorem pdim_adic : pdim p (X.adic p) = rank X :=
  ((X.pban p).pdim_iso (asIso (adicMap p X.πLat))).trans (X.lat.pdim_adic p)

variable {X Y} in
theorem image_adic (f : X ⟶ Y) :
    PBan p (image (adicMap p f)) ∧ pdim p (image (adicMap p f)) = rank.rk f := by
  have := strongEpi_of_epi (adicMap p (factorThruImage f))
  let e : (image f).adic p ≅ image (adicMap p f) :=
    image.isoStrongEpiMono (adicMap p (factorThruImage f)) (adicMap p (image.ι f))
      (by rw [← adicMap_comp,image.fac])
  refine ⟨((image f).pban p).iso e,?_⟩
  rw [← ((image f).pban p).pdim_iso e,pdim_adic, Len.rk_eq_len_image]

/-- Integral origin. -/
def origin (v : Place ℚ) (X : QForm P) : ℝ := match v with
  | .finite p => generator p.p (X.completion p)
  | .infinite _ => integralOrigin X.model.hom

omit [P.Saturated] in
lemma origin_finite : origin (.finite p) X = generator p (X.completion p) := rfl
omit [P.Saturated] in
lemma origin_infinite (w : IPlace ℚ) :
    origin (.infinite w) X = integralOrigin X.model.hom := rfl

lemma origin_chart :
    origin (.finite p) X = -(X.T.completion p).entropy.toReal -
      volR (Part.image ⊤ (X.chartι p)) := by
  let e : kernel (Frac.ι (some p.val) (X.completion p)) ≅ X.T.completion p :=
    (kernelIsKernel _).conePointUniqueUpToIso (X.exact_completionιT p).isKernel
  rw [origin_finite,generator,entropy_iso e, ← π_chartι, Part.image_comp, Part.image_top]

variable (P)

lemma lc_ses {X Y Z : QForm P} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    LC.SES (realizeMap v f) (realizeMap v g) :=
  let e := h.map (realizeFunctor P v)
  ⟨X.lc_realize v,Y.lc_realize v,Z.lc_realize v,e.zero,e.shortExact⟩

theorem realize_exact (v : Place ℚ) :
    (⊤ : ObjectProperty (QForm P)).ExactInto LC (realizeFunctor P v) where
  obj {X} _ := X.lc_realize v
  ses s := lc_ses P v s.shortExact.ses

def haar (v : Place ℚ) : Det (⊤ : ObjectProperty (QForm P)) :=
  ((haarDet P).pullback (realize_exact P v)).shift (origin v)

variable {P} {X Y}

lemma haar_eq :
    haar P v = ((haarDet P).pullback (realize_exact P v)).shift (origin v) := rfl

lemma haar_zero (hX : rank X = 0) : (haar P v).zero X = origin v X := by
  erw [haar, Det.shift_zero, Det.pullback_zero,
    haarDet_zero ((X.rank_eq_zero_realize v).mp hX),zero_add]

lemma haar_iso (f : X ⟶ Y) :
    (haar P v).iso f = logDet (realizeMap v f) + origin v Y - origin v X := rfl

lemma haar_ses {Z : QForm P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (haar P v).ses f g =
      defect (realizeMap v f) (realizeMap v g) + origin v Y - origin v X - origin v Z := rfl

lemma haar_integral {L M N : Form P} {f : L ⟶ M} {g : M ⟶ N} (h : IsSES f g) :
    (haar P v).ses (Form.homQ f) (Form.homQ g) = 0 := by
  rw [haar_ses]
  rcases v with p|w
  · change defect (adicMap p _) (adicMap p _) + _ - _ - _ = _
    rw [adicMap_homQ, adicMap_homQ]
    have e := generator_exact (L.adm_completion p) (M.adm_completion p) (N.adm_completion p)
      (h.map (Form.completionFunctor P p))
    rw [origin_finite, origin_finite, origin_finite]
    erw [e]; ring!
  · change defect (archMap _) (archMap _) + _ - _ - _ = _
    rw [archMap_homQ, archMap_homQ]
    erw [Form.defect_tgtMap h.shortExact]
    change L.integral + N.integral - M.integral + M.integral - L.integral - N.integral = 0
    ring

lemma hasSum_place {f : Place ℚ → ℝ} {a : ℝ}
    (h : HasSum (fun p : Nat.Primes => f (.finite p)) a) :
    HasSum f (a + f (.infinite default)) := by
  let e : (FPlace ℚ ⊕ IPlace ℚ) ≃ Place ℚ :=
    ⟨Sum.elim Place.finite Place.infinite, Place.toSum,
      by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩
  apply e.hasSum_iff.mp
  exact HasSum.sum h (hasSum_unique _)

theorem sum_origin (hX : rank X = 0) :
    HasSum (fun v => origin v X) (entropy X).toReal := by
  have fin : LCFinite X.model.src := X.finite_model_iff.mpr hX
  have e : X.model.src.entropy = entropy X +
      ∑' p : Nat.Primes, (X.completion p).entropy := fin.entropy_eq
  obtain ⟨hx,ht⟩ := ENNReal.add_ne_top.mp (ne_of_eq_of_ne e.symm fin)
  have a : HasSum (fun p : Nat.Primes => origin (.finite p) X)
      (-(∑' p : Nat.Primes, (X.completion p).entropy).toReal) := by
    rw [ENNReal.tsum_toReal_eq]
    · refine (ENNReal.hasSum_toReal ht).neg.congr_fun (fun p => ?_)
      exact (X.adm_completion p).generator_of_zero
        ((X.rank_eq_zero_realize (.finite p)).mp hX)
    · exact fun p => fin.hat p
  have b := hasSum_place (f := fun v => origin v X) a
  have w : origin (.infinite default) X = X.model.src.entropy.toReal :=
    Form.integral_of_isZero_tgt (X.rank_eq_zero.mp hX)
  rw [w,e,ENNReal.toReal_add hx ht,add_comm (entropy X).toReal, neg_add_cancel_left] at b
  exact b

variable {Z : QForm P} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma sum_origin_zero (hX : IsZero X) : HasSum (fun v => origin v X) 0 := by
  simpa only [entropy.len_of_isZero hX, ENNReal.toReal_zero] using
    sum_origin (rank.len_of_isZero hX)

lemma haar_iso_right (s : IsSES f g) (hX : rank X = 0) :
    (haar P v).iso g = -(haar P v).ses f g - origin v X := by
  rw [haar_iso, haar_ses, defect_of_isZero_left (lc_ses P v s)
    ((X.rank_eq_zero_realize v).mp hX)]
  ring

lemma haar_iso_left (s : IsSES f g) (hZ : rank Z = 0) :
    (haar P v).iso f = (haar P v).ses f g + origin v Z := by
  rw [haar_iso, haar_ses, defect_of_isZero_right (lc_ses P v s)
    ((Z.rank_eq_zero_realize v).mp hZ)]
  ring

lemma haar_iso_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso (realizeMap v f)] [IsIso (realizeMap v g)] :
    (haar P v).iso (f ≫ g) = (haar P v).iso f + (haar P v).iso g := by
  rw [haar_iso,haar_iso,haar_iso,realizeMap_comp,(X.lc_realize v).logDet_comp]
  ring

private lemma ses₁ {C : Type*} [Category* C] [Abelian C] {A B : C} (f : A ⟶ B) :
    IsSES (kernel.ι f) (factorThruImage f) :=
  ⟨(exactPair_comp_mono_iff (image.ι f)).mp
    (by rw [image.fac]; exact .kernel _), inferInstance, inferInstance⟩

private lemma ses₂ {C : Type*} [Category* C] [Abelian C] {A B : C} (f : A ⟶ B) :
    IsSES (image.ι f) (cokernel.π f) :=
  ⟨(exactPair_epi_comp_iff (factorThruImage f)).mp
    (by rw [image.fac]; exact .cokernel _), inferInstance, inferInstance⟩

private lemma integral_iso {L M : Form P} (f : L ⟶ M) [IsIso (Form.homQ f)] :
    IsZero (kernel f).toQ ∧ IsZero (cokernel f).toQ ∧
      ∀ v, (haar P v).iso (Form.homQ f) =
        origin v (cokernel f).toQ - origin v (kernel f).toQ := by
  have e := (Form.homQ_comp (factorThruImage f) (image.ι f)).symm
  rw [image.fac] at e
  have := mono_of_mono_fac e
  have := epi_of_epi_fac e
  have := isIso_of_mono_of_epi (Form.homQ (factorThruImage f))
  have := isIso_of_mono_of_epi (Form.homQ (image.ι f))
  have s : IsSES (Form.homQ (kernel.ι f)) (Form.homQ (factorThruImage f)) :=
    (ses₁ f).map (Form.rat P)
  have s' : IsSES (Form.homQ (image.ι f)) (Form.homQ (cokernel.π f)) :=
    (ses₂ f).map (Form.rat P)
  have h₁ := s.isIso_g_iff.mp inferInstance
  have h₂ := s'.isIso_f_iff.mp inferInstance
  refine ⟨h₁,h₂,fun v => ?_⟩
  rw [← e, haar_iso_comp, haar_iso_right v s (rank.len_of_isZero h₁),
    haar_iso_left v s' (rank.len_of_isZero h₂), haar_integral v (ses₁ f),
    haar_integral v (ses₂ f)]
  ring

lemma haar_iso_integral {L M : Form P} (f : L ⟶ M) [IsIso (Form.homQ f)] :
    (haar P v).iso (Form.homQ f) =
      origin v (cokernel f).toQ - origin v (kernel f).toQ :=
  (integral_iso f).2.2 v

private lemma sum_integral {L M : Form P} (f : L ⟶ M) [IsIso (Form.homQ f)] :
    HasSum (fun v => (haar P v).iso (Form.homQ f)) 0 := by
  obtain ⟨hk,hc,e⟩ := integral_iso f
  simpa using ((sum_origin_zero hc).sub (sum_origin_zero hk)).congr_fun e

theorem sum_iso (f : X ⟶ Y) [IsIso f] :
    HasSum (fun v => (haar P v).iso f) 0 := by
  obtain ⟨_,s,g,hs,e⟩ := Form.exists_roof (L := X.model) (M := Y.model) f
  have : IsIso (Form.homQ g) := by rw [← e]; infer_instance
  have k := (sum_integral g).sub (sum_integral s)
  rw [sub_self] at k
  exact k.congr_fun fun v => by rw [← e, haar_iso_comp]; ring

private lemma leftIso (h : IsSES f g)
    {X' Y' Z' : QForm P} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (h' : IsSES f' g')
    (b : Y ⟶ Y') (c : Z ⟶ Z') [IsIso b] [IsIso c] (e : b ≫ g' = g ≫ c) :
    ∃ a : X ⟶ X', IsIso a ∧ a ≫ f' = f ≫ b := by
  have k : (f ≫ b) ≫ g' = 0 := by rw [Category.assoc,e,h.zero_assoc,zero_comp]
  have k' : (f' ≫ inv b) ≫ g = 0 := by
    rw [← cancel_mono c, Category.assoc,← e, Category.assoc, IsIso.inv_hom_id_assoc,
      h'.zero, zero_comp]
  have := h.mono
  have := h'.mono
  refine ⟨h'.lift _ k, ⟨⟨h.lift _ k',?_,?_⟩⟩,h'.lift_f ..⟩
  · rw [← cancel_mono f, Category.assoc, h.lift_f, h'.lift_f_assoc, Category.assoc,
      IsIso.hom_inv_id,Category.comp_id,Category.id_comp]
  · rw [← cancel_mono f', Category.assoc, h'.lift_f, h.lift_f_assoc, Category.assoc,
      IsIso.inv_hom_id,Category.comp_id,Category.id_comp]

lemma exists_integral_ses (h : IsSES f g) :
    ∃ (L M N : Form P) (i : L ⟶ M) (q : M ⟶ N)
      (a : L.toQ ⟶ X) (b : M.toQ ⟶ Y) (c : N.toQ ⟶ Z),
      IsSES i q ∧ IsIso a ∧ IsIso b ∧ IsIso c ∧
      a ≫ f = Form.homQ i ≫ b ∧ b ≫ g = Form.homQ q ≫ c := by
  have := h.epi
  obtain ⟨M,s,k,hs,e⟩ := Form.exists_roof (L := Y.model) (M := Z.model) g
  have e' : Form.homQ s ≫ g = Form.homQ (factorThruImage k) ≫ Form.homQ (image.ι k) := by
    rw [← Form.homQ_comp,image.fac,e]
  have := epi_of_epi_fac e'.symm
  have hc := isIso_of_mono_of_epi (Form.homQ (image.ι k))
  have t := ses₁ k
  have u : IsSES (Form.homQ (kernel.ι k)) (Form.homQ (factorThruImage k)) :=
    t.map (Form.rat P)
  obtain ⟨a,ha,ea⟩ := leftIso u h _ _ e'
  exact ⟨_,_,_,_,_,_,_,_, t,ha,hs,hc,ea,e'⟩

theorem sum_haar (h : (⊤ : ObjectProperty (QForm P)).SES f g) :
    HasSum (fun v => (haar P v).ses f g) 0 := by
  obtain ⟨L,M,N,i,q,a,b,c,t,ha,hb,hc,e,e'⟩ := exists_integral_ses h.shortExact.ses
  have u : IsSES (Form.homQ i) (Form.homQ q) := t.map (Form.rat P)
  have k := ((sum_iso b).sub (sum_iso a)).sub (sum_iso c)
  rw [sub_self,sub_self] at k
  exact k.congr_fun fun v => by
    have d := (haar P v).naturality
      ⟨trivial,trivial,trivial,u.zero,u.shortExact⟩ h a b c e e'
    rwa [haar_integral v t, sub_zero] at d

theorem sum_ses (h : IsSES f g) : HasSum (fun v => (haar P v).ses f g) 0 :=
  sum_haar ⟨trivial,trivial,trivial,h.zero,h.shortExact⟩

lemma sum_iso_right (h : IsSES f g) (hX : rank X = 0) :
    HasSum (fun v => (haar P v).iso g) (-(entropy X).toReal) := by
  simpa only [neg_zero,zero_sub] using
    ((sum_ses h).neg.sub (sum_origin hX)).congr_fun (fun v => haar_iso_right v h hX)

lemma sum_iso_left (h : IsSES f g) (hZ : rank Z = 0) :
    HasSum (fun v => (haar P v).iso f) (entropy Z).toReal := by
  simpa only [zero_add] using
    ((sum_ses h).add (sum_origin hZ)).congr_fun (fun v => haar_iso_left v h hZ)

lemma isIso_realizeMap_iff :
    IsIso (realizeMap v f) ↔ rank (kernel f) = 0 ∧ rank (cokernel f) = 0 := by
  rw [← mono_realizeMap_iff_rank_zero v, ← epi_realizeMap_iff_rank_zero v]
  exact ⟨fun _ => ⟨inferInstance,inferInstance⟩, fun ⟨_,_⟩ => isIso_of_mono_of_epi _⟩

/-- Defect formula in degree zero. Here `iso` uses the log-determinant
formula even if `f` is only an isomorphism after realization. -/
theorem sum_logDet [IsIso (realizeMap v f)] :
    HasSum (fun w => (haar P w).iso f)
      ((entropy (cokernel f)).toReal - (entropy (kernel f)).toReal) := by
  obtain ⟨hk,hc⟩ := (isIso_realizeMap_iff v (f := f)).mp inferInstance
  rw [sub_eq_neg_add]
  refine ((sum_iso_right (ses₁ f) hk).add (sum_iso_left (ses₂ f) hc)).congr_fun (fun w => ?_)
  have : IsIso (realizeMap w (factorThruImage f)) :=
    ((ses₁ f).map (realizeFunctor P w)).isIso_g_iff.mpr
      (((kernel f).rank_eq_zero_realize w).mp hk)
  have : IsIso (realizeMap w (image.ι f)) :=
    ((ses₂ f).map (realizeFunctor P w)).isIso_f_iff.mpr
      (((cokernel f).rank_eq_zero_realize w).mp hc)
  rw [← haar_iso_comp, image.fac]

end QForm

namespace Lat

lemma origin_finite (X : Lat P) :
    QForm.origin (.finite p) X.toQ = -volR (Part.image ⊤ (X.unitι p)) :=
  generator_of_mono (X := X.unit p)

open QForm

theorem sum_logDet {X : Lat P} {Y : QForm P} (f : X.toQ ⟶ Y)
    [IsIso (realizeMap v f)] :
    HasSum (fun w => (haar P w).iso f) (entropy (cokernel f)).toReal := by
  have := mono_of_mono_realize v f
  exact sum_iso_left (.cokernel f)
    ((isIso_realizeMap_iff v (f := f)).mp inferInstance).2

theorem sum_logDet_nonneg {X : Lat P} {Y : QForm P} (f : X.toQ ⟶ Y)
    [IsIso (realizeMap v f)] :
    0 ≤ ∑' w, (haar P w).iso f := by
  rw [(sum_logDet v f).tsum_eq]
  exact ENNReal.toReal_nonneg

theorem sum_logDet_eq_zero {X : Lat P} {Y : QForm P} (f : X.toQ ⟶ Y)
    [IsIso (realizeMap v f)] :
    ∑' w, (haar P w).iso f = 0 ↔ IsIso f := by
  have := mono_of_mono_realize v f
  have k := ((isIso_realizeMap_iff v (f := f)).mp inferInstance).2
  rw [(sum_logDet v f).tsum_eq, ENNReal.toReal_eq_zero_iff,
    or_iff_left ((cokernel f).entropy_ne_top.mpr k),QForm.entropy_eq_zero,
    (IsSES.cokernel f).isIso_f_iff]

end Lat

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
