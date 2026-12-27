module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Zero-semistable objects and clear cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject

universe u
variable {A : Arith.{u}} {X Y Z : A.C}

theorem neutral_of_degree (h : deg X = 0) (h' : ∀ S : Subobject X, subdeg S ≤ 0) :
    Neutral X := by
  have hb : Bundle X :=
    ⟨fun S hs => isZero_of_mass_deg (len_of_isZero hs) (h' _)⟩
  exact ⟨h, h'⟩

theorem deg_eq_zero (X : A.C) [Neutral X] : deg X = 0 :=
  Neutral.deg_zero

theorem subdeg_nonpos [Neutral X] (S : Subobject X) : subdeg S ≤ 0 :=
  Neutral.deg_sub S

theorem cutDeg_nonpos [Neutral X] (U : Cut X) : cutDeg U ≤ 0 :=
  subdeg_nonpos _

theorem deg_nonpos_of_mono (f : X ⟶ Y) [Mono f] [Neutral Y] : deg X ≤ 0 := by
  rw [← subdeg_mk f]
  exact subdeg_nonpos _

theorem deg_nonneg_of_epi (f : X ⟶ Y) [Epi f] [Neutral X] : 0 ≤ deg Y := by
  have h := deg_nonpos_of_mono (kernel.ι f)
  rwa [deg_kernel, deg_eq_zero X, Subobject.image_eq_top_iff.mpr inferInstance,
      subdeg_top, sub_nonpos] at h

theorem neutral_of_mono (f : X ⟶ Y) [Mono f] [Neutral Y] (h : 0 ≤ deg X) :
    Neutral X :=
  neutral_of_degree ((deg_nonpos_of_mono f).antisymm h)
    (fun S => deg_nonpos_of_mono (S.arrow ≫ f))

theorem neutral_of_epi (f : X ⟶ Y) [Epi f] [Neutral X] (h : deg Y ≤ 0) :
    Neutral Y := by
  apply neutral_of_degree (h.antisymm (deg_nonneg_of_epi f))
  intro S
  have hh := deg_nonneg_of_epi (f ≫ S.proj)
  rw [deg_quot, sub_nonneg] at hh
  exact hh.trans h

theorem Neutral.of_iso (e : X ≅ Y) (hy : Neutral Y) : Neutral X :=
  neutral_of_mono e.hom (deg_nonneg_of_epi e.inv)

theorem Neutral.of_isZero (h : IsZero X) : Neutral X :=
  neutral_of_degree (deg_of_isZero h) fun S => (deg_of_isZero (h.of_mono S.arrow)).le

instance : Neutral (0 : A.C) := .of_isZero (isZero_zero _)

theorem neutral_of_shortExact {s : ShortComplex A.C} (h : s.ShortExact)
    (h1 : Neutral s.X₁) (h3 : Neutral s.X₃) : Neutral s.X₂ := by
  apply neutral_of_degree
  · rw [deg_shortExact h, deg_eq_zero s.X₁, deg_eq_zero s.X₃, add_zero]
  intro S
  have := h.mono_f
  have hpre : subdeg (S ⊓ kernelSubobject s.g) ≤ 0 := by
    rw [inf_comm, ← s.exact_iff_image_eq_kernel.mp h.exact, ← Subobject.push_pull,
      subdeg_push_mono]
    exact subdeg_nonpos _
  have hh := subdeg_nonpos (S.push s.g)
  rw [subdeg_push, sub_nonpos] at hh
  exact hh.trans hpre

instance [hx : Neutral X] [hy : Neutral Y] : Neutral (X ⊞ Y) := by
  let s : ShortComplex A.C := .mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd
  have h : s.Splitting := ⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩
  exact neutral_of_shortExact h.shortExact hx hy

instance {ι : Type*} [Finite ι] (B : ι → A.C) [hb : ∀ i, Neutral (B i)] :
    Neutral (⨁ B) := by
  classical
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
    · exact .of_isZero ((IsZero.iff_id_eq_zero _).mpr
        (biproduct.hom_ext _ _ (fun j => isEmptyElim j)))
    let := Fintype.ofFinite ι
    have hlt : Nat.card {j : ι // j ≠ i} < n := by
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := i) (by simp)
    have h' : Neutral (⨁ fun j : {j : ι // j ≠ i} => B j.val) := ih _ hlt _ rfl
    exact neutral_of_shortExact (.mk' (ShortComplex.exact_cokernel (biproduct.ι B i))
          (inferInstanceAs (Mono (biproduct.ι B i)))
          (inferInstanceAs (Epi (cokernel.π (biproduct.ι B i)))))
      (hb i) (h'.of_iso (cokernelBiproductιIso B i))

section Objects
variable [Neutral X]

theorem neutral_sub {S : Subobject X} (hs : 0 ≤ subdeg S) : Neutral (S : A.C) :=
  neutral_of_mono S.arrow hs

theorem neutral_quot {S : Subobject X} (hs : 0 ≤ subdeg S) : Neutral S.quot :=
  neutral_of_epi S.proj (by rw [deg_quot, sub_nonpos, deg_eq_zero]; exact hs)

theorem saturated_of_nonneg {S : Subobject X} (hs : 0 ≤ subdeg S) :
    Saturated S :=
  (neutral_quot hs).toBundle

theorem clear_of_nonneg {U : Cut X} (hu : Rational U) (h : 0 ≤ cutDeg U) :
    Clear U :=
  ⟨hu, (cutDeg_nonpos U).antisymm h⟩

theorem clear_liftCut {S : Subobject X} (hs : 0 ≤ subdeg S) :
    Clear (liftCut S) :=
  clear_of_nonneg (rational_liftCut S) (hs.trans (subdeg_le_cutDeg S))

theorem Clear.neutral {U : Cut X} (hu : Clear U) : Neutral (sat U : A.C) :=
  neutral_sub hu.cutDeg_zero.ge

theorem Clear.quot {U : Cut X} (hu : Clear U) : Neutral (sat U).quot :=
  neutral_quot hu.cutDeg_zero.ge

variable [Neutral Y]

theorem subdeg_image_eq_zero (f : X ⟶ Y) : subdeg (imageSubobject f) = 0 := by
  apply (subdeg_nonpos _).antisymm
  rw [subdeg_image, sub_nonneg, deg_eq_zero X]
  exact deg_nonpos_of_mono (kernel.ι f)

theorem saturated_image (f : X ⟶ Y) : Saturated (imageSubobject f) :=
  saturated_of_nonneg (subdeg_image_eq_zero f).ge

instance (f : X ⟶ Y) : Neutral (kernel f) :=
  neutral_of_mono (kernel.ι f) (by
    rw [deg_kernel, deg_eq_zero X, subdeg_image_eq_zero, sub_zero])

instance (f : X ⟶ Y) : Neutral (cokernel f) :=
  neutral_of_epi (cokernel.π f) (by
    rw [deg_cokernel, deg_eq_zero Y, subdeg_image_eq_zero, sub_zero])

instance (f : X ⟶ Y) : Neutral (image f) :=
  neutral_of_mono (image.ι f) (deg_nonneg_of_epi (factorThruImage f))

theorem neutral_imageSubobject (f : X ⟶ Y) : Neutral (imageSubobject f : A.C) :=
  neutral_sub (subdeg_image_eq_zero f).ge

theorem epi_generic_iff (f : X ⟶ Y) : Epi (A.η.map f) ↔ Epi f := by
  rw [← Subobject.image_eq_top_iff, ← Subobject.image_eq_top_iff, ← liftCut_image,
    ← top_le_iff, ← top_le_iff, (saturated_image f).le_iff, liftCut_top]

theorem isIso_generic_iff (f : X ⟶ Y) : IsIso (A.η.map f) ↔ IsIso f := by
  refine ⟨fun h => ?_, fun _ => inferInstance⟩
  have := (mono_generic_iff f).mp inferInstance
  have := (epi_generic_iff f).mp inferInstance
  exact isIso_of_mono_of_epi _

theorem Rational.cutDeg_push_of_mono (f : X ⟶ Y) [Mono f] {U : Cut X} (hu : Rational U) :
    cutDeg (pushCut f U) = cutDeg U :=
  hu.cutDeg_push_mono f (saturated_image f)

theorem Rational.cutDeg_pull_of_epi (f : X ⟶ Y) [Epi f] {V : Cut Y} (hv : Rational V) :
    cutDeg (pullCut f V) = cutDeg V := by
  rw [hv.cutDeg_pull_epi, deg_eq_zero, add_zero]

omit [Neutral Y] in
theorem subdeg_le_push (f : X ⟶ Y) (S : Subobject X) : subdeg S ≤ subdeg (S.push f) := by
  rw [subdeg_push]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (subdeg_nonpos _))

theorem subdeg_le_pull (f : X ⟶ Y) (T : Subobject Y) : subdeg T ≤ subdeg (T.pull f) :=
  calc
    _ = subdeg (⊤ : Subobject X) + subdeg T := by rw [subdeg_top, deg_eq_zero, zero_add]
    _ = subdeg (Subobject.push f ⊤ ⊔ T) + subdeg (T.pull f) := by
      rw [← subdeg_exchange f, top_inf_eq]
    _ ≤ _ := add_le_of_nonpos_left (subdeg_nonpos _)

end Objects

theorem Rational.cutDeg_le_push [Neutral X] (f : X ⟶ Y) {U : Cut X} (hu : Rational U) :
    cutDeg U ≤ cutDeg (pushCut f U) :=
  (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (cutDeg_nonpos _))).trans
    (hu.cutDeg_push_ge f)

theorem Rational.cutDeg_le_pull [Neutral X] [Neutral Y] (f : X ⟶ Y)
    {V : Cut Y} (hv : Rational V) : cutDeg V ≤ cutDeg (pullCut f V) := by
  rw [← subdeg_sat, ← subdeg_sat (pullCut _ _), hv.sat_pull]
  exact subdeg_le_pull _ _

@[simp] theorem clear_bot (X : A.C) [Bundle X] : Clear (⊥ : Cut X) :=
  ⟨rational_bot X, cutDeg_bot X⟩

@[simp] theorem clear_top (X : A.C) [Neutral X] : Clear (⊤ : Cut X) :=
  ⟨rational_top X, (cutDeg_top X).trans (deg_eq_zero X)⟩

variable [Neutral X] [Neutral Y]
variable {U V : Cut X}

theorem Clear.push (h : Clear U) (f : X ⟶ Y) : Clear (pushCut f U) :=
  clear_of_nonneg (h.rational.push f) (h.cutDeg_zero.ge.trans (h.rational.cutDeg_le_push f))

theorem Clear.pull (h : Clear U) (f : Y ⟶ X) : Clear (pullCut f U) :=
  clear_of_nonneg (h.rational.pull f) (h.cutDeg_zero.ge.trans (h.rational.cutDeg_le_pull f))

theorem Clear.sat_push (h : Clear U) (f : X ⟶ Y) :
    sat (pushCut f U) = (sat U).push f :=
  (saturated_of_nonneg (h.cutDeg_zero.ge.trans (subdeg_le_push f (sat U)))).sat_eq
    (by rw [liftCut_push, h.rational.liftCut_sat])

theorem clear_push_iff (f : X ⟶ Y) [Mono f] : Clear (pushCut f U) ↔ Clear U := by
  refine ⟨fun h => ?_, fun h => h.push f⟩
  rw [← pullCut_pushCut_of_mono f U]
  exact h.pull f

theorem clear_pull_iff (f : Y ⟶ X) [Epi f] : Clear (pullCut f U) ↔ Clear U := by
  refine ⟨fun h => ?_, fun h => h.pull f⟩
  rw [← pushCut_pullCut_of_epi f U]
  exact h.push f

theorem Clear.cutDeg_le_inf (hv : Clear V) (hu : Rational U) :
    cutDeg U ≤ cutDeg (U ⊓ V) := by
  have h := hu.supermodular hv.rational
  rw [hv.cutDeg_zero, add_zero] at h
  exact h.trans (add_le_of_nonpos_left (cutDeg_nonpos _))

theorem Clear.cutDeg_le_sup (hv : Clear V) (hu : Rational U) :
    cutDeg U ≤ cutDeg (U ⊔ V) := by
  have h := hu.supermodular hv.rational
  rw [hv.cutDeg_zero, add_zero] at h
  exact h.trans (add_le_of_nonpos_right (cutDeg_nonpos _))

theorem Clear.inf (hu : Clear U) (hv : Clear V) : Clear (U ⊓ V) :=
  clear_of_nonneg (hu.rational.inf hv.rational)
    (hu.cutDeg_zero.ge.trans (hv.cutDeg_le_inf hu.rational))

theorem Clear.sup (hu : Clear U) (hv : Clear V) : Clear (U ⊔ V) :=
  clear_of_nonneg (hu.rational.sup hv.rational)
    (hu.cutDeg_zero.ge.trans (hv.cutDeg_le_sup hu.rational))

theorem Clear.sat_sup (hu : Clear U) (hv : Clear V) :
    sat (U ⊔ V) = sat U ⊔ sat V := by
  have hs : Saturated (sat U ⊔ sat V) :=
    (hu.rational.supermodular_le_iff hv.rational).mp (by
      rw [(hu.sup hv).cutDeg_zero, (hu.inf hv).cutDeg_zero, hu.cutDeg_zero, hv.cutDeg_zero])
  exact hs.sat_eq (by rw [liftCut_sup, hu.rational.liftCut_sat, hv.rational.liftCut_sat])

theorem isClosed_clear (X : A.C) [Neutral X] :
    IsClosed {U : Cut X | Clear U} := by
  have e (U : Cut X) : Clear U ↔ Rational U ∧ 0 ≤ cutDeg U :=
    ⟨fun h => ⟨h.rational, h.cutDeg_zero.ge⟩, fun h => clear_of_nonneg h.1 h.2⟩
  simp_rw [e]
  exact isClosed_cutDeg _ _

theorem clear_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → Cut X}
    (hp : Filter.Tendsto P l (nhds U)) (h : ∀ᶠ i in l, Clear (P i)) : Clear U :=
  (isClosed_clear X).mem_of_tendsto hp h

theorem clear_finset_sup {ι : Type*} {s : Finset ι} {P : ι → Cut X}
    (h : ∀ i ∈ s, Clear (P i)) : Clear (s.sup P) :=
  Finset.sup_induction (clear_bot X) (fun _ h₁ _ h₂ => h₁.sup h₂) h

theorem clear_sSup {s : Set (Cut X)} (h : ∀ U ∈ s, Clear U) :
    Clear (sSup s) := by
  classical
  have e : sSup s = ⨆ U : s, (U : Cut X) := by rw [sSup_eq_iSup, iSup_subtype]
  rw [e]
  exact clear_of_tendsto (tendsto_finset_sup _)
    (Filter.Eventually.of_forall fun _ => clear_finset_sup fun U _ => h _ U.2)

theorem clear_iSup {ι : Sort*} {P : ι → Cut X} (h : ∀ i, Clear (P i)) :
    Clear (⨆ i, P i) := by
  rw [← sSup_range]
  apply clear_sSup
  rintro _ ⟨i, rfl⟩
  exact h i

theorem clear_finset_inf {ι : Type*} {s : Finset ι} {P : ι → Cut X}
    (h : ∀ i ∈ s, Clear (P i)) : Clear (s.inf P) :=
  Finset.inf_induction (clear_top X) (fun _ h₁ _ h₂ => h₁.inf h₂) h

theorem clear_sInf {s : Set (Cut X)} (h : ∀ U ∈ s, Clear U) :
    Clear (sInf s) := by
  classical
  have e : sInf s = ⨅ U : s, (U : Cut X) := by rw [sInf_eq_iInf, iInf_subtype]
  rw [e]
  exact clear_of_tendsto (tendsto_finset_inf _)
    (Filter.Eventually.of_forall fun _ => clear_finset_inf fun U _ => h _ U.2)

theorem clear_iInf {ι : Sort*} {P : ι → Cut X} (h : ∀ i, Clear (P i)) :
    Clear (⨅ i, P i) := by
  rw [← sInf_range]
  apply clear_sInf
  rintro _ ⟨i, rfl⟩
  exact h i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
