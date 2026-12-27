module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SubOpt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Maps and exact sequences

Euler additivity, lattice exchange, functoriality of the slope filtration
and comparisons of maximized Euler characteristics.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

variable {A : Arith} {X Y : A.C} {b s t : ℝ}

private lemma subchi_def (S : Subobject X) (b : ℝ) :
    subchi S b = subdeg S + b * SharedCat.size (liftCut S) := by
  rw [size_liftCut]
  rfl

lemma subchi_modular (S T : Subobject X) (b : ℝ) :
    subchi (S ⊓ T) b + subchi (S ⊔ T) b = subchi S b + subchi T b := by
  simp only [subchi_def, liftCut_inf, liftCut_sup]
  linarith only [subdeg_modular S T, congrArg (b * ·)
    (SharedCat.size_inf_add_size_sup (liftCut S) (liftCut T))]

lemma subchi_push (f : X ⟶ Y) (S : Subobject X) (b : ℝ) :
    subchi S b = subchi (S ⊓ kernelSubobject f) b + subchi (S.push f) b := by
  simp only [subchi_def, liftCut_inf, liftCut_push, size_pushCut, pullCut_bot, subdeg_push]
  ring

lemma subchi_push_of_mono (f : X ⟶ Y) [Mono f] (S : Subobject X) (b : ℝ) :
    subchi (S.push f) b = subchi S b := by
  simpa only [Subobject.kernel_eq_bot_iff.mpr (inferInstance : Mono f),
    inf_bot_eq, subchi_bot, zero_add] using (subchi_push f S b).symm

lemma subchi_exchange (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) (b : ℝ) :
    subchi (S ⊓ T.pull f) b + subchi (S.push f ⊔ T) b =
      subchi S b + subchi T b := by
  rw [subchi_push f (S ⊓ T.pull f), Subobject.push_inf_pull, inf_assoc,
      inf_eq_right.mpr (Subobject.kernel_le_pull f T)]
  rw [add_assoc, subchi_modular, ← add_assoc, ← subchi_push]

lemma Winning.exchange {S : Subobject X} {T : Subobject Y}
    (hS : Winning S s) (hT : Winning T s) (f : X ⟶ Y) :
    Winning (S ⊓ T.pull f) s ∧ Winning (S.push f ⊔ T) s := by
  refine ⟨winning_of_ge ?_, winning_of_ge ?_⟩ <;>
    linarith only [subchi_exchange f S T (-s), hS.value, hT.value,
      subchi_le_H0 (S ⊓ T.pull f) (-s), subchi_le_H0 (S.push f ⊔ T) (-s)]

lemma push_geSub_le (f : X ⟶ Y) (s : ℝ) :
    (geSub X s).push f ≤ geSub Y s :=
  le_sup_left.trans ((winning_geSub X s).exchange (winning_geSub Y s) f).2.le_geSub

lemma push_gtSub_le (f : X ⟶ Y) (s : ℝ) :
    (gtSub X s).push f ≤ gtSub Y s :=
  Subobject.push_le_iff_le_pull.mpr
    (((winning_gtSub X s).exchange (winning_gtSub Y s) f).1.gtSub_le.trans inf_le_right)

lemma push_geCut_le (f : X ⟶ Y) (s : ℝ) :
    pushCut f (geCut X s) ≤ geCut Y s := by
  rw [← liftCut_geSub, ← liftCut_geSub]
  unfold pushCut liftCut
  rw [← Subobject.fmap_push]
  exact Subobject.fmap_mono _ (push_geSub_le ..)

lemma push_gtCut_le (f : X ⟶ Y) (s : ℝ) :
    pushCut f (gtCut X s) ≤ gtCut Y s := by
  rw [← liftCut_gtSub, ← liftCut_gtSub]
  unfold pushCut liftCut
  rw [← Subobject.fmap_push]
  exact Subobject.fmap_mono _ (push_gtSub_le ..)

lemma H0_le_of_mono (f : X ⟶ Y) [Mono f] (b : ℝ) : H0 X b ≤ H0 Y b :=
  H0_le fun S ↦ (subchi_push_of_mono f S b).ge.trans (subchi_le_H0 ..)

lemma H0_sub_le (S : Subobject X) (b : ℝ) : H0 (S : A.C) b ≤ H0 X b :=
  H0_le_of_mono S.arrow b

lemma H0_sub_mono {S T : Subobject X} (h : S ≤ T) (b : ℝ) :
    H0 (S : A.C) b ≤ H0 (T : A.C) b :=
  H0_le_of_mono (Subobject.ofLE _ _ h) b

lemma subchi_le_chi {S : Subobject X} (h : liftCut S = ⊤) (b : ℝ) :
    subchi S b ≤ chi X b := by
  simpa only [h, cutChi_top] using subchi_le_cutChi S b

lemma H1_le_of_genEpi (f : X ⟶ Y) [Epi (A.η.map f)] (b : ℝ) : H1 Y b ≤ H1 X b := by
  obtain ⟨T,hT⟩ := exists_subchi_eq Y b
  have hlift : liftCut (Subobject.push f ⊤ ⊔ T) = ⊤ := by
    rw [top_le_iff.symm]
    refine le_trans ?_ (Subobject.fmap_mono _ le_sup_left)
    rw [Subobject.push_top, Subobject.fmap_image, Subobject.image_eq_top_iff.mpr inferInstance]
  have he := subchi_exchange f ⊤ T b
  rw [subchi_top, top_inf_eq] at he
  unfold H1
  linarith only [he, hT, subchi_le_H0 (T.pull f) b, subchi_le_chi hlift b]

lemma H1_le_of_epi (f : X ⟶ Y) [Epi f] (b : ℝ) : H1 Y b ≤ H1 X b :=
  H1_le_of_genEpi f b

lemma H1_quot_le (S : Subobject X) (b : ℝ) : H1 S.quot b ≤ H1 X b :=
  H1_le_of_epi S.proj b

lemma H0_iso (e : X ≅ Y) (b : ℝ) : H0 X b = H0 Y b :=
  (H0_le_of_mono e.hom b).antisymm (H0_le_of_mono e.inv b)

lemma H1_iso (e : X ≅ Y) (b : ℝ) : H1 X b = H1 Y b :=
  (H1_le_of_epi e.inv b).antisymm (H1_le_of_epi e.hom b)

lemma chi_iso (e : X ≅ Y) (b : ℝ) : chi X b = chi Y b := by
  rw [← H0_sub_H1, H0_iso e, H1_iso e, H0_sub_H1]

/-- Gain by enlarging the ambient lattice, bounded by its degree gain. -/
lemma H0_le_add_deg_sub (f : X ⟶ Y) [Mono f] [Epi (A.η.map f)] (b : ℝ) :
    H0 Y b ≤ H0 X b + (deg Y - deg X) := by
  have m : mass X = mass Y := by
    have := isIso_of_mono_of_epi (A.η.map f)
    exact (SharedCat.Length.std _).iso' (asIso (A.η.map f))
  have h := H1_le_of_genEpi f b
  rw [H1, H1, chi, chi, m] at h
  linarith only [h]

/-! ## Short exact sequences

The suffix `_pair` is for short exact sequences given directly as
`imageSubobject f = kernelSubobject g` (and mono, epi).
-/

section Pair

variable {Z : A.C} {f : X ⟶ Y} {g : Y ⟶ Z} [Mono f]

lemma subchi_pair (h : imageSubobject f = kernelSubobject g)
    (S : Subobject Y) (b : ℝ) :
    subchi S b = subchi (S.pull f) b + subchi (S.push g) b := by
  rw [← subchi_push_of_mono f (S.pull f), Subobject.push_pull, h, inf_comm]
  exact subchi_push ..

lemma H0_pair (h : imageSubobject f = kernelSubobject g) (b : ℝ) :
    H0 Y b ≤ H0 X b + H0 Z b :=
  H0_le fun S ↦ (subchi_pair h S b).trans_le (add_le_add (subchi_le_H0 ..) (subchi_le_H0 ..))

variable [Epi g]

lemma chi_pair (h : imageSubobject f = kernelSubobject g) (b : ℝ) :
    chi Y b = chi X b + chi Z b := by
  simpa only [Subobject.pull_top, Subobject.push_top,
    Subobject.image_eq_top_iff.mpr (inferInstance : Epi g), subchi_top] using subchi_pair h ⊤ b

lemma H1_pair (h : imageSubobject f = kernelSubobject g) (b : ℝ) :
    H1 Y b ≤ H1 X b + H1 Z b := by
  unfold H1
  linarith only [chi_pair h b, H0_pair h b]

lemma subchi_pull_pair (h : imageSubobject f = kernelSubobject g)
    (T : Subobject Z) (b : ℝ) :
    subchi (T.pull g) b = chi X b + subchi T b := by
  rw [subchi_pair h (T.pull g), Subobject.push_pull_of_epi]
  have eq : (T.pull g).pull f = ⊤ := by
    rw [Subobject.pull_eq_top_iff, h]
    exact Subobject.kernel_le_pull ..
  rw [eq, subchi_top]

lemma le_H0_pair (h : imageSubobject f = kernelSubobject g) (b : ℝ) :
    chi X b + H0 Z b ≤ H0 Y b := by
  have h1 := H1_le_of_epi g b
  unfold H1 at h1
  linarith only [chi_pair h b, h1]

omit [Epi g] in
/-- Additivity of H0 on split short exact sequences. -/
lemma H0_split_pair (h : imageSubobject f = kernelSubobject g)
    (s : Z ⟶ Y) (hs : s ≫ g = 𝟙 Z) (b : ℝ) :
    H0 Y b = H0 X b + H0 Z b := by
  refine (H0_pair h b).antisymm ?_
  obtain ⟨S,hS⟩ := exists_subchi_eq X b
  obtain ⟨T,hT⟩ := exists_subchi_eq Z b
  let U := S.push f ⊔ T.push s
  suffices U.pull f = S ∧ U.push g = T by
    have le := subchi_le_H0 U b
    rwa [subchi_pair h U, this.1, this.2, hS, hT] at le
  unfold U
  constructor
  · have eq : (T.push s).pull f = ⊥ := by
      apply Subobject.push_injective f
      rw [Subobject.push_pull, Subobject.push_bot, h, inf_comm,
          ← Subobject.push_inf_pull, ← Subobject.pull_bot, ← Subobject.pull_comp, hs,
          Subobject.pull_id, inf_bot_eq, Subobject.push_bot]
    rw [sup_comm, Subobject.pull_sup_push, eq, bot_sup_eq]
  · have eq : (S.push f).push g = ⊥ := by
      rw [Subobject.push_eq_bot_iff, ← h]
      exact Subobject.push_le_image ..
    rw [Subobject.push_sup, eq, bot_sup_eq, ← Subobject.push_comp, hs, Subobject.push_id]

end Pair

section

variable {c : ShortComplex A.C} (hc : c.ShortExact)
include hc

lemma chi_shortExact (b : ℝ) :
    chi c.X₂ b = chi c.X₁ b + chi c.X₃ b := by
  have := hc.mono_f
  have := hc.epi_g
  exact chi_pair (c.exact_iff_image_eq_kernel.mp hc.exact) b

lemma H0_shortExact (b : ℝ) :
    H0 c.X₂ b ≤ H0 c.X₁ b + H0 c.X₃ b := by
  have := hc.mono_f
  exact H0_pair (c.exact_iff_image_eq_kernel.mp hc.exact) b

lemma H1_shortExact (b : ℝ) :
    H1 c.X₂ b ≤ H1 c.X₁ b + H1 c.X₃ b := by
  have := hc.mono_f
  have := hc.epi_g
  exact H1_pair (c.exact_iff_image_eq_kernel.mp hc.exact) b

end

variable (X Y) in
private lemma biprod_exact :
    imageSubobject (biprod.inl : X ⟶ X ⊞ Y) = kernelSubobject biprod.snd := by
  let c : ShortComplex A.C := .mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd
  let sp : c.Splitting := ⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩
  exact c.exact_iff_image_eq_kernel.mp sp.shortExact.exact

@[simp] lemma chi_biprod (X Y : A.C) (b : ℝ) :
    chi (X ⊞ Y) b = chi X b + chi Y b :=
  chi_pair (biprod_exact X Y) b

@[simp] lemma H0_biprod (X Y : A.C) (b : ℝ) :
    H0 (X ⊞ Y) b = H0 X b + H0 Y b :=
  H0_split_pair (biprod_exact X Y) biprod.inr biprod.inr_snd b

@[simp] lemma H1_biprod (X Y : A.C) (b : ℝ) :
    H1 (X ⊞ Y) b = H1 X b + H1 Y b := by
  unfold H1
  rw [H0_biprod, chi_biprod]
  ring

lemma image_arrow_eq_kernel_proj (S : Subobject X) :
    imageSubobject S.arrow = kernelSubobject S.proj := by
  rw [← Subobject.push_top, ← Subobject.pull_bot,
    Subobject.push_arrow_top, Subobject.pull_proj_bot]

lemma chi_sub_quot (S : Subobject X) (b : ℝ) :
    chi X b = subchi S b + chi S.quot b :=
  chi_pair (image_arrow_eq_kernel_proj S) b

lemma H0_sub_quot (S : Subobject X) (b : ℝ) :
    H0 X b ≤ H0 (S : A.C) b + H0 S.quot b :=
  H0_pair (image_arrow_eq_kernel_proj S) b

lemma H1_sub_quot (S : Subobject X) (b : ℝ) :
    H1 X b ≤ H1 (S : A.C) b + H1 S.quot b :=
  H1_pair (image_arrow_eq_kernel_proj S) b

lemma subchi_pull_proj (S : Subobject X) (T : Subobject S.quot) (b : ℝ) :
    subchi (T.pull S.proj) b = subchi S b + subchi T b :=
  subchi_pull_pair (image_arrow_eq_kernel_proj S) T b

/-- H0 on a subobject via Euler tests in the enclosing object. -/
lemma H0_sub_le_of_le {S : Subobject X} {r : ℝ}
    (h : ∀ T ≤ S, subchi T b ≤ r) : H0 (S : A.C) b ≤ r := by
  refine H0_le fun T ↦ ?_
  rw [← subchi_push_of_mono S.arrow]
  exact h _ ((Subobject.push_mono S.arrow le_top).trans_eq (Subobject.push_arrow_top _))

lemma subchi_le_H0_sub {S T : Subobject X} (h : T ≤ S) (b : ℝ) :
    subchi T b ≤ H0 (S : A.C) b :=
  (chi_le_H0 ..).trans (H0_sub_mono h b)

lemma H0_sub_le_Hcut (S : Subobject X) (b : ℝ) :
    H0 (S : A.C) b ≤ Hcut (liftCut S) b :=
  H0_sub_le_of_le fun _ h ↦ subchi_le_Hcut (Subobject.fmap_mono _ h) b

lemma Rational.H0_sat {P : Cut X} (h : Rational P) (b : ℝ) :
    H0 (sat P : A.C) b = Hcut P b := by
  apply le_antisymm
  · exact (H0_sub_le_Hcut ..).trans_eq (by rw [h.liftCut_sat])
  · exact Hcut_le fun Q hQ hQP ↦ (hQ.subchi_sat b).ge.trans (subchi_le_H0_sub
      (hQ.sat_mono h hQP) b)

lemma Saturated.Hcut_liftCut {S : Subobject X} (h : Saturated S) (b : ℝ) :
    Hcut (liftCut S) b = H0 (S : A.C) b := by
  have r : Rational (liftCut S) := ⟨S,rfl⟩
  rw [← r.H0_sat, h.sat_liftCut]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
