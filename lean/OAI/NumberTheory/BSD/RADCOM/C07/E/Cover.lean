module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.BoxProfile
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxPartition
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

/-!
# Finite covers, subdivision, intersections

Profile clips and intensity pseudodistance.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {G : QGroup} {ι : Type*}

namespace Intensity

variable (i : Intensity G) (P Q R : Profile G)

lemma δ_triangle : i.δ P R ≤ i.δ P Q + i.δ Q R :=
  measureReal_symmDiff_le _ (i.finite _) (i.finite _)

lemma finite_symmDiff : i.μ (symmDiff P.hypo Q.hypo) ≠ ⊤ :=
  ((P.isBounded_hypo.union Q.isBounded_hypo).subset symmDiff_subset_union).measure_lt_top.ne

lemma δ_inf_right : i.δ (P ⊓ R) (Q ⊓ R) ≤ i.δ P Q := by
  unfold δ
  rw [Profile.hypo_inf, Profile.hypo_inf, ← inter_symmDiff_distrib_right]
  exact measureReal_mono inter_subset_left (i.finite_symmDiff _ _)

lemma δ_inf_left : i.δ (P ⊓ Q) (P ⊓ R) ≤ i.δ Q R := by
  rw [inf_comm P, inf_comm P]
  exact i.δ_inf_right ..

lemma δ_eq_zero : i.δ P Q = 0 ↔ P.hypo =ᵐ[i.μ] Q.hypo := by
  rw [δ, measureReal_eq_zero_iff (i.finite_symmDiff _ _), measure_symmDiff_eq_zero_iff]

lemma m_congr {P Q} (h : i.δ P Q = 0) : i.m P = i.m Q :=
  measureReal_congr ((i.δ_eq_zero ..).mp h)

lemma M_congr {P Q} (h : i.δ P Q = 0) : i.M P = i.M Q :=
  setIntegral_congr_set ((i.δ_eq_zero ..).mp h)

lemma m_sup_of_disjoint {P Q : Profile G} (h : Disjoint P Q) :
    i.m (P ⊔ Q) = i.m P + i.m Q := by
  rw [← m_sup_add_m_inf, h.eq_bot, bot_eq_zero, m_zero, add_zero]

lemma M_sup_of_disjoint {P Q : Profile G} (h : Disjoint P Q) :
    i.M (P ⊔ Q) = i.M P + i.M Q := by
  rw [← M_sup_add_M_inf, h.eq_bot, bot_eq_zero, M_zero, add_zero]

end Intensity

lemma Profile.map_sup_disjoint {M : Type*} [AddCommMonoid M]
    (m : Profile G → M) (h0 : m 0 = 0)
    (hdisj : ∀ {P Q}, Disjoint P Q → m (P ⊔ Q) = m P + m Q)
    {F : ι → Profile G} (h : Pairwise (fun a b => Disjoint (F a) (F b)))
    (s : Finset ι) : m (s.sup F) = ∑ a ∈ s, m (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sum_empty]; exact h0
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, hdisj, ih]
    exact Finset.disjoint_sup_right.mpr fun _ hb => h (ne_of_mem_of_not_mem hb ha).symm

namespace Intensity

variable (i : Intensity G)

lemma m_sup_disjoint {F : ι → Profile G}
    (h : Pairwise (fun a b => Disjoint (F a) (F b))) (s : Finset ι) :
    i.m (s.sup F) = ∑ a ∈ s, i.m (F a) :=
  Profile.map_sup_disjoint i.m i.m_zero i.m_sup_of_disjoint h s

lemma M_sup_disjoint {F : ι → Profile G}
    (h : Pairwise (fun a b => Disjoint (F a) (F b))) (s : Finset ι) :
    i.M (s.sup F) = ∑ a ∈ s, i.M (F a) :=
  Profile.map_sup_disjoint i.M i.M_zero i.M_sup_of_disjoint h s

end Intensity

namespace Box

variable {A B : Box}

lemma disjoint_profile (h : A.Disj B.band) :
    Disjoint (A.profile (G := G)) B.profile :=
  (Profile.disjoint_iff_support_disjoint ..).mpr
    (h.disjoint_strip.mono A.support_profile_subset B.support_profile_subset)

lemma exists_or_disjoint_profile (A B : Box) :
    Disjoint (A.profile (G := G)) B.profile ∨
      ∃ C : Box, C ≤ A ∧ C ≤ B ∧ A.profile (G := G) ⊓ B.profile = C.profile := by
  by_cases h : A.Disj B.band
  · exact .inl (disjoint_profile h)
  let C : Box := ⟨A.band.inter B.band h, A.h ⊓ B.h, le_inf A.h_nonneg B.h_nonneg⟩
  have ha : C ≤ A := ⟨Band.inter_le_left h, inf_le_left⟩
  have hb : C ≤ B := ⟨Band.inter_le_right h, inf_le_right⟩
  refine .inr ⟨C, ha, hb, le_antisymm ?_ (le_inf (profile_mono ha) (profile_mono hb))⟩
  refine C.le_profile_iff.mpr ⟨?_, fun z => min_le_min (A.profile_le z) (B.profile_le z)⟩
  rw [Profile.support_inf]
  have : (C.strip (G := G)) = A.strip ∩ B.strip := by
    simp only [Band.strip, C, Band.carrier_inter, preimage_inter]
  rw [this]
  exact inter_subset_inter A.support_profile_subset B.support_profile_subset

end Box

lemma Intensity.m_box_sup (i : Intensity G) {B : ι → Box}
    (hd : Pairwise (fun a b => (B a).Disj (B b).band)) (s : Finset ι) :
    i.m (s.sup fun a => (B a).profile) = ∑ a ∈ s, (B a).mass := by
  rw [m_sup_disjoint _ (fun _ _ h => Box.disjoint_profile (hd h))]
  simp only [m_profile]

namespace Band.Subdivision

variable {B : Box} {f : ι → Band} (p : B.Subdivision f) (i : Intensity G)
include p

lemma disjoint_clips (P : Profile G) :
    Pairwise fun a b => Disjoint (P ⊓ (B.withBand (f a)).profile)
      (P ⊓ (B.withBand (f b)).profile) :=
  fun _ _ h => (Box.disjoint_profile (p.disj h)).mono inf_le_right inf_le_right

variable [Fintype ι]

lemma δ_profile :
    i.δ B.profile (Finset.univ.sup fun a => (B.withBand (f a)).profile) = 0 := by
  rw [i.δ_comm, i.δ_of_le (Finset.sup_le fun a _ => Box.profile_mono (B.withBand_le (p.le a))),
    i.m_profile, i.m_box_sup (show Pairwise (fun a b =>
      (B.withBand (f a)).Disj (B.withBand (f b)).band) from p.disj),
    p.sum_withBand_mass, sub_self]

lemma δ_clips (P : Profile G) :
    i.δ (P ⊓ B.profile) (Finset.univ.sup fun a => P ⊓ (B.withBand (f a)).profile) = 0 := by
  rw [← Finset.sup_inf_distrib_left]
  exact ((i.δ_inf_left ..).trans (p.δ_profile i).le).antisymm (i.δ_nonneg ..)

lemma m_clips (P : Profile G) :
    i.m (P ⊓ B.profile) = ∑ a, i.m (P ⊓ (B.withBand (f a)).profile) :=
  (i.m_congr (p.δ_clips i P)).trans (i.m_sup_disjoint (p.disjoint_clips P) _)

lemma M_clips (P : Profile G) :
    i.M (P ⊓ B.profile) = ∑ a, i.M (P ⊓ (B.withBand (f a)).profile) :=
  (i.M_congr (p.δ_clips i P)).trans (i.M_sup_disjoint (p.disjoint_clips P) _)

end Band.Subdivision

namespace Profile

lemma exists_box_cover (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Box, (∀ B ∈ s, B.mass < ε) ∧ P ≤ s.sup Box.profile := by
  classical
  have hp : 0 < P.height + 1 := add_pos_of_nonneg_of_pos P.height_nonneg one_pos
  let e := min 0.54 (ε / (P.height + 1))
  have he : 0 < e := lt_min (by norm_num) (div_pos hε hp)
  let B (x : ℝ) : Box :=
    ⟨Band.ofEll (x - e/2) e he (min_le_left ..), P.height, P.height_nonneg⟩
  have hcover : closure P.support ⊆ ⋃ x, (B x).strip := by
    intro z _
    refine mem_iUnion.mpr ⟨z.t, ?_⟩
    change _ - _ < _ ∧ _ < _ - _ + _
    constructor <;> linarith
  obtain ⟨s, hs⟩ := P.isCompact_closure_support.elim_finite_subcover _
    (fun x => (B x).isOpen_strip) hcover
  refine ⟨s.image B, ?_, ?_⟩
  · intro C h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp h
    simp only [Box.mass, B, Band.ell_ofEll]
    have := (le_div_iff₀ hp).mp (min_le_right 0.54 (ε / (P.height + 1)))
    change e * _ ≤ _ at this
    linarith
  · intro z
    by_cases hz : P z = 0
    · rw [hz]; exact Profile.nonneg _ z
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp (hs (subset_closure hz))
    refine le_trans ?_ (Finset.le_sup (f := Box.profile) (Finset.mem_image_of_mem B hx) z)
    rw [Box.profile_of_mem _ hz]
    exact P.le_height z

lemma induction_sup_clip {P Q : Profile G} (h : P ≤ Q)
    {ε : ℝ} (hε : 0 < ε) {C : Profile G → Prop} (hp : C P)
    (step : ∀ S, P ≤ S → S ≤ Q → C S → ∀ B : Box, B.mass < ε →
      C (S ⊔ Q ⊓ B.profile)) :
    C Q := by
  classical
  obtain ⟨s, he, hs⟩ := Q.exists_box_cover hε
  suffices C (P ⊔ Q ⊓ s.sup Box.profile) by
    rwa [inf_eq_left.mpr hs, sup_eq_right.mpr h] at this
  clear hs
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sup_empty, inf_bot_eq, sup_bot_eq]
  | @insert B s _ ih =>
    rw [Finset.sup_insert, sup_comm (Box.profile B), inf_sup_left, ← sup_assoc]
    exact step _ le_sup_left (sup_le h inf_le_left)
      (ih (fun _ h' => he _ (Finset.mem_insert_of_mem h'))) B (he B (Finset.mem_insert_self ..))

lemma of_clip (P : Profile G) {ε : ℝ} (hε : 0 < ε) {C : Profile G → Prop}
    (zero : C 0) (sup : ∀ {S T}, C S → C T → C (S ⊔ T))
    (clip : ∀ B : Box, B.mass < ε → C (P ⊓ B.profile)) :
    C P :=
  induction_sup_clip (C := C) (bot_le : (⊥ : Profile G) ≤ P) hε zero
    (fun _ _ _ h B hB => sup h (clip B hB))

end Profile
end OAI.NumberTheory.BSD.RADCOM
