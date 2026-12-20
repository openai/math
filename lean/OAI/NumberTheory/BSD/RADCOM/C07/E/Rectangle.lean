module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelDefs
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

/-!
# Rectangle approximation in a box

The nets of rectangles used below consist of finite maxima of layers,
indexed by larger and larger finite subsets of all levels. They suffice
to exhaust a strict hypograph *and* contain each individual layer in
the tail. The latter matters for the slot kernel.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {G : QGroup}

namespace Box

variable (B : Box) (P : Profile G)

lemma measurableSet_zone (s : ℝ) : MeasurableSet (B.zone P s) :=
  B.measurableSet_strip.inter (measurableSet_le measurable_const P.measurable)

lemma zone_subset_strip (s : ℝ) : B.zone P s ⊆ B.strip := inter_subset_left

lemma isBounded_zone (s : ℝ) : Bornology.IsBounded (B.zone P s) :=
  B.isBounded_strip.subset (B.zone_subset_strip ..)

lemma zone_clip {s : ℝ} (hs : s ≤ B.h) :
    B.zone (P ⊓ B.profile) s = B.zone P s := by
  ext z
  simp only [zone, mem_inter_iff, mem_ofPred, Profile.inf_apply, le_min_iff]
  refine and_congr_right (fun hz => ?_)
  rw [B.profile_of_mem hz, and_iff_left hs]

lemma zone_sup (Q : Profile G) (s : ℝ) :
    B.zone (P ⊔ Q) s = B.zone P s ∪ B.zone Q s := by
  ext; simp [zone, and_or_left]

lemma zone_mono {P Q : Profile G} (h : P ≤ Q) (s : ℝ) : B.zone P s ⊆ B.zone Q s :=
  fun z hz => ⟨hz.1, hz.2.trans (h z)⟩

lemma zone_piece {M : Set (Z G)} (hm : MeasurableSet M) {s : ℝ} (hs : 0 < s) :
    B.zone (P.piece M) s = B.zone P s ∩ M := by
  ext z
  simp only [zone, mem_inter_iff, mem_ofPred]
  by_cases hz : z ∈ M
  · rw [P.piece_apply_of_mem hm hz, and_iff_left hz]
  · rw [P.piece_apply_of_notMem hz]
    simp only [hz, hs.not_ge, and_false]

lemma step_le_profile {M : Set (Z G)} (hM : M ⊆ B.strip) {s : ℝ} (hs : s ≤ B.h) :
    Profile.step M s ≤ B.profile :=
  Profile.step_le _ (fun _ hz => hs.trans (B.profile_of_mem (hM hz)).ge)

/-- Layer at a level in a box. -/
def layer (s : ℝ) : Profile G := Profile.step (B.zone P s) s

lemma layer_le (s : ℝ) : B.layer P s ≤ P :=
  Profile.step_le _ (fun _ hz => hz.2)

lemma layer_le_profile {s : ℝ} (hs : s ≤ B.h) :
    B.layer P s ≤ B.profile :=
  B.step_le_profile (B.zone_subset_strip ..) hs

/-- Finite maximum of layers. -/
def stairs (s : Finset (Icc 0 B.h)) : Profile G :=
  s.sup (fun x => B.layer P x)

lemma stairs_mono : Monotone (B.stairs P) := fun _ _ h => Finset.sup_mono h

lemma stairs_le (s) : B.stairs P s ≤ P :=
  Finset.sup_le (fun _ _ => B.layer_le P _)

lemma stairs_le_profile (s) : B.stairs P s ≤ B.profile :=
  Finset.sup_le (fun x _ => B.layer_le_profile P x.2.2)

lemma layer_le_stairs {x : Icc 0 B.h} {s : Finset (Icc 0 B.h)} (h : x ∈ s) :
    B.layer P x ≤ B.stairs P s :=
  Finset.le_sup (f := fun x : Icc 0 B.h => B.layer P x) h

lemma exists_stairs {P : Profile G} (hp : P ≤ B.profile) :
    ∃ s : ℕ → Finset (Icc 0 B.h), Monotone s ∧
      ∀ z, Tendsto (fun n => B.stairs P (s n) z) atTop (𝓝 (P z)) := by
  classical
  let f (x : {q : ℚ // (q : ℝ) ∈ Icc 0 B.h}) : Icc 0 B.h := ⟨x.val, x.property⟩
  obtain ⟨t, hm, ht⟩ := exists_seq_monotone_tendsto_atTop_atTop
    (Finset {q : ℚ // (q : ℝ) ∈ Icc 0 B.h})
  refine ⟨fun n => (t n).image f, fun i j h => Finset.image_subset_image (hm h), ?_⟩
  intro z
  refine tendsto_order.mpr ⟨?_, fun b hb => .of_forall (fun n =>
    (B.stairs_le P _ z).trans_lt hb)⟩
  intro b hb
  rcases lt_or_ge b 0 with hb'|hb'
  · exact .of_forall fun _ => hb'.trans_le (Profile.nonneg _ _)
  obtain ⟨q, hl, hu⟩ := exists_rat_btwn hb
  obtain ⟨hsupp, hbound⟩ := B.le_profile_iff.mp hp
  let x : {q : ℚ // (q : ℝ) ∈ Icc 0 B.h} :=
    ⟨q, hb'.trans hl.le, hu.le.trans (hbound z)⟩
  filter_upwards [ht.eventually (eventually_ge_atTop {x})] with n hn
  have hx : z ∈ B.zone P (f x) :=
    ⟨hsupp (P.mem_support.mpr (hb'.trans_lt hb)), hu.le⟩
  have he : B.layer P (f x) z = f x :=
    Profile.step_apply_of_mem (B.measurableSet_zone ..) (B.isBounded_zone ..)
      (f x).2.1 hx
  exact (hl.trans_le he.ge).trans_le
    (B.layer_le_stairs P (Finset.mem_image_of_mem f (Finset.singleton_subset_iff.mp hn)) z)

private lemma piece_layer {M : Set (Z G)} (hm : MeasurableSet M) (x : ℝ) :
    (B.layer P x).piece M = Profile.step (M ∩ B.zone P x) x := by
  classical
  have hz := B.measurableSet_zone P x
  have hb := B.isBounded_zone P x
  ext z
  rw [Profile.piece_apply _ hm, Profile.step_apply (hm.inter hz)
    (hb.subset inter_subset_right)]
  simp only [indicator, mem_inter_iff, layer, Profile.step_apply hz hb, ite_and]

private lemma sup_piece {M : Set (Z G)} (hm : MeasurableSet M) (X Y : Profile G) :
    ∃ M₁ M₂ : Set (Z G), MeasurableSet M₁ ∧ MeasurableSet M₂ ∧
      (X ⊔ Y).piece M = X.piece M₁ ⊔ Y.piece M₂ ∧ Disjoint (X.piece M₁) (Y.piece M₂) := by
  classical
  let A := {z | Y z ≤ X z}
  have ha : MeasurableSet A := measurableSet_le Y.measurable X.measurable
  refine ⟨M ∩ A, M ∩ Aᶜ, hm.inter ha, hm.inter ha.compl, ?_, ?_⟩
  · ext z
    rw [Profile.piece_apply _ hm, Profile.sup_apply,
      Profile.piece_apply _ (hm.inter ha), Profile.piece_apply _ (hm.inter ha.compl)]
    simp only [indicator, Profile.sup_apply, mem_inter_iff, A, mem_compl_iff,
      mem_ofPred, ite_and, ite_not]
    split_ifs with _ h
    · rw [max_eq_left h, max_eq_left (X.nonneg _)]
    · rw [max_eq_right (le_of_not_ge h), max_eq_right (Y.nonneg _)]
    · rw [max_self]
  · rw [Profile.disjoint_iff_support_disjoint, Profile.support_piece _ (hm.inter ha),
      Profile.support_piece _ (hm.inter ha.compl)]
    exact Set.disjoint_left.mpr fun _ h h' => h'.1.2 h.1.2

lemma induction_stairs {C : Profile G → Prop}
    (step : ∀ {x : ℝ} {M : Set (Z G)}, 0 ≤ x → x ≤ B.h →
      MeasurableSet M → M ⊆ B.strip → Profile.step M x ≤ P → C (Profile.step M x))
    (sup : ∀ {X Y}, X ≤ P → Y ≤ P → Disjoint X Y → C X → C Y → C (X ⊔ Y))
    (s : Finset (Icc 0 B.h)) :
    C (B.stairs P s) := by
  classical
  suffices ∀ M, MeasurableSet M → C ((B.stairs P s).piece M) by
    have e : (B.stairs P s).piece univ = B.stairs P s :=
      Profile.ext (fun _ => Profile.piece_apply_of_mem _ .univ trivial)
    exact e ▸ this _ .univ
  induction s using Finset.induction_on with
  | empty =>
    intro M _
    rw [stairs, Finset.sup_empty,
      bot_unique (Profile.piece_le _), bot_eq_zero, ← Profile.step_zero (S := ∅)]
    apply step le_rfl B.h_nonneg .empty (empty_subset _)
    rw [Profile.step_zero]; exact zero_le
  | @insert x s _ ih =>
    intro M hm
    change C ((((insert x s).sup _) : Profile G).piece M)
    rw [Finset.sup_insert]
    obtain ⟨M₁, M₂, h₁, h₂, e, hd⟩ := sup_piece hm (B.layer P x) (B.stairs P s)
    rw [show Finset.sup s _ = B.stairs P s from rfl, e]
    have hx : (B.layer P x).piece M₁ ≤ P :=
      (Profile.piece_le _).trans (B.layer_le _ _)
    refine sup hx ((Profile.piece_le _).trans (B.stairs_le P s)) hd ?_ (ih M₂ h₂)
    rw [piece_layer _ _ h₁] at hx ⊢
    exact step x.2.1 x.2.2 (h₁.inter (B.measurableSet_zone ..))
      (inter_subset_right.trans (B.zone_subset_strip ..)) hx

lemma induction_rectangle (hp : P ≤ B.profile) {C : Profile G → Prop}
    (step : ∀ {x : ℝ} {M : Set (Z G)}, 0 ≤ x → x ≤ B.h →
      MeasurableSet M → M ⊆ B.strip → Profile.step M x ≤ P → C (Profile.step M x))
    (sup : ∀ {X Y}, X ≤ P → Y ≤ P → Disjoint X Y → C X → C Y → C (X ⊔ Y))
    (limit : ∀ f : ℕ → Profile G, Monotone f → (∀ n, f n ≤ P) →
      (∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z))) → (∀ n, C (f n)) → C P) :
    C P := by
  obtain ⟨s, hm, ht⟩ := B.exists_stairs hp
  exact limit _ ((B.stairs_mono P).comp hm) (fun _ => B.stairs_le _ _)
    ht (fun _ => B.induction_stairs P step sup _)

end Box

namespace Profile

variable {P Q : Profile G}

lemma disjoint_hypo (h : Disjoint P Q) : Disjoint P.hypo Q.hypo := by
  rw [Set.disjoint_iff_inter_eq_empty, ← hypo_inf, h.eq_bot, bot_eq_zero, hypo_zero]

lemma iUnion_hypo {f : ℕ → Profile G} (h : ∀ n, f n ≤ P)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z))) :
    (⋃ n, (f n).hypo) = P.hypo := by
  refine (iUnion_subset fun n => hypo_mono (h n)).antisymm ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨n, hn⟩ := ((ht x.1).eventually (lt_mem_nhds hx')).exists
  exact mem_iUnion.mpr ⟨n, hx, hn⟩

lemma hypo_piece (P : Profile G) {M : Set (Z G)} (hm : MeasurableSet M) :
    (P.piece M).hypo = P.hypo ∩ Prod.fst ⁻¹' M := by
  ext x
  simp only [mem_inter_iff, mem_hypo, mem_preimage]
  by_cases h : x.1 ∈ M
  · rw [and_iff_left h, P.piece_apply_of_mem hm h]
  · rw [P.piece_apply_of_notMem h]
    simp [h]

lemma hypo_step {M : Set (Z G)} (hm : MeasurableSet M)
    (hb : Bornology.IsBounded M) {x : ℝ} (hx : 0 ≤ x) :
    (step M x).hypo = M ×ˢ Ico 0 x := by
  ext p
  simp only [mem_hypo, mem_prod, mem_Ico]
  by_cases h : p.1 ∈ M
  · rw [and_iff_right h, step_apply_of_mem hm hb hx h]
  · rw [step_apply_of_notMem h]
    simp [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure (Z G × ℝ)} {g : Z G × ℝ → E}

lemma setIntegral_hypo_sup (h : Disjoint P Q) (hp : IntegrableOn g P.hypo μ)
    (hq : IntegrableOn g Q.hypo μ) :
    ∫ x in (P ⊔ Q).hypo, g x ∂μ =
      (∫ x in P.hypo, g x ∂μ) + ∫ x in Q.hypo, g x ∂μ := by
  rw [hypo_sup]
  exact setIntegral_union (disjoint_hypo h) Q.measurableSet_hypo hp hq

lemma tendsto_setIntegral_hypo {f : ℕ → Profile G} (hm : Monotone f)
    (h : ∀ n, f n ≤ P) (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z)))
    (hp : IntegrableOn g P.hypo μ) :
    Tendsto (fun n => ∫ x in (f n).hypo, g x ∂μ) atTop
      (𝓝 (∫ x in P.hypo, g x ∂μ)) := by
  rw [← iUnion_hypo h ht] at hp ⊢
  exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_hypo _)
    (hypo_mono.comp hm) hp

end Profile
namespace Intensity

variable (i : Intensity G) {P : Profile G} {f : ℕ → Profile G}

lemma tendsto_m (hm : Monotone f) (h : ∀ n, f n ≤ P)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => i.m (f n)) atTop (𝓝 (i.m P)) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one, m] using
    Profile.tendsto_setIntegral_hypo hm h ht
      (i.integrableOn_hypo P (f := fun _ => 1) continuous_const)

lemma tendsto_δ (hm : Monotone f) (h : ∀ n, f n ≤ P)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => i.δ (f n) P) atTop (𝓝 0) := by
  simp only [δ_of_le _ (h _)]
  simpa using (tendsto_const_nhds (x := i.m P)).sub (i.tendsto_m hm h ht)

lemma tendsto_m_stairs (B : Box) (hp : P ≤ B.profile) :
    Tendsto (fun s => i.m (B.stairs P s)) atTop (𝓝 (i.m P)) := by
  apply tendsto_order.mpr
  refine ⟨?_, fun _ h => .of_forall (fun _ =>
    (i.m_mono (B.stairs_le P _)).trans_lt h)⟩
  intro a ha
  obtain ⟨s, hm, ht⟩ := B.exists_stairs hp
  have hu := i.tendsto_m ((B.stairs_mono P).comp hm) (fun _ => B.stairs_le P _) ht
  obtain ⟨n, hn⟩ := (hu.eventually (lt_mem_nhds ha)).exists
  filter_upwards [eventually_ge_atTop (s n)] with t h
  exact lt_of_lt_of_le hn (i.m_mono (B.stairs_mono P h))

end Intensity
end OAI.NumberTheory.BSD.RADCOM
