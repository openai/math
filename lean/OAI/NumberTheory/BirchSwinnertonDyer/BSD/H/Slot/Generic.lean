module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Radix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Codim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.AtlasMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Generic kernels over arbitrary widths
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

open H2 SharedCat _root_.CategoryTheory CategoryTheory Limits Real
open scoped Classical ENNReal

@[expose] def two : Nat.Primes := ⟨2, Nat.prime_two⟩

lemma log_two : logPeriod two = log 2 := by simp [logPeriod,two]

lemma prime_surj (F : Level) (p : Nat.Primes) : ∃ v : FPlace F, v.p = p := by
  obtain ⟨v,hv⟩ := FPlace.below_surjective ℚ F (ratPlace p)
  exact ⟨v, by rw [← v.p_below ℚ,hv]; rfl⟩

namespace Harbor

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff} (H : Harbor A t)
  {c d : Coords σ} {u w : ℝ} {v : FPlace F} {B : FreqBox} {s : Shade F}

include H in
lemma len_wire (c) (hu : 0 ≤ u) :
    len (A.gen.inc.obj (wire F c u)) = cap F c * u := by
  rw [H.lenPres,Primary.len_wire,posPart_of_nonneg hu]

lemma height_top (X : CountCat σ) : A.ht (⊤ : A.gen.Cut X) ≠ ⊤ := by rw [A.ht_top]; simp

lemma finite_pull {X Y : CountCat σ} (f : X ⟶ Y) {Z : A.gen.Cut Y} (h : A.ht Z ≠ ⊤) :
    A.ht (A.gen.pull f Z) ≠ ⊤ :=
  ne_top_of_le_ne_top h (A.ht_pull_le f Z)

/-! A kernel must have finite height and reduce inside the
local kernel. The largest such cut will work. -/

def Good (B : FreqBox) (s : Shade F) (X : A.gen.Cut (wire F c u)) : Prop :=
  A.ht X ≠ ⊤ ∧ ∀ v D, 0 ≤ D → A.red v D X ≤ H.eval v D c u B s

def ker (c : Coords σ) (u : ℝ) (B : FreqBox) (s : Shade F) : A.gen.Cut (wire F c u) :=
  sSup {X | H.Good B s X}

lemma good_red {X : A.gen.Cut (wire F c u)} (hX : H.Good B s X)
    (hr : codim X ≤ s.units c * B.μ) (ha : B.Active v.p u) {D} (hD : 0 ≤ D) :
    A.red v D X = H.eval v D c u B s := by
  refine eq_of_codim (hX.2 v D hD) ?_
  rw [A.codim_red v hD,H.codim_eval v hD c B ha]
  exact mul_le_mul_of_nonneg_left hr hD

lemma widen_good (hu : 0 ≤ u) (hw : u ≤ w)
    {X : A.gen.Cut (wire F c w)} (hX : H.Good B s X) :
    H.Good B s (A.gen.pull (widen F c u w) X) := by
  refine ⟨finite_pull _ hX.1,fun v D hD => ?_⟩
  rw [← H.through_widen v hD c hu hw]
  exact (A.red_le_pull v hD ..).trans (Subobject.pull_mono _ (hX.2 v D hD))

lemma ker_widen (hu : 0 ≤ u) (hw : u ≤ w) {X : A.gen.Cut (wire F c w)} (hX : H.Good B s X)
    (hr : codim X ≤ s.units c * B.μ) (ha : B.Active v.p w) :
    H.ker c u B s = A.gen.pull (widen F c u w) X := by
  refine le_antisymm (sSup_le ?_) (le_sSup (H.widen_good hu hw hX))
  intro Y hY
  change H.Good B s Y at hY
  refine A.le_pull_of_red v (F.mass_pos _) _ hY.1 hX.1 fun D hD => ?_
  rw [H.good_red hX hr ha hD.le,H.through_widen v hD.le c hu hw]
  exact hY.2 v D hD.le

lemma price_nonneg {h} (hh : Generators s.K h) (hu : 0 ≤ u) :
    0 ≤ t.price s h B (s.units c) u :=
  mul_nonneg (mul_nonneg (s.units_nonneg c) B.ν_pos.le)
    (add_nonneg hu (mul_nonneg B.pos.le (t.error_pos B hh).le))

lemma wide (c) (B : FreqBox) (hw : B.h * log 2 < w) (s) {h} (hh : Generators s.K h) :
    H.Good B s (H.ker c w B s) ∧ codim (H.ker c w B s) = s.units c * B.μ ∧
      (A.ht (H.ker c w B s)).toReal ≤ t.price s h B (s.units c) w := by
  obtain ⟨v,hv⟩ := prime_surj F two
  have ha : B.Active v.p w := by rw [FreqBox.Active,hv,log_two]; exact hw.le
  have h₀ := active_width_nonneg ha
  obtain ⟨X,hr,hc,hrd⟩ := H.native c B s h hh w hw
  have hg : H.Good B s X := ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc,hrd⟩
  rw [H.ker_widen h₀ le_rfl hg hr.le ha,widen_id,Cabinet.pull,
    A.gen.inc.map_id,Subobject.pull_id]
  exact ⟨hg,hr,(ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans
    (ENNReal.toReal_ofReal (price_nonneg hh h₀)).le⟩

lemma wide_exists (u : ℝ) (B : FreqBox) (p : Nat.Primes) :
    ∃ w, u < w ∧ B.h * log 2 < w ∧ B.Active p w := by
  obtain ⟨w,hw⟩ := exists_gt (max u (max (B.h * log 2) (B.h * logPeriod p)))
  rw [max_lt_iff,max_lt_iff] at hw
  exact ⟨w,hw.1,hw.2.1,hw.2.2.le⟩

lemma ker_spec (c) (hu : 0 ≤ u) (B s) :
    H.Good B s (H.ker c u B s) ∧ codim (H.ker c u B s) ≤ s.units c * B.μ := by
  obtain ⟨v,_⟩ := prime_surj F two
  obtain ⟨w,h,wid,ha⟩ := wide_exists u B v.p
  obtain ⟨hg,hr,_⟩ := H.wide c B wid s (Tariff.gens_spec _)
  rw [H.ker_widen hu h.le hg hr.le ha]
  exact ⟨H.widen_good hu h.le hg,(codim_pull_le ..).trans_eq hr⟩

lemma finite (c) (hu : 0 ≤ u) (B s) : A.ht (H.ker c u B s) ≠ ⊤ :=
  (H.ker_spec c hu B s).1.1

lemma codim_le (c) (hu : 0 ≤ u) (B s) : codim (H.ker c u B s) ≤ s.units c * B.μ :=
  (H.ker_spec c hu B s).2

lemma red_le (v) {D} (hD : 0 ≤ D) (c) (hu : 0 ≤ u) (B s) :
    A.red v D (H.ker c u B s) ≤ H.eval v D c u B s :=
  (H.ker_spec c hu B s).1.2 v D hD

lemma red_eq (v) {D} (hD : 0 ≤ D) (c) (B : FreqBox) (ha : B.Active v.p u) (s) :
    A.red v D (H.ker c u B s) = H.eval v D c u B s :=
  let h := H.ker_spec c (active_width_nonneg ha) B s
  H.good_red h.1 h.2 ha hD

lemma codim_active (c) (B : FreqBox) {p} (ha : B.Active p u) (s) :
    codim (H.ker c u B s) = s.units c * B.μ := by
  obtain ⟨v,rfl⟩ := prime_surj F p
  have e := H.codim_eval v zero_le_one c B ha s
  rwa [← H.red_eq v zero_le_one c B ha,A.codim_red v zero_le_one,one_mul,one_mul] at e

lemma pb_comp (C : Cabinet (CountCat σ)) {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (U : C.Cut Z) :
    C.pull (f ≫ g) U = C.pull f (C.pull g U) := by
  rw [Cabinet.pull,C.inc.map_comp,Subobject.pull_comp]

lemma le_pull (hu : 0 ≤ u) {X : CountCat σ} (f : X ⟶ wire F c u) {Y : A.gen.Cut X}
    (hy : A.ht Y ≠ ⊤)
    (h : ∀ D, 0 ≤ D → A.red v D Y ≤ (A.loc v D).pull f (H.eval v D c u B s)) :
    Y ≤ A.gen.pull f (H.ker c u B s) := by
  obtain ⟨w,hw,_,ha⟩ := wide_exists u B v.p
  obtain ⟨hg,hr⟩ := H.ker_spec c (active_width_nonneg ha) B s
  rw [H.ker_widen hu hw.le hg hr ha,← pb_comp]
  refine A.le_pull_of_red v (F.mass_pos _) _ hy hg.1 fun D hD => ?_
  rw [pb_comp,H.red_eq v hD.le c B ha,H.through_widen v hD.le c hu hw.le]
  exact h D hD.le

lemma le_ker (hu : 0 ≤ u) {Y : A.gen.Cut (wire F c u)} (hy : A.ht Y ≠ ⊤)
    (h : ∀ D, 0 ≤ D → A.red v D Y ≤ H.eval v D c u B s) :
    Y ≤ H.ker c u B s := by
  simpa [Cabinet.pull] using H.le_pull (v := v) (B := B) (s := s) hu (𝟙 _) hy
    (by simpa [Cabinet.pull])

lemma anti_ker (c) (hu : 0 ≤ u) {C} (h : B ≤ C) (s) :
    H.ker c u C s ≤ H.ker c u B s := by
  obtain ⟨v,_⟩ := prime_surj F two
  exact H.le_ker hu (H.finite _ hu _ _) fun D hD =>
    (H.red_le v hD c hu C s).trans (H.anti v hD c hu h s)

lemma ker_single (c) (hu : 0 ≤ u) (B) (s : Shade F) {g} (h : g ∈ s.colors) :
    H.ker c u B s ≤ H.ker c u B (.single F g) := by
  obtain ⟨v,_⟩ := prime_surj F two
  exact H.le_ker hu (H.finite _ hu _ _) fun D hD =>
    (H.red_le v hD c hu B s).trans (H.le_single v hD c hu B s h)

lemma le_pull_feed (hu : 0 ≤ u) (hw : u ≤ w) {M : Mat c d} (hM : Allowed σ F (w-u) M) (B s) :
    H.ker c u B s ≤ A.gen.pull (feed F u w M) (H.ker d w B s) := by
  obtain ⟨v,_⟩ := prime_surj F two
  exact H.le_pull (hu.trans hw) _ (H.finite c hu B s) fun D hD =>
    (H.red_le v hD c hu B s).trans (H.through v hD hu hw hM B s)

lemma pull_of_exact (hu : 0 ≤ u) (hw : 0 ≤ w) (f : wire F c u ⟶ wire F d w)
    (he : ∀ D, 0 ≤ D → (A.loc v D).pull f (H.eval v D d w B s) = H.eval v D c u B s) :
    A.gen.pull f (H.ker d w B s) = H.ker c u B s := by
  apply le_antisymm
  · refine H.le_ker (v := v) hu (finite_pull f (H.finite d hw B s)) fun D hD => ?_
    rw [← he D hD]
    exact (A.red_le_pull v hD ..).trans (Subobject.pull_mono _ (H.red_le v hD d hw B s))
  · exact H.le_pull hw f (H.finite c hu B s) fun D hD =>
      (H.red_le v hD c hu B s).trans_eq (he D hD).symm

lemma pull_widen (c) (hu : 0 ≤ u) (hw : u ≤ w) (B s) :
    A.gen.pull (widen F c u w) (H.ker c w B s) = H.ker c u B s := by
  obtain ⟨v,_⟩ := prime_surj F two
  exact H.pull_of_exact hu (hu.trans hw) _ fun D hD => H.through_widen v hD c hu hw B s

lemma pull_radix (c) (hu : 0 ≤ u) (hw : u ≤ w) (p : Nat.Primes) (B s) :
    A.gen.pull (radix F c p u w) (H.ker c w B s) = H.ker c u B s := by
  obtain ⟨q,hq⟩ := exists_ne p
  obtain ⟨v,rfl⟩ := prime_surj F q
  exact H.pull_of_exact hu (hu.trans hw) _ fun D hD =>
    H.reflects v D hD c B s u w hu hw p hq.symm

/-! ## Joint kernels -/

variable {ι : Type} (I : Finset ι) (B : ι → FreqBox) (s : ι → Shade F)

abbrev meet (c) (u) := ⨅ i ∈ I, H.ker c u (B i) (s i)

lemma codim_meet_le (c) (hu : 0 ≤ u) :
    codim (H.meet I B s c u) ≤ ∑ i ∈ I, (s i).units c * (B i).μ :=
  (codim_biInf_le ..).trans (Finset.sum_le_sum fun _ _ => H.codim_le _ hu _ _)

lemma finite_meet (c) (hu : 0 ≤ u) : A.ht (H.meet I B s c u) ≠ ⊤ := by
  unfold meet
  induction I using Finset.induction with
  | empty => simpa using (height_top (A := A) (wire F c u))
  | insert _ _ _ ih =>
    rw [Finset.iInf_insert]
    exact A.ht_inf_ne_top (H.finite _ hu _ _) ih

lemma red_meet_le (v) {D} (hD : 0 ≤ D) (c) (hu : 0 ≤ u) :
    A.red v D (H.meet I B s c u) ≤ ⨅ i ∈ I, H.eval v D c u (B i) (s i) :=
  le_iInf₂ fun i hi =>
    (A.red_mono v hD (iInf₂_le i hi)).trans (H.red_le v hD c hu (B i) (s i))

lemma red_meet (v) {D} (hD : 0 ≤ D) (c) (hu : 0 ≤ u)
    (sep : Independent v.p I B s) (act : ∀ i ∈ I, (B i).Active v.p u) :
    A.red v D (H.meet I B s c u) = ⨅ i ∈ I, H.eval v D c u (B i) (s i) := by
  refine eq_of_codim (H.red_meet_le I B s v hD c hu) ?_
  rw [A.codim_red v hD,H.joint v hD c hu I B s sep act]
  exact mul_le_mul_of_nonneg_left (H.codim_meet_le I B s c hu) hD

lemma codim_meet (c) (hu : 0 ≤ u) {p} (sep : Independent p I B s)
    (act : ∀ i ∈ I, (B i).Active p u) :
    codim (H.meet I B s c u) = ∑ i ∈ I, (s i).units c * (B i).μ := by
  obtain ⟨v,rfl⟩ := prime_surj F p
  have he := H.joint v zero_le_one c hu I B s sep act
  rwa [← H.red_meet I B s v zero_le_one c hu sep act,A.codim_red v zero_le_one,
    one_mul,one_mul] at he

lemma pull_widen_meet (c) (hu : 0 ≤ u) (hw : u ≤ w) :
    A.gen.pull (widen F c u w) (H.meet I B s c w) = H.meet I B s c u := by
  unfold meet Cabinet.pull
  simp only [Subobject.pull_iInf]
  exact iInf_congr fun _ => iInf_congr (fun _ => H.pull_widen _ hu hw _ _)

lemma codim_meet_mono (c) (hu : 0 ≤ u) (hw : u ≤ w) :
    codim (H.meet I B s c u) ≤ codim (H.meet I B s c w) := by
  rw [← H.pull_widen_meet I B s c hu hw]
  exact codim_pull_le ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Harbor
