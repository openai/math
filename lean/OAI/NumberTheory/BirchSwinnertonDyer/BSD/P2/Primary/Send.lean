module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Transmitting rows to a box

Elementary calculus of generic evaluation conditions. Emitter
orientation here: a larger cut means more conditions. Row
selection can be done for arbitrary internal sets of indices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}
variable {A B C : ℕ → Type} {c d e : Coords σ}
variable {u v z : ℝ}


open OrderDual

section
variable {G : Type*} [Category* G] [Abelian G] {X Y Z : G}

/-- Pull on conditions. -/
def conduct (f : X ⟶ Y) (p : (Subobject Y)ᵒᵈ) := toDual (p.ofDual.pull f)

lemma conduct_mono (f : X ⟶ Y) : Monotone (conduct f) :=
  fun _ _ h ↦ pull_mono f h

lemma conduct_iSup [SubobjectComplete G] (f : X ⟶ Y) {ι : Sort*} (p : ι → (Subobject Y)ᵒᵈ) :
    conduct f (⨆ i, p i) = ⨆ i, conduct f (p i) :=
  congrArg toDual <| pull_iInf _ _

lemma conduct_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p) :
    conduct (f ≫ g) p = conduct f (conduct g p) :=
  congrArg toDual <| pull_comp _ _ _

lemma conduct_add_le (f g : X ⟶ Y) (p) :
    conduct (f + g) p ≤ conduct f p ⊔ conduct g p :=
  inf_le_pull_add ..

lemma size_conduct_le [Length G] (f : X ⟶ Y) (p) :
    size (conduct f p) ≤ size p := by
  obtain ⟨p,rfl⟩ := toDual.surjective p
  simpa only [conduct,ofDual_toDual,size_toDual,pull_top,dirDist,top_inf_eq] using dirDist_pull_le f ⊤ p

end


namespace World

variable (w : World σ F)

/-- Emitter cuts. -/
abbrev Cond (c : Coords σ) (u : ℝ) := (Subobject (w.tape c u))ᵒᵈ

/-- Conditions of a banded box for a set of colors. -/
def parcel (c : Coords σ) (u : ℝ) (B : FreqBox) (s : Finset F.G) : w.Cond c u :=
  ⨆ g ∈ s, toDual (w.box c u B g)

variable {R S : FreqBox} {s t : Finset F.G}

section
variable (c) [w.Good]

lemma parcel_mono (hu : 0 ≤ u) (h : R ≤ S) (hst : s ⊆ t) :
    w.parcel c u R s ≤ w.parcel c u S t :=
  iSup₂_le fun g hg ↦ le_iSup₂_of_le g (hst hg) (w.anti_box c hu h g)

lemma size_parcel (hR : R.μ ≤ u) (s : Finset F.G) :
    size (w.parcel c u R s) = cap F c * (R.μ / F.degree * s.card) := by
  have hu := R.μ_pos.le.trans hR
  have hd : (s.card : ℝ) ≤ F.degree := by
    rw [← F.card_G, Nat.card_eq_fintype_card]
    exact_mod_cast s.card_le_univ
  have hp : 0 < (F.degree : ℝ) := Nat.cast_pos.mpr F.degree_pos
  have hm : (s.card : ℝ) * (R.μ / F.degree) ≤ u := calc
    _ ≤ F.degree * (R.μ / F.degree) :=
      mul_le_mul_of_nonneg_right hd (div_nonneg R.μ_pos.le hp.le)
    _ = R.μ := mul_div_cancel₀ _ hp.ne'
    _ ≤ _ := hR
  change size (toDual (⨅ g ∈ s, w.box c u R g)) = _
  rw [size_toDual, size_top, w.len_tape, posPart_eq_self.mpr hu,
    Good.size_joint c hu s (fun _ ↦ R) (fun g ↦ g) (fun _ _ _ _ hn e ↦ (hn e).elim),
    Finset.sum_const, nsmul_eq_mul, posPart_eq_self.mpr (sub_nonneg.mpr hm)]
  ring

end

variable {M N : Mat c d}

def send (u : ℝ) (M : Mat c d) (R : FreqBox) (s : Finset F.G) : w.Cond c u :=
  ⨆ v ≥ u, ⨆ (_ : Allowed σ F (v-u) M),
    conduct (w.through u v M) (w.parcel d v R s)

variable [w.Good]

lemma pass_parcel_le (hu : 0 ≤ u) (hv : u ≤ v) (hM : Allowed σ F (v-u) M) (R s) :
    conduct (w.through u v M) (w.parcel d v R s) ≤ w.parcel c u R s := by
  simp only [parcel,conduct_iSup]
  exact iSup₂_mono fun g _ ↦ Good.le_pull_box hu hv hM R g

lemma pass_parcel (hu : 0 ≤ u) (hv : u ≤ v) (hM : Allowed σ F (v-u) M)
    (hi : Inj σ M) (R s) :
    conduct (w.through u v M) (w.parcel d v R s) = w.parcel c u R s := by
  simp only [parcel,conduct_iSup]
  exact iSup_congr fun g ↦ iSup_congr fun _ ↦ congrArg toDual <| Good.pull_box hu hv hM hi R g

lemma widen_parcel (hu : 0 ≤ u) (hv : u ≤ v) (R s) :
    conduct (w.widen c u v) (w.parcel c v R s) = w.parcel c u R s :=
  w.pass_parcel hu hv (.one (sub_nonneg.mpr hv)) .one R s


lemma send_eq (hu : 0 ≤ u) (hv : u ≤ v) (hM : Allowed σ F (v-u) M) (R s) :
    w.send u M R s = conduct (w.through u v M) (w.parcel d v R s) := by
  apply le_antisymm
  · refine iSup₂_le fun z hz ↦ iSup_le fun h ↦ ?_
    rcases le_total z v with hzv|hvz
    · rw [← w.widen_parcel (hu.trans hz) hzv, ← conduct_comp, w.through_widen h hzv]
    · rw [← w.widen_parcel (hu.trans hv) hvz, ← conduct_comp, w.through_widen hM hvz]
  · exact le_iSup₂_of_le v hv (le_iSup_of_le hM le_rfl)

lemma pass_send (hu : 0 ≤ u) (hv : u ≤ v) (hM : Allowed σ F (v-u) M)
    {L : Mat d e} (h : Moderate σ F L) (R s) :
    conduct (w.through u v M) (w.send v L R s) = w.send u (fun n ↦ L n * M n) R s := by
  obtain ⟨z,hz,hL⟩ := h.up v
  rw [w.send_eq (hu.trans hv) hz hL, ← conduct_comp, w.through_comp hM hL,
    w.send_eq hu (hv.trans hz) (hL.comp hM)]

lemma send_le (hu : 0 ≤ u) (M : Mat c d) (R s) : w.send u M R s ≤ w.parcel c u R s :=
  iSup₂_le fun _ hv ↦ iSup_le fun hM ↦ w.pass_parcel_le hu hv hM R s


section
variable (hu : 0 ≤ u)
include hu

lemma send_mono (M : Mat c d) (h : R ≤ S) (hst : s ⊆ t) :
    w.send u M R s ≤ w.send u M S t :=
  iSup₂_mono fun _ hv ↦ iSup_mono fun _ ↦
    conduct_mono _ (w.parcel_mono _ (hu.trans hv) h hst)

lemma send_inj (h : Moderate σ F M) (hi : Inj σ M) (R s) :
    w.send u M R s = w.parcel c u R s := by
  obtain ⟨v,hv,hM⟩ := h.up u
  rw [w.send_eq hu hv hM, w.pass_parcel hu hv hM hi]

lemma send_mul_le (h : Moderate σ F M) {L : Mat d e} (k : Moderate σ F L) (R s) :
    w.send u (fun n ↦ L n * M n) R s ≤ w.send u M R s := by
  obtain ⟨v,hv,hM⟩ := h.up u
  rw [← w.pass_send hu hv hM k, w.send_eq hu hv hM]
  exact conduct_mono _ (w.send_le (hu.trans hv) ..)

lemma send_mul (h : Moderate σ F M) {L : Mat d e} (k : Moderate σ F L) (hi : Inj σ L) (R s) :
    w.send u (fun n ↦ L n * M n) R s = w.send u M R s := by
  obtain ⟨v,hv,hM⟩ := h.up u
  rw [← w.pass_send hu hv hM k, w.send_eq hu hv hM, w.send_inj (hu.trans hv) k hi]


lemma send_congr (h : Moderate σ F M) (he : ∀ᶠ n in σ.f, M n = N n) (R s) :
    w.send u M R s = w.send u N R s := by
  obtain ⟨v,hv,hM⟩ := h.up u
  rw [w.send_eq hu hv hM, w.send_eq hu hv (hM.congr he), w.through_congr hM he]

lemma send_subrow (h : Moderate σ F M) {L : Mat c e} (hs : Subrow σ L M) (R s) :
    w.send u L R s ≤ w.send u M R s := by
  obtain ⟨D,hD,hL⟩ := hs.factor F
  rw [← w.send_congr hu (hD.moderate.mul h) hL]
  exact w.send_mul_le hu h hD.moderate ..

lemma send_zero (R s) : w.send u (0 : Mat c d) R s = ⊥ := by
  rw [w.send_eq hu le_rfl .zero, w.through_zero, conduct, pull_zero]
  rfl

lemma send_add_le (h : Moderate σ F M) (k : Moderate σ F N) (R s) :
    w.send u (M+N) R s ≤ w.send u M R s ⊔ w.send u N R s := by
  obtain ⟨v,hv,hM,hN⟩ := h.joint k u
  rw [w.send_eq hu hv (hM.add hN), w.send_eq hu hv hM, w.send_eq hu hv hN,
    w.through_add hM hN]
  exact conduct_add_le ..



lemma send_cover {ι : Type*} (p : Finset ι) {d : ι → Coords σ}
    (A : ∀ i, Mat c (d i)) (h : ∀ i ∈ p, Moderate σ F (A i)) {M : Mat c e}
    (hc : ∀ᶠ n in σ.f, ∀ j, M n j = 0 ∨ ∃ i ∈ p, ∃ k, M n j = A i n k) (R s) :
    Moderate σ F M ∧ w.send u M R s ≤ ⨆ i ∈ p, w.send u (A i) R s := by
  induction p using Finset.induction_on generalizing M with
  | empty =>
    have h0 : ∀ᶠ n in σ.f, (0 : Mat c e) n = M n := by
      filter_upwards [hc] with n hn
      exact (funext fun j ↦ (hn j).resolve_right (by simp)).symm
    refine ⟨?_, ?_⟩
    · exact ⟨0,Allowed.zero.congr h0⟩
    · rw [← w.send_congr hu .zero h0,w.send_zero hu]
      exact bot_le
  | insert i p hi ih =>
    let N : Mat c e := fun n ↦ .of fun j ↦ if ∃ k, M n j = A i n k then M n j else 0
    have eN n j : N n j = if ∃ k, M n j = A i n k then M n j else 0 := rfl
    have hs : Subrow σ N (A i) := Eventually.of_forall fun n j ↦ by
      rw [eN]
      split
      · exact Or.inr ‹_›
      · exact Or.inl rfl
    have hc' : ∀ᶠ n in σ.f, ∀ j,
        (M-N) n j = 0 ∨ ∃ i ∈ p, ∃ k, (M-N) n j = A i n k := by
      filter_upwards [hc] with n hn j

      rw [show (M-N) n j = M n j - N n j from rfl]
      rw [eN]
      split
      · exact Or.inl (sub_self _)
      · rw [sub_zero]
        simpa [‹¬_›] using hn j
    obtain ⟨hm,hl⟩ := ih (fun _ hj ↦ h _ (Finset.mem_insert_of_mem hj)) hc'
    have ha := h i (Finset.mem_insert_self ..)
    have hn := ha.subrow hs
    rw [← add_sub_cancel N M]
    exact ⟨hn.add hm, (w.send_add_le hu hn hm R s).trans <|
      sup_le (le_iSup₂_of_le i (Finset.mem_insert_self ..) (w.send_subrow hu ha hs R s))
        (hl.trans (iSup₂_mono' fun j hj ↦ ⟨j,Finset.mem_insert_of_mem hj,le_rfl⟩))⟩

end

lemma size_send (h : Moderate σ F M) (hi : Surj σ M) (hR : R.μ ≤ u) (s) :
    size (w.send u M R s) = cap F d * (R.μ / F.degree * s.card) := by
  have hu := R.μ_pos.le.trans hR
  apply le_antisymm
  · obtain ⟨v,hv,hM⟩ := h.up u
    rw [w.send_eq hu hv hM, ← w.size_parcel d (hR.trans hv)]
    exact size_conduct_le ..
  · obtain ⟨D,hD,hin⟩ := hi.pivot F
    have hD' : Allowed σ F (u-u) D := by rwa [sub_self]
    rw [← w.size_parcel d hR, ← w.send_inj hu (h.mul hD.moderate) hin,
      ← w.pass_send hu le_rfl hD' h]
    exact size_conduct_le ..

omit [w.Good] in
lemma send_colors (u) (M : Mat c d) (R s) :
    w.send u M R s = ⨆ g ∈ s, w.send u M R {g} := by
  simp only [send,parcel,conduct_iSup,Finset.mem_singleton,iSup_iSup_eq_left]
  apply eq_of_forall_ge_iff; intro x; simp only [iSup_le_iff]
  exact ⟨fun h _ _ _ _ _ ↦ h _ ‹_› ‹_› _ ‹_›,fun h _ _ _ _ _ ↦ h _ ‹_› _ ‹_› ‹_›⟩



lemma pass_send_comm (hu : 0 ≤ u) (hv : u ≤ v) {U : Mat c c}
    (hU : Allowed σ F (v-u) U) (hi : Inj σ U)
    {M : Mat c c} (h : Moderate σ F M)
    (hc : ∀ᶠ n in σ.f, M n * U n = U n * M n) (R s) :
    conduct (w.through u v U) (w.send v M R s) = w.send u M R s := by
  rw [w.pass_send hu hv hU h, w.send_congr hu (h.mul hU.moderate) hc]
  exact w.send_mul hu h hU.moderate hi ..

end World
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
