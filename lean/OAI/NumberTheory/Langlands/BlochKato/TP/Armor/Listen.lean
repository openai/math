module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Echo

/-!
# A nonzero pinned slot must hear all guards at a common place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)} {x y : ℕ} {e : Seam K}

variable {C D : Set (Paint K)} {a b : Pin} {q : FinPlace ℚ}

def Cast (F : Fabric R (Paint K)) : Prop :=
  ∀ (x) {a b : Pin}, a ⊓ b = 0 → F.CRT (tack K x a) (tack K x b)

/-- Slot pinned at x over q. -/
def Nailed (F : Fabric R (Paint K)) (C : Set (Paint K)) (x : ℕ) (q : FinPlace ℚ) : Prop :=
  ∃ a : Pin, (∀ w, a w ≠ 0 → w.rational = q.toPlace) ∧ F.Guard C (tack K x a)

lemma Nailed.mono (h : Nailed F C x q) (cd : F.Covers C D) : Nailed F D x q :=
  h.imp fun _ h' => ⟨h'.1, cd.guard h'.2⟩

lemma Cast.min (h : Cast F)
    (ha : F.Guard C (tack K x a)) (hb : F.Guard C (tack K x b)) :
    F.Guard C (tack K x (a ⊓ b)) where
  nonneg := by
    simpa using le_inf ((tack_nonneg ..).mp ha.nonneg) ((tack_nonneg ..).mp hb.nonneg)
  le d := by
    have cr := h x (a := a - (a ⊓ b)) (b := b - (a ⊓ b)) (by rw [← inf_sub, sub_self])
    rw [← cr.sup d]
    apply sup_le
    · simpa [sub_sub_eq_add_sub] using
        ha.le (d - tack K x (a - (a ⊓ b)))
    · simpa [sub_sub_eq_add_sub] using
        hb.le (d - tack K x (b - (a ⊓ b)))


variable {L : GField}

/-- All pin guards charge somewhere over v. -/
def Heard (F : Fabric R (Paint K)) (C : Set (Paint K)) (x : ℕ) (L : GField) (v : FinPlace L) : Prop :=
  ∀ a : Pin, F.Guard C (tack K x a) →
    ∃ w : PinPoint, w.place L.toLField = v.toPlace ∧ 0 < a w

lemma Nailed.heard (h : Nailed F C x q) (hc : Cast F) (hz : ¬ F.Guard C 0) (L : GField) :
    ∃ v : FinPlace L, v.restrict (algebraMap ℚ L) = q ∧ Heard F C x L v := by
  classical
  by_contra! hno
  have aux (s : Finset (FinPlace L)) (hs : s ⊆ q.over (algebraMap ℚ L)) :
      ∃ a : Pin, F.Guard C (tack K x a) ∧
        ∀ w, 0 < a w → w.rational = q.toPlace ∧
          ∀ v ∈ s, w.place L.toLField ≠ v.toPlace := by
    induction s using Finset.induction with
    | empty =>
      obtain ⟨a,ha,ga⟩ := h
      exact ⟨a,ga,fun w hw => ⟨ha w hw.ne', by simp⟩⟩
    | @insert v s _ ih =>
      obtain ⟨a,ga,ha⟩ := ih (fun _ h => hs (Finset.mem_insert_of_mem h))
      have hv := hno v (by simpa using hs (Finset.mem_insert_self ..))
      unfold Heard at hv
      push Not at hv
      obtain ⟨b,gb,hb⟩ := hv
      refine ⟨a ⊓ b, hc.min ga gb, ?_⟩
      intro w hw
      obtain ⟨hwa,hwb⟩ := lt_inf_iff.mp hw
      obtain ⟨he,hwv⟩ := ha w hwa
      refine ⟨he, fun v' hv' => ?_⟩
      rcases Finset.mem_insert.mp hv' with rfl | h'
      · exact fun hw => hwb.not_ge (hb w hw)
      · exact hwv _ h'
  obtain ⟨a,ga,ha⟩ := aux _ (fun _ h => h)
  suffices h0 : a = 0 from hz (by simpa [h0] using ga)
  apply le_antisymm _ ((tack_nonneg ..).mp ga.nonneg)
  intro w
  change a w ≤ 0
  by_contra! hw
  obtain ⟨he,hv⟩ := ha w hw
  have hwr := (w.rational_place L.toLField).trans he
  cases hwv : w.place L.toLField with
  | finite v =>
    rw [hwv] at hwr
    exact hv v ((v.mem_over _ q).mpr (Place.finite.inj hwr)) hwv
  | infinite v =>
    rw [hwv] at hwr; cases hwr

lemma Nailed.mask_monic (h : Nailed F C x q) (hc : Cast F) (hu : q.Unram L)
    (b : ℝ) (hb : 0 ≤ b) :
    F.Monic C (tack K x (maskPin L b)) := by
  obtain ⟨a,ha,ga⟩ := h
  have e : maskPin L b ⊓ a = 0 := by
    refine le_antisymm ?_ (le_inf (maskPin_nonneg L hb) ((tack_nonneg ..).mp ga.nonneg))
    intro w
    change maskPin L b w ⊓ a w ≤ 0
    by_cases hw : a w = 0
    · exact inf_le_of_right_le hw.le
    refine inf_le_of_left_le ?_
    rw [maskPin_finite L b (ha w hw), L.toll_unram q hu]
    simp
  exact ((hc x e).waive.restrict (Covers.singleton ga)).monic
