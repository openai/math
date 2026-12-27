module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Tape widths and priors

Only generic (rank) and neutral bundle facts, no period laws here.
No positivity assumptions on widths are needed in most of this API.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2

variable {P Q : Pole} {w v u : ℝ}

namespace Pole

/-- Pin drop, inclusion from width w to width v. -/
structure Drop (P : Pole) (w v : ℝ) : Prop where
  nonneg : 0 ≤ P
  isPin : P.IsPin
  eq : v = w + P.width

theorem Drop.le (h : P.Drop w v) : w ≤ v := h.eq ▸ le_add_of_nonneg_right (width_nonneg h.nonneg)

theorem Drop.width_eq (h : P.Drop w v) : P.width = v-w := by rw [h.eq]; abel

theorem Drop.add (h : P.Drop w v) (k : Q.Drop v u) : (P + Q).Drop w u :=
  ⟨add_nonneg h.nonneg k.nonneg, h.isPin.add k.isPin, by rw [k.eq, h.eq, width_add, add_assoc]⟩

theorem radix_drop (p : Nat.Primes) (h : w ≤ v) : ((v-w) • atBase (.finite p)).Drop w v :=
  ⟨smul_nonneg (sub_nonneg.mpr h) (atBase_nonneg _), (isPin_atBase _).smul _, by simp⟩

theorem drop_sub_width (v : ℝ) (hP : 0 ≤ P) (pP : P.IsPin) : P.Drop (v-P.width) v :=
  ⟨hP, pP, (sub_add_cancel ..).symm⟩

theorem inf_eq_zero_of_pin_anchor (hP : 0 ≤ P) (pP : P.IsPin)
    (hQ : 0 ≤ Q) (aQ : Q.IsAnchor) : P ⊓ Q = 0 := by
  apply le_antisymm _ (le_inf hP hQ)
  intro x
  cases x with
  | inl x => exact le_trans inf_le_right (aQ x).le
  | inr z => exact le_trans inf_le_left (pP z).le

theorem Drop.inf_anchor (h : P.Drop w v) (hQ : 0 ≤ Q) (aQ : Q.IsAnchor) : P ⊓ Q = 0 :=
  inf_eq_zero_of_pin_anchor h.nonneg h.isPin hQ aQ

end Pole

namespace Tape
open H SharedCat
variable {A : Arith} (T : Tape A) [T.Base]

theorem isZero_obj (hw : w ≤ 0) : IsZero (T.obj w) := by
  apply mass_eq_zero_iff.mp
  rw [T.mass_obj, posPart_eq_zero.mpr hw]

@[simp] theorem cut_zero (w : ℝ) : T.cut w 0 = ⊤ := by
  apply (size_eq_mass _).mp
  rw [T.size_cut w le_rfl, T.mass_obj, Pole.width_zero, sub_zero]

theorem cut_eq_bot (hP : 0 ≤ P) (hw : w ≤ P.width) : T.cut w P = ⊥ := by
  apply size_eq_zero.mp
  rw [T.size_cut w hP, posPart_eq_zero.mpr (sub_nonpos.mpr hw)]

theorem incl_comp (h : P.Drop w v) (k : Q.Drop v u) :
    T.incl w v P ≫ T.incl v u Q = T.incl w u (P + Q) := by
  rcases le_total 0 w with hw|hw
  · exact Base.add hw h.nonneg h.isPin k.nonneg k.isPin h.eq k.eq
  · exact (T.isZero_obj hw).eq_of_src _ _

theorem push_incl_cut (h : P.Drop w v) (hQ : 0 ≤ Q) :
    pushCut (T.incl w v P) (T.cut w Q) = T.cut v (P + Q) := by
  rcases le_total 0 w with hw|hw
  · exact Base.map_cut hw h.nonneg h.isPin hQ h.eq
  · rw [T.cut_eq_bot hQ (hw.trans (Pole.width_nonneg hQ)), pushCut_bot]
    symm
    apply T.cut_eq_bot (add_nonneg h.nonneg hQ)
    rw [h.eq, Pole.width_add]
    linarith [Pole.width_nonneg hQ]

theorem push_incl_top (h : P.Drop w v) :
    pushCut (T.incl w v P) ⊤ = T.cut v P := by
  simpa using T.push_incl_cut h (le_refl 0)

theorem mono_incl (h : P.Drop w v) : Mono (T.incl w v P) := by
  apply (mono_generic_iff _).mp
  apply mono_of_len_le_rk
  change mass (T.obj w) ≤ size (imageSubobject (A.η.map (T.incl w v P)))
  rw [← Subobject.push_top]
  change _ ≤ size (pushCut (T.incl w v P) ⊤)
  rw [T.push_incl_top h, T.size_cut _ h.nonneg, T.mass_obj, h.eq, add_sub_cancel_right]

theorem pull_incl_cut (h : P.Drop w v) (hQ : 0 ≤ Q) :
    pullCut (T.incl w v P) (T.cut v Q) = T.cut w (Q-P)⁺ := by
  have := T.mono_incl h
  apply pushCut_injective (T.incl w v P)
  have e : P + (Q-P)⁺ = P ⊔ Q := by
    rw [posPart_def, add_sup, add_sub_cancel, add_zero, sup_comm]
  rw [pushCut_pullCut, T.push_incl_top h, T.push_incl_cut h (posPart_nonneg _), e,
    T.cut_sup _ h.nonneg hQ]

theorem push_incl_cut_le (h : P.Drop w v) (hQ : 0 ≤ Q) :
    pushCut (T.incl w v P) (T.cut w Q) ≤ T.cut v Q := by
  rw [T.push_incl_cut h hQ]; exact T.cut_antitone v hQ (le_add_of_nonneg_left h.nonneg)

theorem pull_incl_cut_disjoint (h : P.Drop w v) (hQ : 0 ≤ Q) (disj : P ⊓ Q = 0) :
    pullCut (T.incl w v P) (T.cut v Q) = T.cut w Q := by
  have := T.mono_incl h
  apply pushCut_injective (T.incl w v P)
  rw [pushCut_pullCut, T.push_incl_top h, T.push_incl_cut h hQ,
    ← inf_add_sup P Q, disj, zero_add, T.cut_sup _ h.nonneg hQ]

theorem pull_incl_cut_anchor (h : P.Drop w v) (hQ : 0 ≤ Q) (aQ : Q.IsAnchor) :
    pullCut (T.incl w v P) (T.cut v Q) = T.cut w Q :=
  T.pull_incl_cut_disjoint h hQ (h.inf_anchor hQ aQ)

theorem image_incl (h : P.Drop w v) :
    imageSubobject (T.incl w v P) = sat (T.cut v P) := by
  symm
  apply (saturated_image _).sat_eq
  rw [← pushCut_top, T.push_incl_top h]

theorem push_sat_incl_cut (h : P.Drop w v) (hQ : 0 ≤ Q) :
    (sat (T.cut w Q)).push (T.incl w v P) = sat (T.cut v (P + Q)) := by
  have := T.mono_incl h
  rw [← (T.rational_cut w hQ).sat_push_mono _ (saturated_image _), T.push_incl_cut h hQ]

theorem cutDeg_cut_add_pin (h : P.Drop w v) (hQ : 0 ≤ Q) :
    cutDeg (T.cut v (P + Q)) = cutDeg (T.cut w Q) := by
  have := T.mono_incl h
  rw [← T.push_incl_cut h hQ, (T.rational_cut w hQ).cutDeg_push_of_mono (T.incl w v P)]

theorem clear_cut_pin (w : ℝ) (hP : 0 ≤ P) (pP : P.IsPin) : Clear (T.cut w P) := by
  rw [← T.push_incl_top (Pole.drop_sub_width w hP pP)]
  exact (clear_top _).push _

/-- Width monotonicity of cost. -/
theorem cutDeg_cut_antitone_anchor (hQ : 0 ≤ Q) (aQ : Q.IsAnchor) :
    Antitone fun w => cutDeg (T.cut w Q) := by
  intro w v hw
  simpa only [T.pull_incl_cut_anchor (Pole.radix_drop ⟨2, Nat.prime_two⟩ hw) hQ aQ] using
    (T.rational_cut v hQ).cutDeg_le_pull (T.incl w v ((v-w) • Pole.atBase (.finite ⟨2, Nat.prime_two⟩)))

theorem cutDeg_cut_pin_anchor (w : ℝ) (hP : 0 ≤ P) :
    cutDeg (T.cut w P) = cutDeg (T.cut (w-P.pin.width) P.anchor) := by
  simpa only [P.pin_add_anchor] using T.cutDeg_cut_add_pin
    (Pole.drop_sub_width w (Pole.pin_nonneg hP) P.isPin_pin) (Pole.anchor_nonneg hP)

/-- Width monotonicity of cost. -/
theorem cutDeg_cut_antitone (hP : 0 ≤ P) :
    Antitone fun w => cutDeg (T.cut w P) := by
  intro w v hw
  dsimp only
  rw [T.cutDeg_cut_pin_anchor _ hP, T.cutDeg_cut_pin_anchor w hP]
  exact T.cutDeg_cut_antitone_anchor (Pole.anchor_nonneg hP) P.isAnchor_anchor
    (sub_le_sub_right hw _)

theorem size_cut_of_le (hP : 0 ≤ P) (hw : P.width ≤ w) :
    size (T.cut w P) = w - P.width := by
  rw [T.size_cut _ hP, posPart_eq_self.mpr (sub_nonneg.mpr hw)]

/-- Independence at sufficient width. -/
theorem cut_inf (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hw : (P ⊔ Q).width ≤ w) :
    T.cut w (P ⊓ Q) = T.cut w P ⊔ T.cut w Q := by
  have hwP := (Pole.width_le_width le_sup_left).trans hw
  have hwQ := (Pole.width_le_width le_sup_right).trans hw
  symm
  refine eq_of_le_of_size_eq
    (sup_le (T.cut_antitone w (le_inf hP hQ) inf_le_left)
      (T.cut_antitone w (le_inf hP hQ) inf_le_right)) ?_
  have h := size_inf_add_size_sup (T.cut w P) (T.cut w Q)
  rw [← T.cut_sup w hP hQ, T.size_cut_of_le (hP.trans le_sup_left) hw,
    T.size_cut_of_le hP hwP, T.size_cut_of_le hQ hwQ] at h
  rw [T.size_cut_of_le (le_inf hP hQ) ((Pole.width_le_width inf_le_left).trans hwP)]
  have hwidth := congrArg Pole.width (inf_add_sup P Q)
  rw [Pole.width_add, Pole.width_add] at hwidth
  linarith

theorem sup_cut_disjoint (hP : 0 ≤ P) (hQ : 0 ≤ Q) (disj : P ⊓ Q = 0)
    (hw : P.width + Q.width ≤ w) :
    T.cut w P ⊔ T.cut w Q = ⊤ := by
  rw [← Pole.width_add, ← inf_add_sup P Q, disj, zero_add] at hw
  rw [← T.cut_inf hP hQ hw, disj, T.cut_zero]

theorem cutDeg_supermodular (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hw : (P ⊔ Q).width ≤ w) :
    cutDeg (T.cut w P) + cutDeg (T.cut w Q) ≤
      cutDeg (T.cut w (P ⊔ Q)) + cutDeg (T.cut w (P ⊓ Q)) := by
  rw [T.cut_sup _ hP hQ, T.cut_inf hP hQ hw]
  conv_rhs => rw [add_comm]
  exact (T.rational_cut w hP).supermodular (T.rational_cut w hQ)

theorem cutDeg_cut_sup_ge (w : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    cutDeg (T.cut w P) + cutDeg (T.cut w Q) ≤ cutDeg (T.cut w (P ⊔ Q)) := by
  rw [T.cut_sup _ hP hQ]
  exact ((T.rational_cut w hP).supermodular (T.rational_cut w hQ)).trans
    (add_le_of_nonpos_left (cutDeg_nonpos _))

theorem cut_finset_sup' (w : ℝ) {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Pole} (hf : ∀ i ∈ s, 0 ≤ f i) :
    T.cut w (s.sup' hs f) = s.inf' hs (fun i => T.cut w (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s his hs ih =>
    simp only [Finset.forall_mem_cons] at hf
    obtain ⟨j,hj⟩ := hs
    rw [Finset.sup'_cons ⟨j,hj⟩, Finset.inf'_cons ⟨j,hj⟩,
      T.cut_sup w hf.1 ((hf.2 j hj).trans (Finset.le_sup' f hj)), ih hf.2]

theorem cutDeg_cut_finset_sup'_ge (w : ℝ) {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Pole} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, cutDeg (T.cut w (f i)) ≤ cutDeg (T.cut w (s.sup' hs f)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s his hs ih =>
    simp only [Finset.forall_mem_cons] at hf
    rw [Finset.sup'_cons hs, Finset.sum_cons]
    refine (add_le_add le_rfl (ih hf.2)).trans (T.cutDeg_cut_sup_ge w hf.1 ?_)
    obtain ⟨j,hj⟩ := hs
    exact (hf.2 j hj).trans (Finset.le_sup' f hj)

section Radix
variable (p : Nat.Primes)

theorem mono_radix (h : w ≤ v) : Mono (T.radix p w v) := T.mono_incl (Pole.radix_drop p h)

theorem radix_comp (h : w ≤ v) (k : v ≤ u) :
    T.radix p w v ≫ T.radix p v u = T.radix p w u := by
  rw [radix, radix, radix, T.incl_comp (Pole.radix_drop p h) (Pole.radix_drop p k),
    ← add_smul, show v-w+(u-v)=u-w by abel]

theorem image_radix (h : w ≤ v) :
    imageSubobject (T.radix p w v) = sat (T.cut v ((v-w) • Pole.atBase (.finite p))) :=
  T.image_incl (Pole.radix_drop p h)

theorem push_radix_top (h : w ≤ v) :
    pushCut (T.radix p w v) ⊤ = T.cut v ((v-w) • Pole.atBase (.finite p)) :=
  T.push_incl_top (Pole.radix_drop p h)

theorem pull_radix_bot (h : w ≤ v) :
    pullCut (T.radix p w v) ⊥ = ⊥ := by
  have := T.mono_radix p h
  exact pullCut_bot_of_mono _

theorem push_radix_cut (h : w ≤ v) (hQ : 0 ≤ Q) :
    pushCut (T.radix p w v) (T.cut w Q) =
      T.cut v ((v-w) • Pole.atBase (.finite p) + Q) := T.push_incl_cut (Pole.radix_drop p h) hQ

theorem push_radix_cut_le (h : w ≤ v) (hQ : 0 ≤ Q) :
    pushCut (T.radix p w v) (T.cut w Q) ≤ T.cut v Q :=
  T.push_incl_cut_le (Pole.radix_drop p h) hQ

theorem pull_radix_cut_anchor (h : w ≤ v) (hQ : 0 ≤ Q) (aQ : Q.IsAnchor) :
    pullCut (T.radix p w v) (T.cut v Q) = T.cut w Q :=
  T.pull_incl_cut_anchor (Pole.radix_drop p h) hQ aQ

theorem radix_comm (q : Nat.Primes) {v' : ℝ}
    (h : w ≤ v) (k : v ≤ u) (e : v-w = u-v') :
    T.radix p w v ≫ T.radix q v u = T.radix q w v' ≫ T.radix p v' u := by
  unfold radix
  rw [T.incl_comp (Pole.radix_drop p h) (Pole.radix_drop q k),
    T.incl_comp (Pole.radix_drop q (show w ≤ v' by linarith)) (Pole.radix_drop p (show v' ≤ u by linarith)),
    e, show u-v = v'-w by linarith, add_comm]

end Radix

theorem epi_desc_incl (h : P.Drop w u) (k : Q.Drop v u) (disj : P ⊓ Q = 0)
    (hu : u ≤ w + v) :
    Epi (biprod.desc (T.incl w u P) (T.incl v u Q)) := by
  apply (epi_generic_iff _).mp
  apply Subobject.image_eq_top_iff.mp
  rw [← Subobject.push_top]
  let d := biprod.desc (T.incl w u P) (T.incl v u Q)
  change pushCut d ⊤ = ⊤
  have hw : P.width + Q.width ≤ u := by linarith [h.eq, k.eq]
  refine top_unique ((T.sup_cut_disjoint h.nonneg k.nonneg disj hw).symm.trans_le (sup_le ?_ ?_))
  · refine Eq.trans_le ?_ (pushCut_mono d (show pushCut biprod.inl ⊤ ≤ _ from le_top))
    rw [← pushCut_comp, show biprod.inl ≫ d = _ from biprod.inl_desc .., T.push_incl_top h]
  · refine Eq.trans_le ?_ (pushCut_mono d (show pushCut biprod.inr ⊤ ≤ _ from le_top))
    rw [← pushCut_comp, show biprod.inr ≫ d = _ from biprod.inr_desc .., T.push_incl_top k]

theorem iso_desc_incl (h : P.Drop w u) (k : Q.Drop v u) (disj : P ⊓ Q = 0)
    (hu : u = w + v) :
    IsIso (biprod.desc (T.incl w u P) (T.incl v u Q)) := by
  have := T.epi_desc_incl h k disj hu.le
  apply isIso_of_epi_of_deg_le
  · have hw : 0 ≤ w := by linarith [k.le]
    have hv : 0 ≤ v := by linarith [h.le]
    simp [hu, hw, hv, add_nonneg hw hv]
  · rw [deg_eq_zero, deg_eq_zero]

end Tape

theorem Pole.disjoint_smul_atBase {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {b c : Place ℚ} (h : b ≠ c) :
    s • Pole.atBase b ⊓ t • Pole.atBase c = 0 := by
  apply Pole.ext'
  · intro x
    by_cases h1 : x.base = b
    · simp [Pole.atBase_inl, h1, h, hs]
    · by_cases h2 : x.base = c
      · simp [Pole.atBase_inl, h2, h.symm, ht]
      · simp [Pole.atBase_inl, h1, h2]
  · simp

namespace Tape
open H
variable {A : Arith} (T : Tape A) [T.Base]

theorem epi_desc_radix {p q : Nat.Primes} (hpq : p ≠ q) (hw : w ≤ u) (hv : v ≤ u)
    (hu : u ≤ w + v) :
    Epi (biprod.desc (T.radix p w u) (T.radix q v u)) :=
  T.epi_desc_incl (Pole.radix_drop _ hw) (Pole.radix_drop _ hv)
    (Pole.disjoint_smul_atBase (sub_nonneg.mpr hw) (sub_nonneg.mpr hv)
      (fun h => hpq (Place.finite.inj h))) hu

theorem iso_desc_radix {p q : Nat.Primes} (hpq : p ≠ q) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hu : u = w + v) :
    IsIso (biprod.desc (T.radix p w u) (T.radix q v u)) :=
  T.iso_desc_incl (Pole.radix_drop _ (by linarith)) (Pole.radix_drop _ (by linarith))
    (Pole.disjoint_smul_atBase (by linarith) (by linarith) (fun h => hpq (Place.finite.inj h))) hu

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
