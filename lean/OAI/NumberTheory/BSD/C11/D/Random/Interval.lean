module

public import OAI.NumberTheory.BSD.C11.D.Random.Atlas
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact
import OAI.NumberTheory.RankCircuits.Cash

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

variable {T : Type} [AddCommGroup T] [Sites T] {C : Stage} [C.Full] {V : C.Obj}

namespace Wing

variable (W : Wing T V)

/-- Pole gain modulo a through constraint. -/
theorem gap_pole_gain (H : ℤ × T) (t : T) (U : T → V.Cut) (A : V.Cut) :
    let R := W.row H
    let S := W.row (H + (1,t))
    gap (R.sec U) (R.thru A) + gap (S.image U t) A ≤ gap (S.sec U) (S.thru A) := by
  intro R S
  obtain ⟨f, ef, rf⟩ := W.pole H t
  have thru : f.comap (S.thru A) = R.thru A :=
    W.comap_thru (I := {t}) (by rw [Finset.coe_singleton]; exact ef) A
  let M := (S.eval t).comap A
  have hthru : S.thru A ≤ M := iInf_le _ t
  have hm : f.range ≤ M := rf.trans_le ((S.eval t).comap_mono bot_le)
  have hmap : f.map (R.sec U) ≤ S.sec U ⊓ M :=
    le_inf (ef.map_sec_le (fun _ _ => le_rfl)) ((f.map_mono le_top).trans hm)
  rw [← thru, ← f.gap_map, Row.image, (S.eval t).gap_map]
  refine (add_le_add (gap_mono_left hmap _) (le_refl (gap (S.sec U) M))).trans ?_
  simp only [gap_eq, inf_assoc, inf_eq_right.mpr hthru]
  exact le_of_eq (sub_add_sub_cancel' ..)

/-- Gain from a lower bound on images at all higher twists. -/
theorem gap_gain_many (t : T) (U : T → V.Cut) (A : V.Cut)
    (d : ℤ) (base jump : ℝ)
    (hb : ∀ K : ℤ × T, K.1 = d →
      base ≤ gap ((W.row K).sec U) ((W.row K).thru A))
    (hj : ∀ K : ℤ × T, d < K.1 → jump ≤ gap ((W.row K).image U t) A)
    (K : ℤ × T) (hk : d ≤ K.1) :
    base + ((K.1 : ℝ) - d) * jump ≤
      gap ((W.row K).sec U) ((W.row K).thru A) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K.1 = d + n := ⟨(K.1 - d).toNat, by omega⟩
  clear hk
  induction n generalizing K with
  | zero => simp at hn; simpa [hn] using hb K hn
  | succ n ih =>
    let L := K - (1,t)
    have hl : L.1 = K.1 - 1 := rfl
    have step := W.gap_pole_gain L t U A
    rw [show L + (1,t) = K from sub_add_cancel ..] at step
    have g := (add_le_add (ih L (by omega)) (hj K (by omega))).trans step
    rw [hl, Int.cast_sub, Int.cast_one] at g
    cash only [g]

theorem gap_thru_le_except (I : Finset T)
    {H K : ℤ × T} (h : H.1 + I.card < K.1)
    {U U' : T → V.Cut} (hu : ∀ t ∉ I, U t ≤ U' t) (A : V.Cut) :
    gap ((W.row H).sec U) ((W.row H).thru A) ≤
      gap ((W.row K).sec U') ((W.row K).thru A) := by
  obtain ⟨f, e, _⟩ := W.poles H I
  rw [← W.comap_thru e, ← f.gap_map]
  exact (gap_mono_left (e.map_sec_le hu) _).trans (W.gap_thru_le h _ _)

open Classical

/-- Upper bound after clearing denominators. The constant a may be
any lower bound on through-corrected ranks for A. -/
private theorem gap_after_poles (K : ℤ × T) (I : Finset T)
    {A Y : V.Cut} (hay : A ≤ Y) {a : ℝ} (ha : ↑a ≤ W.value A) :
    let S := W.row (K + twistOf I)
    let U := fun t => if t ∈ I then A else Y
    gap (S.sec U) (S.thru A) ≤ W.tau K Y - (a + K.1 * len A) := by
  intro S U
  have lo : S.thru A ≤ S.sec U :=
    S.sec_mono (fun _ => by unfold U; split; exact le_rfl; exact hay)
  have hi : S.sec U ≤ S.thru Y :=
    S.sec_mono (fun _ => by unfold U; split; exact hay; exact le_rfl)
  have den : S.sec U ≤ S.test I A :=
    S.le_test.mpr fun t ht => (S.image_le U t).trans_eq (ite_eq_left ht)
  have cost := W.gap_zeros_le_card_mul _ den
  rw [gap_eq, inf_comm] at cost
  have rank : len (S.test I ⊥ ⊓ S.sec U) ≤ W.tau K Y :=
    (len_mono (inf_le_inf le_rfl hi)).trans_eq (W.len_thru_after_poles K I Y)
  have val := WithBot.coe_le_coe.mp (ha.trans (W.value_le (K + twistOf I) A))
  rw [tau, Prod.fst_add, twistOf_fst, Int.cast_add, Int.cast_natCast] at val
  rw [gap_of_ge lo]
  cash only [cost, rank, val]

/-- Fixed denominator trick. For each of finitely many source sites,
move that site to one common target t. Translate the sites J where
the source meets constraint A accordingly, and let I be a common
denominator containing J and all its translates. The twist degree
minus denominator size determines the effective twist degree when
considering sections modulo A. -/
private theorem hull_finite
    {H : ℤ × T} {U : T → V.Cut} {A Y : V.Cut} {J : Finset T}
    (hay : A ≤ Y) (hu : ∀ t, U t ≤ Y) (hj : ∀ t ∈ J, U t ≤ A)
    {a : ℝ} (ha : ↑a ≤ W.value A)
    (P : Finset {t : T // t ∉ J})
    (K : ℤ × T) (hk : H.1 - J.card < K.1) :
    gap ((W.row H).sec U) ((W.row H).thru A) +
      ((K.1 : ℝ) - (H.1 - J.card + 1)) *
        gap (P.sup fun t => (W.row H).image U t) A ≤
      W.tau K Y - (a + K.1 * len A) := by
  let := Sites.infinite T
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset J
  let D (s : {t : T // t ∉ J}) := J.image fun j => j - ((s : T) - t)
  have dc (s) : (D s).card = J.card :=
    Finset.card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  have dm (s) {x} (hx : x ∈ D s) : x + ((s : T) - t) ∈ J := by
    obtain ⟨_,hj',rfl⟩ := Finset.mem_image.mp hx
    simpa using hj'
  let I := J ∪ P.biUnion D
  have ti : t ∉ I := by
    intro h
    obtain hj' | hp := Finset.mem_union.mp h
    · exact ht hj'
    · obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hp
      exact s.property (by simpa using dm s hs)
  let U' (x) := if x ∈ I then A else Y
  let d : ℤ := H.1 - J.card + 1 + I.card
  have high : d ≤ (K + twistOf I).1 := by
    rw [Prod.fst_add, twistOf_fst]
    unfold d
    omega
  have exc (L : Finset T) (hL : L ⊆ I) (e : L.card = J.card) :
      d = H.1 + (I \ L).card + 1 := by
    rw [Finset.card_sdiff_of_subset hL, Nat.cast_sub (Finset.card_le_card hL), e]
    unfold d
    omega
  have sub : (K.1 : ℝ) - (H.1 - J.card + 1) =
      ((K + twistOf I).1 : ℝ) - d := by simp [d]
  rw [sub]
  refine (W.gap_gain_many t U' A d _ _ ?_ ?_ (K + twistOf I) high).trans
    (W.gap_after_poles K I hay ha)
  · intro R hr
    have hj' := exc J Finset.subset_union_left rfl
    refine W.gap_thru_le_except (I \ J) (by omega) (fun x hx => ?_) A
    unfold U'
    split
    · next h => exact hj x (of_not_not fun h' => hx (Finset.mem_sdiff.mpr ⟨h,h'⟩))
    · exact hu x
  · intro R hr
    refine gap_mono_left (Finset.sup_le fun s hs => ?_) _
    have he := exc (D s) (fun x hx => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s,hs,hx⟩)) (dc s)
    have nt : t ∉ I \ D s := fun h => ti (Finset.mem_sdiff.mp h).1
    change (W.row H).image U s ≤ _
    have hu' : ∀ x ∉ I \ D s, U (x + ((s : T) - t)) ≤ U' x := by
      intro x hx
      unfold U'
      split
      · next h =>
          exact hj _ (dm s (of_not_not fun h' => hx (Finset.mem_sdiff.mpr ⟨h,h'⟩)))
      · exact hu _
    simpa using W.image_le_shift_except (H := H) (K := R) _ _ (by omega) hu' t nt

/-- Lower bound on the section degree of the hull modulo A,
given a lower bound on the section degree of A. -/
theorem value_hull (H : ℤ × T) {A : V.Cut} (J : Finset T)
    (Z : (W.row H).W.Cut) (hz : Z ≤ (W.row H).test J A)
    {a : ℝ} (ha : ↑a ≤ W.value A) :
    let Y := (⨆ t, ((W.row H).eval t).map Z) ⊔ A
    ↑(a + gap Z ((W.row H).thru A) -
      ((H.1 : ℝ) - J.card + 1) * gap Y A) ≤ W.value Y := by
  intro Y
  have hay : A ≤ Y := le_sup_right
  let U (t) := ((W.row H).eval t).map Z
  have hu (t) : U t ≤ Y := (le_iSup U t).trans le_sup_left
  have hj : ∀ t ∈ J, U t ≤ A := (W.row H).le_test.mp hz
  have sec : Z ≤ (W.row H).sec U := (W.row H).le_sec.mpr fun _ => le_rfl
  have image : (W.row H).image U = U :=
    le_antisymm ((W.row H).image_le U) (fun t => ((W.row H).eval t).map_mono sec)
  let Y' (P : Finset {t : T // t ∉ J}) := (P.sup fun t => U t) ⊔ A
  have ys : (⨆ P, Y' P) = Y := by
    refine le_antisymm (iSup_le fun P => sup_le (Finset.sup_le fun _ _ => hu _) hay) ?_
    have ale : A ≤ ⨆ P, Y' P := le_sup_right.trans (le_iSup Y' ∅)
    refine sup_le (iSup_le fun t => ?_) ale
    by_cases ht : t ∈ J
    · exact (hj t ht).trans ale
    · refine le_trans ?_ (le_iSup Y' {⟨t,ht⟩})
      change U t ≤ _
      simp [Y']
  have yt : Tendsto Y' atTop (𝓝 Y) := by
    rw [← ys]
    exact tendsto_atTop_iSup (fun _ _ h => sup_le_sup (Finset.sup_mono h) le_rfl)
  let L (n : ℤ) := (n, (0 : T))
  refine ge_of_tendsto (W.tendsto_value (K := L) tendsto_id Y) ?_
  filter_upwards [eventually_gt_atTop (H.1 - J.card)] with n hn
  let K := L n
  change _ ≤ ((W.tau K Y - K.1 * len Y : ℝ) : WithBot ℝ)
  have fin : gap Z ((W.row H).thru A) +
      ((K.1 : ℝ) - (H.1 - J.card + 1)) * gap Y A ≤
      W.tau K Y - (a + K.1 * len A) := by
    refine le_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (yt.gap tendsto_const_nhds))) (Eventually.of_forall fun P => ?_)
    unfold Y'
    rw [gap_sup, ← image]
    exact (add_le_add (gap_mono_left sec _) le_rfl).trans
      (W.hull_finite hay hu hj ha P K hn)
  rw [gap_of_ge hay] at fin ⊢
  rw [WithBot.coe_le_coe]
  cash only [fin]

end Wing

namespace Atlas
variable {X : Type} [AddCommGroup X] (D : Atlas T X V)

/-- Deterministic interval estimate with the loss of one degree.
The upper endpoint need not be regular. -/
theorem interval_gap (x : X) {A B : V.Cut}
    (ha : (D.degree x).reg A) (hab : A ≤ B)
    (H : ℤ × T) (J : Finset T) :
    let R := (D.wing x).row H
    ∀ Z : R.W.Cut, Z ≤ R.thru B → Z ≤ R.test J A →
      gap Z (R.thru A) ≤
        (D.degree x).callBetween A B (J.card - (H.1 : ℝ) - 1) := by
  intro R Z hZ hJ
  let Y := (⨆ t, (R.eval t).map Z) ⊔ A
  have hay : A ≤ Y := le_sup_right
  have hyb : Y ≤ B := sup_le (iSup_le (R.le_thru.mp hZ)) hab
  have va : ((D.degree x).d A : WithBot ℝ) ≤ (D.wing x).value A := by
    rw [← extd_degree, Degree.extd_eq _ ha]
  have h : ↑((D.degree x).d A + gap Z (R.thru A) -
      ((H.1 : ℝ) - J.card + 1) * gap Y A) ≤ (D.wing x).value Y :=
    (D.wing x).value_hull H J Z hJ va
  rw [gap_of_ge hay, ← extd_degree, Degree.coe_le_extd] at h
  refine le_trans ?_ ((D.degree x).le_callBetween h.1 hay hyb _)
  cash only [h.2]

theorem interval (x : X) {A B : V.Cut}
    (ha : (D.degree x).reg A) (hab : A ≤ B)
    (H : ℤ × T) (J : Finset T) :
    let R := (D.wing x).row H
    len (R.thru B ⊓ R.test J A) - (D.wing x).tau H A ≤
      (D.degree x).callBetween A B (J.card - (H.1 : ℝ) - 1) := by
  intro R
  have h : R.thru A ≤ R.thru B ⊓ R.test J A :=
    le_inf (R.thru_mono hab) (R.thru_le_test J A)
  rw [Wing.tau, ← gap_of_ge h]
  exact D.interval_gap x ha hab H J _ inf_le_left inf_le_right

/-- Scaled variant; in particular, the error is uniform in the sites
and what matters is only the effective degree (twist degree minus
number of sites). -/
theorem interval_gap_nsmul (x : X) {A B : V.Cut}
    (ha : (D.degree x).reg A) (hab : A ≤ B)
    (m : ℕ+) (H : ℤ × T) (J : Finset T) (t : ℝ)
    (ht : (m : ℕ)^2 * t ≤ J.card - (H.1 : ℝ)) :
    let R := (D.wing ((m : ℕ) • x)).row H
    ∀ Z : R.W.Cut, Z ≤ R.thru B → Z ≤ R.test J A →
      gap Z (R.thru A) ≤ (m : ℕ)^2 * (D.degree x).callBetween A B t +
        (len B - len A) := by
  intro R Z hZ hJ
  have ha' : (D.degree ((m : ℕ) • x)).reg A := by rwa [reg_nsmul]
  refine (D.interval_gap _ ha' hab H J Z hZ hJ).trans ?_
  apply Degree.callBetween_le _ ha' hab
  intro Y hy hay hyb
  rw [reg_nsmul] at hy
  rw [d_nsmul, d_nsmul]
  cash only [(D.degree x).le_callBetween hy hay hyb t, ht, len_mono hay, len_mono hyb]

end Atlas
end OAI.NumberTheory.BSD.C11.D
