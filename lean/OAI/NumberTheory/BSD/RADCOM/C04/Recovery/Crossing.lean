module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Barrier
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.RF
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt

/-!
# Crossing for recovered packets

Compare at the given source depth d and a slightly smaller
target depth. Choose slope large to make up height differences,
and the barrier lemma applies with s=0. Then use left continuity
(devices for taking limits on reductions are not needed: squeeze
codimensions).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}
  {p : Nat.Primes} {z d : ℝ}
open Topology
variable [W.Zonal]

attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a) (hp : p ∈ Ps) (hz : 0 ≤ z)
include h hz

lemma tint_full (hP : P ∈ E.labels) (hd : d ≤ 0) (B : Box) (w : ℝ) :
    D.tint Ps v p z P d B w = (D.window p z B w).full := by
  rw [tint, h.petal_full hP hd]
  exact (W.place p).spec_full hz (h.rf.bundle_S ..)


lemma tint_left (hP : P ∈ E.labels) {U w}
    (hi : U ≤ (D.window p z B w).full)
    (le : ∀ d', 0 ≤ d' → d' < d → U ≤ D.tint Ps v p z P d' B w) :
    U ≤ D.tint Ps v p z P d B w := by
  rcases le_or_gt d 0 with hd|hd
  · rwa [h.tint_full hz hP hd]
  let x (d : ℝ) := D.tint Ps v p z P d B w
  let size := W.charge.codim (D.window p z B w)
  have m (i) : x i ∈ Set.Iic (D.window p z B w).full := h.tint_le hz hP i B w
  have n : U ⊔ x d ∈ Set.Iic (D.window p z B w).full :=
    Set.mem_Iic.mpr (sup_le hi (m d))
  have st : StrictMonoOn W.charge (Set.Iic (D.window p z B w).full) :=
    D.strict_window p hz B w
  have cont : Continuous (fun i => size (x i)) := by
    unfold size x
    simp only [h.tint_codim hz p hP]
    exact continuous_const.mul (continuous_clip01.comp (continuous_id'.div_const a))
  by_contra ne
  have lt : size (U ⊔ x d) < size (x d) :=
    sub_lt_sub_left (st (m d) n (lt_of_le_not_ge le_sup_right
      (fun bad => ne (le_sup_left.trans bad)))) _
  apply lt.not_ge
  apply le_of_tendsto (cont.continuousAt.tendsto.mono_left (show 𝓝[<] d ≤ 𝓝 d from nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsLT hd] with i hi
  exact sub_le_sub_left (st.monotoneOn n (m i)
    (sup_le (le i hi.1.le hi.2) (h.tint_anti hz hP hi.2.le B w))) _

variable (good : E.Good p)
  {A : Box} {n : ℤ} (align : Box.Aligned p z B A)
  (tr : A.band.translate (n * logPrime p) = B.band) {g g' : E.dyadic}
include hp good align tr

omit hz in
private lemma cross_step (hn : n ≠ 0) (pos : 0 < z)
    {F : NF} (σ : Sector F (some p)) (send : σ.zone.Sends n g g')
    {d' : ℝ} (hd' : 0 ≤ d') (lt : d' < d) (w : ℝ) :
    (D.fam.cross p z B A w).map
      (W.part σ.zone (D.window p z B w) (D.tint Ps v p z g d B w)) ≤
        D.tint Ps v p z g' d' A w := by
  have hg := E.dyadic_labels g.property
  have hg' := E.dyadic_labels g'.property
  have recolor : Recolor σ n g'.val g.val := by
    intro v hv
    rw [← send v (AV.mem_zone.mpr hv), zpow_neg, ← E.gal_mul, inv_mul_cancel, E.gal_one]
  have fpos : 0 < factor p A.band B.band :=
    mul_pos (logPrime_pos p) (lt_min A.nuLo_pos B.nuLo_pos)
  let δ := z / factor p A.band B.band
  have δpos : 0 < δ := div_pos pos fpos
  let β := (A.h + δ)/(d-d')
  have hβ : 0 < β := div_pos (add_pos_of_nonneg_of_pos A.h_nonneg δpos) (sub_pos.mpr lt)
  let t := (A.h + β*d') + δ
  have ht : 0 ≤ t := add_nonneg (add_nonneg A.h_nonneg (mul_nonneg hβ.le hd')) δpos.le
  have cmp : (t-0)/β ≤ d := by
    have e : β * (d-d') = A.h + δ := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
    rw [sub_zero, div_le_iff₀ hβ]
    unfold t
    linarith
  have k := h.barrier hp pos.le good hg' hg hβ ht le_rfl B.h_nonneg hd'
    (hd'.trans lt.le) cmp σ.zone
    ((h.prime hp).cross σ hn tr g'.property g.property recolor hβ pos (by
      rw [h_roof A hβ hd', Band.h_box_of_nonneg _ ht,
        band_roof, Band.band_box]
      dsimp only [t]
      rw [add_sub_cancel_left]
      exact (mul_div_cancel₀ _ fpos.ne').symm))
    (D.fam.cross_on p z B A w) (fun _ le => h.rf.anchor_cross hp pos.le le align.cross)
  rwa [h.stripe_zero pos.le, inf_of_le_right (h.tint_le pos.le hg ..)] at k

lemma cross_sector {F : NF} (σ : Sector F (some p)) (send : σ.zone.Sends n g g')
    (d w : ℝ) :
    (D.fam.cross p z B A w).map
      (W.part σ.zone (D.window p z B w) (D.tint Ps v p z g d B w)) ≤
        D.tint Ps v p z g' d A w := by
  have el (U) :
      (D.fam.cross p z B A w).map U ≤ (D.window p z A w).full := by wt
  have hg' := E.dyadic_labels g'.property
  rcases hz.eq_or_lt with rfl|pos
  · apply le_trans (el _)
    rw [((W.place p).tor_red hz _).full_eq_bot (by
      rw [← W.charge_full, h.charge_window hz, zero_mul])]
    exact bot_le
  by_cases hn : n = 0
  · subst n
    have e : g.val = g'.val := by
      simpa using send σ.lift (AV.mem_zone.mpr σ.restr_lift)
    simp only [Int.cast_zero, zero_mul, Band.translate_zero] at tr
    rw [h.rf.cross_of_le hp hz (show A ≤ B from ⟨tr.le, align.thick⟩), e]
    exact (map_mono _
      (W.part_le _ ((W.place p).local_red hz _) _)).trans (h.tint_res_le hz p hg' d ..)
  exact h.tint_left hz hg' (el _) fun _ hd' lt =>
    h.cross_step hp good align tr hn pos σ send hd' lt w

lemma crossing {S : Zone (some p)} (send : S.Sends n g g') (d w : ℝ) :
    (D.fam.cross p z B A w ⊚ W.project S (D.window p z B w)).map
      (D.tint Ps v p z g d B w) ≤ D.tint Ps v p z g' d A w := by
  obtain ⟨F,hF⟩ := S.exists_over
  obtain ⟨s,rfl⟩ := hF.eq_sup
  rwₒ [map_comp]
  change Arr.map _ (W.part _ _ _) ≤ _
  rw [W.part_zone_finset_sup ((W.place p).local_red hz _), map_finset_sup]
  exact Finset.sup_le fun σ hσ =>
    h.cross_sector hp hz good align tr σ
      (fun v hv => send v ((Finset.le_sup (f := AV.zone) hσ) hv)) d w

end Ordinary

/-- Recovered packet. -/
abbrev bloom (D : Deck W E) (Ps : GoodSet) (v : QRow ℕ) : W.RFPacket E :=
  fun B w g d => D.petal Ps v g.val d B w

lemma Ordinary.bloom_packet (h : D.Ordinary Ps C v a) (good : ∀ p ∈ Ps, E.Good p) :
    D.fam.IsRFPacket Ps a (D.bloom Ps v) where
  fan B w := h.petal_fan (fun g => E.dyadic_labels g.property) Subtype.val_injective B w
  spec_fan {p} hp {d} hd B w := by
    simpa only [zero_add] using
      h.tint_translates hp hd (good p hp) E.labels.zero_mem B w
  map_rad B p u u' g d := h.petal_rad (E.dyadic_labels g.property) d B p u u'
  map_res B A w g d := h.petal_res (E.dyadic_labels g.property) d B A w
  map_cross hp hd align tr _ _ _ send w d :=
    h.crossing hp hd (good _ hp) align tr send d w

end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
