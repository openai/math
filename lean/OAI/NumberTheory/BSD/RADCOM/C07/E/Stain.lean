module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Hermite
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

/-!
# Local collision defect

The `stain` of a specialized tape input and a slot kernel measures
the joint cokernel (colength of their sum, after evaluation). It
is supermodular in the profile, consistent under box restriction,
and fits the ray calculus.

For use with SlotTheory.threeCollision we also implement lower
and upper masked colengths. Work directly with primal cuts, no
duality or actual projector-idempotent splitting needed after
setting up the lower≤upper inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

namespace Sheet.LocLen

variable {C : Sheet} (ℓ : C.LocLen) {A : C.Ob} {M X Y : C.Cut}

/-- Common colength. -/
def common (A : C.Ob) (M X : C.Cut) : ℝ := ℓ.gap A.full (M ⊔ X)

lemma common_eq (ha : ℓ.Local A.full) (hm : M ≤ A.full) (hx : X ≤ A.full) :
    ℓ.common A M X = ℓ.gap A.full X - ℓ.gap M X := by
  rw [common, ℓ.gap_of_ge (sup_le hm hx), ℓ.gap_of_ge hx,
    ℓ.gap_eq_sup (ha.of_le hm) (ha.of_le hx)]
  abel

lemma common_anti (ha : ℓ.Local A.full) (M) : Antitone (ℓ.common A M) :=
  fun _ _ h => ℓ.gap_anti_right ha (sup_le_sup le_rfl h)

lemma gap_submod (hm : ℓ.Local M) (X Y : C.Cut) :
    ℓ.gap M (X ⊓ Y) + ℓ.gap M (X ⊔ Y) ≤ ℓ.gap M X + ℓ.gap M Y := by
  simpa only [inf_idem, sup_idem] using ℓ.gap_sort hm hm X Y

lemma common_supermod (ha : ℓ.Local A.full) (hm : M ≤ A.full)
    (hx : X ≤ A.full) (hy : Y ≤ A.full) :
    ℓ.common A M X + ℓ.common A M Y ≤
      ℓ.common A M (X ⊔ Y) + ℓ.common A M (X ⊓ Y) := by
  rw [ℓ.common_eq ha hm hx, ℓ.common_eq ha hm hy,
    ℓ.common_eq ha hm (sup_le hx hy), ℓ.common_eq ha hm (inf_le_left.trans hx),
    ℓ.gap_of_ge hx, ℓ.gap_of_ge hy, ℓ.gap_of_ge (sup_le hx hy),
    ℓ.gap_of_ge (inf_le_left.trans hx)]
  linarith only [ℓ.val (ha.of_le hx) (ha.of_le hy), ℓ.gap_submod (ha.of_le hm) X Y]

lemma le_common (ha : ℓ.Local A.full) (hm : ℓ.Local M) (hx : ℓ.Local X)
    {Z} (m : ℓ.gap M Z ≤ 0) (x : ℓ.gap X Z ≤ 0) :
    ℓ.gap A.full Z ≤ ℓ.common A M X := by
  have h := (ℓ.gap_sup_le hm hx Z Z).trans (add_nonpos m x)
  rw [sup_idem] at h
  exact (ℓ.gap_triangle ha (hm.sup hx) Z).trans (add_le_of_nonpos_right h)

lemma proj_colengths (ha : ℓ.Local A.full) {p : C.Arr} (hp : p.Proj A) :
    A.Colengths (ℓ.common A p.ker) (ℓ.gap p.im) := by
  have i : ℓ.Local p.im := ha.of_le (p.im_le_full.trans (by wt))
  have k : p.ker ≤ A.full := by wt
  refine ⟨?_, fun h _ => ℓ.common_anti ha _ h, fun h _ => ℓ.gap_anti_right i h, ?_, ?_⟩

  · intro a _
    rw [common, ← hp.sup, sup_comm]
    exact ℓ.gap_sup_left_le (ha.of_le k) i a
  · exact fun hx hy => ℓ.common_supermod ha k hx hy
  · intro a b _ _
    rw [add_comm]
    exact ℓ.gap_submod i ..

lemma gap_im (ha : ℓ.Local A.full) {p : C.Arr} (hp : p.src = A) (X) :
    ℓ.gap p.im X = ℓ.gap A.full (p.comap X) := by
  subst A
  exact ℓ.gap_map p ha le_rfl X

lemma tight (ha : ℓ.Local A.full) {p : C.Arr} (hp : p.Proj A) (hx : X ≤ A.full)
    (g : ℓ.gap X (p.comap X) ≤ 0) :
    ℓ.common A p.ker X = ℓ.gap p.im X := by
  refine ((ℓ.proj_colengths ha hp).le hx).antisymm ?_
  rw [ℓ.gap_im ha hp.src]
  exact ℓ.le_common ha (ha.of_le (by wt)) (ha.of_le hx)
    (ℓ.gap_of_le (p.comap_mono bot_le)).le g

end Sheet.LocLen

namespace PhaseRF

variable [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : PhaseRF W S G) (p : S) (ω : (W.place p.val).Ev) (w : ℝ)

/-- Defect on a new piece, measured on the destination slot. -/
def stain (D : ℝ) (X : W.C.Cut) (B : Box) (P : Profile G) :=
  ω.len.common (F.LS p w D B) ((F.eva p w D B).map X) (F.locSlotKer p D B w P)

variable [KernelTheory] {F p} {R : Rotation (W.evalBase S) G}
  {D : ℝ} {B : Box} {P : Profile G}

namespace Prefull

variable (h : F.Prefull R)
include h

lemma stain_mono (hD : 0 ≤ D) (X B) :
    Monotone (F.stain p ω w D X B) :=
  fun _ _ le => ω.len.common_anti (F.localLS w ω hD B) _
    ((h.toValid.k.loc p.property hD).anti B w le)

lemma stain_zero (hD : 0 ≤ D) (X B) : F.stain p ω w D X B 0 = 0 := by
  rw [stain, (h.toValid.k.loc p.property hD).zero]
  exact ω.len.gap_of_le le_sup_right

lemma stain_supermod (hD : 0 ≤ D) (X B P Q) :
    F.stain p ω w D X B P + F.stain p ω w D X B Q ≤
      F.stain p ω w D X B (P ⊔ Q) + F.stain p ω w D X B (P ⊓ Q) := by
  have k := h.toValid.k.loc p.property hD
  unfold stain
  rw [k.sup, k.inf, add_comm (ω.len.common _ _ (_ ⊓ _))]
  exact ω.len.common_supermod (F.localLS w ω hD B) (h.toValid.eva_le ..) (k.le ..) (k.le ..)

lemma gap_locSlotKer (hD : 0 ≤ D) (hP : P ≤ B.profile) :
    ω.len.gap (F.LS p w D B).full (F.locSlotKer p D B w P) =
      D * (F.fam.ρ * P.mass) := by
  rw [ω.len.gap_of_ge ((h.toValid.k.loc p.property hD).le ..),
    h.toValid.len_LS ω w hD, h.toValid.len_locSlotKer ω w hD, h.toValid.k.len_slotKer,
    inf_eq_left.mpr hP, show F.intensity = _ from h.haar, Intensity.m_haar]
  ring

lemma stain_eq (hD : 0 ≤ D) (X) (hP : P ≤ B.profile) :
    F.stain p ω w D X B P =
      D * (F.fam.ρ * P.mass) -
        ω.len.gap ((F.eva p w D B).map X) (F.locSlotKer p D B w P) := by
  rw [stain, ω.len.common_eq (F.localLS w ω hD B) (h.toValid.eva_le ..)
    ((h.toValid.k.loc p.property hD).le ..), h.gap_locSlotKer ω w hD hP]

lemma stain_box (hD : 0 ≤ D) (X) {A : Box} (ha : A ≤ B) (hP : P ≤ A.profile) :
    F.stain p ω w D X B P = F.stain p ω w D X A P := by
  have hr := (h.toValid.k.loc p.property hD).res ha w P
  rw [inf_eq_left.mpr hP] at hr
  have t := (W.place p.val).redArr_on D (h.rf.valid.res B A w)
  rw [h.stain_eq ω w hD X (hP.trans (Box.profile_mono ha)), h.stain_eq ω w hD X hP,
    ← hr, ← ω.len.gap_map _ (h.toValid.local_eva w ω hD B X)
      (by rw [t.1]; exact h.toValid.eva_le ..),
    ← Arr.map_comp]
  unfold eva
  rw [← Coh.Place.redArr_comp, h.rf.res_eval ha]

  rw [(h.rf.valid.eval ..).2, (h.rf.valid.res ..).1]

variable [LocalTheory] {M : Box} {U : Set (Z G)} {n : ℤ}

local notation "α" => R.α (Sigma.mk p ω)

lemma mask_full_gap {d} (q : Fit p.val M D B d n) (hU : MeasurableSet U) :
    ω.len.gap (F.LS p w D M).full
      ((F.loc p D M w U).comap (F.fam.crossKer p w M D B d)) =
    d * (F.fam.ρ * (B.profile.piece (back α n U)).mass) := by
  rw [h.toSeeded.gap_ray w ω q hU le_rfl,
    Arr.map_full (F.src_ray ..), (h.toValid.epi_ray w q).im, tgt_ray]
  exact h.gap_locSlotKer ω w q.nonneg (Profile.piece_le _)

lemma mask_tight {d} (q : Fit p.val M D B d n) (hU : MeasurableSet U) {c}
    (hc : d * (F.fam.ρ * (B.profile.piece (back α n U)).mass) = c) :
    let k := F.fam.crossKer p w M D B d
    ω.len.common (F.LS p w D M) (F.loc p D M w U).ker k = c ∧
    ω.len.gap (F.loc p D M w U).im k = c := by
  have hD := q.nonneg.trans q.le
  have hl := F.localLS w ω hD M
  have hk : F.fam.crossKer p w M D B d ≤ (F.LS p w D M).full :=
    (F.ray p w M D B d).ker_le_full.trans (by wt)
  have hp := ((h.toValid.local p.property hD).masks M w).proj hU
  dsimp only
  have hup := (ω.len.gap_im hl hp.src _).trans ((h.mask_full_gap ω w q hU).trans hc)
  refine ⟨(ω.len.tight hl hp hk ?_).trans hup, hup⟩
  rw [h.toSeeded.gap_ray w ω q hU hk,
    show F.fam.crossKer p w M D B d = (F.ray p w M D B d).ker from rfl,
    Arr.map_ker, LocLen.gap_bot_left]

lemma stain_ray (q : Fit p.val M D B D n) (hU : MeasurableSet U)
    {X} (hX : X ≤ (F.LT p w D).full) :
    F.stain p ω w D X B (B.profile.piece (back α n U)) =
    ω.len.common (F.LS p w D M) ((F.eva p w D M).map X)
      ((F.loc p D M w U).comap (F.fam.crossKer p w M D B D)) := by
  rw [h.stain_eq ω w q.nonneg X (Profile.piece_le _),
    ω.len.common_eq (F.localLS w ω q.nonneg M) (h.toValid.eva_le ..) (by wt),
    h.mask_full_gap ω w q hU, h.toSeeded.gap_ray_eva w ω q hU X,
    dropT_self, Ob.map_id, inf_eq_left.mpr hX]

/-- Joint collision colength in a masked common slot
is paid for by the stain on the new (third) piece. -/
lemma common_le_stain {A C : Box} {i j : ℤ}
    (fa : Fit p.val M D A D i) (fb : Fit p.val M D B D j) (fc : Fit p.val M D C D n)
    (hU : MeasurableSet U)
    (ha : A.profile.piece (back α i U) ≤ P)
    (hb : B.profile.piece (back α j U) ≤ P) :
    ω.len.common (F.LS p w D M) (F.loc p D M w U).ker
        (F.fam.crossKer p w M D C D ⊔
          (F.fam.crossKer p w M D A D ⊓ F.fam.crossKer p w M D B D)) ≤
      F.stain p ω w D (F.specKer p w D P) C (C.profile.piece (back α n U)) := by
  have hp := ((h.toValid.local p.property fa.nonneg).masks M w).proj hU
  have hl := F.localLS w ω fa.nonneg M
  have hey := h.toValid.local_eva w ω fa.nonneg M (F.specKer p w D P)
  have hk (B) : F.fam.crossKer p w M D B D ≤ (F.LS p w D M).full :=
    (F.ray p w M D B D).ker_le_full.trans (by wt)
  apply le_trans ((ω.len.proj_colengths hl hp).le
    (sup_le (hk C) (inf_le_left.trans (hk A))))
  rw [ω.len.gap_im hl hp.src,
    h.stain_ray ω w fc hU (h.toValid.specKer_le w fa.nonneg P)]

  refine ω.len.le_common hl hey (hl.of_le (by wt)) ?_
    (ω.len.gap_of_le (Arr.comap_mono _ le_sup_left)).le
  apply (ω.len.gap_anti_right hey (Arr.comap_mono _ le_sup_right)).trans
  rw [Arr.comap_inf]
  apply (ω.len.gap_to_inf hey ..).trans
  rw [h.toSeeded.feed w ω fa hU ha le_rfl, h.toSeeded.feed w ω fb hU hb le_rfl, zero_add]

end Prefull
end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
