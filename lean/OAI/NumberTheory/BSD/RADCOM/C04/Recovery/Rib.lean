module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Thread
public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Split

/-!
# Ribs in slot

Recover strands for the tooth kernels, viewed as cuts in slots: ribs.
Their order properties transport from tape, including the barrier
comparison at a prefix. Compute their exact slopes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}

/-- A rib: slot version of a tooth (cone within a prefix, dually). -/
def rib (D : Deck W E) (Ps : GoodSet) (v : QRow ℕ) (P : E.Point KB) (β t : ℝ) (B : Box) :
    ℝ → W.G.Cut :=
  D.fam.strand Ps B (D.tooth v P β B (B.band.box t))

/-- Kernel for the prefix ending at s. -/
def pref (D : Deck W E) (B : Box) (s w : ℝ) : W.G.Cut :=
  (W.η.arr (D.fam.res B (B.band.box s) w)).ker

lemma rank_nonneg (D : Deck W E) (B : Box) : 0 ≤ D.rank B :=
  mul_nonneg D.fam.ρ_nonneg B.mass_nonneg

variable [W.Zonal]
attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a)
include h

lemma rib_thread (hP : P ∈ E.labels) (hβ : 0 < β) (t : ℝ) (B : Box) :
    D.fam.Thread Ps B (D.rib Ps v P β t B) (D.tooth v P β B (B.band.box t)) := by
  refine h.rf.strand_thread (Eventually.of_forall fun _ => le_sup_left) ?_
    ((h.profile hP).length hβ rfl) ?_
  · filter_upwards [(h.profile hP).reg (B.band.box t) hβ] with w r
    exact (h.rf.reg_evalKer B w).sup r
  · filter_upwards [h.rad (B.band.box t) hP hβ] with w e p hp w' hw
    rw [tooth, tooth, Arr.map_sup]
    exact sup_le_sup (h.rf.rad_evalKer ..) (e p hp w' hw)

lemma rib_codim (hP : P ∈ E.labels) (hβ : 0 < β) (ht : 0 ≤ t) (B : Box) (w : ℝ) :
    (D.slot B w).codim (D.rib Ps v P β t B w) = D.rank B * fraction a B.h β t := by
  apply (h.rib_thread hP hβ t B).codim h.rf
  simpa only [Band.h_box_of_nonneg _ ht] using
    (h.profile hP).length (B := B) (T := B.band.box t) hβ rfl

lemma rib_res (hP : P ∈ E.labels) (hβ : 0 < β) (t : ℝ) {A} (hab : A ≤ B) (w : ℝ) :
    (W.η.arr (D.fam.res B A w)).map (D.rib Ps v P β t B w) ≤ D.rib Ps v P β t A w := by
  apply (h.rib_thread hP hβ t B).res_le h.rf hab (h.rib_thread hP hβ t A)
  filter_upwards [(h.profile hP).shrink hβ
    (Box.box_le_box (t := t) hab.1 le_rfl)] with u l
  exact sup_le_sup (h.rf.evalKer_anti hab u) l

lemma rib_res_eq (hP : P ∈ E.labels) (hβ : 0 < β) (t : ℝ)
    {A} (hab : A ≤ B) (band : A.band = B.band) (w : ℝ) :
    (W.η.arr (D.fam.res B A w)).map (D.rib Ps v P β t B w) = D.rib Ps v P β t A w := by
  apply (h.rib_thread hP hβ t B).res_eq h.rf hab (h.rib_thread hP hβ t A)
  exact Eventually.of_forall fun u => by
    rw [tooth, tooth, band, sup_right_comm, sup_of_le_right (h.rf.evalKer_anti hab u)]

lemma rib_compare (hP : P ∈ E.labels) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hu : 0 ≤ u)
    (cmp : ∀ z, 0 ≤ z → z ≤ B.h → z ≤ t → (t-z)/β ≤ (u-z)/γ) :
    D.rib Ps v P γ u B ≤ D.rib Ps v P β t B := by
  apply (h.rib_thread hP hγ u B).le h.rf (h.rib_thread hP hβ t B)
  refine (h.profile hP).compare hβ hγ rfl rfl ?_
  simpa only [Band.h_box_of_nonneg _ ht, Band.h_box_of_nonneg _ hu]

lemma rib_escape (hP : P ∈ E.labels) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) {s} (hs : 0 ≤ s) (hs' : s ≤ B.h)
    (cmp : ∀ z, s ≤ z → z ≤ t → (t-z)/β ≤ (u-z)/γ)
    (w : ℝ) :
    D.pref B s w ⊓ D.rib Ps v P γ u B w ≤ D.rib Ps v P β t B w := by
  have es := (h.profile hP).escape (B := B.band.box s)
    (T := B.band.box t) (U := B.band.box u) hβ hγ rfl rfl (by
      simpa only [Band.h_box_of_nonneg _ hs,
        Band.h_box_of_nonneg _ ht, Band.h_box_of_nonneg _ hu])
  have sb := Box.band_box_le hs'
  apply ((Table.Thread.res_ker h.rf sb).inf h.rf (h.rib_thread hP hγ u B)).le
    h.rf (h.rib_thread hP hβ t B) _ w
  filter_upwards [es] with w' e
  rw [tooth, tooth, inf_comm, sup_inf_assoc_of_le _ (h.rf.evalKer_anti sb w')]
  exact sup_le_sup_left (by simpa only [inf_comm] using e) _

lemma rib_along {D' : Deck W E} {a' : ℝ}
    (h' : D'.Ordinary Ps C v a') {m} (hm : D.fam.IsHom D'.fam m)
    (al : D.Along v D' (fun w => m (.tape w))) (hP : P ∈ E.labels) (hβ : 0 < β)
    (t : ℝ) (B : Box) (w : ℝ) :
    (W.η.arr (m (.slot B w))).map (D.rib Ps v P β t B w) ≤ D'.rib Ps v P β t B w := by
  apply (h.rib_thread hP hβ t B).along h.rf h'.rf (h'.rib_thread hP hβ t B) hm
  filter_upwards [al (B.band.box t) hP hβ] with u e
  rw [tooth, tooth, Arr.map_sup]
  exact sup_le_sup (h.rf.along_evalKer h'.rf hm ..) e

lemma len_slot (B : Box) (w : ℝ) : len (D.slot B w).full = D.rank B := h.rf.rank_S ..

lemma rib_len (hP : P ∈ E.labels) (hβ : 0 < β) (ht : 0 ≤ t) (B : Box) (w : ℝ) :
    len (D.rib Ps v P β t B w) =
      D.fam.ρ * B.h * (1 - fraction a B.h β t) * B.ell := by
  have l := h.rib_codim hP hβ ht B w
  rw [Ob.codim] at l
  change len (D.slot B w).full - _ = _ at l
  rw [h.len_slot, rank, Box.mass] at l
  linear_combination -l

lemma rib_qrate (hP : P ∈ E.labels) (hβ : 0 < β) (ht : 0 ≤ t) (B : Box) (w : ℝ) :
    (D.fam.slot B).qrate (D.rib Ps v P β t B) =
      (D.slot B w).codim (D.rib Ps v P β t B w) * B.avgNu := by
  have r := h.rf.rate_eq_mul_dNu Set.Subset.rfl (h.rf.flow B).two
    (h.rib_thread hP hβ t B).toStable (h.rib_len hP hβ ht B w) (by
      intro J hj
      exact (len_mono (h.rib_res hP hβ t (B.withBand_le hj) w)).trans_eq
        (h.rib_len hP hβ ht (B.withBand J) w))
  rw [Table.qrate_eq, h.rf.speed_slot, r, h.rib_codim hP hβ ht, rank, Box.vol, Box.mass,
    ← B.avgNu_mul_ell]
  ring

lemma rib_bound (hP : P ∈ E.labels) (hβ : 0 < β) (ht : 0 ≤ t)
    (f : ℝ → ℝ) (rate : HasRate f B.avgNu)
    (bound : ∀ᶠ u in atTop, D.Charge u (D.tooth v P β B (B.band.box t) u) (f u))
    (w : ℝ) :
    W.qdeg (D.fam.S B w) (D.rib Ps v P β t B w) ≤
      (D.slot B w).codim (D.rib Ps v P β t B w) * f w := by
  have thread := h.rib_thread hP hβ t B
  apply sub_nonpos.mp
  apply ge_of_tendsto (h.rf.full B)
  filter_upwards [thread.pull, h.rf.eventually_epi_eval B,
    thread.codim_eventually h.rf w, bound] with u pull e len bd
  have slope := (h.rf.flow B).hasRate_qdeg thread.toStable w u
  have loss := (h.rf.qdeg_eval e (thread.reg u)).2
  rw [pull] at loss
  rw [h.rib_qrate hP hβ ht B w, mul_assoc, ← rate w u] at slope
  change (D.tape u).codim _ = _ at len
  rw [Charge, len] at bd
  linear_combination bd + loss - slope

end Ordinary
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
