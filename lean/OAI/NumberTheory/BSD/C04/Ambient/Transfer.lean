module

public import OAI.NumberTheory.BSD.C04.Ambient.LimCharge
public import OAI.NumberTheory.BSD.C04.Ambient.Match
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Transferring local tests via restricted charges

We compare charges *before* quotienting. This gives the two local
tests needed for a match, even over specified bases.
-/

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C04

variable {V : Type*} {A B : Ambient V} {v : V}
variable {q : A.L → F A.L → ℝ}


namespace LocalCh

section

variable {L : Type*} [RankLat L] {f : F L}

private lemma dil_nn (hf : 0 ≤ f) (t) : 0 ≤ dil t f := by simpa using dil_mono t hf
private lemma cell_nn (x : L) (d) : 0 ≤ dil d (indic x) := dil_nn (ind_nonneg _) d

private lemma cell_le (hf : 0 ≤ f) {d} (hd : 0 < d) :
    dil d (indic (scut f d)) ≤ f :=
  (dil_ind_le hd hf).mpr (scut_le_cut ..)

private lemma bound (hf : Capped f) : ∃ d, 0 < d ∧ f ≤ anchor d := by
  obtain ⟨_,d,-,hd⟩ := hf
  exact ⟨max 1 d, lt_max_of_lt_left zero_lt_one, hd.trans (anchor_mono (le_max_right ..))⟩

private lemma upper (hf : Capped f) :
    ∃ d, 0 < d ∧ f ≤ dil d (indic (scut f 0)) := by
  obtain ⟨d,hd,h⟩ := bound hf
  refine ⟨d,hd,le_iff_cut.mpr fun t => ?_⟩
  rw [indic, cut_dil_ind]
  split_ifs with ht htd
  · exact le_top
  · exact cut_le_scut f (not_le.mp ht)
  · rw [le_anchor_iff.mp h t (not_le.mp htd)]

private lemma stretch (f : F L) {d} (hd : 0 < d) :
    Tendsto (fun n : ℝ => scut (dil n f) d) atTop (𝓝 (scut f 0)) := by
  have e : Tendsto (fun n : ℝ => d / n) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_ge_atTop 0).mono fun _ hn => div_nonneg hd.le hn⟩
  exact ((scut_right f 0).tendsto.comp e).congr'
    ((eventually_gt_atTop 0).mono fun _ hn => (scut_dil hn f d).symm)

end

variable (h : LocalCh A v q)
include h

lemma cell_sat {d : ℝ} (hd : 0 ≤ d) (x z) :
    q z (dil d (indic x)) = len (dil d (indic x)) ↔ A.localGap v d x z = 0 := by
  rw [A.localGap_eq_zero_iff v hd, h.charge_indic hd, len_dil hd, indic, len_ind]

lemma sat {f : F A.L} (hf : Capped f) (nf : 0 ≤ f) (z) :
    q z f = len f ↔ ∀ d, 0 < d → A.localGap v d (scut f d) z = 0 := by
  constructor
  · intro e d hd
    have hi := h.inc (show z ≤ ⊤ from le_top) (cell_le nf hd)
    rw [h.top (cell_nn ..), h.top nf, e, sub_self] at hi
    exact (h.cell_sat hd.le _ _).mp (le_antisymm (h.le_len _ (cell_nn ..)) (sub_nonpos.mp hi))
  intro g
  obtain ⟨d,hd,hf'⟩ := bound hf
  apply le_antisymm (h.le_len _ nf)
  change f ∈ {w | len w ≤ q z f}
  refine closure_minimal ?_ (isClosed_le continuous_id.len continuous_const)
    (closure_by_layers hd.le nf hf' (P := fun w => len w ≤ q z w) ?_ ?_)
  · exact fun _ hw => hw.2.2.trans (h.mono z hw.2.1)
  · rw [h.zero, len_zero]
  · intro s t hs hst _ w nw _ hws he hw
    let y := dil t (indic (scut f t))
    have ht := hs.trans_lt hst
    have hy : q z y = len y := (h.cell_sat ht.le _ _).mpr (g t ht)
    have hi : y ⊓ anchor s ≤ w := by
      rw [show y ⊓ anchor s = dil s (ind (X := F A.L) (scut f t)) from
        dil_ind_inf _ hs hst.le]
      rcases hs.eq_or_lt with hs'|hs'
      · rw [← hs', dil_zero_left]; exact nw
      · exact (dil_ind_le hs' nw).mpr ((antitone_scut f hst.le).trans he)
    change len (w ⊔ y) ≤ _
    cash only [hw, hy, h.stack hs nw hws (show 0 ≤ y from cell_nn ..) z,
      len_mono (le_inf hi inf_le_left), len_val w y]


lemma includes_iff {f g : F A.L} (hf : Capped f) (hg : Capped g)
    (ng : 0 ≤ g) (z) :
    A.IncludesOver v (scut g 0) f z ↔
      ∀ t, 0 < t → q z (f ⊔ dil t g) = len (f ⊔ dil t g) := by
  simp_rw [fun t => h.sat (hf.sup (hg.dil t)) ((dil_nn ng t).trans le_sup_right) z, scut_sup]
  constructor
  · intro e t ht d hd
    rw [scut_dil ht]
    exact (A.isLocalGap v).zero_mono (e d hd) le_rfl
      (sup_le_sup le_rfl (antitone_scut g (div_nonneg hd.le ht.le))) le_rfl
  · intro e d hd
    exact tendsto_nhds_unique_of_eventuallyEq
      ((A.isLocalGap v).tendsto tendsto_const_nhds
        (tendsto_const_nhds.sup_nhds (stretch g hd)) tendsto_const_nhds)
      tendsto_const_nhds ((eventually_gt_atTop 0).mono fun t ht => e t ht d hd)

lemma disjoint_iff {x z} {g : F A.L} (hg : Capped g) (ng : 0 ≤ g)
    (hx : x ≤ scut g 0) (hz : x ≤ z) :
    A.DisjointOver v x (scut g 0) z ↔
      ∀ t, 0 < t → q z (dil t g) = q x (dil t g) := by
  have hh (d : ℝ) (hd : 0 < d) : A.overlap v d (scut g 0) x = d * len x := by
    rw [A.overlap_comm, A.overlap_of_le v hx, max_eq_left hd.le]
  constructor
  · intro e t ht
    obtain ⟨d,hd,le⟩ := upper (hg.dil t)
    rw [scut_dil ht, zero_div] at le
    have hi := h.inc hz le
    rw [h.charge_indic hd.le, h.charge_indic hd.le, e d hd, hh d hd, sub_self] at hi
    exact le_antisymm (sub_nonpos.mp hi) (h.mono_x hz (dil_nn ng t))
  · intro e d hd
    rw [← hh d hd]
    apply le_antisymm _ (A.overlap_mono_right v hz ..)
    refine le_of_tendsto_of_tendsto
      (A.tendsto_overlap v tendsto_const_nhds (stretch g hd) tendsto_const_nhds)
      (A.tendsto_overlap v tendsto_const_nhds (stretch g hd) tendsto_const_nhds)
      ((eventually_gt_atTop 0).mono fun t ht => ?_)
    have hi := h.inc hz (cell_le (dil_nn ng t) hd)
    rw [h.charge_indic hd.le, h.charge_indic hd.le, e t ht, sub_self] at hi
    exact sub_nonpos.mp hi

end LocalCh

lemma FlagMatch.Cut.support {L L' : Type*} [RankLat L] [RankLat L']
    {S : SpecSet L} {m : FlagMatch L L' S} {x x'} (hx : m.Cut x x') :
    ∃ g g', m.Rel g g' ∧ 0 ≤ g ∧ scut g 0 = x ∧ scut g' 0 = x' := by
  obtain ⟨g,hg,ng,rfl⟩ := S.cut_support hx.spec
  have h := m.rel_flag hg
  exact ⟨_, _, h, ng, rfl, ((h.cut 0).eq_iff hx).mpr rfl⟩


theorem localMatch_of_ch {S : SpecSet A.L} {m : Match A B S}
    {q' : B.L → F B.L → ℝ}
    (h : LocalCh A v q) (h' : LocalCh B v q')
    (H : ∀ {x x' g g'}, m.Cut x x' → A.ht x ≠ ⊤ → m.Rel g g' → 0 ≤ g → q' x' g' = q x g) :
    LocalMatch m v where
  includesOver hx hf hz _ fz e := by
    obtain ⟨g,g',hg,ng,rfl,rfl⟩ := hx.support
    rw [h.includes_iff (S.capped hf.spec) (S.capped hg.spec) ng] at e
    rw [h'.includes_iff hf.capped hg.capped (hg.nonneg_iff.mpr ng)]
    intro t ht
    have hy := hf.sup (hg.dil t)
    rw [H hz fz hy ((LocalCh.dil_nn ng t).trans le_sup_right), hy.len_eq, e t ht]
  disjointOver hx hy hz xy xz fx fz e := by
    obtain ⟨g,g',hg,ng,rfl,rfl⟩ := hy.support
    rw [h.disjoint_iff (S.capped hg.spec) ng xy xz] at e
    rw [h'.disjoint_iff hg.capped (hg.nonneg_iff.mpr ng)
      ((hx.le_iff hy).mpr xy) ((hx.le_iff hz).mpr xz)]
    intro t ht
    have nn := LocalCh.dil_nn ng t
    rw [H hz fz (hg.dil t) nn, H hx fx (hg.dil t) nn, e t ht]

end OAI.NumberTheory.BSD.C04
