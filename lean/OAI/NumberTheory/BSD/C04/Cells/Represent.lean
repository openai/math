module

public import OAI.NumberTheory.BSD.C04.Cells.RepAPI
import OAI.NumberTheory.BSD.C04.Cells.Rank
import OAI.NumberTheory.BSD.C04.Cells.Strip
import OAI.NumberTheory.BSD.C02.Tape.HubOps

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Hub

open Filter Matrix MeasureTheory ShaFiniteness ShaFiniteness.Stage.Obj HeckeWeil.AR
open scoped Classical

variable {C : ℝ} {s : Scale} {K : NF} {H : Hub C s K}
  {X Y : Coord s} {B T : Box} {c c' : Tint} {w w' : ℝ}
  {U V : (H.T X w).Cut} {P Q : ℝ → Ann X}

namespace Represents

abbrev Age (B : Box) := Set.Ioo 0 B.h

abbrev part (B : Box) (u : Age B) : Box := ⟨B.band, u, u.2.1⟩

lemma part_le (B : Box) (u : Age B) : part B u ≤ B :=
  ⟨le_rfl, u.2.2.le⟩

lemma part_m (hw : B.m ≤ w) (u : Age B) : (part B u).m ≤ w :=
  (Box.m_mono (part_le B u)).trans hw

lemma congr' (r : H.Represents B c U P)
    (h : ∀ u ∈ Set.Ioo 0 B.h, ∀ᶠ n in divF, ∀ x, P u n x ↔ Q u n x) :
    H.Represents B c U Q := by
  obtain ⟨f, rfl, hf⟩ := r.witness
  refine ⟨r.field, r.usable, fun u hu v hv huv => ?_, f, rfl,
    fun u => (hf u).congr (h u u.2)⟩
  filter_upwards [h u hu, h v hv, r.nested u hu v hv huv] with n h1 h2 h3 x
  rw [← h1 x, ← h2 x]
  exact h3 x

lemma sup' (r : H.Represents B c U P) (r' : H.Represents B c V Q) :
    H.Represents B c (U ⊔ V) (fun u n x => P u n x ∧ Q u n x) := by
  obtain ⟨f, rfl, hf⟩ := r.witness
  obtain ⟨g, rfl, hg⟩ := r'.witness
  refine ⟨r.field, r.usable, fun u hu v hv huv => ?_, fun u => f u ⊔ g u,
    iSup_sup_eq.symm, fun u => (hf u).sup (hg u) r.field⟩
  filter_upwards [r.nested u hu v hv huv, r'.nested u hu v hv huv] with n h h' x
  exact And.imp (h x) (h' x)

lemma map' {a : Tbl X Y ℂ}
    (r : H.Represents B c U P) (hw : B.m ≤ w') (ha : a.Price K (w - w')) :
    H.Represents B c ((H.act w w' a).map U) (fun u n x => P u n (a n *ᵥ x)) := by
  obtain ⟨f, rfl, hf⟩ := r.witness
  refine ⟨r.field, hw, fun u hu v hv huv => ?_, _, (Hom.gc _).l_iSup,
    fun u => (hf u).map ha⟩
  exact (r.nested u hu v hv huv).mono fun _ hn _ => hn _

lemma ident' (r : H.Represents B c U P) (hw : B.m ≤ w') (hle : w' ≤ w) :
    H.Represents B c ((H.act w w' (Tbl.ident X ℂ)).map U) P :=
  (r.map' hw ((Tbl.price_ident K X).mono (sub_nonneg.mpr hle))).congr' (by simp)

lemma rad' (r : H.Represents B c U P) (p) (hw : B.m ≤ w') (hle : w' ≤ w) :
    H.Represents B c ((H.rad X w w' p).map U) P := by
  obtain ⟨f, rfl, hf⟩ := r.witness
  exact ⟨r.field, hw, r.nested, _, (Hom.gc _).l_iSup,
    fun u => (hf u).rad p hle⟩

lemma extend' (r : H.Represents B c U P)
    (hb : B.band = T.band) (hh : B.h ≤ T.h) (hw : T.m ≤ w) :
    H.Represents T c U (fun u n x => u < B.h → P u n x) := by
  obtain ⟨f, rfl, hf⟩ := r.witness
  let g (u : Age T) := if hu : u.val < B.h then f ⟨u, u.2.1, hu⟩ else ⊥
  refine ⟨r.field, hw, fun u hu v hv huv => ?_, g, ?_, fun u => ?_⟩
  · by_cases hv' : v < B.h
    · have hu' := huv.trans_lt hv'
      exact (r.nested u ⟨hu.1, hu'⟩ v ⟨hv.1, hv'⟩ huv).mono fun _ hn x hx _ =>
        hn x (hx hu')
    exact .of_forall fun _ _ _ hz => False.elim (hv' hz)
  · refine le_antisymm (iSup_le fun u => ?_) (iSup_le fun u => ?_)
    · let v : Age T := ⟨u, u.2.1, u.2.2.trans_le hh⟩
      refine le_iSup_of_le v ?_
      simp [g, v, u.2.2]
    · unfold g
      split
      · exact le_iSup f _
      · exact bot_le
  · rw [← hb]
    by_cases hu : u.val < B.h
    · simpa [g, hu] using hf ⟨u, u.2.1, hu⟩
    · simpa [g, hu] using Rows.bot H X w ⟨B.band, u, u.2.1⟩ c

variable [CellAPI]

lemma le_cell' (r : H.Represents B c U P) : U ≤ H.cell X w B c := by
  obtain ⟨f, rfl, hf⟩ := r.witness
  exact iSup_le fun u => ((hf u).le_cell r.field).trans
    (H.cell_mono X w r.field (part_le B u))

lemma le_of' (r : H.Represents B c U P) (r' : H.Represents T c' V Q)
    (hb : B ≤ T) (hc : c.colors r.field ⊆ c'.colors r'.field)
    (h : ∀ u ∈ Set.Ioo 0 B.h, ∀ᶠ n in divF, ∀ x, Q u n x → P u n x) :
    U ≤ V := by
  obtain ⟨f, rfl, hf⟩ := r.witness
  obtain ⟨g, rfl, hg⟩ := r'.witness
  refine iSup_le fun u => ?_
  let v : Age T := ⟨u, u.2.1, u.2.2.trans_le hb.2⟩
  exact le_iSup_of_le v ((hf u).le_of (hg v) r.field r'.field (part_m r.usable u)
    ⟨hb.1, le_rfl⟩ hc (h u u.2))

lemma le' (r : H.Represents B c U P) (r' : H.Represents B c V Q) :
    (∀ u ∈ Set.Ioo 0 B.h, ∀ᶠ n in divF, ∀ x, Q u n x → P u n x) → U ≤ V :=
  r.le_of' r' le_rfl (Finset.Subset.refl _)

lemma eq' (r : H.Represents B c U P) (r' : H.Represents B c V P) :
    U = V :=
  (r.le' r' (by simp)).antisymm (r'.le' r (by simp))

lemma row_le (r : H.Represents B c U P) (u : Age B)
    (hv : H.Rows (part B u) c V (P u)) : V ≤ U := by
  obtain ⟨f, rfl, hf⟩ := r.witness
  exact le_iSup_of_le u (hv.eq (hf u) r.field (part_m r.usable u)).le

lemma split' (r : H.Represents B c U P)
    {F : NF} (hc : c.F ≤ F) {V : F.Gal → (H.T X w).Cut}
    (h : ∀ g ∈ c.colors hc, H.Represents B ⟨F, g⟩ (V g) P) :
    U = ⨆ g ∈ c.colors hc, V g := by
  have hF : F ≤ K := by
    obtain ⟨g, hg⟩ := NF.res_surjective hc c.g
    exact (h g (by simpa)).field
  apply le_antisymm
  · obtain ⟨f, rfl, hf⟩ := r.witness
    refine iSup_le fun u => ?_
    obtain ⟨Y, W, a, ha, he, hP⟩ := hf u
    rw [he, H.cell_split Y W _ hc hF, (Hom.gc (H.act W w a)).l_iSup₂]
    exact iSup₂_mono fun g hg => (h g hg).row_le u ⟨Y, W, a, ha, rfl, hP⟩
  · refine iSup₂_le fun g hg => (h g hg).le_of' r le_rfl ?_ (by simp)
    intro x hx
    rw [Tint.mem_colors] at hg hx ⊢
    change NF.res hF x = g at hx
    rw [← NF.res_trans hc hF x, hx, hg]

lemma parts' (r : H.Represents B c U P)
    {t} (ht : Band.Parts t B.band.lo B.band.hi)
    {V : Band → (H.T X w).Cut}
    (h : ∀ I ∈ t, H.Represents ⟨I, B.h, B.pos⟩ c (V I) P) :
    U = ⨆ I ∈ t, V I := by
  apply le_antisymm
  · obtain ⟨f, rfl, hf⟩ := r.witness
    refine iSup_le fun u => ?_
    obtain ⟨Y, W, a, ha, he, hP⟩ := hf u
    rw [he, H.cell_parts Y W (B := part B u) r.field ht, (Hom.gc (H.act W w a)).l_iSup₂]
    exact iSup₂_mono fun I hI => (h I hI).row_le u ⟨Y, W, a, ha, rfl, hP⟩
  · exact iSup₂_le fun I hI =>
      (h I hI).le_of' r ⟨ht.sub hI, le_rfl⟩ (Finset.Subset.refl _) (by simp)

/-! ## Integral formula -/

lemma len_eq' (r : H.Represents B c U P) :
    len U = (K.deg : ℝ) / c.F.deg * B.band.ell *
      ∫ u in Set.Ioo 0 B.h, X.outDim (P u) := by
  rw [← integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le B.pos.le]
  let zone (t : ℝ) :=
    if ht : 0 < t then H.cell X w ⟨B.band, t, ht⟩ c else ⊥
  have hz : MonotoneOn zone (Set.Icc 0 B.h) := by
    intro x _ y _ hxy
    dsimp only [zone]
    split
    · next hx =>
        rw [dite_eq_left (hx.trans_le hxy)]
        exact H.cell_mono X w r.field ⟨le_rfl, hxy⟩
    · exact bot_le
  have hzl (t) (ht : t ∈ Set.Icc 0 B.h) :
      len (zone t) = t * (X.vol K / c.F.deg * B.band.ell) := by
    rcases ht.1.eq_or_lt with rfl | ht'
    · simp [zone]
    · rw [show zone t = _ from dite_eq_left ht', H.len_cell X r.field
        ((Box.m_mono (B := ⟨B.band, t, ht'⟩) (C := B) ⟨le_rfl, ht.2⟩).trans r.usable)]
      dsimp only [Coord.mass, Box.m]
      ring
  have hu : U ≤ zone B.h := by simpa [zone, B.pos] using r.le_cell'
  refine (C04.strip_len B.pos zone hz _ hzl U hu _ ?_).2
  intro x hx
  let u : Age B := ⟨x, hx⟩
  obtain ⟨f, he, hf⟩ := r.witness
  obtain ⟨F, hF⟩ := (hf u).shift B c
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [show zone x = _ from dite_eq_left hx.1]
    exact r.row_le u (hF.restrict r.field r.usable (part_le B u))
  · rw [he]
    refine iSup_le fun v => ?_
    rcases le_total (v : ℝ) x with hv | hv
    · rw [show zone x = _ from dite_eq_left hx.1]
      exact le_sup_of_le_left (((hf v).le_cell r.field).trans
        (H.cell_mono X w r.field ⟨le_rfl, hv⟩))
    · exact le_sup_of_le_right ((hf v).le_of hF r.field r.field (part_m r.usable v)
        (part_le B v) (Finset.Subset.refl _) (r.nested u u.2 v v.2 hv))
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | ht'
    · simp [zone]
    · have htB : (⟨B.band, t, ht'⟩ : Box) ≤ B := ⟨le_rfl, ht.2⟩
      rw [show zone t = _ from dite_eq_left ht',
        (hF.restrict r.field r.usable htB).length r.field ((Box.m_mono htB).trans r.usable)]
      dsimp only [Box.m, u]
      ring

lemma of_rows {A : Ann X} (h : H.Rows B c U A)
    (hc : c.F ≤ K) (hw : B.m ≤ w) :
    H.Represents B c U (fun _ => A) := by
  let f (u : Age B) := U ⊓ H.cell X w (part B u) c
  have r : H.Represents B c (⨆ u, f u) (fun _ => A) :=
    ⟨hc, hw, by simp, f, rfl, fun u => h.restrict hc hw (part_le B u)⟩
  have e : (⨆ u, f u) = U := by
    apply eq_of_len_eq (iSup_le fun _ => inf_le_left)
    rw [r.len_eq', h.length hc hw, setIntegral_const, Real.volume_real_Ioo,
      sub_zero, max_eq_left B.pos.le, smul_eq_mul, Box.m]
    ring
  rwa [e] at r

lemma to_rows {A : Ann X} (r : H.Represents B c U (fun _ => A)) :
    H.Rows B c U A := by
  obtain ⟨_, _, hf⟩ := r.witness
  obtain ⟨u⟩ := (Set.nonempty_Ioo.mpr B.pos).to_subtype
  obtain ⟨V, hV⟩ := (hf u).shift B c
  rwa [r.eq' (of_rows hV r.field r.usable)]

end Represents

public theorem fillRepAPI [CellAPI] : RepAPI where
  represents_cell H X := Represents.of_rows (Rows.cell H X _ _ _)
  represents_bot H X := Represents.of_rows (Rows.bot H X _ _ _)
  represents_strip _ _ _ _ _ hc hw f _ hn hf :=
    ⟨hc, hw, hn, f, rfl, fun u => (hf u).to_rows⟩
  congr r := r.congr'
  le_cell r := r.le_cell'
  le_of r := r.le_of'
  le r := r.le'
  eq r := r.eq'
  sup r := r.sup'
  map r := r.map'
  ident r := r.ident'
  rad r := r.rad'
  extend r := r.extend'
  split r := r.split'
  parts r := r.parts'
  len_eq r := r.len_eq'

end OAI.NumberTheory.BSD.C02.Hub
