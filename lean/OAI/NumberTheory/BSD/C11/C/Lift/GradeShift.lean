module

public import OAI.NumberTheory.BSD.C11.C.Lift.QShift
public import OAI.NumberTheory.BSD.C11.C.Lift.DiagLabel
public import OAI.NumberTheory.BSD.C11.Mural.Spans
public import OAI.NumberTheory.BSD.C11.GradeColumn.QGrades
import OAI.NumberTheory.BSD.Prob.Label.Stage

/-!
# Uncentering graded degrees

On a mural a label from the diagonal is central; changing the
centering as a function of such a label gives a central charge shift.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR MeasureTheory

variable {ι κ : Type} [PartialOrder ι] [Fintype ι] [Fintype κ]
variable {C : Stage} [C.Full] {X Y : C.Obj} (m : Mural ι X Y)
variable {α : Type*} [MeasurableSpace α] (t : ι → α)

namespace Mural

lemma diag_blocks_block (i) : m.diag.blocks.block i = m.piece i :=
  (m.diag.blocks_block i).trans (m.range_pin i)

lemma diag_blocks_split (u) : m.diag.blocks.Split u ↔ m.Split u :=
  m.diag.blocks_split u

lemma diag_blocks_mask_back (s : Set ι) (i) [Decidable (i ∈ s)] :
    m.back i (m.diag.blocks.mask s) = if i ∈ s then m.net.hi i else m.net.lo i := by
  have hhi : m.back i (m.piece i) = m.net.hi i := by
    rw [← m.apply_top, m.back_apply, inf_top_eq, sup_eq_right.mpr (m.net.lo_le_hi i)]
  have hm (u) : m.back i (m.diag.blocks.block i ⊓ u) = m.back i u := by
    rw [diag_blocks_block,back_inf,hhi,inf_eq_right.mpr (m.back_le_hi _ _)]
  rw [← hm,m.diag.blocks.block_inf_mask]
  by_cases hi : i ∈ s <;> simp [hi,diag_blocks_block,hhi]

lemma diag_label_mass :
    (m.diag.label t).mass = ∑ i, ENNReal.ofReal (m.net.wt i) • Measure.dirac (t i) := by
  simp only [Diag.label, Label.blocks_mass, diag_blocks_block, len_piece]

lemma diag_label_preserves {u} (hu : m.Split u) : (m.diag.label t).Preserves u :=
  Label.blocks_preserves _ _ ((m.diag_blocks_split u).mpr hu)

end Mural

namespace QDegree.Grades

variable {m} {D : QDegree κ X.Cut} {E E' : QDegree κ Y.Cut}
    {q q' : ι → QHerm κ} (h : D.Grades E m q)
include h

lemma diag_blocks_mask_reg (s) : E.reg (m.diag.blocks.mask s) := by
  classical
  rw [h.reg]
  refine ⟨(m.diag_blocks_split _).mp (m.diag.blocks.split_mask _), fun i => ?_⟩
  rw [m.diag_blocks_mask_back]
  split
  · exact h.flat.reg_hi _
  · exact h.flat.reg_lo _

lemma diag_blocks_mask_sum (s) :
    E.d (m.diag.blocks.mask s) + E.d (m.diag.blocks.mask sᶜ) = E.d ⊤ := by
  classical
  rw [h.d (h.diag_blocks_mask_reg _), h.d (h.diag_blocks_mask_reg _), h.d E.reg_top,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [m.diag_blocks_mask_back, m.diag_blocks_mask_back, m.back_top]
  by_cases hi : i ∈ s <;> simp [hi]

lemma central_diag_label : (m.diag.label t).All E.Central := by
  refine Label.all_of_meas fun s hs => ⟨?_, fun u hu =>
    m.diag_label_preserves t ((h.reg _).mp hu).1 s⟩
  rw [splits_iff, Label.blocks_cell_yes _ _ hs, Label.blocks_cell_no _ _ hs]
  exact ⟨h.diag_blocks_mask_reg _, h.diag_blocks_mask_reg _, h.diag_blocks_mask_sum _⟩

variable {t}

lemma uncenters [MeasurableSingletonClass α] (h' : D.Grades E' m q')
    {g : α → QHerm κ} (hg : ∀ i, g (t i) = q i - q' i) :
    E.Uncenters E' (m.diag.label t) g := by
  have hr (u) : E'.reg u ↔ E.reg u := (h'.reg u).trans (h.reg u).symm
  refine ⟨h.central_diag_label t, Label.blocks_integrable .., funext fun u =>
    propext (hr u), fun {u} hu => ?_⟩
  have hs := (m.diag_blocks_split u).mpr ((h.reg _).mp hu).1
  rw [h'.d ((hr _).mpr hu), h.d hu, Label.blocks_integral_massOn _ _ hs g,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg,smul_sub,m.diag_blocks_block,m.len_piece_inf,← add_sub_assoc,sub_add_cancel]

end QDegree.Grades

/-! ## Changing coordinates -/

variable {g : α → QHerm κ} {x : Label X.Cut α}

namespace QDegree.Uncenters

lemma of_iso {D D' : QDegree κ X.Cut} {E E' : QDegree κ Y.Cut} {y : Label Y.Cut α}
    (h : E.Uncenters E' y g) (e : X ≅ₒ Y)
    (he : ∀ u, E.extd (e.hom.map u) = D.extd u)
    (he' : ∀ u, E'.extd (e.hom.map u) = D'.extd u)
    (hxy : x.Intertwines e.hom y) : D.Uncenters D' x g := by
  have hr (u) : D.reg u ↔ E.reg (e.hom.map u) := by
    rw [← extd_ne_bot, ← extd_ne_bot, he]
  have hr' (u) : D'.reg u ↔ E'.reg (e.hom.map u) := by
    rw [← extd_ne_bot, ← extd_ne_bot, he']
  have hd (u) : D'.reg u ↔ D.reg u := by rw [hr', hr, h.reg]
  have hp {u} (hu : D.reg u) : x.Preserves u := by
    rw [← Hom.comap_map_of_injective e.injective u]
    exact hxy.preserves_comap (h.preserves ((hr _).mp hu))
  have ht := Hom.range_eq_top.mpr e.surjective
  refine ⟨fun s => ⟨?_, fun _ hu => hp hu s⟩, ?_, funext fun u => propext (hd u), ?_⟩
  · have hy := (hxy.cell s).map_yes
    have hn := (hxy.cell s).compl.map_yes
    simp only [ht,top_inf_eq,Cell.yes_compl] at hy hn
    rw [Splits, ← he, ← he, ← he, hy, hn, Hom.map_top, ht]
    exact h.splits _
  · rw [hxy.mass_mono e.injective,ht,Label.massOn_top]
    exact h.integrable
  · intro u hu
    have hu' := (hd _).mpr hu
    have hv := (hr _).mp hu
    have d : E.d (e.hom.map u) = D.d u := by
      rw [← WithBot.coe_eq_coe, ← E.extd_eq hv, he, D.extd_eq hu]
    rw [← WithBot.coe_eq_coe, ← D'.extd_eq hu', ← he',
      E'.extd_eq ((hr' _).mp hu'), h.d hv, d, hxy.massOn (hp hu),
      Hom.ker_eq_bot.mpr e.injective, Label.massBetween_bot]

end QDegree.Uncenters

lemma Label.intertwines_sheet_perm (x : Label X.Cut α)
    (s t : Sheet X) (e : s.idx ≃ t.idx) :
    (x.sheet s).Intertwines (s.perm t e).hom (x.sheet t) := by
  rw [intertwines_into_sheet]
  intro i
  rw [show (t.coord i).comp (s.perm t e).hom = s.coord (e.symm i) from
    Hom.ext fun _ => Sheet.coord_perm ..]
  exact x.intertwines_coord _ _

lemma QColumn.Uncenters.of_copies {D E : QColumn κ X}
    (h : ∀ (J : Type) [_root_.Finite J],
      (D.copies J).Uncenters (E.copies J) (Label.pi (fun _ => x)) g) :
    D.Uncenters E x g := by
  intro s
  let t := Sheet.copies X s.idx
  have ht : (D.d t).Uncenters (E.d t) (x.sheet t) g := by
    rw [show x.sheet t = _ from x.sheet_copies s.idx]
    exact h _
  exact ht.of_iso (s.perm t (Equiv.refl _)) (D.perm _ _ _) (E.perm _ _ _)
    (x.intertwines_sheet_perm _ _ _)

end OAI.NumberTheory.BSD
