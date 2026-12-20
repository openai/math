module
public import OAI.NumberTheory.BSD.C11.Mural.Grading
public import OAI.NumberTheory.BSD.C11.GradeColumn.Grades
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Degree
public import OAI.NumberTheory.BSD.C11.A.Bridge.Full

/-! # Scalar degrees on a grading -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Fintype ι] [Fintype κ]
variable {C : Stage} [C.Full] {X Y X' Y' : C.Obj}

namespace Net

variable {L : Type*} [RankLat L] (N : Net ι L) {D : Degree L} (h : N.Flat D)

/-- Shifted graded product in canonical cells. Uses **positive** shifts s. -/
abbrev gShift (s : ι → ℝ) : Degree N.Gr :=
  .pi fun i => (D.interval (h.reg_lo i) (h.reg_hi i)).shift (s i)

variable (s : ι → ℝ)

theorem reg_gShift (x) : (N.gShift h s).reg x ↔ ∀ i, D.reg (x i) := Iff.rfl

theorem d_gShift {x} (hx : (N.gShift h s).reg x) :
    (N.gShift h s).d x =
      ∑ i, (D.d (x i) - D.d (N.lo i) + s i * (len (x i).val - len (N.lo i))) := by
  rw [gShift, Degree.d_pi _ hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Degree.d_shift, Degree.d_interval, len_Icc] <;> exact hx i

theorem closed_gShift (hc : D.Closed) : (N.gShift h s).Closed :=
  Degree.closed_pi _ fun _ => (hc.interval ..).shift _

end Net

namespace Mural

theorem Split.unpack_sup {m : Mural ι X Y} {U V} (h : m.Split U) (h' : m.Split V) :
    m.unpack (U ⊔ V) = m.unpack U ⊔ m.unpack V :=
  WProd.ext fun _ => Subtype.ext (h.back_sup h' _)

variable (m : Mural ι X Y)

@[simp] theorem unpack_bot : m.unpack ⊥ = ⊥ := by
  simpa using m.unpack_pack ⊥

def packDegree (D : Degree m.net.Gr) : Degree Y.Cut :=
  .of (fun V => m.Split V ∧ D.reg (m.unpack V)) (fun V => D.d (m.unpack V))
    ⟨m.split_bot, by simp⟩ ⟨m.split_top, by rw [m.pack_gc.u_top]; exact D.reg_top⟩
    (fun h h' => ⟨h.1.inf h'.1, by rw [m.pack_gc.u_inf]; exact D.reg_inf h.2 h'.2⟩)
    (fun h h' => ⟨h.1.sup h'.1, by rw [h.1.unpack_sup h'.1]; exact D.reg_sup h.2 h'.2⟩)
    (by simp)
    (fun h h' => by rw [m.pack_gc.u_inf, h.1.unpack_sup h'.1]; exact D.supermod h.2 h'.2)
    (D.bdd.imp fun _ hb _ h => hb _ h.2)

theorem d_packDegree (D : Degree m.net.Gr) {V} (h : (m.packDegree D).reg V) :
    (m.packDegree D).d V = D.d (m.unpack V) := by
  classical
  exact ite_eq_left h

end Mural

namespace Degree

variable (D : Degree X.Cut) (m : Mural ι X Y) (h : m.net.Flat D) (q : ι → ℝ)

/-- Graded degree (principal-interval degrees, subtracting q). -/
def grade : Degree Y.Cut := m.packDegree (m.net.gShift h (-q))

theorem grades_grade : D.Grades (D.grade m h q) m q where
  flat := h
  reg _ := Iff.rfl
  d hV := by
    rw [grade, m.d_packDegree _ hV, Net.d_gShift _ _ _ hV.2]
    simp only [Mural.unpack_val, Pi.neg_apply, neg_mul, sub_eq_add_neg]

namespace Grades

variable {D m q} {E : Degree Y.Cut} (g : D.Grades E m q)

include g

theorem eq_grade : E = D.grade m g.flat q := g.unique (D.grades_grade ..)

theorem split {V} (hV : E.reg V) : m.Split V := ((g.reg V).mp hV).1

theorem reg_back {V} (hV : E.reg V) (i) : D.reg (m.back i V) :=
  ((g.reg V).mp hV).2 i

theorem reg_pack (x) : E.reg (m.pack x) ↔ ∀ i, D.reg (x i) := by
  rw [g.reg, and_iff_right (m.split_pack x)]
  simp only [Mural.back_pack]

theorem d_top : E.d ⊤ = D.d ⊤ - ∑ i, q i * m.net.wt i := by
  rw [g.d E.reg_top, Finset.sum_sub_distrib, ← g.flat.sum_dw_top]
  simp only [Mural.back_top, Net.dw, Net.wt]

theorem reg_iff_of_grades {E' : Degree Y.Cut} {q'}
    (g' : D.Grades E' m q') (V) : E.reg V ↔ E'.reg V :=
  (g.reg _).trans (g'.reg _).symm

/-- Change of shift ("uncenter" with q' = 0). -/
theorem d_of_grades {E' : Degree Y.Cut} {q'}
    (g' : D.Grades E' m q') {V} (hV : E.reg V) :
    E.d V = E'.d V - ∑ i, (q i - q' i) * len ((m.pin i).map V) := by
  rw [g.d hV, g'.d ((g.reg_iff_of_grades g' V).mp hV), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(g.split hV).len_pin]; ring

end Grades
end Degree

namespace Mural
variable (m : Mural ι X Y)

omit [C.Full] in
@[simp] theorem back_piece (i) : m.back i (m.piece i) = m.net.hi i := by
  rw [← m.apply_hi]
  exact m.back_apply_cell i ⊤

omit [C.Full] in
theorem back_eq_lo {i j} (h : i ≠ j) {V} (hle : V ≤ m.piece j) :
    m.back i V = m.net.lo i := by
  apply le_antisymm _ (m.lo_le_back ..)
  rw [← m.back_bot i]
  intro x hx
  obtain ⟨y,hy,hink⟩ := m.mem_back.mp hx
  exact m.mem_back.mpr ⟨y, Cut.mem_bot.mpr
    ((m.pin_of_mem hink.mem_piece).symm.trans (m.pin_of_ne h (hle hy))), hink⟩

end Mural

namespace Degree.Grades

variable {D : Degree X.Cut} {m : Mural ι X Y} {q : ι → ℝ}
  {E : Degree Y.Cut} (g : D.Grades E m q)

include g

theorem reg_of_le_piece {i V} (h : V ≤ m.piece i) :
    E.reg V ↔ D.reg (m.back i V) := by
  refine ⟨fun hr => g.reg_back hr i, fun hr =>
    (g.reg V).mpr ⟨m.split_of_le_piece h, fun j => ?_⟩⟩
  rcases eq_or_ne j i with rfl|hne
  · exact hr
  rw [m.back_eq_lo hne h]
  exact g.flat.reg_lo _

theorem d_of_le_piece {i V} (h : V ≤ m.piece i) (hr : E.reg V) :
    E.d V = D.d (m.back i V) - D.d (m.net.lo i) - q i * len V := by
  rw [g.d hr, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← m.len_piece_inf, inf_eq_right.mpr h]
  · intro j _ hne
    rw [m.back_eq_lo hne h, sub_self, sub_self, mul_zero, sub_self]

theorem reg_piece (i) : E.reg (m.piece i) := by
  rw [g.reg_of_le_piece le_rfl, m.back_piece]
  exact g.flat.reg_hi _

theorem d_piece (i) : E.d (m.piece i) = m.net.dw D i - q i * m.net.wt i := by
  rw [g.d_of_le_piece le_rfl (g.reg_piece i), m.back_piece, m.len_piece, Net.dw]

theorem reg_apply (i) {U} (hU : D.reg U) : E.reg (m.apply i U) := by
  rw [g.reg_of_le_piece (m.apply_le_piece ..), m.back_apply]
  exact D.reg_sup (g.flat.reg_lo _) (D.reg_inf (g.flat.reg_hi _) hU)

theorem reg_inf_piece (i) {V} (hV : E.reg V) : E.reg (m.piece i ⊓ V) :=
  E.reg_inf (g.reg_piece i) hV

theorem reg_pin (i) {V} (hV : E.reg V) : E.reg ((m.pin i).map V) := by
  rw [(g.split hV).map_pin]
  exact g.reg_inf_piece _ hV

theorem reg_iff_piece (V) : E.reg V ↔ m.Split V ∧ ∀ i, E.reg (m.piece i ⊓ V) := by
  rw [g.reg]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [g.reg_of_le_piece inf_le_left, m.back_inf, m.back_piece,
      inf_eq_right.mpr (m.back_le_hi i V)]

theorem d_eq_sum_piece {V} (hV : E.reg V) : E.d V = ∑ i, E.d (m.piece i ⊓ V) := by
  rw [g.d hV]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.d_of_le_piece inf_le_left (g.reg_inf_piece _ hV),
      m.back_inf, m.back_piece, inf_eq_right.mpr (m.back_le_hi i V), m.len_piece_inf]

theorem d_eq_sum_pin {V} (hV : E.reg V) : E.d V = ∑ i, E.d ((m.pin i).map V) := by
  simpa only [(g.split hV).map_pin] using g.d_eq_sum_piece hV

end Degree.Grades

/-! ## Transport -/

section Linearize

variable (D : Degree X.Cut) (m : Mural ι X Y) (h : m.net.Flat D) (q : ι → ℝ)
  {E : Degree Y.Cut}

variable {D m q} in
theorem Degree.Grades.linearize (g : D.Grades E m q) (e : ι ≃ κ) (he : Monotone e) :
    D.Grades E (m.linearize e he) (q ∘ e.symm) where
  flat := g.flat.push e he
  reg V := by
    rw [g.reg, m.split_linearize, e.surjective.forall]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [m.back_linearize]
    have hs := Mural.single_pull e he (e i)
    rw [e.symm_apply_apply] at hs
    exact (g.flat.cell_sup hs (m.lo_le_back i V) (m.back_le_hi ..)).1.symm
  d {V} hV := by
    rw [g.d hV]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [Function.comp_apply, e.symm_apply_apply, m.back_linearize]
    have hs := Mural.single_pull e he (e i)
    rw [e.symm_apply_apply] at hs
    rw [← (g.flat.cell_sup hs (m.lo_le_back i V) (m.back_le_hi ..)).2 (g.reg_back hV i),
        ← m.net.len_cell_sup hs (m.lo_le_back i V) (m.back_le_hi ..)]
    rfl

theorem Degree.grade_linearize (e : ι ≃ κ) (he : Monotone e) :
    D.grade (m.linearize e he) (h.push e he) (q ∘ e.symm) = D.grade m h q :=
  ((D.grades_grade m h q).linearize e he).eq_grade.symm

end Linearize

/-! ## Grading and bridge -/

section

variable {L : Type*} [RankLat L] {D : Degree L}

theorem Degree.GradingRegular.flat_toNet {g : Grading L} (h : D.GradingRegular g) :
    g.toNet.Flat D :=
  Net.flat_of_linear g.toNet D (g.toNet.reg_of_hi D fun i => by rw [g.hi_toNet]; exact (h i).2)

theorem Net.Flat.asGradingRegular {ι : Type} [LinearOrder ι] [Fintype ι]
    {N : Net ι L} (h : N.Flat D) : D.GradingRegular N.asGrading :=
  fun i => ⟨h.reg_lo i, h.reg_hi i⟩

namespace Net.Flat

variable {N : Net ι L} (h : N.Flat D)

include h

omit [Fintype ι] in
theorem chainNet : N.chainNet.Flat D :=
  h.push order order_mono

theorem gradingRegular : D.GradingRegular N.grading :=
  h.chainNet.asGradingRegular

theorem reg_cellEquiv (i) (x) :
    D.reg (N.cellEquiv i x) ↔ D.reg (x : L) := by
  rw [cellEquiv_val]
  exact (h.cell_sup (single_grading i) x.2.1 x.2.2).1

theorem d_cellEquiv (i) {x : N.Cell i} (hx : D.reg x) :
    D.d (N.cellEquiv i x) - D.d (N.grading.lo (order i)) =
      D.d x - D.d (N.lo i) := by
  rw [cellEquiv_val]
  exact (h.cell_sup (single_grading i) x.2.1 x.2.2).2 hx

theorem reg_grEquiv (s : ι → ℝ) (x) :
    (N.chainNet.gShift h.chainNet s).reg (N.grEquiv x) ↔
      (N.gShift h s).reg x :=
  forall_congr' fun i => h.reg_cellEquiv i _

set_option backward.isDefEq.respectTransparency false in
theorem d_grEquiv (s : ι → ℝ) (x) :
    (N.chainNet.gShift h.chainNet s).d (N.grEquiv x) = (N.gShift h s).d x := by
  by_cases hx : (N.gShift h s).reg x
  · rw [N.chainNet.d_gShift _ _ ((h.reg_grEquiv _ x).mpr hx), N.d_gShift _ _ hx]
    refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (h.d_cellEquiv i (hx i)) ?_
    exact congrArg (_ * ·) ((N.cellEquiv i).len_eq _)
  · rw [Degree.d_eq_zero _ hx, Degree.d_eq_zero _ ((h.reg_grEquiv _ x).not.mpr hx)]

set_option backward.isDefEq.respectTransparency false in
theorem grading_cellMean (i : ι) :
    D.cellMean N.grading (order i) = N.dw D i / N.wt i := by
  rw [Degree.cellMean, h.dw_eq (single_grading i), N.wt_eq (single_grading i)]
  rfl

end Net.Flat

set_option backward.isDefEq.respectTransparency false in
theorem Net.total_grading_cell (N : Net ι L) (i : ι) :
    total (N.grading.Cell (order i)) = N.wt i :=
  (N.wt_eq (Net.single_grading i)).symm

end

/-! ## Full embeddings -/

theorem Net.Flat.fullEmbedding_grEquiv {L : Type*} [RankLat L] {D : Degree L}
    {N : Net ι L} (h : N.Flat D) (s : ι → ℝ) :
    (N.gShift h s).FullEmbedding
      (.pi (fun i => (D.cell h.gradingRegular i).shift (s i))) N.grEquiv where
  embed := N.grEquiv.embed
  reg := h.reg_grEquiv s
  d := h.d_grEquiv s
  surj {_} _ := N.grEquiv.toOrderIso.surjective _

theorem Mural.fullEmbedding_packDegree (m : Mural ι X Y) (D : Degree m.net.Gr) :
    D.FullEmbedding (m.packDegree D) m.pack := by
  refine .mk' m.pack_embed (fun x hx => ?_) (fun V hV => ⟨_, hV.2, hV.1.pack_unpack⟩)
  have hr : (m.packDegree D).reg (m.pack x) :=
    ⟨m.split_pack x, by simpa only [m.unpack_pack] using hx⟩
  exact ⟨hr, by rw [m.d_packDegree D hr, m.unpack_pack]⟩

namespace Degree

variable {D : Degree X.Cut} {E : Degree Y.Cut} {m : Mural ι X Y} {q : ι → ℝ}

namespace Grades

theorem fullEmbedding_pack (g : D.Grades E m q) :
    (m.net.gShift g.flat (-q)).FullEmbedding E m.pack := by
  have h := m.fullEmbedding_packDegree (m.net.gShift g.flat (-q))
  change FullEmbedding _ (D.grade m g.flat q) _ at h
  rwa [← g.eq_grade] at h

theorem closed (g : D.Grades E m q) (hc : D.Closed) : E.Closed :=
  g.fullEmbedding_pack.closed_iff.mpr (m.net.closed_gShift _ _ hc)

theorem fullEmbedding_linearEmb (g : D.Grades E m q) :
    (pi (fun i => (D.cell g.flat.gradingRegular i).shift (-q i))).FullEmbedding E m.linearEmb :=
  (g.linearize Net.order Net.order_mono).fullEmbedding_pack

theorem reg_linear (g : D.Grades E m q) {U} (hU : D.reg U) :
    E.reg (m.linear U) := by
  rw [← m.linearEmb_grade, g.fullEmbedding_linearEmb.reg]
  exact D.reg_grade g.flat.gradingRegular hU

theorem fullEmbedding_linearEmb_zero (g : D.Grades E m 0) :
    (D.graded g.flat.gradingRegular).FullEmbedding E m.linearEmb := by
  have hz {L : Type 1} [RankLat L] (H : Degree L) : H.shift (-0) = H := by
    refine ext _ _ (fun _ => Iff.rfl) fun _ hx => ?_
    rw [d_shift H hx, neg_zero, zero_mul, add_zero]
  have eq : (fun i => (D.cell g.flat.gradingRegular i).shift (-(0 : ι → ℝ) i)) =
      D.cell g.flat.gradingRegular := funext fun _ => hz _
  rw [graded, ← eq]
  exact g.fullEmbedding_linearEmb

theorem d_le_linear (g : D.Grades E m 0) {U} (hU : D.reg U) :
    D.d U ≤ E.d (m.linear U) := by
  rw [← m.linearEmb_grade, g.fullEmbedding_linearEmb_zero.d]
  exact D.d_le_grade g.flat.gradingRegular hU

theorem d_le_linear_add (g : D.Grades E m q) {U} (hU : D.reg U) :
    D.d U ≤ E.d (m.linear U) + ∑ i, q i * len ((m.pin i).map (m.linear U)) := by
  have g' := D.grades_grade m g.flat 0
  rw [g.d_of_grades g' (g.reg_linear hU)]
  simpa only [Pi.zero_apply, sub_zero, sub_add_cancel] using g'.d_le_linear hU

end Grades

theorem Closed.grade (hc : D.Closed) (m : Mural ι X Y) (h : m.net.Flat D) (q) :
    (D.grade m h q).Closed :=
  (D.grades_grade m h q).closed hc

end Degree
end OAI.NumberTheory.BSD
