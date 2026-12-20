module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.LabelDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.SlotRank
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Post
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet

/-! # Labels and slots -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Slot
open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open scoped ENNReal

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ranked]
  {X Y Z : C.Ob} {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  (s : Slot X Y) (L : Label X.End G)

@[simp] theorem event_lab (A : Set G) : (s.lab L).event A = s.op (L.event A) :=
  L.event_post s.continuous_op A

@[simp] theorem cut_lab (A : Set G) : (s.lab L).cut A = s.cut (L.cut A) := by
  rw [Label.cut, Label.proj, event_lab, ← cut_im]; rfl

theorem lab_inj (hY : 0 < Y.rk) : Function.Injective (s.lab (G := G)) :=
  Label.post_injective s.continuous_op (s.inj hY)

theorem lab_commutes {L : Label X.End G} {M : Label X.End H} (h : L.Commutes M) :
    (s.lab L).Commutes (s.lab M) := h.post s.continuous_op

theorem lab_commutes_iff (hY : 0 < Y.rk) {L : Label X.End G} {M : Label X.End H} :
    (s.lab L).Commutes (s.lab M) ↔ L.Commutes M := by
  refine ⟨fun h A B => s.inj hY ?_, s.lab_commutes⟩
  simpa only [Commute, SemiconjBy, map_mul, event_lab] using h A B

theorem commute_lab (M : Label Y.End H) :
    ((right X Y).lab L).Commutes ((left X Y).lab M) := by
  intro A B
  simpa using commute_op (L.event A) (M.event B)

theorem rr_op (f : X.End) : rr (s.op f) = (Y.rk / X.rk) * rr f := by
  rw [Hom.rr_eq, len_op, Hom.rr_eq, mul_comm]


theorem law_lab : (s.lab L).law = ENNReal.ofReal (Y.rk / X.rk) • L.law :=
  Label.law_smul_of_rr _ fun A => by rw [event_lab, rr_op]

theorem prob_lab (hY : 0 < Y.rk) : (s.lab L).prob = L.prob := by
  rw [Label.prob, Label.prob, Label.law_univ, Label.law_univ, law_lab, smul_smul]
  simp only [Hom.rr_one, ENNReal.ofReal_div_of_pos (s.pos hY)]
  rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hY).ne' ENNReal.ofReal_ne_top, one_mul]

theorem comp_lab (t : Slot Y Z) (s : Slot X Y) (L : Label X.End G) : (t.comp s).lab L = t.lab (s.lab L) := by
  ext1; simp

theorem lab_map {g : G → H} (hg : Measurable g) :
    s.lab (L.map g) = (s.lab L).map g := L.post_map s.continuous_op hg

omit [C.ProductLength] in
@[simp] theorem lab_const (x : G) : s.lab (Label.const X.End x) = Label.const Y.End x :=
  Label.post_const ..

@[simp] theorem lab_id : (ofEq rfl).lab L = L := by
  ext1
  rw [event_lab]
  exact Hom.ext (arr_ofEq_op ..)


theorem mem_op_of_proj (hY : 0 < Y.rk) {p : Y.End} (hp : p.arr.Proj Y)
    (hi : p.arr.im ∈ Set.range s.cut) (hk : p.arr.ker ∈ Set.range s.cut) :
    p ∈ Set.range s.op := by
  have := ProductLength.flatRects (C := C)
  have rg {A} (h : A ∈ Set.range s.cut) : ∃ B, B ≤ X.full ∧ s.cut B = A :=
    let ⟨B, hB⟩ := h
    ⟨_, inf_le_right, (s.cut_restrict B).trans hB⟩
  obtain ⟨U, hu, e⟩ := rg hi
  obtain ⟨V, hv, d⟩ := rg hk
  have hd : Disjoint U V := by
    apply disjoint_iff.mpr
    apply (s.cut_inj hY (by wt) (by wt)).mp
    rw [cut_inf, e, d, hp.disjoint.eq_bot, cut_bot]
  have hs : U ⊔ V = X.full := by
    apply (s.cut_inj hY (by wt) (by wt)).mp
    rw [cut_sup, e, d, hp.sup, cut_full]
  let q : X.End := ⟨X.project U V, by wt⟩
  have hq : q.arr.ProjOn X U := projOn_project hd hs
  have kq : q.arr.ker = V := ker_project hd hs
  have idem : IsIdempotentElem q := Hom.ext (proj_iff.mp hq.toProj).2
  refine ⟨q, Hom.ext ((Hom.proj (idem.map s.op)).uniq hp ?_ ?_)⟩
  · rw [← cut_im, hq.im, e]
  · rw [← cut_ker, kq, d]


/-- Descent of a label given descent of event cuts. -/
theorem exists_lab (hY : 0 < Y.rk) (M : Label Y.End G)
    (h : ∀ A, MeasurableSet A → M.cut A ∈ Set.range s.cut) :
    ∃ L, s.lab L = M := by
  suffices ∃ L : Label X.End G, ∀ A, s.op (L.event A) = M.event A from
    let ⟨L, hL⟩ := this
    ⟨L, Label.ext (fun A _ => (event_lab ..).trans (hL A))⟩
  refine M.exists_related (fun x y => s.op y = x) (map_one _)
    (by rintro _ _ _ _ rfl rfl; rw [map_sub])
    (by rintro _ _ _ _ rfl rfl; rw [map_mul]) ?_ ?_
  · refine Label.cont_related_of_rr (p := fun x y => s.op y = x) (Y.rk / X.rk)⁻¹ ?_
    rintro _ _ rfl
    rw [rr_op, inv_mul_cancel_left₀ (div_pos hY (s.pos hY)).ne']
  · intro A
    by_cases ha : MeasurableSet A
    · apply s.mem_op_of_proj hY (M.isProj A) (h A ha)
      rw [Label.arr_event, M.ker_proj ha]
      exact h _ ha.compl
    · exact ⟨0, by rw [M.event_nonmeas ha, map_zero]⟩

end OAI.NumberTheory.BSD.RADCOM.Split.Slot
