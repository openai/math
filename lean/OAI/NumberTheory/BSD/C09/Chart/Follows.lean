module

public import OAI.NumberTheory.BSD.C09.Chart.Column

/-!
# Transport of column charts along isomorphisms

API for `D.Follows E e` asserting direct agreement on each sheet,
equational criteria, transport laws for degrees and integrality.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} {X Y Z : G.Obj}

namespace Sheet
variable (s t : Sheet X)

@[simp] lemma perm_along (p : s.idx ≃ t.idx) (e : X ≅ₒ Y) :
    (s.along e).perm (t.along e) p = s.perm t p :=
  perm_eq _ _ _ _ fun _ _ => congrArg e (coord_perm ..)

-- Equalities preserving the object can be used with a dependent function
-- using `d_eq` below.
@[simp] lemma along_refl : s.along (.refl _) = s := rfl

lemma along_trans (e : X ≅ₒ Y) (f : Y ≅ₒ Z) :
    s.along (e.trans f) = (s.along e).along f := rfl

@[simp] lemma along_symm_along (e : X ≅ₒ Y) :
    (s.along e).along e.symm = s := by
  rw [← along_trans, show e.trans e.symm = Iso.refl _ from Iso.ext e.symm_apply_apply,
    along_refl]

@[simp] lemma along_along_symm (e : Y ≅ₒ X) :
    (s.along e.symm).along e = s := by
  rw [← along_trans, show e.symm.trans e = Iso.refl _ from Iso.ext e.apply_symm_apply,
    along_refl]

lemma pair_along (e : X ≅ₒ Y) :
    (s.along e).pair (t.along e) = (s.pair t).along e := by
  change Sheet.mk _ _ ((s.along e).pair (t.along e)).repr =
    Sheet.mk _ _ ((s.pair t).along e).repr
  congr 1
  refine Iso.ext fun x => funext fun i => ?_
  change ((s.along e).pair (t.along e)).coord i x =
    ((s.pair t).along e).coord i x
  rcases i with i | i
  · rw [coord_pair_inl, coord_along, coord_along, coord_pair_inl]
  · rw [coord_pair_inr, coord_along, coord_along, coord_pair_inr]

end Sheet

namespace ColumnChart

variable [G.Full]

-- Helper for dependent rewrites when objects agree definitionally:
-- `eq_of_heq (E.d_eq (pair_along ...))`.
lemma d_eq (D : ColumnChart X) {s t : Sheet X} (h : s = t) :
    HEq (D.d s) (D.d t) := by cases h; rfl

lemma Follows.refl (D : ColumnChart X) : D.Follows D (.refl _) :=
  fun _ => rfl

@[simp] lemma follows_refl (D E : ColumnChart X) :
    D.Follows E (.refl _) ↔ D = E :=
  ⟨fun h => E.ext D h |>.symm, by rintro rfl; exact .refl _⟩

variable {D : ColumnChart X} {E : ColumnChart Y} {e : X ≅ₒ Y}

lemma Follows.symm (h : D.Follows E e) : E.Follows D e.symm :=
  fun s => (h (s.along e.symm)).symm.trans (eq_of_heq (E.d_eq (s.along_along_symm e)))

lemma Follows.trans {F : ColumnChart Z} {f : Y ≅ₒ Z} (h : D.Follows E e)
    (k : E.Follows F f) : D.Follows F (e.trans f) :=
  fun s => (k (s.along e)).trans (h s)

lemma Follows.closed (h : D.Follows E e) (hd : D.Closed) : E.Closed :=
  fun s => by rw [← h.symm s]; exact hd _

lemma Follows.pair (h : D.Follows E e) (s t : Sheet X) :
    E.d ((s.along e).pair (t.along e)) = D.d (s.pair t) :=
  Eq.trans (b := E.d ((s.pair t).along e))
    (eq_of_heq (E.d_eq (s.pair_along t e))) (h (s.pair t))

/-- Arbitrary presentations: if an iso identifies sheet coordinates up to
index reordering, sheet degrees agree along it. -/
lemma Follows.pull (h : D.Follows E e)
    (s : Sheet X) (t : Sheet Y) (p : s.idx ≃ t.idx)
    (g : s.obj ≅ₒ t.obj)
    (hg : ∀ i a, t.coord (p i) (g a) = e (s.coord i a)) :
    (E.d t).pull g = D.d s := by
  have eg : (s.along e).perm t p = g := by
    refine Sheet.perm_eq _ _ _ _ fun i a => ?_
    rw [Sheet.coord_along, ← hg, p.apply_symm_apply]
  refine Degree.extd_ext _ _ fun U => ?_
  rw [← eg, Degree.extd_pull, E.valid.perm, h]

lemma Follows.base (h : D.Follows E e) : E.base.pull e = D.base :=
  h.pull (.one X) (.one Y) (.refl _) e fun _ _ => by rw [Sheet.coord_one, Sheet.coord_one]

lemma Follows.copies (h : D.Follows E e) (ι : Type) [Finite ι] :
    (E.copies ι).pull (.pi fun _ => e) = D.copies ι :=
  h.pull (.copies X ι) (.copies Y ι) (.refl _) _ fun _ _ => rfl

lemma pull_repr (D : ColumnChart X) (s : Sheet X) :
    (D.copies s.idx).pull s.repr = D.d s :=
  (Follows.refl D).pull s (.copies X s.idx) (.refl _) _ fun _ _ => rfl

lemma follows_iff_copies :
    D.Follows E e ↔ ∀ (ι : Type) [Finite ι],
      (E.copies ι).pull (.pi fun _ => e) = D.copies ι := by
  refine ⟨fun h ι _ => h.copies ι, fun h s => ?_⟩
  rw [← E.pull_repr, ← D.pull_repr, ← h]
  refine Degree.extd_ext _ _ fun U => ?_
  simp only [Degree.extd_pull]
  rw [← Iso.trans_cut]
  rfl

/-- Pull a column chart along an isomorphism. -/
def along (E : ColumnChart Y) (e : X ≅ₒ Y) : ColumnChart X := by
  have pair (s t : Sheet X) :
      E.d ((s.pair t).along e) = E.d ((s.along e).pair (t.along e)) :=
    eq_of_heq (E.d_eq (s.pair_along t e).symm)
  exact {
    d := fun s => E.d (s.along e)
    valid := {
      add s t U V := by rw [pair]; exact E.valid.add ..
      diag s := by rw [pair]; exact E.valid.diag ..
      perm s t p U := by
        rw [← s.perm_along t p e]
        exact E.valid.perm ..
    }
  }

lemma follows_along (E : ColumnChart Y) (e : X ≅ₒ Y) :
    (E.along e).Follows E e := fun _ => rfl

lemma follows_iff_eq_along : D.Follows E e ↔ D = E.along e :=
  ⟨fun h => ((E.along e).ext D h).symm, by rintro rfl; exact follows_along E e⟩

lemma Follows.paired (h : D.Follows E e) (s t : Sheet X) :
    E.chart.paired (s.along e) (t.along e) = D.chart.paired s t :=
  congrArg (fun d : Degree (s.obj ×ₒ t.obj).Cut =>
    d.pull (Iso.refl _).symm) (h.pair s t)

lemma Follows.chart_integral_iff (h : D.Follows E e) (s t : Sheet X) (f) :
    E.chart.Integral (s.along e) (t.along e) f ↔ D.chart.Integral s t f := by
  rw [Chart.Integral, Chart.Integral, h.paired]
  exact eq_iff_eq_cancel_left.mpr
    (congrArg (fun d => Degree.extd d ⊤) (h s))

-- Keep dependency footprint small here, hence local proof
-- not going via Isom.
private lemma int_iff (D : ColumnChart X) (f : X ⟶ₒ X) :
    D.Integral f ↔
    (D.d ((Sheet.one X).pair (.one X))).extd f.graph = D.base.extd ⊤ := by
  change (D.d ((Sheet.one X).pair (.one X))).extd ((Iso.refl _).symm.cut f.graph) = _ ↔ _
  rw [← Iso.cut_symm, Iso.cut_refl]
  rfl

lemma Follows.integral_iff (h : D.Follows E e) {f : X ⟶ₒ X} {g : Y ⟶ₒ Y}
    (sq : e.hom.comp f = g.comp e.hom) : D.Integral f ↔ E.Integral g := by
  have he := h.pull ((Sheet.one X).pair (.one X)) ((Sheet.one Y).pair (.one Y))
    (.refl _) (e.prod e) (by rintro (_|_) p <;> simp <;> rfl)
  have hg : (e.prod e).cut f.graph = g.graph := by
    ext q
    obtain ⟨p, rfl⟩ := (e.prod e).surjective q
    rw [Iso.apply_mem_cut, Hom.mem_graph, Hom.mem_graph]
    have heq : e (f p.1) = g (e p.1) :=
      congrArg (fun l : X ⟶ₒ Y => l p.1) sq
    change _ ↔ g (e p.1) = e p.2
    rw [← heq, e.injective.eq_iff]
  rw [int_iff, int_iff, ← he, ← h.base, Degree.extd_pull, Degree.extd_pull, hg, map_top]

lemma Follows.scalars_iff (h : D.Follows E e) {K : Type*} [Semiring K]
    (S : G.Scalars K) : D.Scalars S ↔ E.Scalars S :=
  forall_congr' fun r => h.integral_iff (S.comm _ r)

end ColumnChart
end OAI.NumberTheory.BSD
