module

public import OAI.NumberTheory.BSD.C09.Chart.Column
public import OAI.NumberTheory.BSD.C09.Chart.Pi
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.Form.ChartOps

/-!
# Finite columns as products

* Structural lemmas for `Sheet`.
* `ColumnChart.isPi_one`: every sheet is a product of copies of the
  single column. Hence integrality is tested entrywise; degree on
  rectangle cuts is additive.
* `Sheet.pi`: arbitrary products of sheets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} {X : G.Obj} (s t u : Sheet X)

namespace Sheet

@[simp] lemma perm_refl : s.perm s (.refl _) = .refl _ :=
  perm_eq _ _ _ _ fun _ _ => rfl

lemma perm_trans (e : s.idx ≃ t.idx) (f : t.idx ≃ u.idx) :
    s.perm u (e.trans f) = (s.perm t e).trans (t.perm u f) := by
  apply perm_eq
  simp

lemma perm_symm (e : s.idx ≃ t.idx) :
    t.perm s e.symm = (s.perm t e).symm := by
  apply perm_eq
  intro i v
  obtain ⟨w,rfl⟩ := (s.perm t e).surjective v
  simp

lemma perm_sumCongr (v : Sheet X) (e : s.idx ≃ u.idx) (f : t.idx ≃ v.idx) :
    (s.pair t).perm (u.pair v) (e.sumCongr f) =
      (s.perm u e).prod (t.perm v f) := by
  apply perm_eq
  rintro (i|i) w
  · rw [coord_pair_inl, Iso.prod_apply]
    change u.coord i (s.perm u e w.1) = (s.pair t).coord (Sum.inl (e.symm i)) w
    rw [coord_perm, coord_pair_inl]
  · rw [coord_pair_inr, Iso.prod_apply]
    change v.coord i (t.perm v f w.2) = (s.pair t).coord (Sum.inr (f.symm i)) w
    rw [coord_perm, coord_pair_inr]

variable {ι : Type} [Finite ι]

@[implicit_reducible] def pi (a : ι → Sheet X) : Sheet X where
  idx := Σ i, (a i).idx
  obj := G.pi fun i => (a i).obj
  repr := (Iso.pi fun i => (a i).repr).trans (piSigma (fun _ : Σ i,(a i).idx => X)).symm

@[simp] lemma coord_pi (a : ι → Sheet X) (ij : Σ i, (a i).idx) (w : (pi a).obj) :
    (pi a).coord ij w = (a ij.1).coord ij.2 (w ij.1) :=
  piSigma_symm_apply (fun _ => X) ((Iso.pi fun i => (a i).repr) w) ij

end Sheet

namespace ColumnChart
open Sheet

variable [G.Full]
variable (D : ColumnChart X) (s t : Sheet X)

lemma paired : D.chart.paired s t = D.d (s.pair t) := by
  apply Degree.extd_ext
  intro U
  change (D.d (s.pair t)).extd ((Iso.refl _).symm.cut U) = _
  rw [← Iso.cut_symm, Iso.cut_refl]; rfl

lemma chart_integral_iff (f : s.obj ⟶ₒ t.obj) :
    D.chart.Integral s t f ↔
    (D.d (s.pair t)).extd f.graph = (D.d s).extd ⊤ := by
  rw [Chart.Integral, D.paired]
  rfl

lemma integral_iff (f : X ⟶ₒ X) :
    D.Integral f ↔
    (D.d ((one X).pair (one X))).extd f.graph = D.base.extd ⊤ :=
  D.chart_integral_iff (one X) (one X) f

lemma integral_perm (e : s.idx ≃ t.idx) :
    D.chart.Integral s t (s.perm t e).hom := by
  have h := D.valid.perm (s.pair s) (s.pair t) ((Equiv.refl _).sumCongr e) s.obj.id.graph
  rw [perm_sumCongr, perm_refl, D.valid.diag] at h
  suffices (((Iso.refl _).prod (s.perm t e)).cut s.obj.id.graph) =
      (s.perm t e).hom.graph by
    rwa [D.chart_integral_iff, ← this]
  let g := s.perm t e
  let r := (Iso.refl s.obj).prod g
  ext p
  obtain ⟨⟨v,w⟩,rfl⟩ := r.surjective p
  rw [Iso.apply_mem_cut, Hom.mem_graph, Hom.mem_graph]
  exact g.injective.eq_iff.symm

lemma isom_perm (e : s.idx ≃ t.idx) :
    D.chart.Isom s t (s.perm t e) :=
  ⟨D.integral_perm s t e, by rw [← perm_symm]; exact D.integral_perm t s _⟩

lemma isom_transport {Y : G.Obj} (e : Y ≅ₒ s.obj) :
    D.chart.Isom (s.transport e) s e := by
  have h : (s.transport e).perm s (.refl _) = e :=
    perm_eq _ _ _ _ fun _ _ => rfl
  exact Eq.mp (congrArg (D.chart.Isom (s.transport e) s) h) (D.isom_perm _ _ _)

lemma integral_inl : D.chart.Integral s (s.pair t) (Obj.inl _ _) := by
  convert D.chart.integral_inl s t using 1
  exact Hom.ext fun v => ((Iso.refl _).symm_apply_apply (Obj.inl s.obj t.obj v)).symm

lemma integral_inr : D.chart.Integral t (s.pair t) (Obj.inr _ _) := by
  convert D.chart.integral_inr s t using 1
  exact Hom.ext fun v => ((Iso.refl _).symm_apply_apply (Obj.inr s.obj t.obj v)).symm

lemma integral_fst : D.chart.Integral (s.pair t) s (Obj.fst _ _) :=
  D.chart.integral_fst s t

lemma integral_snd : D.chart.Integral (s.pair t) t (Obj.snd _ _) :=
  D.chart.integral_snd s t

lemma isPi_one : D.chart.IsPi s (fun _ => one X) s.repr := by
  let t := one X
  let u := s.pair t
  constructor
  · classical
    intro i
    let e : Equiv.Perm (s.idx ⊕ Unit) := Equiv.swap (.inl i) (.inr ())
    convert ((D.integral_snd s t).comp (D.integral_perm u u e)).comp
      (D.integral_inl s t) using 1
    apply Hom.ext
    intro v
    change s.coord i v = (u.perm u e (v,0)).2
    have h := u.coord_perm u e (Sum.inr ()) (v,0)
    rw [show e.symm (Sum.inr ()) = Sum.inl i by simp [e]] at h
    rw [coord_pair_inr, coord_one, coord_pair_inl] at h
    exact h.symm
  · intro _ i
    let e : Equiv.Perm (s.idx ⊕ Unit) := Equiv.swap (.inl i) (.inr ())
    convert ((D.integral_fst s t).comp (D.integral_perm u u e)).comp
      (D.integral_inr s t) using 1
    apply Hom.ext
    intro v
    change s.repr.symm (single (fun _ => X) i v) = (u.perm u e (0,v)).1
    apply s.repr.injective
    rw [Iso.apply_symm_apply]
    funext j
    rw [← coord_apply, ← coord_pair_inl,coord_perm]
    rcases eq_or_ne j i with rfl | h
    · rw [single_apply_same, show e.symm (Sum.inl j) = Sum.inr () by simp [e],
          coord_pair_inr, coord_one]
    · rw [single_apply_of_ne h,
          show e.symm (Sum.inl j) = Sum.inl j by simp [e,h,Equiv.swap_apply_of_ne_of_ne],
          coord_pair_inl, map_zero]

lemma integral_entries (f : s.obj ⟶ₒ t.obj) :
    D.chart.Integral s t f ↔ ∀ j i,
      D.Integral ((t.repr.hom.comp (f.comp s.repr.symm.hom)).entry j i) :=
  (D.isPi_one s).integral_entries (D.isPi_one t)

lemma integral_into (f : s.obj ⟶ₒ t.obj) :
    D.chart.Integral s t f ↔ ∀ j, D.chart.Integral s (one X) ((t.coord j).comp f) :=
  (D.isPi_one t).integral_into

lemma integral_coord (j : s.idx) : D.chart.Integral s (one X) (s.coord j) :=
  (D.isPi_one s).eval j

lemma isPi_pi {ι : Type} [Finite ι] (a : ι → Sheet X) :
    D.chart.IsPi (.pi a) a (.refl _) := by
  constructor
  · intro i
    rw [D.integral_into]
    intro j
    convert D.integral_coord (Sheet.pi a) ⟨i,j⟩ using 1
    exact Hom.ext fun v => (coord_pi a ⟨i,j⟩ v).symm
  · intro _ i
    rw [Iso.symm_refl, D.integral_into]
    rintro ⟨k,j⟩
    let A := fun i => (a i).obj
    rcases eq_or_ne k i with rfl | h
    · convert D.integral_coord (a k) j using 1
      apply Hom.ext
      intro v
      change (Sheet.pi a).coord ⟨k,j⟩ (single A k v) = _
      rw [coord_pi]
      exact congrArg ((a k).coord j) (single_apply_same (A := A) k v)
    · convert D.chart.integral_zero (a i) (one X) using 1
      apply Hom.ext
      intro v
      change (Sheet.pi a).coord ⟨k,j⟩ (single A i v) = 0
      rw [coord_pi]
      change (a k).coord j (single A i v k) = 0
      rw [single_apply_of_ne h, map_zero]

variable {ι κ : Type}

lemma isPi_copies (ι : Type) [Finite ι] :
    D.chart.IsPi (.copies X ι) (fun _ : ι => one X) (.refl _) :=
  D.isPi_one _

lemma isom_repr : D.chart.Isom s (.copies X s.idx) s.repr := by
  convert D.isom_perm s (.copies X s.idx) (.refl _) using 1
  symm
  apply perm_eq
  intro i a
  rfl

lemma integral_copies [Finite ι] [Finite κ] (f : G.copies ι X ⟶ₒ G.copies κ X) :
    D.chart.Integral (.copies X ι) (.copies X κ) f ↔ ∀ j i, D.Integral (f.entry j i) := by
  rw [(D.isPi_copies ι).integral_entries (D.isPi_copies κ), Iso.symm_refl]
  rfl

lemma integral_copies_eval [Finite ι] (i : ι) :
    D.chart.Integral (.copies X ι) (.one X) (Obj.eval (fun _ => X) i) :=
  (D.isPi_copies ι).eval i

lemma integral_copies_single [Finite ι] [DecidableEq ι] (i : ι) :
    D.chart.Integral (.one X) (.copies X ι) (Obj.single (fun _ => X) i) := by
  have h := (D.isPi_copies ι).single i
  rw [Iso.symm_refl] at h
  exact h

lemma extd_copies_pi [Fintype ι] (U : ι → X.Cut) :
    (D.copies ι).extd (Cut.pi U) = ∑ i, D.base.extd (U i) := by
  have h := (D.isPi_copies ι).extd_cutPi U
  erw [Iso.symm_refl,Iso.cut_refl] at h
  exact h

lemma reg_copies_pi [Finite ι] (U : ι → X.Cut) :
    (D.copies ι).reg (Cut.pi U) ↔ ∀ i, D.base.reg (U i) := by
  have h := (D.isPi_copies ι).reg_cutPi U
  erw [Iso.symm_refl,Iso.cut_refl] at h
  exact h

lemma d_copies_pi [Fintype ι] {U : ι → X.Cut} (hr : ∀ i, D.base.reg (U i)) :
    (D.copies ι).d (Cut.pi U) = ∑ i, D.base.d (U i) := by
  have h := (D.isPi_copies ι).d_cutPi (U := U) hr
  erw [Iso.symm_refl,Iso.cut_refl] at h
  exact h

lemma d_copies_top (ι : Type) [Fintype ι] :
    (D.copies ι).d ⊤ = Fintype.card ι * D.base.d ⊤ := by
  simpa using D.d_copies_pi (U := fun _ : ι => ⊤) (fun _ => D.base.reg_top)

end ColumnChart
end OAI.NumberTheory.BSD
