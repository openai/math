module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Tensor
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Ops

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Coh Diag
universe u

section Bundle

variable {D : Coh} [D.Here] {γ α : Type} [Finite γ] [Finite α]

structure BundleGrade (f : D.G.Fil γ) (s : γ → ℝ) (A B : D.C.Ob) : Prop where
  valid : f.Valid
  base : D.Form A f.base
  slicing : ∃ a : γ → D.C.Ob,
    (∀ i, D.chart.Sliced A (f.cell i) (a i)) ∧
    D.Stable f.stack (fun i => (D.place none).shift (s i) (a i)) B

namespace BundleGrade

variable {f : D.G.Fil γ} {s : γ → ℝ} {A B : D.C.Ob} (h : BundleGrade f s A B)
include h

lemma form : D.Form B f.gr := let ⟨_, _, hb⟩ := h.slicing; hb.toForm

lemma reindex (e : α ≃ γ) : BundleGrade (f.reindex e) (s ∘ e) A B :=
  let ⟨a, ha, hb⟩ := h.slicing
  ⟨h.valid.reindex e, h.base, a ∘ e, fun i => ha (e i), hb.reindex e⟩

variable [Coh.ChartTheory]

omit h in
lemma exists_grade (hf : f.Valid) (hA : D.Form A f.base)
    (ok : ∀ i, D.chart.SliceOK A (f.cell i)) (s : γ → ℝ) :
    ∃ B, BundleGrade f s A B := by
  let a (i) : D.C.Ob := D.shapes.slice A (f.cell i)
  have ha (i) : D.chart.Sliced A (f.cell i) (a i) := D.chart_full.slice D.chart_law (ok i)
  refine ⟨_, hf, hA, a, ha, D.stable_total _ (fun i => ?_)⟩
  refine ⟨Bundle.shift _ _ (ha i).ok_tgt, ?_⟩
  rw [Place.eta_shift]
  exact (ha i).obj.symm.trans (hf.obj i)

variable {A' B' : D.C.Ob}

lemma tensor {g : D.G.Fil α} {t : α → ℝ}
    (h' : BundleGrade g t A' B') :
    BundleGrade (f.tensor g) (fun p => s p.1 + t p.2) (A * A') (B * B') := by
  obtain ⟨a, ha, hb⟩ := h.slicing
  obtain ⟨a', ha', hb'⟩ := h'.slicing
  refine ⟨h.valid.tensor h'.valid, h.base.mul h'.base, fun p => a p.1 * a' p.2, fun p => ?_, ?_⟩
  · exact D.chart_monoidal.sliced D.chart_law D.chart_law D.chart_law (ha _) (ha' _)
  · simpa only [Fil.tensor_stack, Place.shift_mul_shift] using hb.tensor hb'

variable {g : D.G.Fil γ}

lemma over (h' : BundleGrade g s A' B') {x y} (w : f.Over g x y) (hx : D.Integral A A' x) :
    D.Integral B B' y := by
  obtain ⟨a, ha, hb⟩ := h.slicing
  obtain ⟨a', ha', hb'⟩ := h'.slicing
  rw [← w.diag]
  refine hb.integral_diag hb' (fun i => Integral.shift _ _ (D.chart_integral.mp ?_))
  exact (ha i).integral D.chart_law (ha' i) (w.cell_over i) (D.chart_integral.mpr hx)

lemma amp {a b : D.G.Stack α} (w : f.Amp g a b)
    (ha : D.Stable a (fun _ => A) A') (hb : D.Stable b (fun _ => B) B')
    (ok : ∀ i, D.chart.SliceOK A' (g.cell i)) :
    BundleGrade g s A' B' := by
  obtain ⟨B'', h'⟩ := exists_grade w.total (w.base ▸ ha.toForm) ok s
  have hs : D.Stable b (fun _ => B) B'' :=
    ⟨w.gr.symm ▸ h'.form, hb.part, fun i => h.over h' (w.inc i) (ha.inc i),
      fun i => h'.over h (w.pr i) (ha.pr i)⟩
  exact (hs.unique hb) ▸ h'

lemma d_compare (h' : BundleGrade g s A B') (same : f.stack = g.stack)
    (tight : ∀ i, D.deg A (f.hi i) - D.deg A (f.lo i) =
      D.deg A (g.hi i) - D.deg A (g.lo i)) :
    D.d B = D.d B' := by
  let := Fintype.ofFinite γ
  obtain ⟨a, ha, hb⟩ := h.slicing
  obtain ⟨a', ha', hb'⟩ := h'.slicing
  rw [hb.d_eq, hb'.d_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have er := (hb.part i).r
  rw [same, ← (hb'.part i).r, Place.r_shift, Place.r_shift] at er
  rw [Place.d_shift, Place.d_shift, er, add_left_inj, ← D.deg_full (a i), ← D.deg_full (a' i)]
  change D.chart.d _ = D.chart.d _
  exact ((ha i).d_eq D.chart_law).trans
    ((tight i).trans ((ha' i).d_eq D.chart_law).symm)

lemma compare (w : f.Over g f.base.id f.gr.id) (same : f.stack = g.stack)
    (ok : ∀ i, D.chart.SliceOK A (g.cell i))
    (tight : ∀ i, D.deg A (f.hi i) - D.deg A (f.lo i) =
      D.deg A (g.hi i) - D.deg A (g.lo i)) :
    BundleGrade g s A B := by
  have e : f.base = g.base := w.arr.tgt
  obtain ⟨B', h'⟩ := exists_grade w.tgt (e ▸ h.base) ok s
  rw [(h.form.below_iff.mpr (h.over h' w h.base.integral_id)).eq_of_d (h.d_compare h' same tight).ge]
  exact h'

end BundleGrade
end Bundle

section Pack

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Here] [D.Here]
  {F : W.Strong T} {L : Joint U T D} [Shifted L]
  {γ α : Type} [Finite γ] [Finite α]

structure PackGrade (f : D.G.Fil γ) (s : γ → ℝ) (P Q : Pack F L) : Prop where
  valid : f.Valid
  base : P.base = f.base
  slicing : ∃ a : γ → Pack F L,
    (∀ i, P.Sliced (f.cell i) (a i)) ∧
    Pack.Stable f.stack (fun i => (a i).shift (s i)) Q

namespace PackGrade

variable {f : D.G.Fil γ} {s : γ → ℝ} {P Q : Pack F L} (h : PackGrade f s P Q)
include h

lemma bundle : BundleGrade f s P.tgt Q.tgt :=
  let ⟨a, ha, hb⟩ := h.slicing
  ⟨h.valid, ⟨P.bundle, h.base⟩, fun i => (a i).tgt, fun i => (ha i).sliced, hb.stable⟩

lemma grade : Q.base = f.gr := h.bundle.form.eta

lemma reindex (e : α ≃ γ) : PackGrade (f.reindex e) (s ∘ e) P Q :=
  let ⟨a, ha, hb⟩ := h.slicing
  ⟨h.valid.reindex e, h.base, a ∘ e, fun i => ha (e i), hb.reindex e⟩

variable [FreeUl U] [Pack.Theory.{u}]

lemma ok (i) : P.SliceOK (f.cell i) := let ⟨_, ha, _⟩ := h.slicing; (ha i).ok

lemma stable : Pack.Stable f.stack (fun i => (P.slice (f.cell i)).shift (s i)) Q :=
  let ⟨_, ha, hb⟩ := h.slicing
  hb.congr (fun i => ((ha i).unique (h.ok i).sliced).shift _) (.refl _)

omit h in
lemma exists_grade (hf : f.Valid) (hp : P.base = f.base)
    (ok : ∀ i, P.SliceOK (f.cell i)) (s : γ → ℝ) :
    ∃ Q, PackGrade f s P Q ∧ (P.NL → s = 0 → Q.NL) := by
  have hb (i) : ((P.slice (f.cell i)).shift (s i)).base = f.stack.part i :=
    (Pack.base_shift ..).trans ((ok i).sliced.obj.symm.trans (hf.obj i))
  refine ⟨_, ⟨hf, hp, _, fun i => (ok i).sliced, Pack.stable_total _ hb⟩, ?_⟩
  rintro hn rfl
  refine Pack.nl_total _ hb (fun i => ?_)
  rw [Pi.zero_apply, Pack.shift_zero]
  exact (ok i).nl hn

variable {P' Q' : Pack F L}

lemma same (e : Q.Same Q') : PackGrade f s P Q' :=
  let ⟨a, ha, hb⟩ := h.slicing
  ⟨h.valid, h.base, a, ha, hb.congr (fun _ => .refl _) e⟩

lemma tensor {g : D.G.Fil α} {t : α → ℝ}
    (h' : PackGrade g t P' Q') :
    PackGrade (f.tensor g) (fun p => s p.1 + t p.2) (P * P') (Q * Q') := by
  obtain ⟨a, ha, hb⟩ := h.slicing
  obtain ⟨a', ha', hb'⟩ := h'.slicing
  refine ⟨h.valid.tensor h'.valid, ?_, fun p => a p.1 * a' p.2,
    fun p => (ha _).mul (ha' _), ?_⟩
  · rw [Pack.base_mul, h.base, h'.base, Fil.tensor_base]
  · exact (hb.tensor hb').congr (fun _ => (Pack.Same.shift_mul ..).symm) (.refl _)

variable {g : D.G.Fil γ}

lemma over (h' : PackGrade g s P' Q') {x y} (w : f.Over g x y) (hx : P.Graph P' x) :
    Q.Graph Q' y := by
  obtain ⟨a, ha, hb⟩ := h.slicing
  obtain ⟨a', ha', hb'⟩ := h'.slicing
  rw [← w.diag]
  exact hb.diag hb' (fun i => ((ha i).over (ha' i) (w.cell_over i) hx).shift _)

lemma amp {a b : D.G.Stack α} (w : f.Amp g a b)
    (ha : Pack.Stable a (fun _ => P) P') (hb : Pack.Stable b (fun _ => Q) Q')
    (ok : ∀ i, P'.SliceOK (g.cell i)) :
    PackGrade g s P' Q' := by
  obtain ⟨Q'', h', -⟩ := exists_grade w.total (ha.total.trans w.base) ok s
  have hs : Pack.Stable b (fun _ => Q) Q'' :=
    ⟨h'.grade.trans w.gr.symm, hb.part, fun i => h.over h' (w.inc i) (ha.inc i),
      fun i => h'.over h (w.pr i) (ha.pr i)⟩
  exact h'.same (hs.unique hb)

lemma compare [Coh.ChartTheory] (w : f.Over g f.base.id f.gr.id) (same : f.stack = g.stack)
    (ok : ∀ i, P.SliceOK (g.cell i))
    (tight : ∀ i, D.deg P.tgt (f.hi i) - D.deg P.tgt (f.lo i) =
      D.deg P.tgt (g.hi i) - D.deg P.tgt (g.lo i)) :
    PackGrade g s P Q := by
  obtain ⟨Q', h', -⟩ := exists_grade w.tgt (h.base.trans w.arr.tgt) ok s
  have e := h.over h' w (h.base ▸ Pack.Graph.id P)
  rw [← h.grade] at e
  exact h'.same (Pack.Same.of_isom (Pack.Isom.of_le e Q.base.iso_id
    (h.bundle.d_compare h'.bundle same tight).ge)).symm

end PackGrade
end Pack
end OAI.NumberTheory.BSD.RADCOM.C11
