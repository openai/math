module

public import OAI.NumberTheory.BSD.C06.Frame.Row
public import OAI.NumberTheory.BSD.C06.Rename.Lex
public import OAI.NumberTheory.BSD.C06.Lex.Prod
public import OAI.NumberTheory.BSD.C06.LexCut.Width

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C06.Frame

open AG
variable {C : Stage} {E : Geo}
variable {s t u : Scope} {f : Axis → Axis} {U V W : Width}
variable {ι : Type}

namespace Tail

variable (h : Tail s t W)

@[implicit_reducible] def aff (h : Tail s t W) : WidthAffine t s :=
  { WidthAffine.affine .proj (WidthAffine.incl h.sub).shape (h.outside.gin.mono Finset.sdiff_subset)
      with wt := winW t W }

lemma aff_wt (V) : h.aff.wt V = winW t W V := rfl

variable [stage.GradeAPI]

/-- The t-window module, centred at W. Strictly compatible with `winW`. -/
@[implicit_reducible] def window (h : Tail s t W) (L : LexMod (widthChart E s) C) :
    LexMod (widthChart E t) C :=
  L.change h.aff

variable {L : LexMod (widthChart E s) C}

lemma win_pd (hL : L.GoodPD) : (h.window L).GoodPD :=
  hL.change _ (fun _ hv pd => (h.win_valid ⟨hv.1, pd⟩).pd)

variable (L)

lemma win_eval (V) : (h.window L).eval V = L.eval (winW t W V) := rfl

variable [EncodeAPI]

lemma win_act (U V a) :
    (h.window L).act U V a = L.act (winW t W U) (winW t W V) a :=
  L.change_act_of_proj h.aff rfl U V a

lemma win_arrow [Finite ι] (r : Row ι) (U V) :
    r.arrow (h.window L) U V = r.arrow L (winW t W U) (winW t W V) := by
  unfold Row.arrow
  simp only [win_act]

lemma win_ker [Finite ι] {r : Row ι} (d : r.D.In t) (U) :
    r.ker (h.window L) U = r.ker L (winW t W U) := by
  rw [Row.ker, Row.ker, win_arrow, ← winW_add_right W U d]

lemma win_epi {r : Row ι} :
    r.Epi (h.window L) U V ↔ r.Epi L (winW t W U) (winW t W V) := by
  unfold Row.Epi
  simp only [win_act]

end Tail

lemma Row.Universal.epi_tail [stage.GradeAPI] [EncodeAPI] {r : Row ι}
    (hr : r.Universal E t) {L : LexMod (widthChart E s) C} (hL : L.GoodPD)
    (h : Tail s t W) :
    r.Epi L W (W + r.D) := by
  have := (h.win_epi L).mp (hr.epi (h.win_pd hL))
  rwa [winW_dflt, winW_dflt_add W hr.inc.supp] at this

namespace Model

variable {R : RankStage} {A : R.C.Obj} (m : Model E R s A)

/-- Pointing at an expression equal to default. -/
def pointAt (h : U = dflt s) : A ≅ₒ m.lex.eval U := h.symm ▸ m.point

lemma pointAt_kernel [Finite ι] (r : Row ι) (h : U = dflt s) :
    (Copy.arrow ι (m.pointAt h).hom).comap (r.ker m.lex U) = m.kernel r := by
  subst U; rfl

variable [stage.GradeAPI]

@[implicit_reducible]
def freeze (h : t ⊆ s) : Model E R t A where
  lex := (tail_dflt m.ad h).window m.lex
  ad := m.ad.mono h
  pd := (tail_dflt m.ad h).win_pd m.pd
  lin := m.lin.pre ((tail_dflt m.ad h).aff.isLinear_pre E)
  point := m.pointAt (winW_dflt _ _)

omit [stage.GradeAPI] in
lemma placed_wt (h : RenameEq t s f) (V) :
    h.symm.affine.wt V = renameW t f V := h.affine_symm_wt V

omit [stage.GradeAPI] in
lemma placed_dflt (h : RenameEq t s f) :
    h.symm.affine.wt (dflt t) = dflt s := by
  rw [placed_wt, renameW_dflt h.toRenames, h.image]

/-- Rename contravariantly. The model on the target gives one on the source. -/
@[implicit_reducible]
def placed (h : RenameEq t s f) : Model E R t A where
  lex := m.lex.rename h.symm
  ad := h.symm.allDiv m.ad
  pd := m.pd.rename h.symm
  lin := m.lin.rename h.symm
  point := m.pointAt (placed_dflt h)

variable [EncodeAPI]

lemma freeze_kernel [Finite ι] (h : t ⊆ s) {r : Row ι} (d : r.D.In t) :
    (m.freeze h).kernel r = m.kernel r := by
  unfold kernel freeze
  rw [(tail_dflt m.ad h).win_ker m.lex d]
  exact m.pointAt_kernel r (winW_dflt _ _)

lemma placed_kernel [Finite ι] (h : RenameEq t s f)
    {r : Row ι} (hr : r.Ok E t) :
    (m.placed h).kernel r = m.kernel (r.rename t f) := by
  let c := h.symm.affine
  let r' := r.rename t f
  let V := dflt t + r.D
  have d : r'.D = c.wt V - c.wt (dflt t) := by
    rw [placed_wt, placed_wt, ← renameW_sub, add_sub_cancel_left]
    rfl
  have arr : r.arrow (m.placed h).lex (dflt t) V =
      r'.arrow m.lex (c.wt (dflt t)) (c.wt V) := by
    unfold Row.arrow
    apply congrArg
    funext i
    change (m.lex.change c).act _ _ _ = _
    have dt := dflt_valid (h.symm.allDiv m.ad)
    have hi : r.a i ∈ marks E (V - dflt t) := by simpa [V] using hr.mem i
    rw [m.lex.change_act c dt.gin (dt.add hr.inc).gin hi, h.affine_symm_A]
    rfl
  rw [kernel, Row.ker, arr, ← m.pointAt_kernel r' (placed_dflt h), Row.ker_eq _ _ d]
  rfl

variable [MarkAPI]

lemma freeze_profile (h : t ⊆ s) {e : Edge} (he : e.scope ⊆ t) :
    (m.freeze h).profile e = m.profile e :=
  profile_eq_of_kernel_eq _ _ _ fun _ hr => m.freeze_kernel h (hr.inc.mono he).supp

lemma placed_profile (h : RenameEq t s f) {e : Edge} (he : e.scope ⊆ t) :
    (m.placed h).profile e = m.profile (e.rename f) := by
  symm
  apply profile_rename _ _ e (h.mono he)
  intro ι _ r hr
  rw [placed_kernel _ _ (hr.mono he), hr.rename_subscope he h.toRenames]

end Model

/-! ## The relation cut in a window

Suppose a universal row lives in a separate block of axes. Varying a
window at a joint tail yields a Lex cut of relations; this cut is
GoodPD since the row is epic pointwise at valid widths.
-/

/-- Copies lex module. -/
abbrev copies (ι : Type) [Finite ι] (L : LexMod (widthChart E s) C) :=
  LexMod.pi fun _ : ι => L

lemma copies_act (ι : Type) [Finite ι] (L : LexMod (widthChart E s) C)
    (U V a) : (copies ι L).act U V a = Copy.arrow ι (L.act U V a) := rfl

lemma copies_pd (ι : Type) [Finite ι] {L : LexMod (widthChart E s) C}
    (hL : L.GoodPD) : (copies ι L).GoodPD :=
  fun _ hv pd => ⟨hv, fun d => .pi fun _ => (hL _ hv pd).acyclic_add d⟩

lemma Valid.diag (h : Valid s U) (d : DiagonalWidthIn s V) : Valid s (U + V) :=
  h.add ⟨d.valid, d.nonneg⟩

lemma Valid.acyclic {L : LexMod (widthChart E s) C}
    (h : Valid s W) (hL : L.GoodPD) : L.IsAcyclic W :=
  (hL W h.gin h.pd).isAcyclic

lemma pd_of_acyclic {L : LexMod (widthChart E s) C}
    (h : ∀ W, Valid s W → L.IsAcyclic W) : L.GoodPD :=
  fun _ hv pd => ⟨hv, fun d => h _ (Valid.diag ⟨hv.1,pd⟩ d)⟩

variable [Finite ι]
variable [stage.GradeAPI] [EncodeAPI]

namespace Row

lemma Ok.naturality {r : Row ι} (hr : r.Ok E s) (L : LexMod (widthChart E s) C)
    {U' V' : Width} (eU : U' = U + r.D) (eV : V' = V + r.D)
    (d : GoodWidthIn s (V - U)) {a} (ha : a ∈ marks E (V - U)) :
    L.act U' V' a ∘ₒ r.arrow L U U' =
      r.arrow L V V' ∘ₒ Copy.arrow ι (L.act U V a) := by
  have e₁ : U' - U = r.D := by rw [eU, add_sub_cancel_left]
  have e₂ : V' - V = r.D := by rw [eV, add_sub_cancel_left]
  have e₃ : V' - U' = V - U := by rw [eU, eV, add_sub_add_right_eq_sub]
  refine row_square_iff.mpr fun i => ?_
  rw [← L.act_mul_diff (e₁.symm ▸ hr.inc.valid) (e₃.symm ▸ d)
      (e₃.symm ▸ ha) (e₁.symm ▸ hr.mem i),
      ← L.act_mul_diff d (e₂.symm ▸ hr.inc.valid) (e₂.symm ▸ hr.mem i) ha,
      mul_comm]

variable [stage.SetupAPI] [LexCogenAPI]

lemma Ok.window_arrow {r : Row ι} (hr : r.Ok E s) (L : LexMod (widthChart E s) C)
    (hw : Tail s t W) (hw' : Tail s t (W + r.D)) :
    ∃ q : (copies ι (hw.window L)).Hom (hw'.window L),
      ∀ V, GoodWidthIn t V →
        q.eval V = r.arrow L (winW t W V) (winW t (W + r.D) V) := by
  let p (V : Width) (_ : GoodWidthIn t V) :
      (copies ι (hw.window L)).eval V ⟶ₒ (hw'.window L).eval V :=
    r.arrow L (winW t W V) (winW t (W + r.D) V)
  refine ⟨LexMod.Hom.ofValid p ?_, fun _ hv => LexMod.Hom.ofValid_eval _ _ hv⟩
  intro U hu V hv a ha
  rw [copies_act, hw.win_act, hw'.win_act]
  symm
  apply hr.naturality L (winW_add_left ..) (winW_add_left ..)
  · rw [winW_sub W hv.2 hu.2]
    exact (hv.sub hu).mono hw.sub
  · rwa [winW_sub W hv.2 hu.2]

lemma Universal.window_cut {r : Row ι} (hr : r.Universal E u)
    {L : LexMod (widthChart E s) C} (hL : L.GoodPD)
    (hw : Tail s (u ∪ t) W) (d : Disjoint u t) :
    ∃ X : (copies ι (hw.right.window L)).Cut,
      X.GoodPD ∧ ∀ V, Valid t V → X.eval V = r.ker L (winW t W V) := by
  have hw' : Tail s t (W + r.D) :=
    Tail.add (show Tail s (t ∪ u) W by rwa [Finset.union_comm]) d.symm hr.inc
  obtain ⟨q, eq⟩ := (hr.mono hw.left.sub).window_arrow L hw.right hw'
  refine ⟨q.ker, pd_of_acyclic ?_, fun V hv => ?_⟩
  · intro V hv
    refine q.ker_acyclic_of_surjective (.ofTag V)
      (hv.acyclic (copies_pd ι (hw.right.win_pd hL))) ?_
    have epi : r.Epi L (winW t W V) (winW t (W + r.D) V) := by
      rw [winW_add_left]
      exact hr.epi_tail hL (hw.win d hv)
    change Function.Surjective (q.eval V)
    rw [eq V hv.gin]
    exact epi.surjective
  · rw [LexMod.Hom.ker_eval, eq V hv.gin, ker, ← winW_add_left]

end Row

/-! ## Propagation lemma for respecting a row -/

namespace Square

variable {L N : LexMod (widthChart E s) C}

omit [stage.GradeAPI] [EncodeAPI] in
lemma copy (ι : Type) [Finite ι]
    {f : L.eval U ⟶ₒ N.eval U} {g : L.eval V ⟶ₒ N.eval V}
    (h : Square L N f g) :
    Square (copies ι L) (copies ι N) (Copy.arrow ι f) (Copy.arrow ι g) := by
  intro a ha
  rw [copies_act, copies_act, ← Copy.arrow_comp, ← Copy.arrow_comp, h a ha]

lemma in_window (hw : Tail s t W)
    {f : L.eval (winW t W U) ⟶ₒ N.eval (winW t W U)}
    {g : L.eval (winW t W V) ⟶ₒ N.eval (winW t W V)}
    (h : Square L N f g) (hu : U.In t) (hv : V.In t) :
    Square (hw.window L) (hw.window N) f g := by
  intro a ha
  rw [hw.win_act, hw.win_act]
  exact h a (by rwa [winW_sub W hv hu])

variable [LexPSD]

omit [stage.GradeAPI] [EncodeAPI] in
lemma cut {f : L.eval U ⟶ₒ N.eval U} {g : L.eval V ⟶ₒ N.eval V}
    (h : Square L N f g) (ad : AllDiv s) (hu : Valid s U) (d : Inc s (V - U))
    {X : L.Cut} {Y : N.Cut} (hX : X.GoodPD)
    (hf : X.eval U ≤ f.comap (Y.eval U)) :
    X.eval V ≤ g.comap (Y.eval V) := by
  obtain ⟨ι, _, r, hr, hok, epi⟩ := Row.exists_epi hX ad hu d
  let Z := (X.incl.eval V).comap (g.comap (Y.eval V))
  intro x hx
  refine JointEpi.induction epi (· ∈ Z) Z.zero_mem (fun h₁ h₂ => Z.add_mem h₁ h₂) ?_ ⟨x,hx⟩
  intro i y
  change (g ∘ₒ L.act U V (r.a i)) y.val ∈ Y.eval V
  rw [h _ (hr ▸ hok.mem i)]
  exact Y.act_mem U V (r.a i) (hf y.property)

variable [stage.SetupAPI] [LexCogenAPI]

/-- Suppose two maps make a commuting square with marks of an
increment off a block u, starting at a tail (default in both blocks).
For a universal row on u, if the first map respects its relation
kernel, then so does the second. -/
lemma propagate (hL : L.GoodPD) (hN : N.GoodPD)
    (hw : Tail s (u ∪ t) W) (d : Disjoint u t) (inc : Inc t (V - W))
    {r : Row ι} (hr : r.Universal E u) :
    ∀ {f : L.eval W ⟶ₒ N.eval W} {g : L.eval V ⟶ₒ N.eval V},
      Square L N f g → Respects L N f r → Respects L N g r := by
  obtain ⟨X,hX,x⟩ := hr.window_cut hL hw d
  obtain ⟨Y,_,y⟩ := hr.window_cut hN hw d
  let A := dflt t
  let B := A + (V - W)
  have hA : Valid t A := dflt_valid hw.right.allDiv
  have hB : Valid t B := hA.add inc
  have eA : W = winW t W A := (winW_dflt _ _).symm
  have eB : V = winW t W B := ((winW_dflt_add W inc.supp).trans (add_sub_cancel ..)).symm
  have d' : Inc t (B - A) := by simpa [B]
  rw [eA, eB]
  intro f g h hf
  have h' := (h.in_window hw.right hA.supp hB.supp).copy ι
  have xA : X.eval A ≤ (Copy.arrow ι f).comap (Y.eval A) := by
    rw [x A hA, y A hA]
    exact hf
  have xB := h'.cut hw.right.allDiv hA d' hX xA
  rw [x B hB, y B hB] at xB
  exact xB

end Square

end OAI.NumberTheory.BSD.C06.Frame
