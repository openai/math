module

public import OAI.NumberTheory.BSD.C06.Frame.State
public import OAI.NumberTheory.BSD.AG.Widths.Positive
import OAI.NumberTheory.BSD.C06.Poly.Basic

@[expose] public section
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C06.Frame

variable {s t u : Scope} {f g : Axis → Axis} {U V W : Width}

lemma diagW_eq (s : Scope) (x : Axis → ℝ) :
    diagW s x = ∑ i ∈ s, x i • i.sq := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Axis.sq_eq]
  ext1
  simp [FMat.single_apply]

lemma diagW_const (s : Scope) (c : ℝ) :
    diagW s (fun _ => c) = c • projW s := by
  rw [diagW_eq, ← Finset.smul_sum, sum_sq]

lemma diagW_sdiff (h : t ⊆ s) (x : Axis → ℝ) :
    diagW (s \ t) x = diagW s x - diagW t x := by
  rw [eq_sub_iff_add_eq, ← diagW_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

lemma dflt_eq (s : Scope) :
    dflt s = (1 / 2 : ℝ) • projW s := diagW_const _ _

lemma dflt_sdiff (h : t ⊆ s) : dflt (s \ t) = dflt s - dflt t := diagW_sdiff h _

lemma renameW_congr (h : Set.EqOn f g s) : renameW s f = renameW s g := by
  have eq : graphW s f = graphW s g :=
    Finset.sum_congr rfl fun i hi => by rw [h hi]
  unfold renameW
  rw [eq]

lemma renameW_id (s : Scope) (W : Width) : renameW s id W = W.restrict s s :=
  pullW_proj ..

lemma renameW_diag (hf : Renames s f) (x : Axis → ℝ) :
    renameW s f (diagW s (x ∘ f)) = diagW (s.image f) x := by
  rw [diagW_eq, renameW, pullW_sum, diagW_eq, Finset.sum_image hf.inj]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pullW_smul, pullW_graph_sq hi, Function.comp_apply]

lemma renameW_dflt (hf : Renames s f) :
    renameW s f (dflt s) = dflt (s.image f) :=
  renameW_diag hf (fun _ => 1 / 2)

lemma renameW_in (s : Scope) (f) (W) :
    (renameW s f W).In (s.image f) :=
  (graphW_cols ..).pullW

lemma renameW_comp (s : Scope) (f g) (W) :
    renameW s (g ∘ f) W = renameW (s.image f) g (renameW s f W) := by
  unfold renameW graphW
  rw [pullW_pullW, FMat.graph_mul_graph (fun _ hi => Finset.mem_image_of_mem _ hi)]

lemma renameW_add (s : Scope) (f) (U V) :
    renameW s f (U + V) = renameW s f U + renameW s f V :=
  pullW_add ..

lemma renameW_sub (s : Scope) (f) (U V) :
    renameW s f (U - V) = renameW s f U - renameW s f V :=
  pullW_sub ..

lemma renameW_subscope (h : t ⊆ s) (f : Axis → Axis) (hW : W.In t) :
    renameW s f W = renameW t f W :=
  hW.pullW_congr fun k hk i => by simp [graphW, FMat.graph_apply, hk, h hk]

lemma renameW_split (f : Axis → Axis) (hu : U.In s) (hv : V.In t) :
    renameW (s ∪ t) f (U + V) = renameW s f U + renameW t f V := by
  rw [renameW_add, renameW_subscope Finset.subset_union_left _ hu,
      renameW_subscope Finset.subset_union_right _ hv]

/-- Admissible width. -/
structure Valid (s : Scope) (W : Width) : Prop where
  good : GoodWidth W
  pd : W.PD s

/-- Nonnegative increment. -/
structure Inc (s : Scope) (D : Width) : Prop where
  valid : GoodWidthIn s D
  nonneg : 0 ≤ D

namespace Valid

lemma supp (h : Valid s W) : W.In s := h.pd.supp

lemma gin (h : Valid s W) : GoodWidthIn s W := ⟨h.good, h.supp⟩

lemma inc (h : Valid s W) : Inc s W := ⟨h.gin, h.pd.nonneg⟩

lemma union (h : Valid s U) (k : Valid t V) : Valid (s ∪ t) (U + V) :=
  ⟨h.good.add k.good, h.pd.add_union k.pd⟩

lemma add (h : Valid s U) (k : Inc s V) : Valid s (U + V) :=
  ⟨h.good.add k.valid.1, h.pd.mono (h.supp.add k.valid.2) (le_add_of_nonneg_right k.nonneg)⟩

lemma sub (h : Valid s U) (k : Valid s V) (l : V ≤ U) : Inc s (U - V) :=
  ⟨h.gin.sub k.gin, sub_nonneg.mpr l⟩

lemma rename (h : Valid s U) (hf : Renames s f) : Valid (s.image f) (renameW s f U) :=
  ⟨(h.gin.rename hf).1, h.pd.pullW_graph f⟩

lemma empty : Valid ∅ 0 := ⟨.zero, .empty⟩

lemma proj (ad : AllDiv s) : Valid s (projW s) := ⟨.proj ad, .proj⟩

lemma scale (h : Valid s U) (ad : AllDiv s) (c : ℚ) (hc : 0 < c) :
    Valid s ((c : ℝ) • U) :=
  ⟨by rw [Rat.cast_smul_eq_qsmul]; exact (h.gin.qsmul ad c).1,
    h.pd.smul (by exact_mod_cast hc)⟩

end Valid

namespace Inc

lemma supp (h : Inc s U) : U.In s := h.valid.2

lemma zero : Inc s 0 := ⟨.zero, le_rfl⟩

lemma mono (h : Inc s U) (k : s ⊆ t) : Inc t U := ⟨h.valid.mono k, h.nonneg⟩

lemma add (h : Inc s U) (k : Inc s V) : Inc s (U + V) :=
  ⟨h.valid.add k.valid, add_nonneg h.nonneg k.nonneg⟩

lemma rename (h : Inc s U) (hf : Renames s f) : Inc (s.image f) (renameW s f U) :=
  ⟨h.valid.rename hf, pullW_nonneg _ h.nonneg⟩

end Inc

lemma dflt_valid (ad : AllDiv s) : Valid s (dflt s) := by
  rw [dflt_eq]
  simpa using (Valid.proj ad).scale ad (1 / 2) (by norm_num)

lemma quarter_valid (ad : AllDiv s) : Valid s (quarter s) := by
  rw [quarter, diagW_const]
  simpa using (Valid.proj ad).scale ad (1 / 4) (by norm_num)

lemma add_quarter (s : Scope) : quarter s + quarter s = dflt s := by
  rw [quarter, diagW_const, dflt_eq, ← add_smul]
  norm_num

lemma sub_quarter (s : Scope) : dflt s - quarter s = quarter s :=
  sub_eq_iff_eq_add.mpr (add_quarter s).symm

lemma Valid.small (h : Valid s W) (k : W ≤ dflt s) : Small s W :=
  ⟨h.good, h.pd, k⟩

lemma Small.valid (h : Small s W) : Valid s W := ⟨h.good, h.pd⟩

lemma dflt_small (ad : AllDiv s) : Small s (dflt s) :=
  (dflt_valid ad).small le_rfl

lemma quarter_small (ad : AllDiv s) : Small s (quarter s) := by
  apply (quarter_valid ad).small
  rw [← sub_nonneg, sub_quarter]
  exact (quarter_valid ad).pd.nonneg

lemma rename_small (hf : Renames s f) (h : Small s W) :
    Small (s.image f) (renameW s f W) := by
  apply (h.valid.rename hf).small
  rw [← renameW_dflt hf]
  exact pullW_mono _ h.le

/-- The window operation on weights, chosen to match affine substitution. -/
def winW (t : Scope) (W V : Width) : Width :=
  pullW (projW t) V + (W - dflt t)

lemma winW_eq (W) (h : V.In t) :
    winW t W V = V + (W - dflt t) := by
  rw [winW, h.pullW_proj]

@[simp] lemma winW_dflt (t) (W) : winW t W (dflt t) = W := by
  rw [winW_eq _ (dflt_in t), add_sub_cancel]

lemma winW_dflt_add (W) (h : U.In t) :
    winW t W (dflt t + U) = W + U := by
  rw [winW_eq _ ((dflt_in t).add h)]
  abel

lemma winW_add_left (t) (W U V) :
    winW t (W + U) V = winW t W V + U := by unfold winW; abel

lemma winW_add_right (W U) (h : V.In t) :
    winW t W (U + V) = winW t W U + V := by
  unfold winW
  rw [pullW_add, h.pullW_proj, add_right_comm]

lemma winW_sub (W) (h : U.In t) (k : V.In t) :
    winW t W U - winW t W V = U - V := by
  rw [winW_eq _ h, winW_eq _ k, add_sub_add_right_eq_sub]

lemma winW_comm (s t W U V) :
    winW t (winW s W U) V = winW s (winW t W V) U := by unfold winW; abel

/-- Valid tail to t inside s: a setting of the other axes at a valid width,
with t axes still at default. -/
structure Tail (s t : Scope) (W : Width) : Prop where
  ad : AllDiv s
  sub : t ⊆ s
  outside : Valid (s \ t) (W - dflt t)

lemma tail_dflt (ad : AllDiv s) (h : t ⊆ s) : Tail s t (dflt s) :=
  ⟨ad, h, by rw [← dflt_sdiff h]; exact dflt_valid (ad.mono Finset.sdiff_subset)⟩

lemma Valid.tail_empty (h : Valid s W) (ad : AllDiv s) : Tail s ∅ W :=
  ⟨ad, Finset.empty_subset _, by simpa⟩

namespace Tail

lemma allDiv (h : Tail s t W) : AllDiv t := h.ad.mono h.sub

lemma win_valid (h : Tail s t W) (k : Valid t V) : Valid s (winW t W V) := by
  rw [winW_eq W k.supp]
  have h' := k.union h.outside
  rwa [Finset.union_sdiff_of_subset h.sub] at h'

lemma valid (h : Tail s t W) : Valid s W := by
  simpa only [winW_dflt] using h.win_valid (dflt_valid h.allDiv)

lemma add_inc (h : Tail s t W) (k : Inc (s \ t) U) : Tail s t (W + U) :=
  ⟨h.ad, h.sub, by rw [add_sub_right_comm]; exact h.outside.add k⟩

lemma win (h : Tail s (u ∪ t) W) (d : Disjoint u t) (k : Valid t V) :
    Tail s u (winW t W V) := by
  refine ⟨h.ad, Finset.subset_union_left.trans h.sub, ?_⟩
  have sub : t ⊆ s \ u :=
    Finset.subset_sdiff.mpr ⟨Finset.subset_union_right.trans h.sub, d.symm⟩
  rw [winW_eq W k.supp, add_sub_assoc, sub_sub, add_comm (dflt t), ← dflt_union d]
  have h' := k.union h.outside
  have eq : s \ (u ∪ t) = (s \ u) \ t := by ext; simp [and_assoc]
  rwa [eq, Finset.union_sdiff_of_subset sub] at h'

lemma mono (h : Tail s t W) (k : u ⊆ t) : Tail s u W := by
  have h' : Tail s (u ∪ (t \ u)) W := by rwa [Finset.union_sdiff_of_subset k]
  simpa only [winW_dflt] using h'.win Finset.disjoint_sdiff
    (dflt_valid (h.allDiv.mono Finset.sdiff_subset))

lemma left (h : Tail s (t ∪ u) W) : Tail s t W := h.mono Finset.subset_union_left
lemma right (h : Tail s (t ∪ u) W) : Tail s u W := h.mono Finset.subset_union_right

lemma add (h : Tail s (u ∪ t) W) (d : Disjoint u t) (k : Inc t U) : Tail s u (W + U) := by
  rw [← winW_dflt_add W k.supp]
  exact h.win d ((dflt_valid h.right.allDiv).add k)

end Tail

namespace Good

variable {σ : Type} {p q : Pattern σ}

lemma winW_eval (g : Good σ) (h : p ≤ q) (hw : Tail q.scope p.scope W)
    (hv : V.In p.scope) :
    g.poly q (winW p.scope W V) = g.poly p V * g.poly q W := by
  have hh {U : Width} (hu : U.In p.scope) :
      g.poly q (winW p.scope W U) =
      g.poly p U * g.poly (q \ p) (W - dflt p.scope) := by
    rw [winW_eq W hu]
    simpa only [Pattern.union_sdiff h] using
      g.split (Pattern.disjoint_sdiff h) hu
        (show (W - dflt p.scope).In _ by rw [Pattern.scope_sdiff h]; exact hw.outside.supp)
  have hd := hh (dflt_in _)
  rw [winW_dflt, g.normalized, one_mul] at hd
  rw [hh hv, hd]

lemma tail_add_eval (g : Good σ) (h : p ≤ q) (hw : Tail q.scope p.scope W)
    (hv : V.In p.scope) :
    g.poly q (W + V) = g.poly p (dflt p.scope + V) * g.poly q W := by
  rw [← winW_dflt_add W hv, g.winW_eval h hw ((dflt_in _).add hv)]

lemma nonneg_valid (g : Good σ) (p : Pattern σ) (h : Valid p.scope W) :
    0 ≤ g.poly p W :=
  nonneg_eval (g.nonneg _) h.good.toRealWidth h.pd.nonneg

lemma rename_add_eval (g : Good σ) (hr : Renames p.scope f) (V) :
    g.poly (p.rename f) (dflt (p.rename f).scope + renameW p.scope f V) =
    g.poly p (dflt p.scope + V) := by
  rw [Pattern.scope_rename hr, ← renameW_dflt hr, ← renameW_add]
  exact g.rename hr _

lemma exists_lt_dflt_add [WProp] {g g' : Good σ} (hne : g ≠ g') :
    ∃ (p : Pattern σ) (W : Width), Inc p.scope W ∧
      g.poly p (dflt p.scope + W) < g'.poly p (dflt p.scope + W) := by
  by_contra! h
  apply hne
  symm
  refine ext fun p => ?_
  have eq : EP.shift (dflt p.scope) • g'.poly p =
      EP.shift (dflt p.scope) • g.poly p := by
    refine WProp.ext_le p.allDiv ((g'.on _).op _) ((g.on _).op _) ?_ ?_
    · intro W hw
      rw [EP.shift_apply, EP.shift_apply]
      exact h p W hw.valid.inc
    · rw [EP.shift_apply, EP.shift_apply, dflt_eq, quarter, diagW_const, ← add_smul,
          ← diagW_const, g.diag, g'.diag]
  apply EP.Poly.ext
  intro W
  have eq' := congrArg (fun p' : EP.Poly => p' (W - dflt p.scope)) eq
  simpa only [EP.shift_apply, add_sub_cancel] using eq'

end Good

end OAI.NumberTheory.BSD.C06.Frame
