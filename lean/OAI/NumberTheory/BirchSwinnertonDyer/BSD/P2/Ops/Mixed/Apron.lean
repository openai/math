module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PanelBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Narrow

/-!
## Elementary panel calculations for pieces

* Initial bars themselves: these are the untwisted pieces. Their
  meets use the disjointness of the X and Y baselines; vanishing even
  for empty intervals uses total jet budgets.
* All expression levels are preserved (one-sided) by rectangle
  inclusions.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat
attribute [local instance 2000] Preorder.smallCategory

variable {K : Type} [Fintype K]
variable {P : K → Pencil} {u : Factorial} (T : TilePackage u P)
variable {X Y : Rectangle K}

namespace Apron

@[expose] public def step (P : Pencil) (a : ℚ) (x : P.Point) : ℝ :=
  (a : ℝ) / P.deg * P.divX x

lemma sups (P : Pencil) (a b : ℚ) (x : P.Point) :
    step P (a ⊔ b) x = step P a x ⊔ step P b x := by
  have m : Monotone (fun a => step P a x) := by
    intro a b h
    change step P a x ≤ step P b x
    unfold step
    gcongr
  exact m.map_sup a b

lemma sum_step (P : Pencil) (a : ℚ) :
    ∑ x ∈ P.divX.support, step P a x = a := by
  unfold step; rw [← Finset.mul_sum]
  have := congrArg (fun n : ℕ => (n : ℝ)) P.sum_divX
  rw [Finsupp.sum] at this
  push_cast at this
  rw [this, div_mul_cancel₀]
  exact (Nat.cast_pos.mpr P.deg_pos).ne'

lemma baseline (P : Pencil) (a) {x : P.Point} (hx : x ∈ P.divX.support) :
    P.baseline a x = 0 := by
  rcases P.good.frame x with h|⟨h,_⟩
  · simp [Pencil.baseline, h]
  · have := P.order_tX x
    rw [h] at this
    simp at this
    exact (Finsupp.mem_support_iff.mp hx (by simpa using this.symm)).elim

public def gate (P : K → Pencil) (l : K → ℚ) : Term (Marker P) :=
  .gateAll (fun i => .gateAll (fun x : (P i).divX.support =>
    .shift (.atom (.jet i x)) (-step (P i) (l i) x)))

public lemma gate_read {L : Type*} [CompleteLattice L] [Score.HasGap L]
    (l) (v : Marker P → Score L) :
    ((gate P l).eval v).level 0 =
      ⨅ i, ⨅ x ∈ (P i).divX.support, (v (.jet i x)).level (step (P i) (l i) x) := by
  simp [gate, Term.level_gateAll, iInf_subtype]

abbrev hem (X : Rectangle K) (l : K → ℚ) :=
  ((gate P l).eval (T.T.mark X)).level 0

lemma hem_zero (X) : hem T X 0 = ⊤ := by
  rw [hem, gate_read]
  simp [step, Panel.mark, T.diag.laws.jet_zero]

lemma hem_pull (h : X ≤ Y) (l) :
    (hem T Y l).pull (T.T.W.incl h) = hem T X l := by
  simp only [hem, gate_read, Subobject.pull_iInf]
  refine iInf_congr fun i => iInf_congr fun x => iInf_congr fun hx => ?_
  have := T.diag.laws.pull_jet h i x (step (P i) (l i) x)
  rw [baseline _ _ hx, add_zero] at this
  exact this

lemma hem_inf (X) (l l') :
    hem T X l ⊓ hem T X l' = hem T X (l ⊔ l') := by
  simp only [hem, gate_read, ← iInf_inf_eq, Pi.sup_apply, sups]
  refine iInf_congr fun i => iInf_congr fun x => iInf_congr fun hx => ?_
  exact (Score.antitone _ |>.map_sup _ _).symm

public def patch (a : Bar K) := T.T.W.put (hem T a.1 a.left)

public lemma patch_eq (a : Bar K) :
    patch T a = T.T.W.put (((gate P a.left).eval (T.T.mark a.1)).level 0) := by
  unfold patch hem
  exact (id rfl)

public lemma patch_rect (X : Rectangle K) :
    patch T (X,0) = T.T.W.span X :=
  (congrArg T.T.W.put (hem_zero T X))

lemma patch_large (a : Bar K) (h : a.1 ≤ X) :
    patch T a = T.T.W.span a.1 ⊓ T.T.W.put (hem T X a.left) := by
  rw [patch, ← hem_pull T h, ← T.T.W.put_cut h,
    ← Sheet.put_inf, Sheet.cut_eq_image, ← Subobject.push_pull, Sheet.put_push]

public lemma patch_inf (a b : Bar K) :
    patch T (a ⊓ b) = patch T a ⊓ patch T b := by
  let X := a.1 ⊔ b.1
  have h : (a ⊓ b).1 ≤ X := inf_le_left.trans le_sup_left
  rw [patch_large _ _ h, patch_large (X:=X) _ a le_sup_left,
    patch_large (X:=X) _ b le_sup_right]
  symm
  rw [inf_inf_inf_comm, ← Sheet.span_inf, ← Sheet.put_inf, hem_inf]
  rfl

public lemma patch_empty (a : Bar K) (h : ¬0 ≤ a.wide.2) :
    patch T a = ⊥ := by
  rw [Bar.snd_wide, sub_nonneg] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [patch, ← T.T.W.put_bot a.1, Sheet.put_inj, hem, gate_read]
  apply bot_unique
  refine (iInf_le _ i).trans (le_of_eq ?_)
  exact T.diag.total a.1.2 a.1.1 i (P i).divX.support (step (P i) (a.left i))
    (by rw [sum_step]; exact Rat.cast_le.mpr (not_le.mp hi).le)

end Apron

lemma push_atom (h : X ≤ Y) (m) (t) :
    ((T.T.mark X m).level t).push (T.T.W.incl h) ≤ (T.T.mark Y m).level t := by
  cases m with
  | jet i x =>
    change ((T.T.jet X i x).level t).push _ ≤ (T.T.jet Y i x).level t
    rw [T.diag.laws.push_jet]
    exact inf_le_right.trans (Score.antitone _
      (le_add_of_nonneg_right (Pencil.baseline_nonneg _ _ (sub_nonneg.mpr (h.2 i)))))
  | pin d =>
    unfold Panel.mark
    by_cases hd : d.IsPin ∧ 0 < d
    · rw [Wire.mark_pin _ _ _ _ hd.1, Wire.mark_pin _ _ _ _ hd.1]
      change ((T.T.depth X d).level t).push _ ≤ (T.T.depth Y d).level t
      rw [T.diag.laws.depth_level _ hd.2, T.diag.laws.depth_level _ hd.2, Sheet.push_cut]
      refine T.T.W.cut_mono ?_ _
      exact ⟨sub_le_sub_right h.1 _, h.2⟩
    rw [Wire.mark_pin_of_neg _ _ _ _ hd, Wire.mark_pin_of_neg _ _ _ _ hd,
      Score.level_zero, Score.level_zero]
    split
    · exact le_top
    · simp

public lemma push_level (h : X ≤ Y) (e : Term (Marker P)) (t) :
    ((e.eval (T.T.mark X)).level t).push (T.T.W.incl h) ≤ (e.eval (T.T.mark Y)).level t := by
  have k : Score.IsMap (Subobject.pull (T.T.W.incl h)) :=
    .of_continuous (fun _ _ => Subobject.pull_mono _) (continuous_pull _)
      (by rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]; infer_instance) (by simp)
  rw [Subobject.push_le_iff_le_pull, ← Score.level_map _ _ k]
  refine le_trans ?_ (e.map_eval_ge _ _ k (Subobject.pull_inf _) t)
  exact e.eval_mono (fun m r => by
    rw [Score.level_map, ← Subobject.push_le_iff_le_pull]
    exact push_atom ..) t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
