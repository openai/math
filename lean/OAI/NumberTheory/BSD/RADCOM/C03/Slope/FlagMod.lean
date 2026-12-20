module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.RFlag
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grid
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.PanelDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Panel
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Component
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.AtCut
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Modification by a rational flag

Accumulate panels for flag levels by joins, starting at the lowest score.
Modularity determines the successive grades; hence the new degree.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A : W.C.Ob}

private lemma glue {b p m : W.C.Ob} (h : W.Below b m) (k : W.Comm p m)
    (l : W.Below (W.meet p m) b) :
    W.meet (W.join p b) m = b ∧ W.join (W.join p b) m = W.join p m := by
  let x : W.Forms m := ⟨p, k.symm⟩
  let y : W.Forms m := ⟨b, h.comm.symm⟩
  let z : W.Forms m := Forms.base k.right
  have yz : y ≤ z := h
  have inf : z ⊓ x ≤ y := inf_comm x z ▸ (show x ⊓ z ≤ y from l)
  have e : (x ⊔ y) ⊓ z = y := by
    rw [inf_comm, ← inf_sup_assoc_of_le x yz, sup_of_le_right inf]
  have f : (x ⊔ y) ⊔ z = x ⊔ z := by rw [sup_assoc, sup_of_le_right yz]
  exact ⟨congrArg Forms.val e, congrArg Forms.val f⟩

variable [W.Metric] {X : W.G.Ob}

namespace Place

/-- Successive stages of the lattice construction over a grid. -/
structure Builds (v : W.Place) (A : W.C.Ob) (x : X.Flag) (g : Levels)
    (B : Fin (g.n+1) → W.C.Ob) : Prop where
  rflag : W.RFlag A x
  supports : g.Supports x
  start : B 0 = v.shift g.lo A
  step (i : Fin g.n) :
    B i.succ = W.join (v.panel g.lo (g i.succ) A (x.atCut (g i.succ))) (B i.castSucc)

variable {x : X.Flag} {g : Levels}

omit [W.Strict] in
lemma builds_exists (v : W.Place) (h : W.RFlag A x) (hg : g.Supports x) :
    ∃ B, v.Builds A x g B :=
  ⟨Fin.induction (v.shift g.lo A)
    (fun i => W.join (v.panel g.lo (g i.succ) A (x.atCut (g i.succ)))),
   h, hg, rfl, fun _ => Fin.induction_succ ..⟩

namespace Builds
variable {v : W.Place} {B} (h : v.Builds A x g B)
include h

omit [W.Strict] in
private lemma dom (t) : v.Dom A (x.atCut t) := (h.rflag.reg t).dom v

lemma bound (i) : v.Bound g.lo (g i) A (B i) := by
  induction i using Fin.induction with
  | zero => rw [h.start]; exact v.bound_shift h.rflag.bundle _
  | succ i ih =>
    rw [h.step]
    exact ((h.dom _).bound_panel (g.lo_le _)).join
      (ih.widen le_rfl (g.lt_succ i).le)

private lemma step_comm (i : Fin g.n) :
    W.Comm (v.panel g.lo (g i.succ) A (x.atCut (g i.succ))) (B i.castSucc) :=
  ((h.dom _).bound_panel (g.lo_le _)).comm.symm.trans (h.bound _).comm

lemma mono {i j} (le : i ≤ j) : W.Below (B i) (B j) := by
  let b : _ → W.Forms A := fun i => ⟨B i, (h.bound i).comm⟩
  have hm : Monotone b := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    change W.Below (B _) (B _)
    rw [h.step k]
    exact (h.step_comm k).join_right
  exact hm le

lemma generated (i) :
    W.Below (v.panel g.lo (g i) A (x.atCut (g i))) (B i) := by
  cases i using Fin.cases with
  | zero => rw [h.start]; exact (h.dom _).hi_panel le_rfl
  | succ i => rw [h.step]; exact (h.step_comm i).join_left

/-- Grades by modularity. -/
lemma grades (i : Fin g.n) :
    W.meet (B i.succ) (v.shift (g i.castSucc) A) = B i.castSucc ∧
    W.join (B i.succ) (v.shift (g i.castSucc) A) =
      v.panel (g i.castSucc) (g i.succ) A (x.atCut (g i.succ)) := by
  have st := (g.lt_succ i).le
  rw [h.step, ← (h.dom _).panel_join (g.lo_le i.castSucc) st]
  apply glue (h.bound _).hi ((h.dom _).comm_panel_shift (g.lo_le _) _)
  rw [(h.dom _).panel_meet (g.lo_le _) st]
  exact ((h.dom _).panel_mono (g.lo_le _) (h.dom _) (atCut_antitone x st)).trans
    (h.generated _)

lemma d_step (i : Fin g.n) : W.d (B i.succ) - W.d (B i.castSucc) =
    v.weight * (g.jump i * len (x.atCut (g i.succ))) := by
  have val := ((h.bound i.succ).comm.symm.trans
    (v.comm_shift_right h.rflag.bundle (g i.castSucc))).valuation
  rw [(h.grades i).1, (h.grades i).2, (h.dom _).d_panel (g.lt_succ i).le] at val
  unfold Levels.jump
  linear_combination -val

lemma d_last : W.d (B (.last _)) = W.d A + v.weight * len x := by
  have e := sum_rises (fun i => W.d (B i))
  simp only [h.d_step, ← Finset.mul_sum, h.start, d_shift] at e
  have r : rate X.Flag = W.r A := by rw [X.rate_flag, ← h.rflag.eta]; rfl
  have ll : len x = g.lo * W.r A + ∑ i : Fin g.n, g.jump i * len (x.atCut (g i.succ)) := by
    rw [← r]
    exact h.supports.len_eq
  rw [ll]
  linear_combination -e

private lemma contains_base {t : ℝ} (le : g.lo ≤ t) :
    W.Below (v.panel g.lo t A (x.atCut t)) (B (.last _)) := by
  rcases le.eq_or_lt with e | ht
  · subst t
    exact ((h.dom _).hi_panel le_rfl).trans (h.bound _).lo
  rcases le_or_gt t g.hi with ht' | ht'
  · obtain ⟨i,lo,hi⟩ := g.exists_Ioc ht ht'
    have eq : x.atCut t = x.atCut (g i.succ) :=
      congrArg Subtype.val (h.supports.gap i lo hi)
    rw [eq]
    exact (((h.dom _).panel_upper le hi).trans (h.generated _)).trans
      (h.mono (Fin.le_last _))
  · have eq : x.atCut t = ⊥ := congrArg Subtype.val (h.supports.hi ht')
    rw [eq, v.panel_bot le h.rflag.bundle]
    exact (h.bound _).lo

lemma contains {l t : ℝ} (lo : anchor l ≤ x) (le : l ≤ t) :
    W.Below (v.panel l t A (x.atCut t)) (B (.last _)) := by
  rcases le_total l g.lo with e | e
  · rcases le_total t g.lo with f | f
    · exact (((h.dom _).hi_panel le).trans (v.shift_mono f h.rflag.bundle)).trans
        (h.bound _).lo
    · exact ((h.dom _).panel_lower e f).trans (h.contains_base f)
  have eq : x.atCut l = (W.η.ob A).full := by
    rw [h.rflag.eta]
    exact congrArg Subtype.val (anchor_le_iff.mp lo)
  have b := h.contains_base e
  rw [eq, v.panel_full e h.rflag.bundle] at b
  rw [← (h.dom _).panel_join e le]
  exact (h.contains_base (e.trans le)).join b

private lemma join_closure (P : W.C.Ob → Prop)
    (gen : ∀ i, P (v.panel g.lo (g i) A (x.atCut (g i))))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D))
    (j) : P (B j) := by
  induction j using Fin.induction with
  | zero =>
    have p := gen 0
    rw [Levels.val_zero, (h.dom _).panel_point] at p
    rwa [h.start]
  | succ j ih =>
    rw [h.step]
    exact join (h.step_comm j) (gen _) ih

lemma last : B (.last _) = v.flagMod A x := by
  have spec : v.Lat A (v.flagMod A x) ∧
      W.d (v.flagMod A x) = W.d A + v.weight * len x ∧
      ∀ ⦃l t : ℝ⦄, anchor l ≤ x → l ≤ t →
      W.Below (v.panel l t A (x.atCut t)) (v.flagMod A x) := by
    let P (L) := v.Lat A L ∧ W.d L = W.d A + v.weight * len x ∧
      ∀ ⦃l t : ℝ⦄, anchor l ≤ x → l ≤ t →
      W.Below (v.panel l t A (x.atCut t)) L
    exact Classical.epsilon_spec (show ∃ L, P L from
      ⟨_, (h.bound (.last _)).lat, h.d_last, fun _ _ => h.contains⟩)
  exact (h.join_closure (fun L => W.Below L (v.flagMod A x))
    (fun i => spec.2.2 h.supports.cap.1 (g.lo_le i))
    (fun _ _ _ => Below.join) _).eq_of_d (spec.2.1.trans h.d_last.symm).le

end Builds
end Place

namespace RFlag

variable {x : X.Flag} (h : W.RFlag A x) (v : W.Place) {l u : ℝ}
include h

lemma bound (le : l ≤ u) (cap : InCap l u x) : v.Bound l u A (v.flagMod A x) := by
  obtain ⟨g,rfl,rfl,hg⟩ := h.simple.levels_cap le cap
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.bound _

lemma lattice : v.Lat A (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  exact (h.bound v g.lo_le_hi hg.cap).lat

lemma d : W.d (v.flagMod A x) = W.d A + v.weight * len x := by
  obtain ⟨g,hg⟩ := h.simple.levels
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.d_last

lemma contains (lo : anchor l ≤ x) {t : ℝ} (le : l ≤ t) :
    W.Below (v.panel l t A (x.atCut t)) (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.contains lo le

lemma join_closure (le : l ≤ u) (cap : InCap l u x)
    {P : W.C.Ob → Prop}
    (gen : ∀ t, l ≤ t → t ≤ u → P (v.panel l t A (x.atCut t)))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D)) :
    P (v.flagMod A x) := by
  obtain ⟨g,rfl,rfl,hg⟩ := h.simple.levels_cap le cap
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.join_closure P (fun i => gen _ (g.lo_le i) (g.le_hi i)) join _

lemma join_closure_width (le : l ≤ u) (cap : InCap l u x)
    {w : ℝ} (hw : u-l ≤ w)
    {P : W.C.Ob → Prop}
    (gen : ∀ t, l ≤ t → t ≤ u → P (v.panel (t-w) t A (x.atCut t)))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D)) :
    P (v.flagMod A x) := by
  refine h.join_closure v le cap ?_ join
  intro t ht ht'
  have r : t - w ≤ l := by linarith
  have xdom := (h.reg t).dom v
  rw [← xdom.panel_join r ht]
  apply join (xdom.comm_panel_shift (r.trans ht) _) (gen t ht ht')
  have e : x.atCut l = (W.η.ob A).full := by
    rw [h.eta]
    exact congrArg Subtype.val (cap.cut_top le_rfl)
  have H := gen l le_rfl le
  rwa [e, v.panel_full (by linarith) h.bundle] at H

end RFlag
end OAI.NumberTheory.BSD.RADCOM.Coh
