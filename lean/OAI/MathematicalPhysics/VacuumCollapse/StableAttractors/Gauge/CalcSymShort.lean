module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Short jets and full-derivative bounds

Feed symbol estimates for first partial derivatives into a `Drift`
constructor, with particular conveniences at orders one and two.
Control the full derivative from column estimates.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Gauge} {x : ℋ E} {f : ℋ (E → F)} {k l : ℕ∞} {c : ℋ (ι → ℝ)}
  {s r : ℋ ℝ} {m : Mask ι}

lemma Drift.of_pd_after (hf : UCAt k f x) (hl : k ≤ l + 1)
    (h : 1 ≤ k → ∀ i (hi : [i] ∈ m),
      P.Sym l (StableAttractors.pd i f) x c (s * c i) (m.after [i] hi)) :
    P.Drift k f x c s m := by
  refine ⟨hf, fun w hn hw hm => ?_⟩
  cases w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w i =>
    have hi := m.sub (List.sublist_append_right ..) hm
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hw
    have hk := le_add_self.trans hw
    have len := (ENat.add_le_add_iff_right (by decide)).mp (hw.trans hl)
    simp only [pds_append, pds_cons, pds_nil, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using (h hk i hi).bound w len hm

lemma Drift.of_pd_succ (hf : UCAt (k + 1) f x)
    (h : ∀ i, P.Sym k (StableAttractors.pd i f) x c (s * c i) m) :
    P.Drift (k + 1) f x c s m :=
  .of_pd_after hf le_rfl fun _ i hi => (h i).mask (m.after_le hi)

lemma Drift.of_pd_top (hf : UCAt ⊤ f x)
    (h : ∀ i, P.Sym ⊤ (StableAttractors.pd i f) x c (s * c i) m) :
    P.Drift ⊤ f x c s m :=
  .of_pd_succ (k := ⊤) hf h

lemma Drift.build0 (h : UCAt 0 f x) : P.Drift 0 f x c s m :=
  .of_pd_after h (l := 0) (by decide) fun h => ((by decide : ¬ (1 : ℕ∞) ≤ 0) h).elim

lemma Drift.build1 (h : UCAt 1 f x)
    (d : ∀ i, P.Dom (StableAttractors.pd i f x) (s * c i)) :
    P.Drift 1 f x c s :=
  .of_pd_succ (k := 0) h fun i => (build0 (h.pd i le_rfl)).sym (d i)

lemma Drift.build2 (h : UCAt 2 f x)
    (d : ∀ i, P.Dom (StableAttractors.pd i f x) (s * c i))
    (dd : ∀ i j, P.Dom (StableAttractors.pd i (StableAttractors.pd j f) x) (s * (c i * c j))) :
    P.Drift 2 f x c s := by
  refine .of_pd_succ (k := 1) h fun j => (build1 (h.pd j le_rfl) ?_).sym (d j)
  intro i
  simpa only [mul_assoc, mul_comm, mul_left_comm] using dd i j

lemma Drift.p1 (h : P.Drift k f x c s) (hk : 1 ≤ k) (i) :
    P.Dom (StableAttractors.pd i f x) (s * c i) :=
  (h.pd (l := 0) i hk).val

lemma Drift.p2 (h : P.Drift k f x c s) (hk : 2 ≤ k) (i j) :
    P.Dom (StableAttractors.pd i (StableAttractors.pd j f) x) (s * (c i * c j)) := by
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (h.pd (l := 1) j hk).drift.p1 le_rfl i

lemma Sym.of_columns {D κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Axes D κ] [Fintype κ] {L : ℋ (E → D →L[ℝ] F)}
    (h : ∀ j, P.Sym k (fun y => L y (axis D j)) x c s m) :
    P.Sym k L x c s m := by
  rw [← funext fun [Cur] => funext fun y => sum_columnL (L y)]
  exact .sum _ fun j _ => (h j).clm _

variable [Fintype ι]

lemma Dom.of_columns {L : ℋ (E →L[ℝ] F)} (h : ∀ i, P.Dom (L (axis E i)) s) :
    P.Dom L s := by
  rw [← funext fun [Cur] => sum_columnL L]
  exact .sum _ fun i _ => (h i).clm _

lemma Dom.fderiv_of_pd (h : ∀ i, P.Dom (StableAttractors.pd i f x) s) : P.Dom (fderiv ℝ f x) s :=
  .of_columns h

lemma Sym.fderiv_of_pd (h : ∀ i, P.Sym k (StableAttractors.pd i f) x c s m) :
    P.Sym k (fderiv ℝ f) x c s m :=
  .of_columns h

lemma Drift.fderiv_bound (h : P.Drift k f x c s) (hl : l + 1 ≤ k)
    (d : ∀ i, P.Dom (s * c i) r) : P.Sym l (fderiv ℝ f) x c r :=
  .fderiv_of_pd fun i => (h.pd i hl).mono (d i)

lemma Drift.fderiv_iso (h : P.Drift k f x (fun _ => r) s) (hl : l + 1 ≤ k) :
    P.Sym l (fderiv ℝ f) x (fun _ => r) (s * r) :=
  .fderiv_of_pd fun i => h.pd i hl

lemma Drift.fderiv_one (h : P.Drift k f x (fun _ => 1) s) (hl : l + 1 ≤ k) :
    P.Sym l (fderiv ℝ f) x (fun _ => 1) s := by
  simpa only [mul_one] using h.fderiv_iso hl

lemma Drift.d1 (h : P.Drift k f x (fun _ => r) s) (hk : 1 ≤ k) :
    P.Dom (fderiv ℝ f x) (s * r) :=
  .fderiv_of_pd (h.p1 hk)

lemma Drift.d1_one (h : P.Drift k f x (fun _ => 1) s) (hk : 1 ≤ k) :
    P.Dom (fderiv ℝ f x) s :=
  (h.fderiv_one (l := 0) hk).val

lemma Drift.d2 (h : P.Drift k f x (fun _ => r) s) (hk : 2 ≤ k) :
    P.Dom (fderiv ℝ (fderiv ℝ f) x) (s * (r * r)) := by
  simpa only [mul_assoc] using (h.fderiv_iso (l := 1) hk).drift.d1 le_rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
