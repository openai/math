module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Last
import OAI.ArithmeticGeometry.Langlands.TwoGeneratorIdeals

/-!
# Incremental cost: potential argument

Fix an arbitrary budget (family of submodules) to cover. Potential at a
state is the integral of current capacity of the budget. We can buy patches
within budget, with drop in potential covering the cost. Thus also finite joins.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open ArithmeticGeometry.Langlands

open Filter MeasureTheory Reading VerticalSystem
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type} [Nontrivial N] [VerticalSystem]
local notation "R" => AinfC p
variable {a : Apt N} {t : ℝ} {r : Reading p X} {f : Plane → ℝ}

omit [VerticalSystem] in
lemma digit_ball {k l : ℕ} (h : k ≤ l) (y : X → R) (b) :
    (digit l y).ball b ≤ (digit k y).ball b := by
  apply Submodule.comap_mono
  rw [slice_def,slice_def]
  exact iSup₂_mono (fun _ _ => boxPair_mono (pow_dvd_pow _ h) dvd_rfl)

variable {w : Window p N} {L : Type} [Finite L] [Nonempty L] {s : w.State L} {x : L → X}

section
variable (a t x)

def pot (K : Plane → Submodule R (X → R)) (s : w.State L) :=
  ∫⁻ q, (w.spectrum s).capacity a t x q (K q) ∂Λ Plane

/-- Able to reach target, paying by drop in potential. -/
def Reaches (K : Plane → Submodule R (X → R)) (s z : w.State L) : Prop :=
  ∃ u, w.Free u s ∧ w.Free u z ∧
    w.gap s u + pot a t x K u ≤ pot a t x K s

def Advance (K : Plane → Submodule R (X → R)) (z : w.State L) : Prop :=
  ∀ ⦃s⦄, w.Held s (0,t) x → Reaches a t x K s z

end

variable {K : Plane → Submodule (AinfC p) (X → AinfC p)} {y z : w.State L}

lemma free_reaches (h : w.Free s z) : Reaches a t x K s z :=
  ⟨s,.refl ..,h,by rw [Window.gap,State.gapLim_self,zero_add]⟩

lemma Advance.le (hy : Advance a t x K y) (h : w.Held s (0,t) x) :
    w.gap s y ≤ pot a t x K s := by
  obtain ⟨u,_,hu,k⟩ := hy h
  exact (hu.gapLim_right s).trans (le_self_add.trans k)

lemma Advance.via (hy : Advance a t x K y)
    (h : ∀ s, w.Held s (0,t) x → w.Free s y → Reaches a t x K s z) :
    Advance a t x K z := by
  intro s hx
  obtain ⟨u,hus,huy,g⟩ := hy hx
  obtain ⟨v,hvu,hvz,g'⟩ := h u (hx.mono hus) huy
  refine ⟨v,hvu.trans hus,hvz,(add_le_add (w.gap_triangle s u v) le_rfl).trans ?_⟩
  rw [add_assoc]; exact (add_le_add le_rfl g').trans g

lemma Advance.sup (hy : Advance a t x K y) (hz : Advance a t x K z) :
    Advance a t x K (y ⊔ z) := by
  refine hy.via fun s hx h => ?_
  obtain ⟨u,hus,huz,g⟩ := hz hx
  exact ⟨u,hus,w.free_sup.mpr ⟨hus.trans h,huz⟩,g⟩

lemma advance_join {ι : Type} [Finite ι] {v : ι → w.State L}
    (hv : ∀ i, Advance a t x K (v i)) :
    Advance a t x K (⨆ i, v i) := by
  let := Fintype.ofFinite ι
  rw [show ⨆ i, v i = (Finset.univ.sup v) by simp [Finset.sup_eq_iSup]]
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; intro _ _; exact free_reaches (State.Free.of_le bot_le)
  | insert i u _ ih => rw [Finset.sup_insert]; exact (hv i).sup ih

variable [VerticalSystem.Law] [DigitLaws] [ProfileAPI]

lemma capacity_ge (hx : w.Held s (0,t) x)
    (h : w.Free y s) {q} (hq : q ≠ 0) (U) :
    (w.spectrum y).capacity a t x q U ≤ (w.spectrum s).capacity a t x q U := by
  rw [(w.spectrum s).capacity_def]
  refine Capacity.le_gen _ ?_ U
  rintro ⟨row,v,hv⟩
  have hy : w.Free y (w.pull id s) := by simpa
  refine ((w.spectrum y).le_profile (valid_digit ..)).mp
    (le_trans ?_ (persist hx id hy a (valid_digit ..) hq))
  rw [(w.spectrum s).profile_digit]
  exact le_of_lt hv

variable {d : Patch}

lemma pay (hr : r.Valid) (hx : w.Held s (0,t) x)
    (hb : ∀ q ∈ d.cell, K q ≤ r.ball d.b)
    (hg : w.gap s (w.pull x (w.test a t r d.depth)) ≤
      ∫⁻ q, d.val q - (w.spectrum s).profile a t x r q ∂Λ Plane) :
    Reaches a t x K s (w.pull x (w.test a t r d.depth)) := by
  let y := s ⊔ w.pull x (w.test a t r d.depth)
  have hys : w.Free y s := State.Free.of_le le_sup_left
  have hyd : w.Free y (w.pull x (w.test a t r d.depth)) := State.Free.of_le le_sup_right
  refine ⟨y,hys,hyd,?_⟩
  have gy : w.gap s y = _ := State.gapLim_sup ..
  refine (add_le_add (gy.trans_le hg) le_rfl).trans ?_
  have hm : Measurable d.val := d.isDepth.measurable_ofReal
  unfold pot
  rw [← lintegral_add_left (f:=fun q => d.val q - (w.spectrum s).profile a t x r q)
    (hm.sub ((w.spectrum s).profile_lsc _ _ _ hr).measurable)]
  apply lintegral_mono_ae
  filter_upwards [ae_ne_zero] with q hq
  refine (add_le_add (Capacity.deficit _ hr (d.depth q)) le_rfl).trans ?_
  refine Capacity.step (fun U h => nonpos_iff_eq_zero.mp ((capacity_ge hx hys hq U).trans_eq h))
    (((w.spectrum y).le_profile hr).mp (((patch_free hr d).mp hyd).2 q)) ?_
  by_cases h : q ∈ d.cell
  · rw [d.on h]; exact hb q h
  · rw [d.off h,hr.ball_top le_rfl]; exact le_top

lemma advance_digit {k} (u : X → R)
    (hb : ∀ q ∈ d.cell, K q ≤ (digit k u).ball d.b) :
    Advance a t x K (w.pull x (w.test a t (digit k u) d.depth)) := by
  induction k with
  | zero =>
    obtain ⟨h,hr⟩ := (ready p 0 d.b).exists
    obtain ⟨_,hcl⟩ := exists_close h 0 u
    intro s hx
    refine free_reaches ((window_perfect _ _ (valid_digit ..) d w s x).mpr
      ((d.accepts ..).mpr ⟨hx,(decode _ _ _ hx hcl le_rfl hr).mpr (by simp)⟩))
  | succ k ih =>
    apply (ih (fun q hq => (hb q hq).trans (digit_ball (Nat.le_succ k) _ _))).via
    intro s hx h
    have hc := (window_perfect _ _ (valid_digit ..) d w s x).mp h
    exact pay (valid_digit ..) hx hb (last hx ((d.accepts ..).mp hc).2)

omit [VerticalSystem.Law] [DigitLaws] [ProfileAPI] in
lemma advance_record : Advance a t x K (w.record (0,t) x) := by
  intro s hx; exact free_reaches (w.held_iff.mp hx)

lemma advance (hr : r.Valid) (hb : ∀ q ∈ d.cell, K q ≤ r.ball d.b) :
    Advance a t x K (w.pull x (w.test a t r d.depth)) := by
  obtain ⟨_,_,k,u,he⟩ := hr.model' d.b
  unfold Window.test
  simp_rw [test_model _ _ _ _ hr k u (he _ le_rfl)]
  rw [at_sites,w.pull_sup,w.pull_iSup,w.pull_record,Function.id_comp]
  rw [he _ le_rfl] at hb
  exact advance_record.sup (advance_join fun i =>
    advance_digit _ (fun q hq => (hb q hq).trans (iInf_le _ i)))

lemma advance_part (hr : r.Valid) (hb : ∀ q, K q ≤ r.ball (f q))
    {v : Finset Patch} (hv : hull v ≤ target f) :
    Advance a t x K (w.pull x (fun n => part (w.c n) a t r v)) := by
  unfold part
  rw [at_sites,w.pull_sup,w.pull_iSup,w.pull_record,Function.id_comp]
  refine advance_record.sup (advance_join fun d => advance hr ?_)
  intro q hq
  have hh := d.val.val_le.mp ((val_le_hull d.property).trans hv) q hq
  have h := depth_ofReal_le.mp hh
  rcases le_sup_iff.mp h with hd|hd
  · exact (hb q).trans (hr.anti hd)
  · rw [hr.ball_top hd]; exact le_top

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page
