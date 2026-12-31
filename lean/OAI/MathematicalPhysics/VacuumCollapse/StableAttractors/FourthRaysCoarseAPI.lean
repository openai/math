module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysCoarse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Coarse path calculus, free comparison with the station metric

ERays, shared by ray and wave propagation arguments.
Two layers:

* The additive budget language `Free`, `Reach` (see `Coarse`
  for definitions). The main comparison `free_compare` projects
  every step of a free path to one reference time. For bounded
  duration it is a Lipschitz shadowing estimate; over longer durations we
  expect exponential losses.
* The power-accuracy language `PFree`, `PReach`. These still
  describe **internal chains**, but the condition on the budget
  is external. Conveniently they are transitive; we also prove chaining for PReach
  through subpower length. Shadowing now applies for durations
  small compared to log K.

No scene-specific analysis here; see Freq and Knots for the
frequency and itinerary theorems.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Dominance EvRW Price
set_option autoImplicit false

section
namespace Scan

open Real (exp)

/-! ## Ordinary resolution

### Node API
-/

section Basic

variable {x y z : Node} {s : Scene} {e f : ℝ} {b : Bend}

namespace Node

lemma ok_iff : x.ok ↔ x.p ≠ 0 := len_pos

lemma ok.pos (hx : x.ok) : 0 < x.freq := hx

lemma len_dir (hx : x.ok) : len x.dir = 1 := Ray.freq_dir (ok_iff.mp hx)

lemma exp_lf (hx : x.ok) : exp x.lf = x.freq := Real.exp_log hx.pos

lemma freq_smul_dir (hx : x.ok) : x.freq • x.dir = x.p := smul_inv_smul₀ hx.pos.ne' _

@[simp] lemma pt_mk (q : X 4) (p : X 3) : (mk q p).pt = q := X.cons_tail _

@[simp] lemma mk_pt_p (x : Node) : mk x.pt x.p = x := by
  change mk (X.cons x.t x.x) x.p = x
  rw [mk, X.tail_cons, X.cons_zero]

lemma gap_max (x y : Node) :
    x.gap y = max (dist x.pt y.pt) (max (dist x.dir y.dir) |x.lf - y.lf|) := rfl

lemma gap_le_iff : x.gap y ≤ e ↔ dist x.pt y.pt ≤ e ∧ dist x.dir y.dir ≤ e ∧ |x.lf - y.lf| ≤ e := by
  rw [gap_max, max_le_iff, max_le_iff]

lemma gap_nonneg : 0 ≤ x.gap y := dist_nonneg

@[simp] lemma gap_self (x : Node) : x.gap x = 0 := dist_self _

lemma gap_comm (x y : Node) : x.gap y = y.gap x := dist_comm _ _

lemma gap_triangle (x y z : Node) : x.gap z ≤ x.gap y + y.gap z := dist_triangle _ y.log _

lemma dist_pt_le_gap : dist x.pt y.pt ≤ x.gap y := (gap_le_iff.mp le_rfl).1

lemma abs_time_le_gap : |x.t - y.t| ≤ x.gap y := by
  exact (dist_le_pi_dist x.pt y.pt 0).trans dist_pt_le_gap

lemma dist_dir_le_gap : dist x.dir y.dir ≤ x.gap y := (gap_le_iff.mp le_rfl).2.1

lemma abs_lf_le_gap : |x.lf - y.lf| ≤ x.gap y := (gap_le_iff.mp le_rfl).2.2

variable {k : ℝ}

lemma freq_dil (x : Node) (hk : 0 < k) : (x.dil k).freq = k * x.freq :=
  Ray.freq_dil hk.le _

lemma ok_dil (hx : x.ok) (hk : 0 < k) : (x.dil k).ok := by
  rw [ok, freq_dil _ hk]
  exact mul_pos hk hx

lemma dir_dil (x : Node) (hk : 0 < k) : (x.dil k).dir = x.dir :=
  congrArg Prod.snd (Ray.dir_dil hk _)

lemma lf_dil (hx : x.ok) (hk : 0 < k) : (x.dil k).lf = Real.log k + x.lf := by
  rw [lf, freq_dil _ hk, Real.log_mul hk.ne' hx.pos.ne']
  rfl

lemma gap_dil (hx : x.ok) (hy : y.ok) (hk : 0 < k) : (x.dil k).gap (y.dil k) = x.gap y := by
  rw [gap_max, gap_max, dir_dil _ hk, dir_dil _ hk, lf_dil hx hk, lf_dil hy hk,
    add_sub_add_left_eq_sub]
  rfl

end Node
open Node

/-! ### Path constructors and composition -/

lemma Jump.nonneg (h : Jump e x y) : 0 ≤ e := gap_nonneg.trans h.gap

lemma Jump.mono (h : Jump e x y) (hef : e ≤ f) : Jump f x y := ⟨h.left, h.right, h.gap.trans hef⟩

lemma Jump.forward (h : Jump e x y) : -e ≤ y.t - x.t := by
  price only [abs_time_le_gap.trans h.gap]

lemma Glide.nonneg (h : Glide s e x y) : 0 ≤ e := gap_nonneg.trans h.gap

lemma Glide.mono (h : Glide s e x y) (hef : e ≤ f) : Glide s f x y := by
  refine ⟨h.left, h.right, (neg_le_neg hef).trans h.forward, h.short, h.gap.trans hef, ?_⟩
  intro u hu
  obtain ⟨p, hp, hd⟩ := h.stays u hu
  exact ⟨p, hp, hd.trans hef⟩

lemma Turn.nonneg (h : Turn s e b x y) : 0 ≤ e := dist_nonneg.trans h.left_pt

lemma Turn.mono (h : Turn s e b x y) (hef : e ≤ f) : Turn s f b x y := by
  obtain ⟨p, hp, hd⟩ := h.left_fan
  obtain ⟨q, hq, hd'⟩ := h.right_fan
  exact ⟨h.left, h.right, h.mem, h.left_pt.trans hef, h.right_pt.trans hef,
    ⟨p, hp, hd.trans hef⟩, ⟨q, hq, hd'.trans hef⟩, h.label.trans hef⟩

lemma Turn.forward (h : Turn s e b x y) : -(2 * e) ≤ y.t - x.t := by
  have h1 : |x.t - b.t| ≤ e := (dist_le_pi_dist x.pt b.pt 0).trans h.left_pt
  have h2 : |y.t - b.t| ≤ e := (dist_le_pi_dist y.pt b.pt 0).trans h.right_pt
  price only [h1, h2]

/-- One step in free propagation. -/
abbrev Hop (s : Scene) (e : ℝ) (x y : Node) :=
  Glide s e x y ∨ Jump e x y

lemma Hop.nonneg (h : Hop s e x y) : 0 ≤ e := h.elim Glide.nonneg Jump.nonneg
lemma Hop.forward (h : Hop s e x y) : -e ≤ y.t - x.t := h.elim Glide.forward Jump.forward
lemma Hop.left (h : Hop s e x y) : x.ok := h.elim Glide.left Jump.left
lemma Hop.right (h : Hop s e x y) : y.ok := h.elim Glide.right Jump.right

lemma Free.nonneg (h : Free s e x y) : 0 ≤ e := by
  induction h with
  | idle _ h => exact h
  | step _ h' le ih => exact (add_nonneg ih (Hop.nonneg h')).trans le

lemma Free.mono (h : Free s e x y) (hef : e ≤ f) : Free s f x y := by
  cases h with
  | idle hx he => exact .idle hx (he.trans hef)
  | step h h' le => exact .step h h' (le.trans hef)

lemma Free.forward (h : Free s e x y) : -e ≤ y.t - x.t := by
  induction h with
  | idle _ h => price
  | step _ h' le ih => price only [le, ih, Hop.forward h']

lemma Free.left (h : Free s e x y) : x.ok := by
  induction h with
  | idle hx => exact hx
  | step _ _ _ ih => exact ih

lemma Free.right (h : Free s e x y) : y.ok := by
  cases h with
  | idle hx => exact hx
  | step _ h' => exact Hop.right h'

lemma Reach.nonneg (h : Reach s e x y) : 0 ≤ e := by
  induction h with
  | free h => exact h.nonneg
  | step _ ht hf le ih =>
    exact (add_nonneg (add_nonneg ih ht.nonneg) hf.nonneg).trans le

lemma Reach.mono (h : Reach s e x y) (hef : e ≤ f) : Reach s f x y := by
  cases h with
  | free h => exact .free (h.mono hef)
  | step h ht hf le => exact .step h ht hf (le.trans hef)

lemma Reach.forward (h : Reach s e x y) : -(2 * e) ≤ y.t - x.t := by
  induction h with
  | free h => price only [h.nonneg, h.forward]
  | step _ ht hf le ih =>
    price only [le, ih, ht.forward, hf.forward, hf.nonneg]

lemma Reach.left (h : Reach s e x y) : x.ok := by
  induction h with
  | free h => exact h.left
  | step _ _ _ _ ih => exact ih

lemma Reach.right (h : Reach s e x y) : y.ok := by
  cases h with
  | free h => exact h.right
  | step _ _ hf => exact hf.right

lemma Free.refl (hx : x.ok) : Free s 0 x x := .idle hx le_rfl

lemma Hop.free (h : Hop s e x y) : Free s e x y :=
  .step (.refl h.left) h (zero_add _).le

lemma Glide.free (h : Glide s e x y) : Free s e x y := Hop.free (.inl h)

lemma Jump.free (h : Jump e x y) : Free s e x y := Hop.free (.inr h)

lemma Free.trans (h : Free s e x y) (h' : Free s f y z) : Free s (e + f) x z := by
  induction h' with
  | idle _ hn => exact h.mono (le_add_of_nonneg_right hn)
  | step _ h' le ih => exact .step (ih h) h' (by price only [le])

lemma Free.reach (h : Free s e x y) : Reach s e x y := .free h

lemma Reach.refl (hx : x.ok) : Reach s 0 x x := .free (.refl hx)

lemma Turn.reach (h : Turn s e b x y) : Reach s e x y :=
  .step (.refl h.left) h (.refl h.right) (by rw [zero_add, add_zero])

lemma Reach.trans_free (h : Reach s e x y) (h' : Free s f y z) : Reach s (e + f) x z := by
  cases h with
  | free h => exact .free (h.trans h')
  | step h ht hf le => exact .step h ht (hf.trans h') (by price only [le])

lemma Reach.trans (h : Reach s e x y) (h' : Reach s f y z) : Reach s (e + f) x z := by
  induction h' with
  | free h' => exact h.trans_free h'
  | step _ ht hf le ih => exact .step (ih h) ht hf (by price only [le])

lemma Glide.mono_zone {D : Set (X 4)} (h : Glide s e x y) (hD : s.zone ⊆ D) :
    Glide { s with zone := D } e x y := by
  refine ⟨h.left, h.right, h.forward, h.short, h.gap, ?_⟩
  intro u hu
  obtain ⟨p, hp, hd⟩ := h.stays u hu
  exact ⟨p, hD hp, hd⟩

lemma Free.mono_zone {D : Set (X 4)} (h : Free s e x y) (hD : s.zone ⊆ D) :
    Free { s with zone := D } e x y := by
  induction h with
  | idle hx he => exact .idle hx he
  | step _ h' le ih => exact .step ih (h'.imp_left (·.mono_zone hD)) le

variable {g : X 4 → Mat 4} {t u C : ℝ}

/-! ### Station flow bounds, in any scene with uniform regularity -/

lemma flows (hg : Ray.Regular g C) (hx : x.ok) (t : ℝ) : Ray.Flows g 0 x.t t x.z :=
  hg.flows _ _ (ok_iff.mp hx)

lemma flow_ok (hg : Ray.Regular g C) (hx : x.ok) : (flow g t x).ok := (flows hg hx t).freq_pos

lemma flow_refl : flow g x.t x = x := by rw [flow, Ray.flow_self]

lemma flow_flow (hg : Ray.Regular g C) (hx : x.ok) : flow g t (flow g u x) = flow g t x :=
  Prod.ext rfl ((flows hg hx u).flow_change (flows hg hx t))

lemma flow_dil (hg : Ray.Regular g C) (hx : x.ok) {k : ℝ} (hk : 0 < k) :
    flow g t (x.dil k) = (flow g t x).dil k :=
  Prod.ext rfl ((flows hg hx t).flow_dil hk)

lemma dist_pt (x y : Node) :
    dist x.pt y.pt = max |x.t - y.t| (dist x.x y.x) :=
  (X.consEquiv 3).isometry.dist_eq (x.t, x.x) (y.t, y.x)

private lemma gap_compare (x y : Node) :
    x.gap y ≤ max |x.t - y.t| (Ray.logDist x.z y.z) ∧
    Ray.logDist x.z y.z ≤ 2 * x.gap y := by
  have h : Ray.logDist x.z y.z = max (dist x.x y.x) (dist x.dir y.dir) + |x.lf - y.lf| := rfl
  rw [h, gap_max, dist_pt]
  price

lemma flow_bound (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {g : X 4 → Mat 4}, Ray.Regular g C →
      ∀ {x : Node}, x.ok → ∀ t, x.gap (flow g t x) ≤ A * |t - x.t| := by
  obtain ⟨B, hB, hb⟩ := Ray.flow_bounds 3 C
  refine ⟨1 + B, by price, ?_⟩
  intro g hg x hx t
  rw [gap_comm]
  have h := (hb _ _ _ _ (flows hg hx t) (fun _ _ => (hg _).2)).2
  refine (gap_compare _ _).1.trans (max_le ?_ (h.trans ?_))
  · change |t - x.t| ≤ _
    price only [hB]
  · price only

lemma flow_lip (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {g : X 4 → Mat 4}, Ray.Regular g C →
      ∀ {x y : Node}, x.ok → y.ok → ∀ t,
        (flow g t x).gap (flow g t y) ≤ A * exp (A * |t - x.t|) * x.gap y := by
  obtain ⟨B, hB, hb⟩ := flow_bound C
  obtain ⟨A, hA, ha⟩ := Ray.regular_lipschitz 3 C
  refine ⟨A + 2 * (1 + B), by price only [hA, hB], ?_⟩
  intro g hg x y hx hy t
  let z := flow g x.t y
  have hxz : x.gap z ≤ (1 + B) * x.gap y := by
    refine (x.gap_triangle y z).trans ?_
    have h : y.gap z ≤ B * |x.t - y.t| := hb hg hy _
    price only [h, hB, abs_time_le_gap (x := x) (y := y)]
  have eq : flow g t z = flow g t y := flow_flow hg hy
  rw [← eq]
  have b := ha g hg x.t t x.z z.z (ok_iff.mp hx) (ok_iff.mp (flow_ok hg hy))
  have nn := gap_nonneg (x := x) (y := y)
  refine (gap_compare _ _).1.trans (max_le ?_ (b.trans ?_))
  · change |t - t| ≤ _
    price only [hA, hB, nn]
  · have he : exp (A * |t - x.t|) ≤ exp ((A + 2 * (1 + B)) * |t - x.t|) :=
      Real.exp_le_exp.mpr (by price only [hB])
    price only [hA, hB, hxz, (gap_compare x z).2, he, nn]

/-! ### Scaling -/

section Scaling

variable {k : ℝ}

lemma Jump.dil (h : Jump e x y) (hk : 0 < k) : Jump e (x.dil k) (y.dil k) :=
  ⟨ok_dil h.left hk, ok_dil h.right hk, (gap_dil h.left h.right hk).le.trans h.gap⟩

lemma Glide.dil (h : Glide s e x y) (hg : Ray.Regular s.g C) (hk : 0 < k) :
    Glide s e (x.dil k) (y.dil k) := by
  refine ⟨ok_dil h.left hk, ok_dil h.right hk, h.forward, h.short, ?_, ?_⟩
  · rw [flow_dil hg h.left hk, gap_dil (flow_ok hg h.left) h.right hk]
    exact h.gap
  · intro u hu
    rw [flow_dil hg h.left hk]
    exact h.stays u hu

lemma label_dil (hx : x.ok) (hk : 0 < k) :
    label s b (x.dil k) = Real.log k + label s b x := by
  rw [label, lf_dil hx hk, dir_dil _ hk, add_assoc]
  rfl

lemma Turn.dil (h : Turn s e b x y) (hk : 0 < k) :
    Turn s e b (x.dil k) (y.dil k) := by
  refine ⟨ok_dil h.left hk, ok_dil h.right hk, h.mem, h.left_pt, h.right_pt, ?_, ?_, ?_⟩
  · rw [dir_dil _ hk]
    exact h.left_fan
  · rw [dir_dil _ hk]
    exact h.right_fan
  · rw [label_dil h.right hk, label_dil h.left hk, add_sub_add_left_eq_sub]
    exact h.label

lemma Free.dil (h : Free s e x y) (hg : Ray.Regular s.g C) (hk : 0 < k) :
    Free s e (x.dil k) (y.dil k) := by
  induction h with
  | idle hx he => exact .idle (ok_dil hx hk) he
  | step _ h le ih => exact .step ih (h.imp (·.dil hg hk) (·.dil hk)) le

lemma Reach.dil (h : Reach s e x y) (hg : Ray.Regular s.g C) (hk : 0 < k) :
    Reach s e (x.dil k) (y.dil k) := by
  induction h with
  | free h => exact .free (h.dil hg hk)
  | step _ ht hf le ih => exact .step ih (ht.dil hk) (hf.dil hg hk) le

end Scaling

/-! ### Splitting paths -/

/-- Split at first turn; the budget can be used separately on all three portions. -/
lemma Reach.first (h : Reach s e x y) :
    Free s e x y ∨ ∃ u v b, Free s e x u ∧ Turn s e b u v ∧ Reach s e v y := by
  induction h with
  | free h => exact .inl h
  | @step a b c ε _ _ _ _ _ h ht hf le ih =>
    right
    have bounds : a ≤ ε ∧ b ≤ ε ∧ c ≤ ε := by
      price only [le, h.nonneg, ht.nonneg, hf.nonneg]
    rcases ih with h | ⟨u, v, d, f, g, i⟩
    · exact ⟨_, _, _, h.mono bounds.1, ht.mono bounds.2.1, .free (hf.mono bounds.2.2)⟩
    · exact ⟨u, v, d, f.mono bounds.1, g.mono bounds.1, .step i ht hf le⟩

lemma Reach.last (h : Reach s e x y) :
    Free s e x y ∨ ∃ u v b, Reach s e x u ∧ Turn s e b u v ∧ Free s e v y := by
  cases h with
  | free h => exact .inl h
  | step h ht hf le =>
    have a := h.nonneg
    have b := ht.nonneg
    have c := hf.nonneg
    exact .inr ⟨_, _, _, h.mono (by price), ht.mono (by price), hf.mono (by price)⟩

lemma Turn.noop (h : Turn s e b x y) : Turn s e b y y := by
  exact ⟨h.right, h.right, h.mem, h.right_pt, h.right_pt, h.right_fan, h.right_fan,
    by rw [sub_self, abs_zero]; exact h.nonneg⟩

open Set

lemma Jump.cut (h : Jump e x y) (ht : t ∈ uIcc x.t y.t) :
    ∃ z, z.t = t ∧ Jump e x z ∧ Jump e z y := by
  change min x.t y.t ≤ t ∧ t ≤ max x.t y.t at ht
  have hg := h.gap
  rw [gap_max, dist_pt] at hg
  refine ⟨(t, x.z), rfl, ⟨h.left, h.left, ?_⟩, ⟨h.left, h.right, ?_⟩⟩
  · rw [gap_max, dist_pt]
    change max (max |x.t - t| (dist x.x x.x)) (max (dist x.dir x.dir) |x.lf - x.lf|) ≤ e
    rw [dist_self, dist_self]
    price
  · rw [gap_max, dist_pt]
    change max (max |t - y.t| (dist x.x y.x)) (max (dist x.dir y.dir) |x.lf - y.lf|) ≤ e
    price

lemma Glide.cut (h : Glide s e x y) (hg : Ray.Regular s.g C) (ht : t ∈ uIcc x.t y.t) :
    ∃ z, z.t = t ∧ Glide s e x z ∧ Glide s e z y := by
  obtain ⟨f₀, f₁, f₂, f₃⟩ : -e ≤ t - x.t ∧ t - x.t ≤ 1 ∧ -e ≤ y.t - t ∧ y.t - t ≤ 1 := by
    change min x.t y.t ≤ t ∧ t ≤ max x.t y.t at ht
    price only [ht, h.forward, h.nonneg, h.short]
  refine ⟨flow s.g t x, rfl,
    ⟨h.left, flow_ok hg h.left, f₀, f₁, ?_, ?_⟩,
    ⟨flow_ok hg h.left, h.right, f₂, f₃, ?_, ?_⟩⟩
  · exact (gap_self _).le.trans h.nonneg
  · exact fun u hu => h.stays u (uIcc_subset_uIcc_left ht hu)
  · rw [flow_flow hg h.left]
    exact h.gap
  · intro u hu
    rw [flow_flow hg h.left]
    exact h.stays u (uIcc_subset_uIcc_right ht hu)

lemma Hop.cut (h : Hop s e x y) (hg : Ray.Regular s.g C) (ht : t ∈ uIcc x.t y.t) :
    ∃ z, z.t = t ∧ Hop s e x z ∧ Hop s e z y := by
  rcases h with h | h
  · obtain ⟨z, hz, a, b⟩ := h.cut hg ht
    exact ⟨z, hz, .inl a, .inl b⟩
  · obtain ⟨z, hz, a, b⟩ := h.cut ht
    exact ⟨z, hz, .inr a, .inr b⟩

/-- Cut at *any* intermediate time; no increase in budget on either side,
even if cutting in the middle of a jump. -/
lemma Free.cut (h : Free s e x y) (hg : Ray.Regular s.g C) (ht : t ∈ uIcc x.t y.t) :
    ∃ z, z.t = t ∧ Free s e x z ∧ Free s e z y := by
  induction h with
  | idle hx he =>
    rw [uIcc_self, mem_singleton_iff] at ht
    exact ⟨_, ht.symm, .idle hx he, .idle hx he⟩
  | @step a b ε x u y h h' le ih =>
    rcases uIcc_subset_uIcc_union_uIcc (b := u.t) ht with ht | ht
    · obtain ⟨z, hz, f, g⟩ := ih ht
      exact ⟨z, hz, f.mono (by price only [le, Hop.nonneg h']), .step g h' le⟩
    · obtain ⟨z, hz, f, g⟩ := Hop.cut h' hg ht
      exact ⟨z, hz, .step h f le, g.free.mono (by price only [le, h.nonneg])⟩

/-- Travel stays near zone (or is essentially a jump).
Use on all pieces thanks to `cut`. -/
lemma Free.zone (h : Free s e x y) :
    Jump e x y ∨
      ((∃ p ∈ s.zone, dist x.pt p ≤ 2 * e) ∧ ∃ p ∈ s.zone, dist y.pt p ≤ 2 * e) := by
  induction h with
  | idle hx he =>
    exact .inl ⟨hx, hx, (gap_self _).le.trans he⟩
  | @step a b ε x u y h h' le ih =>
    have a0 := h.nonneg
    have b0 := Hop.nonneg h'
    rcases h' with g | j
    · right; constructor
      · rcases ih with j | ⟨⟨p, hp, hd⟩, -⟩
        · obtain ⟨p, hp, hd⟩ := g.stays _ left_mem_uIcc
          rw [flow_refl] at hd
          exact ⟨p, hp, (dist_triangle _ u.pt _).trans (by price [dist_pt_le_gap.trans j.gap])⟩
        · exact ⟨p, hp, by price⟩
      · obtain ⟨p, hp, hd⟩ := g.stays _ right_mem_uIcc
        refine ⟨p, hp, (dist_triangle _ (flow s.g y.t u).pt _).trans ?_⟩
        rw [dist_comm y.pt]
        price [dist_pt_le_gap.trans g.gap]
    · rcases ih with i | ⟨⟨p, hp, hd⟩, q, hq, hd'⟩
      · exact .inl ⟨i.left, j.right, (x.gap_triangle u y).trans (by price [i.gap, j.gap])⟩
      · right; refine ⟨⟨p, hp, by price⟩, q, hq, (dist_triangle _ u.pt _).trans ?_⟩
        rw [dist_comm y.pt]
        price [dist_pt_le_gap.trans j.gap]

/-! ### Shadowing

Project to one target time all along the broken flight. Thus the
Lipschitz loss enters additively and no bound on path step count
is needed.
-/

lemma free_compare (C : ℝ) :
    ∃ A > 0, ∀ {s : Scene} {e : ℝ} {x y : Node} {t R : ℝ},
      Ray.Regular s.g C → Free s e x y →
      |t - x.t| + (y.t - x.t) + 2 * e ≤ R →
      (flow s.g t x).gap (flow s.g t y) ≤ A * exp (A * R) * e := by
  obtain ⟨A, hA, lip⟩ := flow_lip C
  refine ⟨A, hA, ?_⟩
  intro s e x y t R hg h hR
  let B := A * exp (A * R)
  have hB : 0 ≤ B := mul_nonneg hA.le (Real.exp_pos _).le
  have hl {u v : Node} {b : ℝ} (hu : u.ok) (hv : v.ok)
      (d : u.gap v ≤ b) (dt : |t - u.t| ≤ R) :
      (flow s.g t u).gap (flow s.g t v) ≤ B * b := by
    have le : A * exp (A * |t - u.t|) ≤ B :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left dt hA.le)) hA.le
    exact (lip hg hu hv t).trans (mul_le_mul le d gap_nonneg hB)
  change _ ≤ B * e
  induction h with
  | idle hx he =>
    exact (gap_self _).le.trans (mul_nonneg hB he)
  | @step a b ε x u y h h' le ih =>
    obtain ⟨dr, dt, dt'⟩ : |t - x.t| + (u.t - x.t) + 2 * a ≤ R ∧
        |t - u.t| ≤ R ∧ |t - y.t| ≤ R := by
      price only [h.forward, Hop.forward h', h.nonneg, Hop.nonneg h', hR, le]
    refine (gap_triangle _ (flow s.g t u) _).trans ?_
    refine (add_le_add (ih dr) (show _ ≤ B * b from ?_)).trans ?_
    · rcases h' with g | j
      · have hi := hl (flow_ok hg g.left) g.right g.gap dt'
        rwa [flow_flow hg g.left] at hi
      · exact hl j.left j.right j.gap dt
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left le hB

end Basic

end Scan
end

/-! ## Calculus for scaled time, log frequency

We often use `K.Mag a (exp t)` to say the duration (or change
in log frequency) `t`, divided by log K, has standard part `a`.
-/

section
namespace Scale

variable {K : Scale} {t u : ℋ ℝ} {a b : ℝ}

lemma pow_eq_exp (K : Scale) [Cur] (c : ℝ) :
    K.val ^ c = Real.exp (c * Real.log K.val) := by rw [Real.rpow_def_of_pos K.pos, mul_comm]

lemma bd_exp_iff :
    K.Bd a (Real.exp t) ↔ ∀ ε : ℝ, 0 < ε → Ev (t ≤ (a + ε) * Real.log K.val) := by
  simp only [Bd, Scale.pow_eq_exp, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  constructor
  · intro h ε hε
    exact h _ (lt_add_of_pos_right _ hε)
  · intro h c hc
    evt [h (c - a) (sub_pos.mpr hc)] with h
    price

lemma lo_exp_iff :
    K.Lo a (Real.exp t) ↔ ∀ ε : ℝ, 0 < ε → Ev ((a - ε) * Real.log K.val ≤ t) := by
  simp only [Lo, Scale.pow_eq_exp, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  constructor
  · intro h ε hε
    exact h _ (sub_lt_self _ hε)
  · intro h c hc
    evt [h (a - c) (sub_pos.mpr hc)] with h
    price

lemma mag_exp_iff :
    K.Mag a (Real.exp t) ↔
      ∀ ε : ℝ, 0 < ε → Ev (|t - a * Real.log K.val| ≤ ε * Real.log K.val) := by
  rw [Mag, bd_exp_iff, lo_exp_iff]
  constructor
  · rintro ⟨h, h'⟩ ε hε
    evt [h ε hε, h' ε hε] with h h'
    price
  · intro h
    constructor <;> intro ε hε <;>
      evt [h ε hε] with h <;> price

lemma exists_mag_exp :
    (∃ a, K.Mag a (Real.exp t)) ↔ ordinary.Dom t (Real.log K.val) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨|a| + 1, ?_⟩
    evt [mag_exp_iff.mp ha 1 one_pos] with h
    price only [h, Real.log_pos K.one_lt]
  · rintro ⟨c, h⟩
    have h₁ : K.Bd c (Real.exp t) := by
      apply bd_exp_iff.mpr
      intro ε hε
      evt [h]
      price [Real.log_pos K.one_lt]
    have h₂ : K.Lo (-c) (Real.exp t) := by
      apply lo_exp_iff.mpr
      intro ε hε
      evt [h]
      price [Real.log_pos K.one_lt]
    exact h₁.modt.mag (by dominance only [h₂])

lemma large_log (K : Scale) (a : ℝ) : Ev (a ≤ Real.log K.val) := by
  evt [K.large (Real.exp a)] with h
  exact (Real.le_log_iff_exp_le K.pos).mpr h

lemma mag_exp_zero (K : Scale) (h : ordinary.Dom t 1) : K.Mag 0 (Real.exp t) := by
  apply mag_exp_iff.mpr
  intro ε hε
  obtain ⟨c, h⟩ := h
  evt [h, K.large_log (c / ε)] with h h'
  price

lemma Mag.exp_add (h : K.Mag a (Real.exp t)) (h' : K.Mag b (Real.exp u)) :
    K.Mag (a + b) (Real.exp (t + u)) := by
  simp only [Real.exp_add]
  exact h.mul h'

lemma Mag.exp_sub (h : K.Mag a (Real.exp t)) (h' : K.Mag b (Real.exp u)) :
    K.Mag (a - b) (Real.exp (t - u)) := by
  simp only [Real.exp_sub]
  exact h.div h'

lemma Mag.exp_mul (h : K.Mag a (Real.exp t)) (c : ℝ) :
    K.Mag (c * a) (Real.exp (c * t)) := by
  have e : Ev (Real.exp (c * t) = Real.exp t ^ c) := by
    evt []
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  evrw [e]
  dominance only [h]

lemma Mag.le_exp (h : K.Mag a (Real.exp t)) (h' : K.Mag b (Real.exp u)) (hle : Ev (t ≤ u)) :
    a ≤ b := by
  have e : Ev (Real.exp t ≤ Real.exp u) := hle.mono fun h => Real.exp_le_exp.mpr h
  dominance only [h, h', e]

lemma Mag.exp_abs (h : K.Mag a (Real.exp t)) : K.Mag |a| (Real.exp |t|) := by
  apply mag_exp_iff.mpr
  intro ε hε
  evt [mag_exp_iff.mp h ε hε] with h
  rw [← abs_of_pos (Real.log_pos K.one_lt), ← abs_mul]
  simpa only [abs_of_pos (Real.log_pos K.one_lt)] using (abs_abs_sub_abs_le_abs_sub t _).trans h

end Scale
end

namespace Scan

open Real (exp)
open Ep (K)
open Set Node

variable {s : ℋ Scene} {b : ℋ Bend} {x y z : ℋ Node}

/-! ## In powers -/

lemma mag_freq_iff {a : ℝ} (hx : Ev x.ok) (hy : Ev y.ok) :
    K.Mag a (y.freq / x.freq) ↔ K.Mag a (exp (y.lf - x.lf)) := by
  have eq : Ev (exp (y.lf - x.lf) = y.freq / x.freq) := by
    evt [hx, hy]
    rw [Real.exp_sub, exp_lf hy, exp_lf hx]
  evrw [eq]
  rfl

lemma PReach.left (h : PReach s x y) : Ev x.ok := by
  obtain ⟨_, _, h⟩ := h
  exact h.mono Reach.left

lemma PReach.right (h : PReach s x y) : Ev y.ok := by
  obtain ⟨_, _, h⟩ := h
  exact h.mono Reach.right

lemma PReach.forward (h : PReach s x y) : ¬ K.Lo 0 (min 0 (y.t - x.t)) := by
  obtain ⟨ε, hε, h⟩ := h
  have g : Ev (|min 0 (y.t - x.t)| ≤ 2 * ε) := by
    evt [h]
    price only [h.nonneg, h.forward]
  dominance only [g, hε]

lemma PReach.duration (h : PReach s x y) {a : ℝ} (hd : K.Mag a (exp (y.t - x.t))) : 0 ≤ a := by
  have m : K.Mag 0 (exp (min 0 (y.t - x.t))) :=
    K.mag_exp_zero (by dominance only [h.forward])
  exact m.le_exp hd (.all (min_le_right ..))

lemma PFree.reach (h : PFree s x y) : PReach s x y := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, h.mono Free.reach⟩

lemma PFree.left (h : PFree s x y) : Ev x.ok := h.reach.left

lemma PFree.right (h : PFree s x y) : Ev y.ok := h.reach.right

lemma PFree.forward (h : PFree s x y) : ¬ K.Lo 0 (min 0 (y.t - x.t)) :=
  h.reach.forward

lemma PFree.duration (h : PFree s x y) {a : ℝ} (hd : K.Mag a (exp (y.t - x.t))) : 0 ≤ a :=
  h.reach.duration hd

lemma PTurn.reach (h : PTurn s b x y) : PReach s x y := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, h.mono Turn.reach⟩

lemma PTurn.left (h : PTurn s b x y) : Ev x.ok := h.reach.left

lemma PTurn.right (h : PTurn s b x y) : Ev y.ok := h.reach.right

lemma PGlide.free (h : PGlide s x y) : PFree s x y := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, h.mono Glide.free⟩

lemma PGlide.left (h : PGlide s x y) : Ev x.ok := h.free.left

lemma PGlide.right (h : PGlide s x y) : Ev y.ok := h.free.right

lemma PGlide.forward (h : PGlide s x y) : ¬ K.Lo 0 (min 0 (y.t - x.t)) :=
  h.free.forward

lemma PJump.free (h : PJump x y) : PFree s x y := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, h.mono Jump.free⟩

lemma PJump.left (h : PJump x y) : Ev x.ok := (h.free (s := ⟨0, ∅, ∅⟩)).left

lemma PJump.right (h : PJump x y) : Ev y.ok := (h.free (s := ⟨0, ∅, ∅⟩)).right

/-! ### Single-step characterizations -/

private lemma small {α : Type*} [SeminormedAddCommGroup α] {x : ℋ α} {ε : ℋ ℝ}
    (hε : ¬ K.Lo 0 ε) (hx : Ev (‖x‖ ≤ ε)) : ¬ K.Lo 0 x := by dominance

private lemma smallGap {ε : ℋ ℝ} (hε : ¬ K.Lo 0 ε) (hx : Ev (x.gap y ≤ ε)) :
    ¬ K.Lo 0 (x.gap y) :=
  small hε (by evt [hx]; rw [Real.norm_of_nonneg gap_nonneg]; exact hx)

lemma pjump_iff : PJump x y ↔ Ev x.ok ∧ Ev y.ok ∧ ¬ K.Lo 0 (x.gap y) := by
  constructor
  · intro h
    refine ⟨h.left, h.right, ?_⟩
    obtain ⟨_, hε, h⟩ := h
    exact smallGap hε (h.mono Jump.gap)
  · rintro ⟨hx, hy, hm⟩
    exact ⟨_, hm, by evt [hx, hy]; exact ⟨hx, hy, le_rfl⟩⟩

lemma PJump.gap (h : PJump x y) : ¬ K.Lo 0 (x.gap y) := (pjump_iff.mp h).2.2

lemma PJump.refl (hx : Ev x.ok) : PJump x x := by
  refine pjump_iff.mpr ⟨hx, hx, ?_⟩
  simp only [gap_self]
  dominance only

lemma PJump.symm (h : PJump x y) : PJump y x := by
  refine pjump_iff.mpr ⟨h.right, h.left, ?_⟩
  simpa only [gap_comm] using h.gap

lemma PJump.trans (h : PJump x y) (h' : PJump y z) : PJump x z := by
  refine pjump_iff.mpr ⟨h.left, h'.right, ?_⟩
  exact smallGap (ε := x.gap y + y.gap z) (by dominance only [h.gap, h'.gap])
    (.all (x.gap_triangle y z))

/-- To find a power-small budget it suffices to test
all positive non-power-small budgets. -/
lemma tighten (P : ℋ (ℝ → Prop))
    (h : ∀ ε : ℋ ℝ, Ev (0 ≤ ε) → K.Lo 0 ε → Ev (P ε)) :
    ∃ ε : ℋ ℝ, ¬ K.Lo 0 ε ∧ Ev (P ε) := by
  by_contra! hall
  -- Underspill on inverse budgets.
  obtain ⟨x, hx, hx'⟩ := Gauge.Dom.underspill (G := K.g) (p := fun x => ¬ P x⁻¹) (by
    intro x large ge
    exact Ev.not_iff.mpr (hall _ (by dominance only [large, ge])))
  obtain ⟨ge, bad⟩ := Ev.and_iff.mp hx'
  exact Ev.not_iff.mp bad (h x⁻¹ (by dominance only [ge]) (by dominance only [ge, hx]))

section

variable {δ : ℋ ℝ} {α : Type*} [SeminormedAddCommGroup α] {w : ℋ α} {S : ℋ (Set α)}

lemma small_le (hn : Ev (0 ≤ δ)) (hl : K.Lo 0 δ) (hw : ¬ K.Lo 0 w) :
    Ev (‖w‖ ≤ δ) := by dominance

lemma small_ev (hn : Ev (0 ≤ δ)) (hl : K.Lo 0 δ)
    {v : ℋ ℝ} (hv : ¬ K.Lo 0 v) : Ev (v ≤ δ) := by
  evt [small_le hn hl hv] with h
  exact (le_abs_self _).trans h

private lemma smallWitness (hd : ¬ K.Lo 0 δ) (hw : Ev (∃ p ∈ S, dist w p ≤ δ)) :
    ∃ p : ℋ α, Ev (p ∈ S) ∧ ¬ K.Lo 0 (w - p) := by
  rw [Ev.exists_iff] at hw
  obtain ⟨p, hp⟩ := hw
  refine ⟨p, hp.mono And.left, small hd ?_⟩
  evt [hp]
  rw [← dist_eq_norm]
  exact hp.2

private lemma witness_le (hn : Ev (0 ≤ δ)) (hl : K.Lo 0 δ)
    (hw : ∃ p : ℋ α, Ev (p ∈ S) ∧ ¬ K.Lo 0 (w - p)) :
    Ev (∃ p ∈ S, dist w p ≤ δ) := by
  obtain ⟨p, hp, hd⟩ := hw
  evt [hp, small_le hn hl hd] with hp hd
  exact ⟨p, hp, (dist_eq_norm ..).le.trans hd⟩

end

lemma pglide_iff : PGlide s x y ↔
    Ev x.ok ∧ Ev y.ok ∧
    ¬ K.Lo 0 (min 0 (y.t - x.t)) ∧ Ev (y.t - x.t ≤ 1) ∧
    ¬ K.Lo 0 ((flow s.g y.t x).gap y) ∧
    ∀ u : ℋ ℝ, Ev (u ∈ Set.uIcc x.t y.t) →
      ∃ p : ℋ (X 4), Ev (p ∈ s.zone) ∧ ¬ K.Lo 0 ((flow s.g u x).pt - p) := by
  constructor
  · intro h
    refine ⟨h.left, h.right, h.forward, ?_⟩
    obtain ⟨_, hd, h⟩ := h
    refine ⟨h.mono Glide.short, smallGap hd (h.mono Glide.gap), ?_⟩
    intro u hu
    apply smallWitness hd
    evt [h, hu]
    exact h.stays u hu
  · rintro ⟨hx, hy, ht, hs, hg, h⟩
    apply tighten (fun e => Glide s e x y)
    intro δ hn hl
    have hs' : Ev (∀ u ∈ uIcc x.t y.t, ∃ p ∈ s.zone, dist (flow s.g u x).pt p ≤ δ) := by
      rw [Ev.forall_iff]
      intro u
      exact Ev.imp_iff.mpr (fun hu => witness_le hn hl (h u hu))
    evt [hx, hy, hs, hs', small_le hn hl ht, small_ev hn hl hg] with hx hy hs hs' ht hg
    exact ⟨hx, hy, by price only [ht], hs, hg, hs'⟩

lemma pturn_iff : PTurn s b x y ↔
    Ev x.ok ∧ Ev y.ok ∧ Ev (b ∈ s.bends) ∧
    ¬ K.Lo 0 (x.pt - b.pt) ∧
    ¬ K.Lo 0 (y.pt - b.pt) ∧
    (∃ p : ℋ (X 3), Ev (p ∈ b.fan) ∧ ¬ K.Lo 0 (x.dir - p)) ∧
    (∃ p : ℋ (X 3), Ev (p ∈ b.fan) ∧ ¬ K.Lo 0 (y.dir - p)) ∧
    ¬ K.Lo 0 (label s b y - label s b x) := by
  constructor
  · intro h
    refine ⟨h.left, h.right, ?_⟩
    obtain ⟨_, hd, h⟩ := h
    exact ⟨h.mono Turn.mem,
      small hd (by simpa only [← dist_eq_norm] using h.mono Turn.left_pt),
      small hd (by simpa only [← dist_eq_norm] using h.mono Turn.right_pt),
      smallWitness hd (h.mono Turn.left_fan), smallWitness hd (h.mono Turn.right_fan),
      small hd (h.mono Turn.label)⟩
  · rintro ⟨hx, hy, hb, hl, hr, hu, hv, he⟩
    apply tighten (fun e => Turn s e b x y)
    intro _ hn hm
    evt [hx, hy, hb, small_le hn hm hl, small_le hn hm hr,
         witness_le hn hm hu, witness_le hn hm hv, small_le hn hm he]
         with hx hy hb hl hr hu hv he
    exact ⟨hx, hy, hb, (dist_eq_norm ..).le.trans hl, (dist_eq_norm ..).le.trans hr, hu, hv, he⟩

lemma PTurn.mem (h : PTurn s b x y) : Ev (b ∈ s.bends) :=
  (pturn_iff.mp h).2.2.1

lemma PTurn.left_pt (h : PTurn s b x y) : ¬ K.Lo 0 (x.pt - b.pt) :=
  (pturn_iff.mp h).2.2.2.1

lemma PTurn.right_pt (h : PTurn s b x y) : ¬ K.Lo 0 (y.pt - b.pt) :=
  (pturn_iff.mp h).2.2.2.2.1

lemma PTurn.left_fan (h : PTurn s b x y) :
    ∃ p : ℋ (X 3), Ev (p ∈ b.fan) ∧ ¬ K.Lo 0 (x.dir - p) :=
  (pturn_iff.mp h).2.2.2.2.2.1

lemma PTurn.right_fan (h : PTurn s b x y) :
    ∃ p : ℋ (X 3), Ev (p ∈ b.fan) ∧ ¬ K.Lo 0 (y.dir - p) :=
  (pturn_iff.mp h).2.2.2.2.2.2.1

lemma PTurn.label (h : PTurn s b x y) :
    ¬ K.Lo 0 (label s b y - label s b x) :=
  (pturn_iff.mp h).2.2.2.2.2.2.2

lemma close_symm {α : Type*} [SeminormedAddCommGroup α] {v w : ℋ α} (h : ¬ K.Lo 0 (v - w)) :
    ¬ K.Lo 0 (w - v) := by
  have e : Ev (w - v = -(v - w)) := by evt []; rw [neg_sub]
  evrw [e]; dominance only [h]

lemma close_trans {α : Type*} [SeminormedAddCommGroup α] {u v w : ℋ α}
    (h : ¬ K.Lo 0 (u - v)) (h' : ¬ K.Lo 0 (v - w)) : ¬ K.Lo 0 (u - w) := by
  have e : Ev (u - w = (u - v) + (v - w)) := by evt []; rw [sub_add_sub_cancel]
  evrw [e]; dominance only [h, h']

lemma PTurn.symm (h : PTurn s b x y) : PTurn s b y x :=
  pturn_iff.mpr ⟨h.right, h.left, h.mem, h.right_pt, h.left_pt,
    h.right_fan, h.left_fan, close_symm h.label⟩

lemma PTurn.trans (h : PTurn s b x y) (h' : PTurn s b y z) : PTurn s b x z :=
  pturn_iff.mpr ⟨h.left, h'.right, h.mem, h.left_pt, h'.right_pt,
    h.left_fan, h'.right_fan, close_trans h'.label h.label⟩

/-! ### Chaining -/

lemma PFree.refl (hx : Ev x.ok) : PFree s x x :=
  ⟨0, by dominance only, hx.mono Free.refl⟩

lemma PFree.trans (h : PFree s x y) (h' : PFree s y z) : PFree s x z := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨δ, hd, h'⟩ := h'
  exact ⟨ε + δ, by dominance only [he, hd], by evt [h, h']; exact h.trans h'⟩

lemma PReach.refl (hx : Ev x.ok) : PReach s x x :=
  ⟨0, by dominance only, hx.mono Reach.refl⟩

lemma PReach.trans (h : PReach s x y) (h' : PReach s y z) : PReach s x z := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨δ, hd, h'⟩ := h'
  exact ⟨ε + δ, by dominance only [he, hd], by evt [h, h']; exact h.trans h'⟩

lemma PReach.chain {i j : ℋ ℕ} (f : ℋ (ℕ → Node)) (hij : Ev (i ≤ j))
    (hi : Ev (f i).ok)
    (hlen : K.Bd 0 (Nat.cast (R := ℝ) (j - i)))
    (h : ∀ k : ℋ ℕ, Ev (i ≤ k ∧ k < j) → PReach s (f k) (f (k + 1))) :
    PReach s (f i) (f j) := by
  -- Uniform cost over all links.
  obtain ⟨e, he, hr⟩ := tighten (fun e =>
    ∀ k, i ≤ k ∧ k < j → Reach s e (f k) (f (k + 1))) (by
      intro δ hn hl
      simp only [Ev.forall_iff, Ev.imp_iff]
      intro k hk
      obtain ⟨e, he, hr⟩ := h k hk
      evt [hr, small_ev hn hl he] with hr le
      exact hr.mono le)
  refine ⟨↑(j - i) * e, by dominance only [he, hlen], ?_⟩
  evt [hij, hi, hr]
  suffices ∀ k, i ≤ k → k ≤ j → Reach s (↑(k - i) * e) (f i) (f k) from this _ hij le_rfl
  intro k hik hkj
  induction k, hik using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, Nat.cast_zero, zero_mul]
    exact .refl hi
  | succ k hik ih =>
    rw [Nat.succ_sub hik, Nat.cast_succ, add_mul, one_mul]
    exact (ih (Nat.le_of_succ_le hkj)).trans (hr k ⟨hik, hkj⟩)

/-! ### Splitting -/

lemma PTurn.noop (h : PTurn s b x y) : PTurn s b y y := by
  obtain ⟨_, he, h⟩ := h
  exact ⟨_, he, h.mono Turn.noop⟩

lemma PReach.first (h : PReach s x y) :
    PFree s x y ∨ ∃ (u v : ℋ Node) (b : ℋ Bend),
      PFree s x u ∧ PTurn s b u v ∧ PReach s v y := by
  obtain ⟨_, he, h⟩ := h
  rcases Ev.or_iff.mp (h.mono Reach.first) with h | h
  · exact .inl ⟨_, he, h⟩
  · simp only [Ev.exists_iff, Ev.and_iff] at h
    obtain ⟨u, v, b, H, T, G⟩ := h
    exact .inr ⟨u, v, b, ⟨_, he, H⟩, ⟨_, he, T⟩, ⟨_, he, G⟩⟩

lemma PReach.last (h : PReach s x y) :
    PFree s x y ∨ ∃ (u v : ℋ Node) (b : ℋ Bend),
      PReach s x u ∧ PTurn s b u v ∧ PFree s v y := by
  obtain ⟨_, he, h⟩ := h
  rcases Ev.or_iff.mp (h.mono Reach.last) with h | h
  · exact .inl ⟨_, he, h⟩
  · simp only [Ev.exists_iff, Ev.and_iff] at h
    obtain ⟨u, v, b, H, T, G⟩ := h
    exact .inr ⟨u, v, b, ⟨_, he, H⟩, ⟨_, he, T⟩, ⟨_, he, G⟩⟩

/-- Isolate first and last turn (possibly copies via an idle Turn
if they coincide). -/
lemma PReach.split (h : PReach s x y) :
    PFree s x y ∨
    ∃ (u v w z : ℋ Node) (b b' : ℋ Bend),
      PFree s x u ∧ PTurn s b u v ∧ PReach s v w ∧ PTurn s b' w z ∧ PFree s z y := by
  rcases h.first with h | ⟨u, v, b, hu, t, hv⟩
  · exact .inl h
  right
  rcases hv.last with h | ⟨w, z, b', h, t', h'⟩
  · exact ⟨u, v, v, v, b, b, hu, t, .refl t.right, t.noop, h⟩
  · exact ⟨_, _, _, _, _, _, hu, t, h, t', h'⟩

lemma PReach.free (h : PReach s x y) (hn : Ev (s.bends = ∅)) : PFree s x y := by
  rcases h.first with h | ⟨_, _, _, _, t, _⟩
  · exact h
  exfalso
  apply Ev.const_iff.mp
  evt [t.mem, hn] with hm hn
  rw [hn] at hm
  exact hm

/-! ### Free shadowing, scaling -/

lemma PFree.mono_zone (h : PFree s x y) {D : ℋ (Set (X 4))} (hD : Ev (s.zone ⊆ D)) :
    PFree ⟨s.g, D, s.bends⟩ x y := by
  obtain ⟨_, he, h⟩ := h
  exact ⟨_, he, by evt [h, hD]; exact h.mono_zone hD⟩

/-- Uniform regularity, used to shadow free broken paths. -/
def Regular (s : ℋ Scene) : Prop :=
  ∃ C : ℝ, Ev (Ray.Regular s.g C)

lemma PFree.dil (h : PFree s x y) (hs : Regular s) {k : ℋ ℝ} (hk : Ev (0 < k)) :
    PFree s (x.dil k) (y.dil k) := by
  obtain ⟨_, he, h⟩ := h
  obtain ⟨_, hs⟩ := hs
  exact ⟨_, he, by evt [h, hs, hk]; exact h.dil hs hk⟩

lemma PTurn.dil (h : PTurn s b x y) {k : ℋ ℝ} (hk : Ev (0 < k)) :
    PTurn s b (x.dil k) (y.dil k) := by
  obtain ⟨_, he, h⟩ := h
  exact ⟨_, he, by evt [h, hk]; exact h.dil hk⟩

lemma PReach.dil (h : PReach s x y) (hs : Regular s) {k : ℋ ℝ} (hk : Ev (0 < k)) :
    PReach s (x.dil k) (y.dil k) := by
  obtain ⟨_, he, h⟩ := h
  obtain ⟨_, hs⟩ := hs
  exact ⟨_, he, by evt [h, hs, hk]; exact h.dil hs hk⟩

/-- Cut even at an exact intermediate time. -/
lemma PFree.split (h : PFree s x y) (hs : Regular s)
    {t : ℋ ℝ} (ht : Ev (t ∈ Set.uIcc x.t y.t)) :
    ∃ z : ℋ Node, Ev (z.t = t) ∧ PFree s x z ∧ PFree s z y := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨_, hs⟩ := hs
  have : Ev (∃ z, z.t = t ∧ Free s ε x z ∧ Free s ε z y) := by
    evt [h, hs, ht]
    exact h.cut hs ht
  simp only [Ev.exists_iff, Ev.and_iff] at this
  obtain ⟨z, hz, h₁, h₂⟩ := this
  exact ⟨z, hz, ⟨ε, he, h₁⟩, ⟨ε, he, h₂⟩⟩

lemma PFree.compare (h : PFree s x y) (hs : Regular s)
    (hd : K.Mag 0 (exp (y.t - x.t))) {t : ℋ ℝ} (ht : K.Mag 0 (exp (t - x.t))) :
    PJump (flow s.g t x) (flow s.g t y) := by
  obtain ⟨C, hs⟩ := hs
  refine pjump_iff.mpr
    ⟨by evt [hs, h.left] with hs hx; exact flow_ok hs hx,
      by evt [hs, h.right] with hs hy; exact flow_ok hs hy, ?_⟩
  obtain ⟨A, hA, bound⟩ := free_compare C
  obtain ⟨ε, he, h⟩ := h
  let r : ℋ ℝ := |t - x.t| + (y.t - x.t) + 2 * ε
  have hr : K.Mag 0 (exp (A * r)) := by
    have h₂ : K.Mag 0 (exp (2 * ε)) := K.mag_exp_zero (by dominance only [he])
    simpa only [abs_zero, add_zero, mul_zero] using
      (((ht.exp_abs.exp_add hd).exp_add h₂).exp_mul A)
  have hb : ¬ K.Lo 0 (A * exp (A * r) * ε) := by dominance only [he, hr]
  apply smallGap hb
  evt [h, hs]
  exact bound hs h le_rfl

lemma PFree.shadow (h : PFree s x y) (hs : Regular s) (ht : K.Mag 0 (exp (y.t - x.t))) :
    PJump (flow s.g y.t x) y := by
  simpa only [flow_refl] using h.compare hs ht ht

lemma PFree.shadow_back (h : PFree s x y) (hs : Regular s) (ht : K.Mag 0 (exp (y.t - x.t))) :
    PJump (flow s.g x.t y) x := by
  have hx : K.Mag 0 (exp (x.t - x.t)) := by
    simp only [sub_self, Real.exp_zero]
    dominance only
  simpa only [flow_refl] using (h.compare hs ht hx).symm

lemma PJump.pt (h : PJump x y) : ¬ K.Lo 0 (x.pt - y.pt) :=
  small h.gap (by evt []; rw [← dist_eq_norm]; exact dist_pt_le_gap)

lemma PJump.dir (h : PJump x y) : ¬ K.Lo 0 (x.dir - y.dir) :=
  small h.gap (by evt []; rw [← dist_eq_norm]; exact dist_dir_le_gap)

lemma PJump.lf (h : PJump x y) : ¬ K.Lo 0 (x.lf - y.lf) :=
  small h.gap (.all abs_lf_le_gap)

lemma PJump.time (h : PJump x y) : ¬ K.Lo 0 (x.t - y.t) :=
  small h.gap (.all abs_time_le_gap)

lemma PFree.zone (h : PFree s x y) :
    PJump x y ∨
      (∃ p : ℋ (X 4), Ev (p ∈ s.zone) ∧ ¬ K.Lo 0 (x.pt - p)) ∧
      (∃ p : ℋ (X 4), Ev (p ∈ s.zone) ∧ ¬ K.Lo 0 (y.pt - p)) := by
  obtain ⟨ε, he, h⟩ := h
  rcases Ev.or_iff.mp (h.mono Free.zone) with h | h
  · exact .inl ⟨_, he, h⟩
  · have h₂ : ¬ K.Lo 0 (2 * ε) := by dominance only [he]
    exact .inr ⟨smallWitness h₂ (h.mono And.left), smallWitness h₂ (h.mono And.right)⟩

lemma PFree.zone_cut (hx : PFree s x z) (hy : PFree s z y) (hd : K.Lo 0 (y.t - x.t)) :
    ∃ p : ℋ (X 4), Ev (p ∈ s.zone) ∧ ¬ K.Lo 0 (z.pt - p) := by
  rcases hx.zone with hx | h
  · rcases hy.zone with hy | h
    · exact ((hx.trans hy).symm.time hd).elim
    · exact h.1
  · exact h.2

lemma PFree.stays (h : PFree s x y) (hs : Regular s) (hd : K.Lo 0 (y.t - x.t))
    {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc x.t y.t)) (hsht : K.Mag 0 (exp (t - x.t))) :
    ∃ p : ℋ (X 4), Ev (p ∈ s.zone) ∧ ¬ K.Lo 0 ((flow s.g t x).pt - p) := by
  obtain ⟨z, hz, hx, hy⟩ := h.split hs (ht.mono fun h => Icc_subset_uIcc h)
  obtain ⟨p, hp, hzp⟩ := hx.zone_cut hy hd
  evrw [← hz] at hsht
  refine ⟨p, hp, ?_⟩
  evrw [← hz]
  exact close_trans (hx.shadow hs hsht).pt hzp

lemma PFree.stays_back (h : PFree s x y) (hs : Regular s) (hd : K.Lo 0 (y.t - x.t))
    {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc x.t y.t)) (hsht : K.Mag 0 (exp (y.t - t))) :
    ∃ p : ℋ (X 4), Ev (p ∈ s.zone) ∧ ¬ K.Lo 0 ((flow s.g t y).pt - p) := by
  obtain ⟨z, hz, hx, hy⟩ := h.split hs (ht.mono fun h => Icc_subset_uIcc h)
  obtain ⟨p, hp, hzp⟩ := hx.zone_cut hy hd
  evrw [← hz] at hsht
  refine ⟨p, hp, ?_⟩
  evrw [← hz]
  exact close_trans (hy.shadow_back hs hsht).pt hzp

/-! ### Short free paths -/

lemma gap_short (reg : Regular s) {E : ℋ ℝ}
    (h : Ev (Free s E x y)) (small : ¬ K.Lo 0 E)
    (short : ordinary.Dom (y.t - x.t) 1) :
    ordinary.Dom (x.gap y) (|y.t - x.t| + E) := by
  obtain ⟨C, r⟩ := reg
  obtain ⟨A, ap, m⟩ := free_compare C
  obtain ⟨B, bp, w⟩ := flow_bound C
  obtain ⟨M, bd⟩ := short
  have se : Ev (E ≤ 1) := by dominance only [small]
  refine ⟨A * exp (A * (2 * M + 2)) + B, ?_⟩
  evt [r, h, bd, se] with r h b e
  have ww := w r h.left y.t
  have mm := m (R := 2 * M + 2) (t := y.t) r h (by price only [b, e])
  rw [flow_refl] at mm
  rw [Real.norm_of_nonneg Node.gap_nonneg]
  apply (x.gap_triangle _ _).trans
  apply (add_le_add ww mm).trans
  price only [ap, bp, h.nonneg, Real.exp_pos (A * (2 * M + 2))]

lemma PFree.finite_freq (h : PFree s x y) (reg : Regular s)
    (short : ordinary.Dom (y.t - x.t) 1) :
    ordinary.Dom (y.lf - x.lf) 1 := by
  obtain ⟨E, e, r⟩ := h
  have d : Ev (|y.lf - x.lf| ≤ x.gap y) := Ev.all ((abs_sub_comm ..).le.trans Node.abs_lf_le_gap)
  dominance only [gap_short reg r e short, short, e, d]

lemma PFree.stationary (h : PFree s x y) (reg : Regular s)
    (t : ¬ K.Lo 0 (y.t - x.t)) : PJump x y := by
  refine pjump_iff.mpr ⟨h.left, h.right, ?_⟩
  obtain ⟨E, e, r⟩ := h
  dominance only [Scan.gap_short reg r e (by dominance only [t]), t, e]

/-- A jump after matching the frequency. -/
lemma match_jump (ox : Ev x.ok) (oy : Ev y.ok) (pt : ¬ K.Lo 0 (x.pt - y.pt))
    (dir : ¬ K.Lo 0 (x.dir - y.dir)) :
    ∃ s : ℋ ℝ, Ev (0 < s) ∧ PJump (x.dil s) y := by
  let s : ℋ ℝ := y.freq / x.freq
  have p : Ev (0 < s) := (ox.and oy).mono fun ⟨hx, hy⟩ => div_pos hy.pos hx.pos
  refine ⟨s, p, pjump_iff.mpr ⟨(ox.and p).mono fun ⟨h, p⟩ => Node.ok_dil h p, oy, ?_⟩⟩
  have e : Ev ((x.dil s).gap y = max (dist x.pt y.pt) (dist x.dir y.dir)) := by
    evt [ox, p] with h p
    rw [Node.gap_max, x.dir_dil p, Node.lf, x.freq_dil p]
    rw [show s * x.freq = y.freq from div_mul_cancel₀ _ h.pos.ne']
    rw [Node.lf, sub_self, abs_zero, max_eq_left dist_nonneg]
    rfl
  simp only [dist_eq_norm] at e
  dominance only [e, pt, dir]

/-! ### Long paths from windows -/

/-- Subpower partition of a time interval into non-long steps. -/
lemma grid {a b d : ℋ ℝ}
    (hab : Ev (a ≤ b)) (hb : K.Bd 0 (b - a))
    (hd : Ev (0 < d)) (hl : K.Lo 0 d) :
    ∃ (n : ℋ ℕ) (t : ℋ (ℕ → ℝ)), K.Bd 0 (Nat.cast (R := ℝ) n) ∧
      Ev (t 0 = a) ∧ Ev (t n = b) ∧
      Ev (∀ i, a ≤ t i ∧ t i ≤ t (i + 1) ∧ t (i + 1) ≤ b ∧ t (i + 1) - t i ≤ d) := by
  refine ⟨⌈(b - a) / d⌉₊, fun i => min (a + i * d) b, ?_, ?_, ?_, ?_⟩
  · have hi : Ev (|↑⌈(b - a) / d⌉₊| ≤ |(b - a) / d| + (1 : ℝ)) := by evt []; price only
    dominance only [hi, hb, hl]
  · evt [hab]
    price only [hab]
  · evt [hab, hd]
    have h := (div_le_iff₀ hd).mp (Nat.le_ceil ((b - a) / d))
    exact min_eq_right ((sub_le_iff_le_add'.mp h))
  · evt [hab, hd]
    intro i
    price only [hab, hd]

end Scan

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
