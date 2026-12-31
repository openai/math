module

public import OAI.NumberTheory.Langlands.Replay
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Slot lower order and thin comparison

Slot gap readings (divided by scale) have a positive linear combination
lower bound by an endpoint reading on the orbit. More generally we can
rotate all centers together. Also allow signed terms if the corresponding
slot thicknesses tend to zero *after* the data.

These support-function statements give the thin closed convex hull
comparison needed in the mesh argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Cloud Wires Filter
open scoped Topology

variable [Serre.Available.{0}] [Brew]
variable {I J L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I} {W : UFrame J}
variable {P : Pod B D}

/-- Thickness tends to 0 after U: smaller than every positive threshold
pulled back along r. -/
def Shot.Thin {K} (s : Shot S a W K) (r : W.Reindex U) : Prop :=
  ∀ δ : I → ℝ, (∀ i, 0 < δ i) → ∀ᶠ j in W.f, s.t j < δ (r j)

/-- Rotation of endpoint families. -/
def Band.rotate (a : Band D) (z : a.Ends J) (g : J → D.Spin) : a.Ends J :=
  fun j => ⟨D.rot (g j) (z j), by rw [D.rot_val]; exact (z j).2⟩

namespace Witness

def avg (w : Witness P) (k : ℕ) (z : D.Pt) : ℝ :=
  w.offset + D.mean k (fun y => B.W.crk w.d (w.f y)) z

omit [Serre.Available.{0}] [Brew] in
lemma sum_read (w : Witness P) (k : ℕ) (z : D.Pt) :
    ∑ g ∈ D.patch k, w.read (D.rot g z) = (D.patch k).card * w.avg k z := by
  have hp : 0 < (D.patch k).card := Finset.card_pos.mpr ⟨_, D.one_mem k⟩
  simp only [read, avg, DiskChart.mean, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne' : ((D.patch k).card : ℝ) ≠ 0)]

variable [B.Central] (h : S.Valid P)
include h

lemma avg_le_slot (w : Witness P) {k} (hk : P.At k w.f) (z : a.End)
    {t} (ht : 0 < t) : w.avg k z ≤ w.slot S a.c z t :=
  add_le_add le_rfl <| (le_div_iff₀' ht).mpr (h.lower a.pos z.2.1 ht _ hk)

lemma eventually_thin (w : Witness P) (a : Band D) {k} (hk : P.At k w.f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z : a.End, |w.slot S a.c z t - w.avg k z| < ε := by
  filter_upwards [self_mem_nhdsWithin, h.limit_eval a.pos a.C w.d hk (half_pos he)]
    with t ht hh
  intro z
  change 0 < t at ht
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [slot, avg, add_sub_add_left_eq_sub, div_sub' ht.ne', abs_div,
    abs_of_pos ht, div_le_iff₀ ht]
  exact hh z z.2.1 z.2.2

lemma thin_sub_tendsto (r : W.Reindex U) {K} (s : Shot S a W K)
    (ht : s.Thin r) (w : I → Witness P) (k : I → ℕ)
    (hw : ∀ i, P.At (k i) (w i).f) :
    Tendsto (fun j => (w (r j)).slot S a.c (s.z j) (s.t j) -
      (w (r j)).avg (k (r j)) (s.z j)) W.f (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  choose δ hd hδ using fun i =>
    mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_thin h (w i) a (hw i) he)
  filter_upwards [ht δ hd] with j hj
  rw [Real.dist_eq, sub_zero]
  exact hδ (r j) ⟨s.tpos _,hj⟩ (s.z j)

end Witness

omit [Serre.Available.{0}] [Brew] in
private lemma exists_spin {N : Type*} [Fintype N] (k : ℕ)
    (w : N → Witness P) (z : N → D.Pt) (c : N → ℝ) :
    ∃ g : D.Spin, ∑ n, c n * (w n).read (D.rot g (z n)) ≤
      ∑ n, c n * (w n).avg k (z n) := by
  have eq : (∑ g ∈ D.patch k, ∑ n, c n * (w n).read (D.rot g (z n))) =
      ∑ _g ∈ D.patch k, ∑ n, c n * (w n).avg k (z n) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum, Witness.sum_read, mul_left_comm]
  obtain ⟨g, -, hg⟩ := Finset.exists_le_of_sum_le ⟨_,D.one_mem k⟩ eq.le
  exact ⟨g,hg⟩

namespace Slide

variable [Blend] [ExtensionKit.{0,0}] [B.Central] [U.CI] [W.CI] {Lid : Slide S a}

private lemma majorize {t : (Lid.rig U).actor.Test} {w : I → Witness P}
    (hc : Lid.Certifies t w) (h : Lid.Valid P)
    (k : I → ℕ) (hk : ∀ i, P.At (k i) (w i).f)
    (r : W.Reindex U) {K} (s : Shot S a W K)
    (c : ℝ) (cond : 0 ≤ c ∨ s.Thin r) :
    ∃ f : J → ℝ, (∀ j, c * (w (r j)).avg (k (r j)) (s.z j) ≤ f j) ∧
      Tendsto f W.f
        (𝓝 (c * (((t.map (Lid.incl r)).sp ((Lid.rig W).slot s)).gap / s.scale))) := by
  rcases cond with hpos | ht
  · refine ⟨_, ?_, (hc.slot r s).const_mul c⟩
    intro j
    exact mul_le_mul_of_nonneg_left
      (Witness.avg_le_slot h.slots _ (hk (r j)) _ (s.tpos j)) hpos
  · refine ⟨_, fun _ => le_rfl, ?_⟩
    simpa only [sub_zero, sub_sub_cancel] using ((hc.slot r s).sub
      (Witness.thin_sub_tendsto h.slots r s ht w k hk)).const_mul c

namespace Valid

variable (h : Lid.Valid P) (r : W.Reindex U)
variable {N : Type*} [Fintype N]
include h

lemma slot_order (t : N → (Lid.rig U).actor.Test) (c : N → ℝ)
    {K : N → J → (V.brew fun _ => B).N}
    (s : ∀ n, Shot S a W (K n)) (cond : ∀ n, 0 ≤ c n ∨ (s n).Thin r) :
    ∃ g : J → D.Spin,
      ∑ n, c n * (((t n).map (Lid.incl r)).sp ((Lid.rig W).ep (a.rotate (s n).z g))).gap ≤
      ∑ n, c n * ((((t n).map (Lid.incl r)).sp ((Lid.rig W).slot (s n))).gap / (s n).scale) := by
  choose w hw using fun n => h.cert U (t n)
  choose l hl using fun n i => (w n i).poly
  let k (i : I) := Finset.univ.sup fun n => l n i
  have hk (n : N) (i : I) : P.At (k i) (w n i).f :=
    (hl n i).mono (Finset.le_sup (f := fun n => l n i) (Finset.mem_univ n))
  choose f hf ht using fun n => majorize (hw n) h k (hk n) r (s n) (c n) (cond n)
  choose g hg using fun j => exists_spin (k (r j)) (fun n => w n (r j))
    (fun n => (s n).z j) c
  refine ⟨g, le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ (fun n _ => ((hw n).ep r (a.rotate (s n).z g)).const_mul (c n)))
    (tendsto_finsetSum _ (fun n _ => ht n)) ?_⟩
  exact fun j => (hg j).trans (Finset.sum_le_sum fun n _ => hf n j)

/-- Compare back to original endpoints. -/
lemma slot_compare (t : N → (Lid.rig U).actor.Test) (c : N → ℝ)
    {K} (s : Shot S a W K) (cond : ∀ n, 0 ≤ c n ∨ s.Thin r) :
    ∃ z : a.Ends I,
      ∑ n, c n * ((t n).sp ((Lid.rig U).ep z)).gap ≤
      ∑ n, c n * ((((t n).map (Lid.incl r)).sp ((Lid.rig W).slot s)).gap / s.scale) := by
  obtain ⟨g,hg⟩ := h.slot_order r t c (K := fun _ => K) (fun _ => s) cond
  obtain ⟨z,hz⟩ := h.replay t r (a.rotate s.z g)
  simp_rw [hz] at hg
  exact ⟨z,hg⟩

lemma one_compare (t : (Lid.rig U).actor.Test) {K} (s : Shot S a U K) :
    ∃ z : a.Ends I, (t.sp ((Lid.rig U).ep z)).gap ≤
      (t.sp ((Lid.rig U).slot s)).gap / s.scale := by
  obtain ⟨z,hz⟩ := h.slot_compare (.id U) (fun _ : Unit => t) (fun _ => 1)
    (s.reindex (.id U)) (fun _ => Or.inl zero_le_one)
  simp_rw [(h.reindex (.id U)).gap_slot] at hz
  exact ⟨z, by simpa [Shot.reindex] using hz⟩

end Valid
end Slide
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
