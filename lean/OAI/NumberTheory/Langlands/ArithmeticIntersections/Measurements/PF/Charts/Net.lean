module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source

/-!
# Lower semicontinuity by local minorization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

open Analysis.Langlands

open Filter Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {N L : Type} [Finite L] {X : Roster B N} {p : Nat.Primes}

/-- Probe varying over the price world. -/
abbrev Cloud (X : Roster B N) (p : Nat.Primes) (L : Type) [Finite L] :=
  ∀ i : X.world p, Probe (X.localD p i).data L

abbrev Slip (B : Base) [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    (p : Nat.Primes) (N L : Type) :=
  Trial (C := (B.prime p).L) (RayStar N) Bundle.BoundedSlopes L

abbrev issue (X : Roster B N) (u : Slip B p N L) : Cloud X p L :=
  fun i => (X.localD p i).ofTrial u

/-- At each point, supremum of (shifted) trial probes that minorize on a neighborhood. -/
def Net (x : Cloud X p L) : Prop :=
  ∀ i, x i ≤ ⨆ u, ⨆ r : ℝ, ⨆ (_ : ∀ᶠ j in 𝓝 i, (issue X u j).shift r ≤ x j),
    (issue X u i).shift r

variable {x y : Cloud X p L}

theorem net_issue (X : Roster B N) (u : Slip B p N L) : Net (issue X u) := by
  intro i
  refine le_iSup_of_le u (le_iSup₂_of_le 0 (Eventually.of_forall ?_) ?_)
  · simp
  · simp

set_option backward.isDefEq.respectTransparency.types false in
theorem Net.mul (hx : Net x) (hy : Net y) : Net (fun i => x i * y i) := by
  intro i
  refine le_trans (mul_le_mul' (hx i) (hy i)) ?_
  simp_rw [Probe.iSup_mul, Probe.mul_iSup]
  refine iSup_le fun u => iSup₂_le fun a ha => iSup_le fun v => iSup₂_le fun b hb => ?_
  have eq (j) : (issue X (u.mul v) j).shift ↑(b+a) =
      (issue X u j).shift a * (issue X v j).shift b := by
    rw [Probe.shift_mul, Probe.mul_shift, Probe.shift_shift]
    simp only [EReal.coe_add,issue,Scene.ofTrial_mul]
  refine le_iSup_of_le (u.mul v) (le_iSup₂_of_le (b+a) ?_ (eq i).ge)
  filter_upwards [ha,hb] with j ha hb
  rw [eq]
  exact mul_le_mul' ha hb

set_option backward.isDefEq.respectTransparency.types false in
theorem Net.vert (hx : Net x) (t : ℝ) : Net (fun i => (X.localD p i).vert t (x i)) := by
  intro i
  refine le_trans ((X.localD p i).vert_mono t (hx i)) ?_
  simp_rw [Scene.vert_iSup]
  refine iSup_le fun u => iSup₂_le fun a ha => ?_
  refine le_iSup_of_le (u.vert t) (le_iSup₂_of_le a ?_ ?_)
  · filter_upwards [ha] with j hj
    simpa only [Scene.vert_shift, issue, Scene.vert_ofTrial] using (X.localD p j).vert_mono t hj
  · rw [Scene.vert_shift]
    simp only [issue, Scene.vert_ofTrial, le_rfl]

variable {M : Type} [Finite M]

set_option backward.isDefEq.respectTransparency.types false in
theorem Net.pull (hx : Net x) (f : M → L) : Net (fun i => (x i).pull f) := by
  intro i
  refine le_trans (Probe.pull_mono f (hx i)) ?_
  simp_rw [Probe.pull_iSup]
  refine iSup_le fun u => iSup₂_le fun a ha => ?_
  refine le_iSup_of_le (u.pull f) (le_iSup₂_of_le a ?_ ?_)
  · filter_upwards [ha] with j hj
    simpa only [Probe.pull_shift, issue, Scene.ofTrial_pull] using Probe.pull_mono f hj
  · rw [Probe.pull_shift]
    simp only [issue, Scene.ofTrial_pull, le_rfl]

theorem Net.shift (hx : Net x) (b : ℝ) : Net (fun i => (x i).shift b) := by
  intro i
  refine le_trans (Probe.shift_mono (hx i) le_rfl) ?_
  simp_rw [Probe.iSup_shift]
  refine iSup_le fun u => iSup₂_le fun a ha => ?_
  refine le_iSup_of_le u (le_iSup₂_of_le (a+b) ?_ ?_)
  · filter_upwards [ha] with j hj
    rw [EReal.coe_add, ← Probe.shift_shift]
    exact Probe.shift_mono hj le_rfl
  · rw [Probe.shift_shift,EReal.coe_add]

private theorem extend (hy : Net y) (i) (h : ∀ᶠ j in 𝓝 i, y j ≤ x j) :
    y i ≤ ⨆ u, ⨆ r : ℝ, ⨆ (_ : ∀ᶠ j in 𝓝 i, (issue X u j).shift r ≤ x j),
      (issue X u i).shift r :=
  (hy i).trans (iSup_mono fun _ => iSup_mono fun _ => iSup_le fun H =>
    le_iSup_of_le ((H.and h).mono fun _ g => g.1.trans g.2) le_rfl)

theorem net_of_local
    (h : ∀ i, ∃ y, Net y ∧ ∀ᶠ j in 𝓝 i, y j = x j) : Net x := by
  intro i
  obtain ⟨y,hy,h⟩ := h i
  exact h.self_of_nhds.ge.trans (extend hy i (h.mono fun _ hj => hj.le))

theorem net_iSup {ι : Sort*} {x : ι → Cloud X p L} (hx : ∀ k, Net (x k)) :
    Net (fun i => ⨆ k, x k i) := fun i =>
  iSup_le fun k => extend (hx k) i (Eventually.of_forall fun _ => le_iSup (fun k => x k _) k)

theorem net_of_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, Net y ∧
      (∀ i, y i ≤ (x i).shift ε) ∧ (∀ i, x i ≤ (y i).shift ε)) : Net x := by
  intro i
  apply Probe.le_of_le_shift
  intro ε hε
  obtain ⟨y,hy,h₁,h₂⟩ := h (ε/2) (by positivity)
  have H := extend (x := x) (hy.shift (-(ε/2))) i <| Eventually.of_forall fun j => by
    rw [Probe.shift_le_iff]
    simpa using h₁ j
  refine (h₂ i).trans (le_trans ?_ (Probe.shift_mono H le_rfl))
  rw [Probe.shift_shift, ← EReal.coe_add, show -(ε/2)+ε=ε/2 by ring]


set_option backward.isDefEq.respectTransparency.types false in
theorem lsc_issue (u : Slip B p N L) :
    LowerSemicontinuous (fun i => (issue X u i).price) := by
  simp_rw [issue, Scene.price_ofTrial]
  exact (X.law.regular (post B p)).lsc u.legal.total

set_option backward.isDefEq.respectTransparency.types false in
theorem bounded_issue (u : Slip B p N L) :
    ∃ r : ℝ, ∀ i, (issue X u i).price ≤ r := by
  obtain ⟨r,h⟩ := (X.law.regular (post B p)).bounded u.legal.total
  refine ⟨r, fun i => ?_⟩
  rw [issue, Scene.price_ofTrial]
  simpa using! wExtend_mono (h i)

theorem Net.lsc (hx : Net x) : LowerSemicontinuous (fun i => (x i).price) := by
  intro i a ha
  have h := ha.trans_le (Probe.price_mono (hx i))
  simp_rw [Probe.price_iSup, Probe.price_shift, lt_iSup_iff] at h
  obtain ⟨u,r,h,hr⟩ := h
  rw [← not_le, ← EReal.le_sub_iff_add_le (by simp) (by simp), not_le] at hr
  filter_upwards [h,lsc_issue (X := X) u i _ hr] with j hj hlt
  refine lt_of_lt_of_le ?_ (Probe.price_mono hj)
  rwa [Probe.price_shift, ← not_le, ← EReal.le_sub_iff_add_le (by simp) (by simp), not_le]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts
