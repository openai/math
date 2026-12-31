module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Profiles
public import OAI.Analysis.Calculus.JetBounds.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
public import OAI.Analysis.Calculus.JetBounds.Interpolation

/-!
# Jets in label and graph coordinates

Estimates in the `DJetAt` norms with the longitudinal weights.

For simple interpolation see `DJetOn.interp`. `DJets` is an aggregate
for simultaneous bounds through a first difference.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer

open Filter Metric
open scoped Topology FastVector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {d : ℝ} {f g : R3 → E} {x : R3} {s : Set R3} {A B : ℝ}

namespace DJetAt

lemma norm_le (h : DJetAt k d f x A) : ‖f x‖ ≤ A := by
  simpa only [map_zero, add_zero] using JetBoundAt.norm_le h

lemma nonneg (h : DJetAt k d f x A) : 0 ≤ A := JetBoundAt.nonneg h

lemma weaken (h : DJetAt k d f x A) (hb : A ≤ B) : DJetAt k d f x B :=
  JetBoundAt.weaken h hb

lemma order (h : DJetAt k d f x A) {j} (hj : j ≤ k) : DJetAt j d f x A :=
  JetBoundAt.order h hj

lemma congr (h : DJetAt k d f x A) (he : g =ᶠ[𝓝 x] f) : DJetAt k d g x A := by
  have cont : Tendsto (fun y => x + vertScale d y) (𝓝 0) (𝓝 x) := by
    simpa only [map_zero, add_zero] using tendsto_const_nhds (x := x) |>.add
      ((vertScale d).continuous.tendsto 0)
  exact JetBoundAt.congr h (he.comp_tendsto cont)

lemma add (hf : DJetAt k d f x A) (hg : DJetAt k d g x B) :
    DJetAt k d (fun y => f y + g y) x (A + B) :=
  JetBoundAt.add hf hg

lemma sub (hf : DJetAt k d f x A) (hg : DJetAt k d g x B) :
    DJetAt k d (fun y => f y - g y) x (A + B) :=
  JetBoundAt.sub hf hg

lemma map (hf : DJetAt k d f x A) (L : E →L[ℝ] F) :
    DJetAt k d (fun y => L (f y)) x (‖L‖ * A) :=
  JetBoundAt.map L hf

lemma const_smul (hf : DJetAt k d f x A) (c : ℝ) :
    DJetAt k d (fun y => c • f y) x (|c| * A) :=
  JetBoundAt.const_smul c hf

lemma neg (hf : DJetAt k d f x A) :
    DJetAt k d (fun y => -f y) x A :=
  JetBoundAt.neg hf

end DJetAt

namespace DJetOn

lemma weaken (h : DJetOn k d f s A) (hb : A ≤ B) : DJetOn k d f s B :=
  fun x hx => (h x hx).weaken hb

lemma subset (h : DJetOn k d f s A) {t} (ht : t ⊆ s) : DJetOn k d f t A :=
  fun x hx => h x (ht hx)

lemma order (h : DJetOn k d f s A) {j} (hj : j ≤ k) : DJetOn j d f s A :=
  fun x hx => (h x hx).order hj

lemma add (hf : DJetOn k d f s A) (hg : DJetOn k d g s B) :
    DJetOn k d (fun y => f y + g y) s (A + B) :=
  fun x hx => (hf x hx).add (hg x hx)

lemma sub (hf : DJetOn k d f s A) (hg : DJetOn k d g s B) :
    DJetOn k d (fun y => f y - g y) s (A + B) :=
  fun x hx => (hf x hx).sub (hg x hx)

lemma map (hf : DJetOn k d f s A) (L : E →L[ℝ] F) :
    DJetOn k d (fun y => L (f y)) s (‖L‖ * A) :=
  fun x hx => (hf x hx).map L

lemma const_smul (hf : DJetOn k d f s A) (c : ℝ) :
    DJetOn k d (fun y => c • f y) s (|c| * A) :=
  fun x hx => (hf x hx).const_smul c

lemma neg (hf : DJetOn k d f s A) :
    DJetOn k d (fun y => -f y) s A :=
  fun x hx => (hf x hx).neg

end DJetOn
end

section
variable {k : ℕ} {d e : ℝ} {f : R3 → E} {x : R3} {s : Set R3} {A : ℝ}

lemma DJetAt.resize (h : DJetAt k d f x A) (he : |e| ≤ d) : DJetAt k e f x A := by
  obtain hd | hd := ((abs_nonneg _).trans he).eq_or_lt
  · subst d
    obtain rfl := abs_nonpos_iff.mp he
    exact h
  have hm : d * (e / d) = e := mul_div_cancel₀ e hd.ne'
  have hL : ‖vertScale (e/d)‖ * 1 ≤ 1 := by
    rw [mul_one]
    refine (norm_vertScale_le _).trans (max_le le_rfl ?_)
    rwa [abs_div, abs_of_pos hd, div_le_one hd]
  have h' : JetBoundAt k 1 1 (fun y => f (x + vertScale d y)) (vertScale (e/d) 0) A := by
    rw [map_zero]
    exact h
  simpa only [vertScale_comp_apply, hm, DJetAt] using h'.precomp _ hL

lemma DJetOn.resize (h : DJetOn k d f s A) (he : |e| ≤ d) : DJetOn k e f s A :=
  fun x hx => (h x hx).resize he

lemma dJetAt_one : DJetAt k 1 f x A ↔ JetBoundAt k 1 1 f x A := by
  simp only [DJetAt, vertScale_one, one_apply_eq_self]
  constructor
  · intro h
    rw [← neg_add_cancel x] at h
    simpa only [add_neg_cancel_left] using h.shift
  · intro h
    exact JetBoundAt.shift (by simpa using h)

lemma dJetOn_one : DJetOn k 1 f s A ↔ JetBoundOn k 1 1 f s A := by
  simp only [DJetOn, JetBoundOn, dJetAt_one]

lemma DJetAt.of_jet (h : JetBoundAt k 1 1 f x A) (hd : |d| ≤ 1) : DJetAt k d f x A :=
  (dJetAt_one.mpr h).resize hd

lemma DJetOn.of_jet (h : JetBoundOn k 1 1 f s A) (hd : |d| ≤ 1) : DJetOn k d f s A :=
  (dJetOn_one.mpr h).resize hd

lemma DJetAt.center {y : R3} (h : DJetAt k d f (x + vertScale d y) A) :
    JetBoundAt k 1 1 (fun z => f (x + vertScale d z)) y A := by
  unfold DJetAt at h
  rw [← neg_add_cancel y] at h
  simpa only [add_assoc, ← map_add, add_neg_cancel_left] using h.shift

lemma DJetAt.smooth (h : DJetAt k d f x A) (hd : d ≠ 0) : ContDiffAt ℝ k f x := by
  have hc : ContDiffAt ℝ k (fun z => vertScale d⁻¹ (z - x)) x :=
    (vertScale d⁻¹).contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
  unfold DJetAt at h
  rw [← map_zero (vertScale d⁻¹), ← sub_self x] at h
  simpa only [Function.comp_def, vertScale_cancel_inv hd, add_sub_cancel]
    using h.smooth.comp x hc

/-- Interpolation cost for buffer 1/10. -/
def dInterpCost (k : ℕ) : ℝ := 10 ^ k * interpCost 1 ^ (2 * k)

lemma one_le_dInterpCost (k : ℕ) : 1 ≤ dInterpCost k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (one_le_interpCost 1))

variable {ε : ℝ}

lemma DJetOn.interp_at (h : DJetOn (2*k) d f s A)
    (hε : ∀ x ∈ s, ‖f x‖ ≤ ε)
    (hx : ∀ y, ‖y‖ ≤ 0.1 → x + vertScale d y ∈ s) :
    DJetAt k d f x (dInterpCost k * Real.sqrt (ε * A)) := by
  have hj : JetBoundOn (2*k) 1 0.1 (fun y => f (x + vertScale d y)) (closedBall 0 0.1) A :=
    fun y hy => ((h _ (hx y (mem_closedBall_zero_iff.mp hy))).center).shrink (by norm_num)
  have := hj.interp_half (by norm_num)
    (fun y hy => hε _ (hx y (mem_closedBall_zero_iff.mp hy)))
  rw [dInterpCost, mul_assoc]
  exact (this.scale (by norm_num)).shrink (by norm_num)

lemma DJetOn.interp {w : R3} {B a : ℝ} (h : DJetOn (2*k) d f (box w B a) A)
    (hd : 0 < d) (hB : d ≤ B)
    (hε : ∀ x ∈ box w B a, ‖f x‖ ≤ ε) :
    DJetOn k d f (box w B (a - 0.1)) (dInterpCost k * Real.sqrt (ε * A)) :=
  fun _ hx => h.interp_at hε fun _ hy => sub_add_cancel a 0.1 ▸ box_add hd hB hx hy

end

/-- Jet controls for two values and a magnified difference. -/
def DJets (k : ℕ) (d a : ℝ) (u : Bool → R3 → E) (S : Set R3) (A : ℝ) : Prop :=
  (∀ b, DJetOn k d (u b) S A) ∧ DJetOn k d (a • (u true - u false)) S A

namespace DJets

variable {k : ℕ} {d a A : ℝ} {u : Bool → R3 → E} {S : Set R3}
variable (h : DJets k d a u S A)

include h

lemma subset {T} (ht : T ⊆ S) : DJets k d a u T A :=
  ⟨fun b => (h.1 b).subset ht, h.2.subset ht⟩

lemma weaken {B} (he : A ≤ B) : DJets k d a u S B :=
  ⟨fun b => (h.1 b).weaken he, h.2.weaken he⟩

lemma order {j} (hj : j ≤ k) : DJets j d a u S A :=
  ⟨fun b => (h.1 b).order hj, h.2.order hj⟩

lemma add {v B} (h' : DJets k d a v S B) : DJets k d a (u + v) S (A + B) := by
  refine ⟨fun b => (h.1 b).add (h'.1 b), ?_⟩
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, smul_add]
  exact h.2.add h'.2

lemma resize {d' : ℝ} (hd : |d'| ≤ d) : DJets k d' a u S A :=
  ⟨fun i => (h.1 i).resize hd, h.2.resize hd⟩

omit h in
lemma smooth (hf : DJets 4 d a u S A) (hd : 0 < d) (i : Bool) {x} (hx : x ∈ S) :
    ContDiffAt ℝ 2 (u i) x :=
  ((hf.1 i x hx).smooth hd.ne').of_le (by decide)

end DJets
end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
