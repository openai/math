module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PolyBudget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris

open Stabilization

/-! # Peeping at the slow fields -/

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow
open Stabilization.Branching Stabilization.Branching.Stab

open SmoothBranching.Ultra Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Soft pair bounds, and appending a hard layer

Before taking the phase integral we work with the same types of estimates
for all the inputs (slots, backgrounds and waves). We compare through the
first two layers with all derivatives. The last layer has only crude
finite regularity bounds; comparison to it is done in values only here.
See also `Fuse`.
-/

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser

local notation "β" => pulse.sub
local notation "poly" => pulse.poly
local notation "a₀" => pulse.a

@[expose] public section Tint

variable {D E F G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Pair (A : Hy ℝ) (f m : Hy (E → F)) (x : Hy E) : Prop where
  lower : AllJetAt β A f x
  error : AllJetAt β (a₀*A) (m - f) x

structure Tint (k : ℕ) (A : Hy ℝ) (f m h : Hy (E → F)) (x : Hy E) :
    Prop extends Pair A f m x where
  higher : JetAt poly k A h x
  fast : ‖h x - m x‖ ≺[poly] A
  smooth : Ev (ContDiffAt ℝ ∞ m x)

variable {A B : Hy ℝ} {f m h f' m' h' : Hy (E → F)} {x : Hy E} {k : ℕ}

namespace Pair

lemma middle (p : Pair A f m x) : AllJetAt β A m x := by
  have le : a₀*A ≲[β] A := by ugrow [pulse.a_sub]
  exact ((p.error.mono le).add p.lower).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))

lemma slow (p : Pair 1 f m x) : ‖m x - f x‖ ≲[β] a₀ := by
  simpa only [mul_one] using! p.error.val

lemma mono (p : Pair A f m x) (hb : A ≲[β] B) : Pair B f m x :=
  ⟨p.lower.mono hb, p.error.mono (.mul .rfl hb)⟩

lemma congr (p : Pair A f m x)
    (hf : Ev (f' =ᶠ[𝓝 x] f)) (hm : Ev (m' =ᶠ[𝓝 x] m)) :
    Pair A f' m' x :=
  ⟨p.lower.congr hf, p.error.congr (by
    filter_upwards [hm, hf] with _ hm hf using hm.sub hf)⟩

lemma diag (hf : AllJetAt β A f x) : Pair A f f x :=
  ⟨hf, .congr .zero (.of_forall (.of_forall fun _ => sub_self _))⟩

lemma prodMk {g n : Hy (E → G)} (p : Pair A f m x) (q : Pair A g n x) :
    Pair A (fun y => (f y, g y)) (fun y => (m y, n y)) x :=
  ⟨p.lower.prodMk q.lower, p.error.prodMk q.error⟩

lemma map (p : Pair A f m x) (L : F →L[ℝ] G) :
    Pair A (fun y => L (f y)) (fun y => L (m y)) x :=
  ⟨p.lower.map L, (p.error.map L).congr (.of_forall (.of_forall fun _ => (map_sub _ _ _).symm))⟩

lemma add (p : Pair A f m x) (q : Pair A f' m' x) : Pair A (f + f') (m + m') x :=
  (p.prodMk q).map (.coprod (.id ℝ F) (.id ℝ F))

lemma clm_apply {L M : Hy (E → F →L[ℝ] G)} (p : Pair A L M x) (q : Pair B f m x) :
    Pair (A*B) (fun y => L y (f y)) (fun y => M y (m y)) x := by
  refine ⟨p.lower.clm_apply q.lower, ?_⟩
  have le1 : a₀*A*B ≲[β] a₀*(A*B) := by ugrow []
  have le2 : A*(a₀*B) ≲[β] a₀*(A*B) := by ugrow []
  apply (((p.error.clm_apply q.middle).mono le1).add
    ((p.lower.clm_apply q.error).mono le2)).congr
  refine .of_forall (.of_forall fun y => ?_)
  simp only [Pi.sub_apply, sub_apply, map_sub]; abel

lemma pre {u : Hy (D → E)} {z : Hy D}
    (p : Pair A f m (u z)) (hu : ∀ j, Step β j u z) :
    Pair A (f ∘ u) (m ∘ u) z :=
  ⟨fun j => (hu j).thenJet (p.lower j), fun j => (hu j).thenJet (p.error j)⟩

lemma mid_near {y : F} (p : Pair 1 f m x) (hn : Near (𝓝 y) (f x)) :
    Near (𝓝 y) (m x) := by
  refine hn.trans_dist (near_zero_iff.mpr ?_)
  simp only [dist_eq_norm']
  exact (p.slow.trans_strict pulse.a_sub).strict

lemma comp_centered [CompleteSpace G] {u v : Hy (F → G)}
    (hs : ∀ j, Step β j f x) (ht : ∀ j, Step β j m x)
    (hd : AllJetAt β a₀ (m-f) x)
    (hp : ∀ y : Hy F, Ev (y ∈ segment ℝ (m x) (f x)) → Pair A u v y) :
    Pair A (u ∘ f) (v ∘ m) x := by
  have hr := (hp _ (.of_forall (right_mem_segment ℝ _ _)))
  have hl := (hp _ (.of_forall (left_mem_segment ℝ _ _)))
  refine ⟨hr.lower.comp_centered hs, ?_⟩
  have swing : AllJetAt β (A*a₀) (fun y => u (m y) - u (f y)) x :=
    AllJetAt.comp_sub_centered hd ht hs fun y hy => (hp y hy).lower
  have le : A*a₀ ≲[β] a₀*A := by ugrow []
  apply ((hl.error.comp_centered ht).add (swing.mono le)).congr
  exact .of_forall (.of_forall fun _ => (sub_add_sub_cancel _ _ _).symm)

lemma comp [CompleteSpace G] {u v : Hy (F → G)} {y₀ : F}
    (p : Pair 1 f m x) (hn : Near (𝓝 y₀) (f x))
    (q : ∀ y : Hy F, Near (𝓝 y₀) y → Pair A u v y) :
    Pair A (u ∘ f) (v ∘ m) x :=
  comp_centered (fun j => .ofJet (p.lower j)) (fun j => .ofJet (p.middle j))
    (by simpa only [mul_one] using p.error)
    (fun y hy => q y ((p.mid_near hn).of_segment hn hy))

end Pair

namespace Tint

lemma hi_near {y : F} (p : Tint k 1 f m h x) (hn : Near (𝓝 y) (f x)) :
    Near (𝓝 y) (h x) := by
  refine (p.mid_near hn).trans_dist (near_zero_iff.mpr ?_)
  simpa only [dist_eq_norm'] using p.fast.strict

lemma mono (p : Tint k A f m h x) (le : A ≲[β] B) :
    Tint k B f m h x :=
  ⟨p.toPair.mono le, p.higher.mono (le.mono pulse.sub_le),
    p.fast.trans_bound (le.mono pulse.sub_le), p.smooth⟩

lemma of_le {j : ℕ} (p : Tint k A f m h x) (le : j ≤ k) :
    Tint j A f m h x :=
  ⟨p.toPair, p.higher.of_le (.of_forall le), p.fast, p.smooth⟩

lemma congr (p : Tint k A f m h x)
    (hf : Ev (f' =ᶠ[𝓝 x] f)) (hm : Ev (m' =ᶠ[𝓝 x] m)) (hh : Ev (h' =ᶠ[𝓝 x] h)) :
    Tint k A f' m' h' x := by
  refine ⟨p.toPair.congr hf hm, p.higher.congr hh, ?_, ?_⟩
  · refine (Budget.Bound.norm_ev_eq ?_).trans_strict p.fast
    filter_upwards [hh, hm] with _ hh hm using (hh.sub hm).eq_of_nhds
  · filter_upwards [p.smooth, hm] with _ hs hm using hs.congr_of_eventuallyEq hm

lemma change (p : Tint k A f m h x) (hj : JetAt poly k A h' x)
    (he : ‖h' x - h x‖ ≺[poly] A) : Tint k A f m h' x :=
  ⟨p.toPair, hj, he.norm_gap_trans p.fast, p.smooth⟩

lemma prodMk {g n r : Hy (E → G)}
    (p : Tint k A f m h x) (q : Tint k A g n r x) :
    Tint k A (fun y => (f y, g y)) (fun y => (m y, n y)) (fun y => (h y, r y)) x := by
  refine ⟨p.toPair.prodMk q.toPair, p.higher.prodMk q.higher, ?_, ?_⟩
  · refine (Budget.Bound.norm_of_le ?_ .rfl).trans_strict (p.fast.add q.fast)
    exact .of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  · filter_upwards [p.smooth, q.smooth] with _ h g using h.prodMk g

lemma middle_eq (p : Pair 1 f m x) (hs : Ev (ContDiffAt ℝ ∞ m x)) :
    Tint k 1 f m m x := by
  refine ⟨p, (p.middle k).mono_budget pulse.sub_le, ?_, hs⟩
  simp only [sub_self, norm_zero]
  ugrow []

lemma diag (hf : AllJetAt β 1 f x) (hs : Ev (ContDiffAt ℝ ∞ f x)) :
    Tint k 1 f f f x := middle_eq (.diag hf) hs

lemma global {u : E → F} {y : E} (h : ContDiff ℝ ∞ u) (hx : Near (𝓝 y) x) :
    Tint k 1 u u u x :=
  diag (.of_near h.contDiffAt hx) (.of_forall h.contDiffAt)

lemma pre {u : Hy (D → E)} {z : Hy D} (p : Tint k A f m h (u z))
    (hu : ∀ j, Step β j u z) (hs : Ev (ContDiffAt ℝ ∞ u z)) :
    Tint k A (f ∘ u) (m ∘ u) (h ∘ u) z := by
  refine ⟨p.toPair.pre hu, ?_, p.fast, ?_⟩
  · exact Step.thenJet ((hu k).jet.mono_budget pulse.sub_le) p.higher
  · filter_upwards [p.smooth, hs] with _ hp hs using hp.comp _ hs

lemma comp [CompleteSpace G] {u v w : Hy (F → G)} {y₀ : F}
    (p : Tint k 1 f m h x) (hn : Near (𝓝 y₀) (f x))
    (q : ∀ y : Hy F, Near (𝓝 y₀) y → Tint k A u v w y) :
    Tint k A (u ∘ f) (v ∘ m) (w ∘ h) x := by
  have vm := p.mid_near hn
  have vh := p.hi_near hn
  refine ⟨p.toPair.comp hn fun y hy => (q y hy).toPair,
    (Step.ofJet p.higher).thenJet (q _ vh).higher, ?_, ?_⟩
  · refine (q _ vh).fast.norm_gap_trans ((PB.lip fun y hy =>
      ((q y (vh.of_segment vm hy)).middle 1).mono_budget pulse.sub_le).trans_strict ?_)
    ugrow [p.fast, (q _ vh).fast]
  · filter_upwards [(q _ vm).smooth, p.smooth] with _ h1 h2 using h1.comp _ h2

end Tint

end Tint

/-!
## From the slow WKB fields to paired observations

Here we read a screening and its variation, on passive paths
(possibly arbitrarily close to the vertex). We axiomatize a
permitted observation in `Peep`. Loosely: it reads the board with
all derivatives and need pay only an inverse scale when reading
one ambient derivative.

For variations we must undo the Y-motion term in the film;
there is no variation of the sampling coordinates in our final
reading (`past`).
-/

@[expose] public section Preview

open SmoothBranching.Stab.Laser.Next Stabilization.Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Exterior Stabilization.Branching.Stab.Laser.Exterior SmoothBranching.EAlg Stabilization.Branching.EAlg

variable {θ : Turf}

variable {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The board's grade in the special case of constant families. -/
def Grade (B : Board θ) (b : Budget) (A : Hy ℝ) (z : Hy ℂ) (f : Hy (Lilt θ)) :=
  ∃ d, B.LiltGrade b A z univ d (fun _ : ℝ => f)

/-- Raw readings at an observation. The understudy can be read
anywhere. So can the chart and slot data. What matters is reading
the field remainder with a gain, and (if the multiplier is one)
reading the gradient. -/
structure Peep (B : Board θ) (P : Hy (X → Sp)) (x : Hy X) (d : Hy ℝ) : Prop where
  step (j : ℕ) : Step .base j P x
  smooth : Ev (ContDiffAt ℝ ∞ P x)
  inside : Ev (P x ∈ interior B.E)
  pos : Ev (0 < d)
  bounded : d ≲ 1
  residual {b} {A : Hy ℝ} {z : Hy ℂ} {f : Hy (Lilt θ)} (h : Grade B b A z f) :
    AllJetAt b (A * B.fee z (P x) * d^2) ((f.g - f.under) ∘ P) x
  grad {b} {A : Hy ℝ} {f : Hy (Lilt θ)} (h : Grade B b A 1 f) :
    AllJetAt b (A * d⁻¹) ((fderiv ℝ f.g) ∘ P) x

structure Preview (B : Board θ) (l₀ : Lilt θ) (l : Hy (Lilt θ)) : Prop where
  axle : B.Axle
  origin : B.LiltProper l₀
  proper : Ev (B.LiltProper l)
  slots : l₀.slots = B.τ.slots
  field : EqOn l₀.g B.τ.u.uncurry B.E
  ξ : l₀.ξ = 0
  ζ : l₀.ζ = 0
  rate : Grade B .base 1 1 l₀.film
  change : Grade B β a₀ 1 (l.film - l₀.film)

structure Variant (B : Board θ) (l₀ : Lilt θ) (l : Hy (Lilt θ)) (z : Hy ℂ)
    (v₀ v : Hy (Lilt θ)) : Prop where
  origin : Ev (B.Lit l₀ v₀ ∧ B.FitVar l₀ v₀)
  proper : Ev (B.Lit l v ∧ B.FitVar l v)
  rate : Grade B β 1 z (l₀.dfilm v₀)
  change : Grade B β (a₀^5) z (l.dfilm v - a₀^4 • l₀.dfilm v₀)

variable {B : Board θ} {P : Hy (X → Sp)} {x : Hy X} {d : Hy ℝ}
variable {l₀ : Lilt θ} {l : Hy (Lilt θ)} {z : Hy ℂ} {v₀ v : Hy (Lilt θ)}

variable {b : Budget} {A : Hy ℝ} {f : Hy (Lilt θ)}

private lemma specialize_jet {g : Hy (X → R)}
    (h : AllJetAt b A (fun y : ℝ × X => g y.2) (0, x)) : AllJetAt b A g x :=
  fun j => ((Step.ofJet JetAt.zero).prodMk (stepId b j x)).thenJet (h j)

namespace Grade

private lemma under (h : Grade B b A z f) (y : Hy Sp) :
    AllJetAt b (A * B.fee z y) f.under y :=
  specialize_jet ((Classical.choose_spec h).under _ (.of_forall (mem_univ _)) y)

private lemma xi (h : Grade B b A z f) (y : Hy Sp) :
    AllJetAt b (A * B.fee z y) f.ξ y :=
  specialize_jet ((Classical.choose_spec h).ξ _ (.of_forall (mem_univ _)) y)

private lemma zeta (h : Grade B b A z f) (y : Hy Sp) :
    AllJetAt b (A * B.fee z y) f.ζ y :=
  specialize_jet ((Classical.choose_spec h).ζ _ (.of_forall (mem_univ _)) y)

private lemma slots (h : Grade B b A 1 f) (t : Hy ℝ) :
    AllJetAt b A f.slots t := by
  have j := (Classical.choose_spec h).slots 0 (.of_forall (mem_univ _)) t
  simp only [fare_one, mul_one] at j
  exact specialize_jet j

end Grade

lemma Peep.walk (p : Peep B P x d) (b : Budget) (j : ℕ) : Step b j P x :=
  (p.step j).jet.mono_budget b.base_le

private lemma Peep.g (p : Peep B P x d) (h : Grade B b A z f) :
    AllJetAt b (A * B.fee z (P x)) (f.g ∘ P) x := by
  refine (((p.residual h).mono ?_).add
    ((h.under _).comp_centered (p.walk b))).congr ?_
  · exact b.of_bound (by ugrow [p.bounded])
  · exact .of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm)

namespace Preview

variable (h : Preview B l₀ l)
include h

private lemma y_id : l₀.Y = id := by rw [Lilt.Y, h.ξ, add_zero]

private lemma xi (y : Hy Sp) : AllJetAt β a₀ l.ξ y := by
  have j : AllJetAt β (a₀ * B.fee 1 y) (l.ξ-l₀.ξ) y := h.change.xi y
  simpa only [Board.fee, fare_one, mul_one, h.ξ, sub_zero] using j

private lemma zeta (y : Hy Sp) : AllJetAt β a₀ l.ζ y := by
  have j : AllJetAt β (a₀ * B.fee 1 y) (l.ζ-l₀.ζ) y := h.change.zeta y
  simpa only [Board.fee, fare_one, mul_one, h.ζ, sub_zero] using j

lemma pair_slots (t : Hy ℝ) : Pair 1 B.τ.slots l.slots t := by
  rw [← h.slots]
  refine ⟨(h.rate.slots t).mono_budget (β).base_le, ?_⟩
  simp only [mul_one]
  exact h.change.slots t

private lemma defectY (y : Hy Sp) : AllJetAt β a₀ (l.Y-id) y := by
  simpa only [Lilt.Y, add_sub_cancel_left] using h.xi y

private lemma defectZ (y : Hy Sp) : AllJetAt β a₀ (l.Z-id) y := by
  simpa only [Lilt.Z, add_sub_cancel_left] using h.zeta y

omit h in
private lemma shifted {u : Hy Endo} {y : Hy Sp} (hu : AllJetAt β a₀ (u-id) y)
    (j : ℕ) : Step β j u y :=
  (((Step.ofJet ((hu.mono pulse.a_sub.bound) j)).jet).add
    (stepId β j y).jet).congr (.of_forall (.of_forall fun _ => by
      simp only [Pi.sub_apply, id_eq]; abel))

lemma stepY (y : Hy Sp) (j : ℕ) : Step β j l.Y y := shifted (h.defectY y) j
private lemma stepZ (y : Hy Sp) (j : ℕ) : Step β j l.Z y := shifted (h.defectZ y) j

lemma tintZ {y : Hy Sp} {x₀ : Sp} (hy : Near (𝓝 x₀) y) (k : ℕ) :
    Tint k 1 id l.Z l.Z y := by
  refine .middle_eq ⟨.of_near contDiffAt_id hy, ?_⟩ (h.proper.mono fun g => g.fit.Z_cd.contDiffAt)
  simpa only [mul_one] using h.defectZ y

private lemma cdY : Ev (ContDiff ℝ ∞ l.Y) := h.proper.mono fun g => h.axle.Y_cd g.fit

lemma under_base (y : Hy Sp) : AllJetAt .base 1 l₀.under y := by
  have t : AllJetAt .base (1 * B.fee 1 y) (l₀.under ∘ l₀.Y) y := h.rate.under y
  simpa only [Board.fee, fare_one, mul_one, h.y_id, Function.comp_id] using t

lemma pair_under (y : Hy Sp) : Pair 1 l₀.under l.under y := by
  have q (w : Hy Sp) : Pair 1 l₀.under (l.under ∘ l.Y) w := by
    have t : AllJetAt β (a₀ * B.fee 1 w) ((l.under ∘ l.Y) - (l₀.under ∘ l₀.Y)) w :=
      h.change.under w
    refine ⟨(h.under_base w).mono_budget (β).base_le, ?_⟩
    simpa only [Board.fee, fare_one, h.y_id, Function.comp_id] using t
  refine (Pair.comp_centered (fun j => stepId β j y) (h.stepZ y)
    (h.defectZ y) (fun w _ => q w)).congr (.of_forall .rfl) ?_
  exact h.proper.mono fun g => .of_forall fun w => congrArg l.under (g.fit.right w).symm

variable (p : Peep B P x d)
include p

private lemma pair_g :
    Pair 1 (l₀.film.g ∘ P) (l.film.g ∘ P) x := by
  have j := p.g h.rate
  have r := p.g h.change
  simp only [Board.fee, fare_one] at j r
  rw [mul_one] at j
  exact ⟨j.mono_budget (β).base_le, r⟩

private lemma pair_grad :
    Pair (d⁻¹) (fderiv ℝ l₀.film.g ∘ P) (fderiv ℝ l.film.g ∘ P) x := by
  have j := p.grad h.rate
  have r : AllJetAt β (a₀*d⁻¹) (fderiv ℝ (l.film.g - l₀.film.g) ∘ P) x :=
    p.grad h.change
  simp only [one_mul] at j
  refine ⟨j.mono_budget (β).base_le, r.congr ?_⟩
  filter_upwards [p.inside, p.smooth, h.proper] with _ hi cp hl
  have cg {f : Lilt θ} (hf : B.LiltProper f) {y} (hy : P y ∈ B.E) :
      DifferentiableAt ℝ f.film.g (P y) :=
    ((hf.lit.g _ ⟨_, hy, rfl⟩).comp _ (h.axle.Y_cd hf.fit).contDiffAt).differentiableAt (by simp)
  filter_upwards [cp.continuousAt (mem_interior_iff_mem_nhds.mp hi)] with y hy
  exact (fderiv_fun_sub (cg hl hy) (cg h.origin hy)).symm

private lemma root_eq {q g : Hy TenField} (hr : Ev (EqOn g q B.E)) :
    Ev ((q ∘ P) =ᶠ[𝓝 x] (g ∘ l₀.Y ∘ P)) := by
  rw [h.y_id]
  filter_upwards [hr, p.inside, p.smooth] with _ hr hi cp
  filter_upwards [cp.continuousAt (mem_interior_iff_mem_nhds.mp hi)]
    with _ hy using (hr hy).symm

lemma pair_field :
    Pair 1 (B.τ.u.uncurry ∘ P) (l.g ∘ l.Y ∘ P) x :=
  (h.pair_g p).congr (h.root_eq p (.of_forall fun hx => h.field hx)) (.of_forall .rfl)

lemma field_cd : Ev (ContDiffAt ℝ ∞ (l.g ∘ l.Y ∘ P) x) := by
  filter_upwards [p.smooth, p.inside, h.proper, h.cdY] with _ cp hi hl cy
  exact (hl.lit.g _ ⟨_, interior_subset hi, rfl⟩).comp x (f := l.Y ∘ P)
    (cy.contDiffAt.comp x (f := P) cp)

lemma residual_lo :
    AllJetAt .base (d^2) ((B.τ.u.uncurry - l₀.under) ∘ P) x := by
  have j := p.residual h.rate
  simp only [Board.fee, fare_one, one_mul] at j
  refine j.congr ?_
  filter_upwards [h.root_eq p (g := l₀.g) (q := B.τ.u.uncurry)
    (.of_forall fun hx => h.field hx)] with _ hr
  exact hr.sub (show (l₀.under ∘ P) =ᶠ[𝓝 x] (l₀.under ∘ l₀.Y ∘ P) from by rw [h.y_id]; exact .rfl)

lemma residual_mid :
    AllJetAt β (d^2) ((l.g - l.under) ∘ l.Y ∘ P) x := by
  have j := p.residual h.rate
  have r : AllJetAt β (a₀ * B.fee 1 (P x) * d^2)
      (((l.film.g - l₀.film.g) - (l.film.under - l₀.film.under)) ∘ P) x :=
    p.residual h.change
  simp only [Board.fee, fare_one, one_mul, mul_one] at j r
  have le : a₀*d^2 ≲[β] d^2 := by ugrow [pulse.a_sub]
  apply ((r.mono le).add (j.mono_budget (β).base_le)).congr
  refine .of_forall (.of_forall fun _ => ?_)
  rw [sub_sub_sub_comm]
  exact (sub_add_cancel _ _).symm

end Preview

private lemma unroll {l v : Lilt θ} (h : B.LiltProper l) (k : B.FitVar l v)
    (a : B.Axle) {y : Sp} (hy : y ∈ B.E) :
    v.g (l.Y y) = (l.dfilm v).g y + fderiv ℝ l.film.g y (v.ζ (l.Y y)) := by
  -- D g = D film.g · D Z
  have fy : DifferentiableAt ℝ l.film.g (l.Z (l.Y y)) := by
    rw [h.fit.left]
    exact ((h.lit.g _ ⟨_, hy, rfl⟩).comp _ (a.Y_cd h.fit).contDiffAt).differentiableAt (by simp)
  have pull : l.film.g ∘ l.Z = l.g := funext fun z => congrArg l.g (h.fit.right z)
  have eq := fderiv_comp (l.Y y) fy (h.fit.Z_cd.differentiable (by simp) _)
  rw [pull, h.fit.left] at eq
  change _ = (v.g (l.Y y) + fderiv ℝ l.g (l.Y y) (v.ξ y)) + _
  rw [eq, k.inv, map_neg, ContinuousLinearMap.comp_apply]
  exact (add_neg_cancel_right _ _).symm

lemma Step.chain {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Hy (X → Y)} {u : Hy (Y → R)} {j : ℕ}
    (hg : Step b j g x) (hu : Step b j u (g x)) : Step b j (u ∘ g) x :=
  hg.thenJet hu.jet

namespace Variant

local notation "s" => (a₀^4)⁻¹

private lemma normalize {g m : Hy (X → R)}
    (h : AllJetAt β (1*A) g x) (k : AllJetAt β (a₀^5*A) (m - a₀^4 • g) x) :
    Pair A g (s • m) x := by
  simp only [one_mul] at h
  refine ⟨h, ((k.const_smul (c := s) .rfl).mono ?_).congr ?_⟩
  · ugrow [pulse.a_pos]
  · filter_upwards [pulse.a_pos] with _ ha
    refine .of_forall fun y => ?_
    rw [Pi.sub_apply, Pi.smul_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_sub, inv_smul_smul₀ (pow_ne_zero 4 ha.ne')]

variable (k : Variant B l₀ l z v₀ v) (h : Preview B l₀ l) (p : Peep B P x d)
include k h p

local notation "w" => B.fee z (P x)

private lemma zeta :
    Pair w ((v₀.ζ ∘ l₀.Y) ∘ P) ((s • v.ζ) ∘ (l.Y ∘ P)) x := by
  rw [h.y_id]
  let t := p.walk β
  refine Pair.comp_centered t (fun j => (t j).chain (h.stepY ..))
    ((h.defectY _).comp_centered t) ?_
  intro y hy
  have q : Pair (B.fee z y) v₀.ζ (s • v.ζ) y :=
    normalize (k.rate.zeta y) (k.change.zeta y)
  refine q.mono (Budget.SameOrder.of_ev_eq ?_).1
  filter_upwards [hy, h.proper] with _ hy hl
  apply congrArg (fare B.P z)
  rw [segment_eq_image'] at hy
  obtain ⟨_, _, he⟩ := hy
  rw [← he]
  simp [hl.fit.Y_time]

lemma pair_field {g : Hy TenField} (hr : Ev (EqOn v₀.g g B.E)) :
    Pair (d⁻¹*w) (g ∘ P) ((s • v.g) ∘ l.Y ∘ P) x := by
  have q : Pair w ((l₀.dfilm v₀).g ∘ P) (s • ((l.dfilm v).g ∘ P)) x :=
    normalize (p.g k.rate) (p.g k.change)
  have c := (h.pair_grad p).clm_apply (k.zeta h p)
  have le : w ≲[β] d⁻¹*w := (β).of_bound (by ugrow [p.pos, p.bounded])
  apply ((q.mono le).add c).congr
  · filter_upwards [h.root_eq p hr, p.smooth, p.inside, k.origin]
      with _ hr cp hi hk
    filter_upwards [hr, cp.continuousAt (mem_interior_iff_mem_nhds.mp hi)] with _ hr hy
    exact hr.trans (unroll h.origin hk.2 h.axle hy)
  · filter_upwards [p.smooth, p.inside, k.proper, h.proper] with _ cp hi hk hl
    filter_upwards [cp.continuousAt (mem_interior_iff_mem_nhds.mp hi)] with _ hy
    simp only [Function.comp_apply, Pi.smul_apply, Pi.add_apply,
      unroll hl hk.2 h.axle hy, map_smul, smul_add]

lemma field_cd : Ev (ContDiffAt ℝ ∞ ((s • v.g) ∘ l.Y ∘ P) x) := by
  filter_upwards [p.smooth, p.inside, k.proper, h.cdY] with _ cp hi hk cy
  have cv := hk.1.g _ ⟨_, interior_subset hi, rfl⟩
  exact (cv.const_smul s).comp x (f := l.Y ∘ P)
    (cy.contDiffAt.comp x (f := P) cp)

end Variant

end Preview

/-!
## Peeping through the sector

Away from the missing edge one can read ambient jets at all
orders. At the edge itself the scaled observations are essential.
Comoving points read the board in exactly the scaled pencils for
which bounds are available (`Board.cam`). In particular the full
comoving jet can be sold for the ordinary weight. We use that the
passive label has nonzero lateral position.
-/

@[expose] public section Peep
open SmoothBranching.Extensions

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Next Stabilization.Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Exterior Stabilization.Branching.Stab.Laser.Exterior SmoothBranching.EAlg Stabilization.Branching.EAlg

variable {θ : Turf}

open SmoothBranching.Frame Ultra.Frame SmoothBranching.Wedge Stabilization.Branching.Wedge

variable {X D : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {B : Board θ} {P : Hy (X → Sp)} {x : Hy X} {d : Hy ℝ}

namespace Peep

private lemma pre {u : Hy (D → X)} {y : Hy D} (p : Peep B P (u y) d)
    (hu : ∀ j, Step .base j u y) (hs : Ev (ContDiffAt ℝ ∞ u y)) :
    Peep B (P ∘ u) y d where
  step j := (hu j).chain (p.step j)
  smooth := by filter_upwards [hs, p.smooth] with _ hu hp using hp.comp _ hu
  inside := p.inside
  pos := p.pos
  bounded := p.bounded
  residual h j := Step.thenJet ((hu j).jet.mono_budget (Budget.base_le _)) (p.residual h j)
  grad h j := Step.thenJet ((hu j).jet.mono_budget (Budget.base_le _)) (p.grad h j)

private lemma congr {Q : Hy (X → Sp)} (p : Peep B P x d) (eq : Ev (P = Q)) :
    Peep B Q x d where
  step j := (p.step j).jet.congr (eq.mono fun h => by rw [h])
  smooth := by filter_upwards [eq, p.smooth] with _ h hp using h ▸ hp
  inside := by filter_upwards [eq, p.inside] with _ h hp using h ▸ hp
  pos := p.pos
  bounded := p.bounded
  residual h := ((p.residual h).mono
    (Budget.SameOrder.of_ev_eq (eq.mono fun e => by rw [e])).1).congr
      (eq.mono fun e => by rw [e])
  grad h := (p.grad h).congr (eq.mono fun e => by rw [e])

variable {t : Hy Sp}

private lemma stationary (hi : Ev (t ∈ interior B.E)) (hd : Ev (0 < d)) (hd' : d ≲ 1)
    (hr : ∀ {b} {A : Hy ℝ} {z : Hy ℂ} {f : Hy (Lilt θ)}, Grade B b A z f →
      AllJetAt b (A * B.fee z t * d^2) (f.g - f.under) t) :
    Peep B id t d where
  step j := stepId _ j _
  smooth := .of_forall contDiffAt_id
  inside := hi
  pos := hd
  bounded := hd'
  residual := hr
  grad {b A f} h := by
    have r := hr h
    have u := h.under t
    simp only [Board.fee, fare_one, mul_one] at r u
    apply AllJetAt.fderiv
    exact ((r.mono (b.of_bound (by ugrow [hd, hd']))).add
      (u.mono (b.of_bound (by ugrow [hd, hd'])))).congr (.of_forall
      (.of_forall fun _ => (sub_add_cancel _ _).symm))

variable (a : B.Axle)
include a

theorem away {z : Sp} (hz : z ∈ B.E) (ht : Near (𝓝 z) t) : Peep B id t 1 := by
  have he := ht.open a.isOpen_E hz
  have hc : 1 ≲ ‖B.tag.coord t‖ := by
    have hn := ht.map_nhds a.coord_cd.continuous.continuousAt
    by_contra hc
    exact a.coord_ne hz.1 (norm_eq_zero.mp (hn.norm.unique (near_zero_iff.mpr hc)))
  refine stationary (a.isOpen_E.interior_eq.symm ▸ he) (.of_forall zero_lt_one) .rfl ?_
  intro b A c f h
  obtain ⟨_, g⟩ := h
  simp only [one_pow, mul_one]
  exact specialize_jet fun j => a.sound_jet (g.g.sound_sub g.under)
    (.of_forall (mem_univ 0)) he j (Or.inl hc)

private lemma lower (hz : Ev (t ∈ B.S.lower)) (hd : Ev (0 < d)) (hd' : d ≲ 1) :
    Peep B id (B.X t) d := by
  refine stationary ?_ hd hd' ?_
  · rw [a.isOpen_E.interior_eq]
    exact hz.mono fun h => a.sector_sub ⟨_, a.sector_valid.lower_subset h, rfl⟩
  intro b A c f h
  obtain ⟨_, g⟩ := h
  apply AllJetAt.zero.congr
  filter_upwards [hz, g.g.lower] with _ hz h
  have h0 : EqOn (f.g ∘ B.X) (f.under ∘ B.X) B.S.lower := h 0 (mem_univ _)
  rw [← a.unX_X t] at hz
  filter_upwards [a.unX_cd.continuous.continuousAt
    (a.sector_valid.isOpen_lower.mem_nhds hz)] with y hy
  exact sub_eq_zero.mpr (by simpa only [Function.comp_apply, a.X_unX] using h0 hy)

private lemma band (ht : Ev (t ∈ B.S.band))
    (hd : Ev (0 < d)) (hd' : d ≲ 1)
    (hw : B.S.ρ (sp t) ≐ d) (hb : 2 ≤ B.baseDrop) :
    Peep B (B.cam t) 0 d := by
  have step (b : Budget) (j : ℕ) : Step b j (B.cam t) 0 :=
    (a.focus_ride (w := 1) ht).centered.base j
  have res {b} {A : Hy ℝ} {z : Hy ℂ} {f : Hy (Lilt θ)}
      (h : Grade B b A z f) :
      AllJetAt b (A * B.fee z (B.cam t 0) * d^2)
        ((f.g - f.under) ∘ B.cam t) 0 := by
    obtain ⟨_, g⟩ := h
    have le : B.S.ρ (sp t) ^ B.baseDrop ≲ B.S.ρ (sp t) ^ 2 := by
      apply Bound.of_abs_le
      filter_upwards [ht] with _ ht
      have pos := a.sector_valid.ρ_pos ht
      rw [abs_of_pos (Real.rpow_pos_of_pos pos _), abs_of_pos (pow_pos pos _)]
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge pos
        (a.sector_valid.ρ_lt_one_band ht).le hb
    simp only [Board.cam_zero]
    refine (specialize_jet (g.g.band 0 (.of_forall (mem_univ _)) _ ht)).mono (b.of_bound ?_)
    simp only [Board.feeBand, Board.fee, Board.X_time]
    ugrow [le, hw]
  refine ⟨step _, ?_, ?_, hd, hd', res, ?_⟩
  · exact .of_forall (a.X_cd.comp (B.S.contDiff_zoom t)).contDiffAt
  · simp only [Board.cam_zero, a.isOpen_E.interior_eq]
    exact ht.mono fun h => a.sector_sub ⟨_, h.1, rfl⟩
  · intro b A f h
    have u := (h.under _).comp_centered (step b)
    have r := res h
    simp only [Board.fee, fare_one, mul_one] at u r
    have j : AllJetAt b A (f.g ∘ B.cam t) 0 :=
      ((r.mono (b.of_bound (by ugrow [hd']))).add u).congr
        (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))
    exact ((a.focus_ride (w := 1) ht).base_fderiv j).mono (b.of_bound (by ugrow [hw]))

end Peep

local notation "T" => ℝ × Bichar.Phase

def point {n : ℕ} (r : Rates) (s : ℝ → Slot n) (p : T) : Sp :=
  tx p.1 ((s p.1).X (r.dil p.1 * p.2.1))

def seat (r : Rates) (p : T) : Sp := tx p.1 (r.dil p.1 * p.2.1)

lemma point_chart {n : ℕ} (r : Rates) (s : ℝ → Slot n) (p : T) :
    point r s p = chart s (seat r p) := by simp [point, chart, seat]

lemma cd_seat (r : Rates) : ContDiff ℝ ∞ (seat r) :=
  contDiff_fst.tx (((cd_dilation _).comp contDiff_fst).mul contDiff_snd.fst)

private lemma deep_seat {r : Rates} {n : ℕ} (hr : r.Valid n) {p : Hy T} (ht : Near atBot p.1)
    {l : Bichar.Phase} (hl : Near (𝓝 l) p.2) :
    Near (𝓝 0) (sp (seat r p)) := by
  simp only [seat, sp_tx]
  exact (deep_lift (b := .base) (k := 0) hr ht hl).near.fst

section
variable (S : Sector)

private def offset (p q : T) : Sp :=
  tx (q.1 - p.1)
    (S.r.scale (S.ρ p.2.1)⁻¹ * (S.r.dil (q.1 - p.1) * q.2.1 - p.2.1))

private lemma offset_self (p) : offset S p p = 0 := by simp [offset, Rates.dil_zero]

private lemma offset_cd (p : T) : ContDiff ℝ ∞ (offset S p) :=
  (contDiff_fst.sub contDiff_const).tx
    (contDiff_const.mul ((((cd_dilation _).comp (contDiff_fst.sub contDiff_const)).mul
      contDiff_snd.fst).sub contDiff_const))

variable {S}

private lemma seat_ρ (h : S.Valid) (p : T) :
    S.ρ (sp (seat S.r p)) = Real.exp (p.1 * S.r.κ) * S.ρ p.2.1 := by
  rw [seat, sp_tx, ← h.weights.scale_exp]
  exact h.ρ_scale (Real.exp_pos _) _

private lemma offset_zoom (h : S.Valid) (p : T) (hp : 0 < S.ρ p.2.1) (q : T) :
    S.zoom (seat S.r p) (offset S p q) = seat S.r q := by
  have mul (t : ℝ) (x y : V 3) : tx 1 x * tx t y = tx t (x*y) := by
    ext i
    cases i using Fin.cases <;> simp
  rw [Sector.zoom, seat_ρ h, offset, Rates.scale4, mul, ← mul_assoc,
    ← S.r.scale_mul (mul_nonneg (Real.exp_pos _).le hp.le) (inv_nonneg.mpr hp.le),
    mul_inv_cancel_right₀ hp.ne', h.weights.scale_exp,
    mul_sub, ← mul_assoc, ← S.r.dil_add,
    seat, ← tx_add, add_sub_cancel _ _, add_sub_cancel _ _, seat]

private lemma offset_step {p : Hy T} {l : Bichar.Phase} (hl : Near (𝓝 l) p.2)
    {c : ℝ} (hc : 0 < c) (hn : Near (𝓝 c) (S.ρ p.2.1)) (j : ℕ) :
    Step .base j (offset S p) p := by
  have cont : ContinuousAt (fun x => S.r.scale x⁻¹) c := by
    apply continuousAt_pi.mpr
    intro i
    exact (continuousAt_id.inv₀ hc.ne').rpow_const (.inl (inv_ne_zero hc.ne'))
  have scale := hn.map_nhds cont
  have i := stepId .base j p
  have t : Quiet .base j (fun q : T => q.1 - p.1) p 0 :=
    ⟨i.fst.jet, by simp only [sub_self]; exact .const _⟩
  have x := (i.snd.quiet hl).fst
  exact t.step.tx ((Quiet.const scale).mul
    (((t.post (cd_dilation _).contDiffAt).mul x).sub (.const hl.fst))).step

end

local notation "r" => B.τ.rates

/-- Deep peep hypotheses. -/
structure Depth (B : Board θ) (p : Hy T) : Prop where
  past : Near atBot p.1
  angle : ∃ l, Near (𝓝 l) p.2 ∧ sp l.1 ≠ 0
  seat : Ev (point B.τ.rates B.frame p ∈ B.D)

variable {p : Hy T}

namespace Depth

variable (h : Depth B p) (a : B.Axle) (v : B.τ.rates.Valid θ.a)
include h a v

local notation "slot" => Iris.seat r p

private lemma sector : Ev (slot ∈ B.S.domain) := by
  obtain ⟨_, hl, _⟩ := h.angle
  have hd : Ev (B.X (slot) ∈ B.D) := by simpa only [point_chart] using! h.seat
  have t : ‖B.tag.coord (B.X (slot))‖ ≺ 1 := by
    simp only [a.tag_X]
    exact near_zero_iff.mp (by simpa only [norm_zero] using (deep_seat v h.past hl).norm)
  simpa only [a.unX_X] using a.tiny_sector hd t

lemma align {l : Hy (Lilt θ)} (hl : Ev (B.Fitted l)) :
    Ev (point r l.frame =ᶠ[𝓝 p] l.Y ∘ point r B.frame) := by
  filter_upwards [hl, h.sector a v] with _ hl hs
  filter_upwards [(cd_seat r).continuous.continuousAt
    (a.sector_valid.isOpen_domain.mem_nhds hs)] with q hq
  simp only [Function.comp_apply, point_chart]
  exact (a.Y_sector hl hq).symm

lemma peep (hb : 2 ≤ B.baseDrop) :
    Peep B (point r B.frame) p (Real.exp (p.1 * (r).κ)) := by
  rw [show point r B.frame = B.X ∘ Iris.seat r from funext (point_chart _ _)]
  let depth : Hy ℝ := Real.exp (p.1 * (r).κ)
  have hd : Ev (0 < depth) := .of_forall (Real.exp_pos _)
  have hd' : depth ≲ 1 := (near_zero_iff.mp (vanish_exp h.past v.κ_pos)).bound
  obtain ⟨l, hl, hne⟩ := h.angle
  by_cases low : Ev (slot ∈ B.S.lower)
  · have ssh (j : ℕ) : Step .base j (Iris.seat r) p :=
      (stepId ..).fst.tx (deep_lift v h.past hl).step.fst
    have xsh (j : ℕ) : Step .base j B.X slot :=
      (a.X_ride (w := 1) (h.sector a v)).centered.base j
    exact (Peep.lower a low hd hd').pre (u := B.X ∘ Iris.seat r)
      (fun j => (ssh j).chain (xsh j)) (.of_forall (a.X_cd.comp (cd_seat r)).contDiffAt)
  have band : Ev (slot ∈ B.S.band) := by
    filter_upwards [h.sector a v, ev_not.mpr low] with _ h g using ⟨h, g⟩
  have n := hl.fst.map_nhds a.sector_valid.continuous_ρ.continuousAt
  have pos : 0 < B.S.ρ l.1 := a.sector_valid.weights.rho_pos hne
  have w : B.S.ρ p.2.1 ≐ 1 :=
    ⟨.of_big (n.tendsto.isBigO_one _), by
      by_contra hc
      exact pos.ne' (n.unique (near_zero_iff.mpr hc))⟩
  have q : B.S.ρ (sp (Iris.seat B.S.r p)) ≐ depth := by
    simp only [seat_ρ a.sector_valid]
    change (depth * B.S.ρ p.2.1) ≐ depth
    ugrow [w]
  have cam : Peep B (B.cam slot) (offset B.S p p) depth := by
    simp only [offset_self]
    exact Peep.band a band hd hd' q hb
  apply (cam.pre (offset_step hl pos n) (.of_forall (offset_cd _ _).contDiffAt)).congr
  exact (n.ev (eventually_gt_nhds pos)).mono fun hy =>
    funext fun y => congrArg B.X (offset_zoom a.sector_valid p hy y)

end Depth

end Peep

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris
