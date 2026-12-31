module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AuxJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Jet tracking

The robust estimate compares *two* small solutions to a reference. Besides
smallness O(ε) we want their difference priced at O(ε d), for the Lipschitz
estimate (d = distance of inputs). All estimates are on ordinary unscaled
jets; bounded modulo possibly large translations of the time coordinate.

* `Center`: bounded jets modulo constant
* `Visible`: bounded jets with standard limit point of values
* `Track`: track Center to O(ε) with difference price O(ε d)
* `Escort`: track Visible with same prices
* `Track.after`: compare compositions using chord bounds

All jet estimates are pointwise (no standard-radius or internal-set bounds
needed); through a composition we use the outer estimates at points
infinitesimally close to the image of the center.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

@[expose] public section Track
open SmoothBranching

open SmoothBranching.Ultra

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z : Hy E} {x₀ : E}

/-- Infinitesimal difference; allows unbounded points. -/
def Close (x y : Hy E) : Prop := Near (𝓝 0) (x - y)

namespace Close

lemma refl (x : Hy E) : Close x x := by
  simp only [Close, sub_self]
  exact .const _

lemma symm (h : Close x y) : Close y x := by
  simpa only [Close, neg_zero, neg_sub] using Near.neg h

lemma trans (h : Close x y) (g : Close y z) : Close x z := by
  simpa only [Close, add_zero, sub_add_sub_cancel] using Near.add h g

lemma near_left (h : Close x y) (g : Near (𝓝 x₀) y) : Near (𝓝 x₀) x := by
  simpa only [zero_add, sub_add_cancel] using Near.add h g

lemma strict (h : Close x y) : ‖x - y‖ ≺ 1 := by
  simpa only [dist_zero_right] using near_nhds_iff.mp h

lemma of_strict (h : ‖x - y‖ ≺ 1) : Close x y :=
  near_nhds_iff.mpr (by simpa only [dist_zero_right])

lemma prodMk {u v : Hy F} (h : Close x y) (g : Close u v) : Close (x, u) (y, v) :=
  Near.prodMk h g

lemma fst {u v : Hy (E × F)} (h : Close u v) : Close u.1 v.1 := Near.fst h
lemma snd {u v : Hy (E × F)} (h : Close u v) : Close u.2 v.2 := Near.snd h

lemma of_segment [NormedSpace ℝ E] (h : Close x y)
    (g : Ev (z ∈ segment ℝ x y)) : Close z x :=
  of_strict (Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) <| by
    filter_upwards [g] with _ hz
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact segment_subset_closedBall_left _ _ hz) h.strict)

end Close

lemma extractNear [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ v, Near (𝓝 v) x := by
  obtain ⟨C, hC, h⟩ := h
  apply exists_near_of_norm_le (C := C)
  filter_upwards [h] with _ h
  simpa using h

end

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Ordinary jet bound, base budget and standard order. -/
abbrev J (k : ℕ) (p : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  JetAt .base k p f x

structure Center (k : ℕ) (f : Hy (E → F)) (x : Hy E) : Prop where
  jet : J k 1 (fun z => f z - f x) x

structure Visible (k : ℕ) (f : Hy (E → F)) (x : Hy E) (v : F) : Prop where
  jet : J k 1 f x
  near : Near (𝓝 v) (f x)

structure Track (d : Hy ℝ) (k : ℕ) (ε : Hy ℝ) (f : Hy (E → F))
    (g : Hy (Bool → E → F)) (x : Hy E) : Prop where
  small : ε ≺ 1
  center : Center k f x
  err : Twin d k ε (fun i z => g i z - f z) x

structure Escort (d : Hy ℝ) (k : ℕ) (ε : Hy ℝ) (f : Hy (E → F))
    (g : Hy (Bool → E → F)) (x : Hy E) (v : F) : Prop where
  track : Track d k ε f g x
  near : Near (𝓝 v) (f x)

variable {x y : Hy E} {f f' : Hy (E → F)} {g g' : Hy (Bool → E → F)}
  {r : Hy (E → G)} {s : Hy (Bool → E → G)}
  {p q d ε : Hy ℝ} {j k : ℕ} {v : F} {w : G}

lemma J.weaken (h : J k p f x) (hp : p ≲ q) : J k q f x :=
  h.mono (Budget.bound_base.mpr hp)

lemma J.boundVal (h : J k p f x) : ‖f x‖ ≲ p := Budget.bound_base.mp h.val

lemma J.lower (h : J k p f x) (hj : j ≤ k) : J j p f x := h.of_le (.of_forall hj)

lemma J.pre {y : Hy G} {r : Hy (G → E)} (hr : Center k r y) (h : J k p f (r y)) :
    J k p (fun z => f (r z)) y :=
  h.comp_centered hr.jet (.const k)

lemma J.center (h : J k 1 f x) : Center k f x := ⟨AuxJet.centered h⟩

lemma J.visible (h : J k p f x) (hp : p ≺ 1) : Visible k f x 0 := by
  refine ⟨h.weaken hp.bound, near_nhds_iff.mpr ?_⟩
  simpa only [dist_zero_right] using h.boundVal.trans_strict hp

lemma J.extract [ProperSpace F] (h : J k 1 f x) : ∃ v, Visible k f x v := by
  obtain ⟨v, hv⟩ := extractNear h.boundVal
  exact ⟨v, h, hv⟩

namespace Center

lemma lower (h : Center k f x) (hj : j ≤ k) : Center j f x := ⟨h.jet.lower hj⟩

lemma visible (h : Center k f x) (hv : Near (𝓝 v) (f x)) : Visible k f x v := by
  refine ⟨?_, hv⟩
  simpa only [sub_add_cancel] using h.jet.add (.const (Budget.bound_base.mpr (AuxJet.near_fin hv)))

lemma cd (h : Center k f x) : Ev (ContDiffAt ℝ k f x) := by
  filter_upwards [h.jet.cd] with _ h
  simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := f x))

lemma congr (h : Center k f x) (he : Ev (f' =ᶠ[𝓝 x] f)) : Center k f' x := by
  refine ⟨h.jet.congr ?_⟩
  filter_upwards [he] with _ he
  exact he.sub (.of_forall fun _ => he.self_of_nhds)

lemma const (v : Hy F) : Center k (fun _ => v) x :=
  ⟨by simp only [sub_self]; exact JetAt.zero⟩

protected lemma id : Center k (fun z => z) x := by
  constructor
  have h : ‖ - x + x‖ ≲ 1 := by simp only [neg_add_cancel]; exact .const _
  simpa only [neg_add_eq_sub] using JetAt.comp_add_left (-x)
    (JetAt.id (k := k) (Budget.bound_base.mpr h))

lemma prod (hf : Center k f x) (hr : Center k r x) :
    Center k (fun z => (f z, r z)) x :=
  ⟨hf.jet.prodMk hr.jet⟩

lemma fst {f : Hy (E → F × G)} (h : Center k f x) :
    Center k (fun z => (f z).1) x := ⟨h.jet.fst⟩

lemma snd {f : Hy (E → F × G)} (h : Center k f x) :
    Center k (fun z => (f z).2) x := ⟨h.jet.snd⟩

lemma add (hf : Center k f x) (hg : Center k f' x) :
    Center k (fun z => f z + f' z) x :=
  ⟨(hf.jet.add hg.jet).congr (.of_forall (.of_forall fun _ => add_sub_add_comm ..))⟩

lemma sub (hf : Center k f x) (hg : Center k f' x) :
    Center k (fun z => f z - f' z) x :=
  ⟨(hf.jet.sub hg.jet).congr (.of_forall (.of_forall fun _ => sub_sub_sub_comm ..))⟩

lemma pre {y : Hy G} {r : Hy (G → E)} (h : Center k f (r y)) (hr : Center k r y) :
    Center k (fun z => f (r z)) y :=
  ⟨h.jet.pre hr⟩

protected lemma fderiv (h : Center (k + 1) f x) : J k 1 (fderiv ℝ f) x :=
  h.jet.fderiv.congr (.of_forall (.of_forall fun _ => (fderiv_sub_const _).symm))

lemma track (h : Center k f x) (he : ε ≺ 1) :
    Track d k ε f (fun _ => f) x :=
  ⟨he, h, by simp only [sub_self]; exact .zero⟩

end Center

namespace Visible

lemma center (h : Visible k f x v) : Center k f x := h.jet.center

lemma congr (h : Visible k f x v) (he : Ev (f' =ᶠ[𝓝 x] f)) : Visible k f' x v := by
  refine ⟨h.jet.congr he, h.near.congr ?_⟩
  filter_upwards [he] with _ he
  exact he.self_of_nhds.symm

lemma const (v : F) : Visible k (fun _ => v) x v :=
  (Center.const v).visible (.const v)

lemma prod (hf : Visible k f x v) (hr : Visible k r x w) :
    Visible k (fun z => (f z, r z)) x (v, w) :=
  ⟨hf.jet.prodMk hr.jet, hf.near.prodMk hr.near⟩

lemma fst {f : Hy (E → F × G)} {v : F × G} (h : Visible k f x v) :
    Visible k (fun z => (f z).1) x v.1 := ⟨h.jet.fst, h.near.fst⟩

lemma snd {f : Hy (E → F × G)} {v : F × G} (h : Visible k f x v) :
    Visible k (fun z => (f z).2) x v.2 := ⟨h.jet.snd, h.near.snd⟩

lemma add {w : F} (hf : Visible k f x v) (hg : Visible k f' x w) :
    Visible k (fun z => f z + f' z) x (v + w) :=
  ⟨hf.jet.add hg.jet, hf.near.add hg.near⟩

lemma pre {y : Hy G} {r : Hy (G → E)} (hr : Center k r y) (h : Visible k f (r y) v) :
    Visible k (fun z => f (r z)) y v := ⟨h.jet.pre hr, h.near⟩

lemma of_near {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀) (hx : Near (𝓝 x₀) x) :
    Visible k f x (f x₀) :=
  ⟨.of_near (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hx, hx.map_nhds hf.continuousAt⟩

lemma map (h : Visible k f x v) (r : F → G) (hr : ContDiffAt ℝ ∞ r v) :
    Visible k (fun z => r (f z)) x (r v) :=
  (of_near hr h.near).pre h.center

lemma escort (h : Visible k f x v) (he : ε ≺ 1) :
    Escort d k ε f (fun _ => f) x v :=
  ⟨h.center.track he, h.near⟩

end Visible

namespace Track

lemma lower (h : Track d k ε f g x) (hj : j ≤ k) : Track d j ε f g x :=
  ⟨h.small, h.center.lower hj, h.err.of_le hj⟩

lemma weaken (h : Track d k ε f g x) (hp : ε ≲ p) (hs : p ≺ 1) :
    Track d k p f g x := ⟨hs, h.center, h.err.mono hp⟩

lemma escort (h : Track d k ε f g x) (hv : Near (𝓝 v) (f x)) :
    Escort d k ε f g x v := ⟨h, hv⟩

lemma dev (h : Track d k ε f g x) (i : Bool) :
    J k ε (fun z => g i z - f z) x := h.err.member i

lemma close (h : Track d k ε f g x) (i : Bool) : Close (g i x) (f x) :=
  .of_strict ((h.dev i).boundVal.trans_strict h.small)

lemma side (h : Track d k ε f g x) (i : Bool) : Center k (g i) x := by
  simpa only [sub_add_cancel] using ((h.dev i).visible h.small).center.add h.center

lemma diff (h : Track d k ε f g x) : J k (ε * d) (fun z => g false z - g true z) x := by
  simpa only [sub_sub_sub_cancel_right] using h.err.diff

lemma congr (h : Track d k ε f g x) (he : Ev (f' =ᶠ[𝓝 x] f))
    (hg : ∀ i : Bool, Ev (g' i =ᶠ[𝓝 x] g i)) :
    Track d k ε f' g' x := by
  refine ⟨h.small, h.center.congr he, h.err.congr fun i => ?_⟩
  filter_upwards [he, hg i] with _ he hg
  exact hg.sub he

/-- Change center (by a common function small on the error scale). -/
lemma recenter (h : Track d k ε f g x) (he : J k ε (fun z => f z - f' z) x) :
    Track d k ε f' g x := by
  refine ⟨h.small, ?_, ?_⟩
  · simpa only [sub_sub_cancel] using h.center.sub (he.visible h.small).center
  · simpa only [sub_add_sub_cancel] using h.err.add (.single he)

lemma prod (hf : Track d k ε f g x) (hr : Track d k ε r s x) :
    Track d k ε (fun z => (f z, r z)) (fun i z => (g i z, s i z)) x :=
  ⟨hf.small, hf.center.prod hr.center, hf.err.prodMk hr.err⟩

lemma fst {f : Hy (E → F × G)} {g : Hy (Bool → E → F × G)}
    (h : Track d k ε f g x) :
    Track d k ε (fun z => (f z).1) (fun i z => (g i z).1) x :=
  ⟨h.small, h.center.fst, h.err.fst⟩

lemma snd {f : Hy (E → F × G)} {g : Hy (Bool → E → F × G)}
    (h : Track d k ε f g x) :
    Track d k ε (fun z => (f z).2) (fun i z => (g i z).2) x :=
  ⟨h.small, h.center.snd, h.err.snd⟩

lemma add (hf : Track d k ε f g x) (hg : Track d k ε f' g' x) :
    Track d k ε (fun z => f z + f' z) (fun i z => g i z + g' i z) x :=
  ⟨hf.small, hf.center.add hg.center, (hf.err.add hg.err).congr fun _ =>
    .of_forall (.of_forall fun _ => add_sub_add_comm ..)⟩

lemma pre {y : Hy G} {r : Hy (G → E)} (hr : Center k r y) (h : Track d k ε f g (r y)) :
    Track d k ε (fun z => f (r z)) (fun i z => g i (r z)) y :=
  ⟨h.small, h.center.pre hr, h.err.comp_right hr.jet⟩

protected lemma fderiv [ProperSpace (E →L[ℝ] F)] (h : Track d (k + 1) ε f g x) :
    ∃ v, Escort d k ε (fderiv ℝ f) (fun i => fderiv ℝ (g i)) x v := by
  obtain ⟨v, hv⟩ := h.center.fderiv.extract
  refine ⟨v, ⟨h.small, hv.center, h.err.fderiv.congr fun i => ?_⟩, hv.near⟩
  filter_upwards [h.center.cd, (h.side i).cd] with _ hf hg
  filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hf hg
  exact (fderiv_fun_sub (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))).symm

end Track

namespace Escort

lemma lower (h : Escort d k ε f g x v) (hj : j ≤ k) : Escort d j ε f g x v :=
  ⟨h.track.lower hj, h.near⟩

lemma weaken (h : Escort d k ε f g x v) (hp : ε ≲ p) (hs : p ≺ 1) :
    Escort d k p f g x v := ⟨h.track.weaken hp hs, h.near⟩

lemma visible (h : Escort d k ε f g x v) : Visible k f x v :=
  h.track.center.visible h.near

lemma side (h : Escort d k ε f g x v) (i : Bool) : Visible k (g i) x v :=
  (h.track.side i).visible ((h.track.close i).near_left h.near)

lemma twin (h : Escort d k ε f g x v) : Twin d k 1 g x :=
  ⟨(h.side _).jet, (h.side _).jet, h.track.diff.weaken (h.track.small.bound.mul .rfl)⟩

lemma congr (h : Escort d k ε f g x v) (he : Ev (f' =ᶠ[𝓝 x] f))
    (hg : ∀ i : Bool, Ev (g' i =ᶠ[𝓝 x] g i)) : Escort d k ε f' g' x v :=
  ⟨h.track.congr he hg, (h.visible.congr he).near⟩

lemma recenter (h : Escort d k ε f g x v) (he : J k ε (fun z => f z - f' z) x) :
    Escort d k ε f' g x v := by
  have h' := h.track.recenter he
  exact ⟨h', (h'.close false).symm.near_left (h.side false).near⟩

lemma prod (hf : Escort d k ε f g x v) (hr : Escort d k ε r s x w) :
    Escort d k ε (fun z => (f z, r z)) (fun i z => (g i z, s i z)) x (v, w) :=
  ⟨hf.track.prod hr.track, hf.near.prodMk hr.near⟩

lemma pre {y : Hy G} {r : Hy (G → E)} (hr : Center k r y) (h : Escort d k ε f g (r y) v) :
    Escort d k ε (fun z => f (r z)) (fun i z => g i (r z)) y v :=
  ⟨h.track.pre hr, h.near⟩

end Escort

/-! ## Composition through infinitesimal neighborhoods -/

lemma J.changeInput [CompleteSpace G] {r : Hy (F → G)}
    (h : J k p (fun z => f z - f' z) x)
    (hf : Center k f x) (hf' : Center k f' x)
    (hh : Close (f x) (f' x))
    (hr : ∀ y : Hy F, Close y (f x) → J (k + 1) q r y) :
    J k (q * p) (fun z => r (f z) - r (f' z)) x :=
  h.comp_sub_centered hf.jet hf'.jet (fun y hy => hr y (hh.of_segment hy)) (.const k)

/-- Compare a pair of error fields before/after a change of inputs. -/
lemma Track.changeInput [CompleteSpace G] {r : Hy (Bool → F → G)}
    (h : Track d k ε f g x)
    (hr : ∀ y : Hy F, Close y (f x) → Twin d (k + 1) q r y) :
    Twin d k (q * ε) (fun i z => r i (g i z) - r i (f z)) x := by
  have h₁ (i : Bool) : J k (q * ε) (fun z => r i (g i z) - r i (f z)) x :=
    (h.dev i).changeInput (h.side i) h.center (h.close i)
      fun y hy => (hr y (hy.trans (h.close i))).member i
  refine ⟨h₁ _, h₁ _, ?_⟩
  have a := h.diff.changeInput (h.side _) (h.side _)
    ((h.close _).trans (h.close _).symm)
    (r := r false) fun y hy => (hr y (hy.trans (h.close _))).left
  have b := (h.dev true).changeInput (h.side _) h.center (h.close _)
    (r := fun z => r false z - r true z)
    fun y hy => (hr y (hy.trans (h.close _))).diff
  rw [show (q * d * ε : Hy ℝ) = (q * ε * d : Hy ℝ) from funext fun _ => mul_right_comm ..] at b
  simp only [← mul_assoc] at a
  refine (a.add b).congr (.of_forall (.of_forall fun z => ?_))
  dsimp only
  rw [← add_sub_assoc, sub_add_sub_cancel, sub_sub_sub_comm]

lemma Track.after_any [CompleteSpace G] {r : Hy (F → G)} {s : Hy (Bool → F → G)}
    (h : Track d k ε f g x)
    (hr : ∀ y : Hy F, Close y (f x) → ∃ w, Escort d (k + 1) ε r s y w) :
    ∃ w, Escort d k ε (fun z => r (f z)) (fun i z => s i (g i z)) x w := by
  obtain ⟨w, hw⟩ := hr _ (.refl _)
  have a := (hw.lower (Nat.le_succ k)).pre h.center
  have b := h.changeInput (r := s) fun y hy => (hr y hy).choose_spec.twin
  simp only [one_mul] at b
  refine ⟨w, ⟨h.small, a.track.center, ?_⟩, a.near⟩
  simpa only [sub_add_sub_cancel] using b.add a.track.err

lemma Track.after [CompleteSpace G] {r : Hy (F → G)} {s : Hy (Bool → F → G)}
    (h : Track d k ε f g x)
    (hr : ∀ y : Hy F, Close y (f x) → Escort d (k + 1) ε r s y w) :
    Escort d k ε (fun z => r (f z)) (fun i z => s i (g i z)) x w := by
  obtain ⟨_, h'⟩ := h.after_any fun y hy => ⟨w, hr y hy⟩
  exact h'.track.escort (hr _ (.refl _)).near

lemma Escort.map [CompleteSpace G] (h : Escort d k ε f g x v)
    (r : F → G) (hr : ContDiffAt ℝ ∞ r v) :
    Escort d k ε (fun z => r (f z)) (fun i z => r (g i z)) x (r v) :=
  h.track.after fun _ hy => (Visible.of_near hr (hy.near_left h.near)).escort h.track.small

/-- Postcompose by a single function with bounded jets on the microhalo. -/
lemma Track.post [CompleteSpace G] {r : Hy (F → G)}
    (h : Track d k ε f g x)
    (hr : ∀ y : Hy F, Close y (f x) → J (k + 1) 1 r y) :
    Track d k ε (fun z => r (f z)) (fun i z => r (g i z)) x := by
  refine ⟨h.small, (((hr _ (.refl _)).lower (Nat.le_succ k)).pre h.center).center, ?_⟩
  simpa only [one_mul] using h.changeInput (r := fun _ => r) fun y hy => .single (hr y hy)

/-! ## Vanishing -/

lemma Visible.mapSub [CompleteSpace G] (hf : Visible k f x v) (hg : Visible k f' x v)
    (h : J k p (fun z => f z - f' z) x) (r : F → G) (hr : ContDiffAt ℝ ∞ r v) :
    J k p (fun z => r (f z) - r (f' z)) x :=
  h.comp_sub_of_near hf.jet hg.jet (hr.of_le (WithTop.coe_le_coe.mpr le_top)) hf.near hg.near

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- A smooth function vanishing along a subspace. -/
lemma Visible.vanish (hf : Visible k f x v)
    (hr : J k p r x) (hp : p ≺ 1)
    (m : F × G → H) (hm : ContDiffAt ℝ ∞ m (v, 0))
    (hz : ∀ᶠ u in 𝓝 v, m (u, 0) = 0) :
    J k p (fun z => m (f z, r z)) x := by
  have e : J k p (fun z => (f z, r z) - (f z, 0)) x := by
    change J k p (fun z => (f z - f z, r z - 0)) x
    simp only [sub_self, sub_zero]
    exact JetAt.zero.prodMk hr
  refine ((hf.prod (hr.visible hp)).mapSub (hf.prod (.const _)) e _ hm).congr ?_
  filter_upwards [hf.jet.cd, hf.near.ev hz.eventually_nhds] with _ hc hz
  filter_upwards [hc.continuousAt.eventually hz] with z hz
  exact (sub_eq_self.mpr hz).symm

lemma Visible.taylor (hf : Visible k f x v) {r : Hy (E → F)}
    (hr : J k p r x) (hp : p ≺ 1) (m : F → H) (hm : ContDiffAt ℝ ∞ m v) :
    J k (p * p) (fun z => m (f z + r z) - m (f z) - fderiv ℝ m (f z) (r z)) x := by
  have hv := (hf.add (hr.visible hp)).prod hf
  rw [add_zero] at hv
  have c : ContDiffAt ℝ ∞ (chord m) (v, v) := by
    apply contDiffAt_chord _ (by simp)
    rw [segment_same]
    simpa
  have d := hv.mapSub (hf.prod hf) (p := p) (by
    change J k p (fun z => (f z + r z - f z, f z - f z)) x
    simp only [add_sub_cancel_left, sub_self]
    exact hr.prodMk JetAt.zero) _ c
  refine (d.clm_apply hr (.const k)).congr ?_
  have a := eventually_chord_apply_sub (f := m) (x := v) (y := v) (by
    rw [segment_same]
    rintro _ rfl
    exact hm.of_le (WithTop.coe_le_coe.mpr le_top))
  filter_upwards [hv.jet.cd, hv.near.ev a.eventually_nhds] with _ hc ha
  filter_upwards [hc.continuousAt.eventually ha] with z hz
  rw [sub_apply, chord_diag, ← hz, add_sub_cancel_left]

/-- Quadratic version, via the mean derivative to the zero section. -/
lemma Visible.vanish_sq (hf : Visible k f x v)
    (hr : J k p r x) (hp : p ≺ 1)
    (m : F × G → H) (hm : ContDiffAt ℝ ∞ m (v, 0))
    (hz : ∀ᶠ u in 𝓝 v, m (u, 0) = 0 ∧ ∀ b : G, fderiv ℝ m (u, 0) (0, b) = 0) :
    J k (p * p) (fun z => m (f z, r z)) x := by
  refine ((hf.prod (.const _)).taylor (JetAt.zero.prodMk hr) hp _ hm).congr ?_
  filter_upwards [hf.jet.cd, hf.near.ev hz.eventually_nhds] with _ hc hz
  filter_upwards [hc.continuousAt.eventually hz] with z hz
  rw [hz.1, hz.2]
  simp

end Track

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam
