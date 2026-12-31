module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Showtime.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Masking, scheduling, show geometry theorem

Final part of show geometry. We design cell masks, the taper,
and hinge schedules, with the necessary joint lifting and sweeping.
Taking the `Rig` from a record, we get all clauses of `Jar.Geometry`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Gluing over a tabular cover

When descending joint lifts from a pen-coordinate chart family, at a given point
we'll lift via *some* chart passing a recognizable test. A single choice
is enough; the choice itself needn't lift, as the target does not depend
on it.
-/

section
namespace Showtime

open ZoomCalc Ultra

variable [Zoom] {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T]
  [Tabular C]
variable {U : Set A} {f : A → B} {P Q : A × C → Prop}

theorem glue_exists (g : B) (dp : DetectOn (U ×ˢ Set.univ) P)
    (cover : ∀ a ∈ U, ∃ c, P (a, c))
    (lift : LiftsOn (fun z => f z.1) {z | z.1 ∈ U ∧ P z}) :
    LiftsOn f U := by
  classical
  obtain ⟨d, hd⟩ := dp
  let test : Hy (R → ℕ → T → Prop) := fun x n t => t ∈ tableZ C ∧ d n (x, t)
  let find : Hy (R → ℕ) := fun x => Render.search (fun n => ∃ t, test x n t)
  refine ⟨(fun x => if h : ∃ t, test x (find x) t then lift.model (x, h.choose) else rep g),
    fun a ha x hx => ?_⟩
  obtain ⟨c, pa⟩ := cover a ha
  obtain ⟨n, hn⟩ := (hd ⟨ha, trivial⟩ (hx.pair (.rep c))).mp pa
  have ht : ∃ n, Ev (∃ t, test x n t) :=
    ⟨n, ev_exists.mpr ⟨_, (Reads.rep c).mem_tableZ.and hn⟩⟩
  obtain ⟨k, hk, he⟩ := Render.search_ev ht
  change Ev (find x = k) at he
  have hex : Ev (∃ t, test x (find x) t) := (he.and hk).mono (fun h => h.1.symm ▸ h.2)
  let y : Hy T := if h : ∃ t, test x (find x) t then h.choose else rep c
  have hy : Ev (test x k y) := by
    filter_upwards [he, hex] with i eq h
    rw [← eq, show y = _ from dite_eq_left h]
    exact h.choose_spec
  obtain ⟨c', hcy⟩ := (tabulates C).sound hy.left
  have hpa : P (a, c') := (hd ⟨ha, trivial⟩ (hx.pair hcy)).mpr ⟨k, hy.right⟩
  exact (lift.models ⟨ha, hpa⟩ (hx.pair hcy)).congr (hex.mono (fun h => by simp only [y, dite_eq_left h]))

private theorem detect (dp : DetectOn (U ×ˢ Set.univ) P) :
    DetectOn U (fun a => ∃ c, P (a, c)) ∧ DetectOn U (fun a => ∀ c, P (a, c)) := by
  have sound (y : Hy T) (h : Ev (y ∈ (tableZ C : Set T))) :
      ∃ c ∈ Set.univ, Reads (c : C) y :=
    let ⟨_, r⟩ := (tabulates C).sound h
    ⟨_, trivial, r⟩
  have complete (c : C) (_ : c ∈ Set.univ) :
      ∃ y : Hy T, Reads c y ∧ Ev (y ∈ (tableZ C : Set T)) :=
    ⟨_, Reads.rep c, (Reads.rep c).mem_tableZ⟩
  simpa only [Set.mem_univ, true_and, forall_true_left] using And.intro
    (dp.exists_compact _ sound complete)
    (dp.forall_compact _ sound complete)

/-- Two detectable zones for each cell, a lift zone and an exclusion zone.
Lift on each cell's lift zone jointly. Away from all cells (i.e. excluded
from each) give the constant value `g`. -/
theorem glue_zone (g : B)
    (dp : DetectOn (U ×ˢ Set.univ) P) (dq : DetectOn (U ×ˢ Set.univ) Q)
    (cover : ∀ a ∈ U, ∀ c, P (a, c) ∨ Q (a, c))
    (support : ∀ a ∈ U, f a ≠ g → ∃ c, ¬Q (a, c))
    (lift : LiftsOn (fun z => f z.1) {z | z.1 ∈ U ∧ P z}) :
    LiftsOn f U := by
  refine .glue₂ (detect dp).1 (detect dq).2 ?_ ?_ ?_
  · intro a ha
    exact or_iff_not_imp_left.mpr fun hn c => (cover a ha c).resolve_left (fun hp => hn ⟨_, hp⟩)
  · exact glue_exists g (dp.mono fun _ h => ⟨h.1.1, trivial⟩) (fun _ h => h.2)
      (lift.mono fun _ h => ⟨h.1.1, h.2⟩)
  · refine (LiftsOn.const g).congr fun a h => ?_
    by_contra hn
    obtain ⟨c, hc⟩ := support a h.1 (Ne.symm hn)
    exact hc (h.2 c)

end Showtime
end

/-!
## Two-path sampling of a rail inverse

Along a transport ruling, recall the hinge interval and its switch
(`Axis.Rail`). The inversions sample a function between the evaluation
parameter $s$ and the ends of the interval. For a spreading hinge,
we want to be able to vary $s$ while sampling at **fixed offset**
from $s$ (for motion estimates).

Here is a rule on two paths $[s-G,s],[s,s+G]$, where $G$ is large.
In the average we can use the slope along both paths since the part
outside the hinge has weight zero. Likewise for the take (primitive)
using the switch on the left and the switch minus one on the right.
A second mode handles spot hinges, which do not need fixed offsets.
-/

section
namespace Sweep

open ZoomCalc
variable [Zoom]

def clamp (t : K) := min 1 (max 0 t)
def along (a b t : K) := a + (b - a) * clamp t

/-- Sample point. `true` mode: spreading; `true` branch: left path. -/
def sample (G : K) (mode b : Bool) (l s t : K) : K :=
  if mode then
    if b then along (s-G) s t else along s (s+G) t
  else if b then l else along l s t

def wC (G : K) (mode b : Bool) (slope : K) : K :=
  if mode then G * slope else if b then 1 else 0

def wT (G : K) (mode b : Bool) (l s switch : K) : K :=
  if mode then G * (if b then switch else switch - 1) else if b then 0 else s - l

private theorem clamp_nonneg (t : K) : 0 ≤ clamp t :=
  le_min zero_le_one (le_max_left ..)

private theorem clamp_le (t : K) : clamp t ≤ 1 :=
  min_le_left ..

private theorem along_mem (a b t : K) : along a b t ∈ Set.uIcc a b := by
  have ht : clamp t ∈ unitZ.set := by rw [unitZ_set_k]; exact ⟨clamp_nonneg t, clamp_le t⟩
  rw [← boxZ_set_k]; exact Cart.mapsTo_boxMap a b ht

open scoped FastAdd

abbrev small : Set K := {x | Price 0 x}

variable {a b : K}

theorem uIcc_price {p : ℝ} (ha : Price p a) (hb : Price p b) {x : K}
    (hx : x ∈ Set.uIcc a b) : Price p x := by
  have aux : ∀ {a b : K}, Price p a → Price p b → a ≤ x → x ≤ b → Price p x := by
    intro _ _ h k h₁ h₂
    rcases le_total 0 x with h₀ | h₀
    · exact k.of_le h₀ h₂
    · simpa using (h.neg.of_le (neg_nonneg.mpr h₀) (neg_le_neg h₁)).neg
  rcases Set.mem_uIcc.mp hx with hx | hx
  · exact aux ha hb hx.1 hx.2
  · exact aux hb ha hx.1 hx.2

section
variable [IntegrationTheory] {f : K → SW.Lane KC}

private theorem add {c} (hf : LiftsOn f small) (ha : a ∈ small)
    (hb : b ∈ small) (hc : c ∈ small) :
    integralZ (boxZ a b) f + integralZ (boxZ b c) f = integralZ (boxZ a c) f :=
  boxZ_add_k (hf.mono (Set.union_subset (fun _ => uIcc_price ha hb)
    (fun _ => uIcc_price hb hc)))

private theorem changeVars (hf : LiftsOn f small) (ha : a ∈ small) (hb : b ∈ small) :
    integralZ (boxZ a b) f = ∫ᶻ t in 0..1, (b-a) • f (along a b t) := by
  rw [boxZ_eq_unitZ (by rw [boxZ_set_k]; exact hf.mono (fun _ => uIcc_price ha hb)),
    Cart.content_k, ← integralZ_smul]
  refine integralZ_congr fun t ht => ?_
  rw [unitZ_set_k] at ht
  rw [along, clamp, max_eq_right ht.1, min_eq_right ht.2]
  rfl

variable {G s : K}

/-- Integral from an anchor b to s when zero before b. -/
private theorem left (hf : LiftsOn f small) (hs : Price 0 s) (hb : Price 0 b)
    (hg : Price 0 G) (h : s-G ≤ b) (hz : ∀ t ≤ b, f t = 0) :
    integralZ (boxZ b s) f = ∫ᶻ t in 0..1, G • f (along (s-G) s t) := by
  have H := add hf (hs.sub hg) hb hs
  have e : integralZ (boxZ (s-G) b) f = 0 := by
    rw [← integralZ_zero (boxZ (s-G) b)]
    refine integralZ_congr fun t ht => hz t ?_
    rw [boxZ_set_k, Set.uIcc_of_le h] at ht
    exact ht.2
  rw [e, zero_add, changeVars hf (hs.sub hg) hs, sub_sub_cancel] at H
  exact H

private theorem right (hf : LiftsOn f small) (hs : Price 0 s) (hb : Price 0 b)
    (hg : Price 0 G) (h : b ≤ s+G) (hz : ∀ t ≥ b, f t = 0) :
    integralZ (boxZ s b) f = ∫ᶻ t in 0..1, G • f (along s (s+G) t) := by
  have H := add hf hs hb (hs.add hg)
  have e : integralZ (boxZ b (s+G)) f = 0 := by
    rw [← integralZ_zero (boxZ b (s+G))]
    refine integralZ_congr fun t ht => hz t ?_
    rw [boxZ_set_k, Set.uIcc_of_le h] at ht
    exact ht.1
  rwa [e, add_zero, changeVars hf hs (hs.add hg), add_sub_cancel_left] at H

end

/-- Geometry needed for sampling. -/
structure Fit (G : K) (mode : Bool) (r : Axis.Rail) : Prop where
  stretch : Price 0 G
  nonneg : 0 ≤ G
  left : Price 0 r.left
  right : Price 0 r.right
  now : Price 0 r.now
  switch : Lifts r.switch
  slope : Lifts r.slope
  spot : mode = false → r.right = r.left ∧ r.switch = 0
  pre : mode → ∀ x ≤ r.left, r.switch x = 0 ∧ r.slope x = 0
  post : mode → ∀ x ≥ r.right, r.switch x = 1 ∧ r.slope x = 0
  lo : r.now-G ≤ r.left
  hi : r.right ≤ r.now+G

abbrev atS (G : K) (mode : Bool) (r : Axis.Rail) (b : Bool) :=
  sample G mode b r.left r.now

abbrev C (G : K) (mode : Bool) (r : Axis.Rail) (b : Bool) (t : K) :=
  wC G mode b (r.slope (atS G mode r b t))

abbrev T (G : K) (mode : Bool) (r : Axis.Rail) (b : Bool) (t : K) :=
  wT G mode b r.left r.now (r.switch (atS G mode r b t))

namespace Fit
variable {G : K} {mode : Bool} {r : Axis.Rail}
variable (h : Fit G mode r)
include h
section
variable [IntegrationTheory] {f : K → SW.Lane KC}

theorem average (hf : LiftsOn f small) :
    r.average f = ∑ b : Bool, ∫ᶻ t in 0..1, C G mode r b t • f (atS G mode r b t) := by
  have hs : LiftsOn (fun x => r.slope x • f x) small :=
    (h.slope.mono (Set.subset_univ _)).smul hf
  rw [Axis.Rail.average, Fintype.sum_bool]
  cases mode
  · obtain ⟨he, hz⟩ := h.spot rfl
    rw [he, changeVars hs h.left h.left, hz]
    simp [C, atS, wC, sample, integralZ_const_boxZ, Cart.content_k]
  · rw [(h.pre rfl _ le_rfl).1, (h.post rfl _ le_rfl).1,
      ← add hs h.left h.now h.right,
      Sweep.left hs h.now h.left h.stretch h.lo ?_, Sweep.right hs h.now h.right h.stretch h.hi ?_]
    · simp [C, atS, wC, sample, smul_smul]
    · intro x hx; rw [(h.post rfl _ hx).2, zero_smul]
    · intro x hx; rw [(h.pre rfl _ hx).2, zero_smul]

theorem take (hf : LiftsOn f small) :
    r.take f r.now = ∑ b : Bool, ∫ᶻ t in 0..1, T G mode r b t • f (atS G mode r b t) := by
  rw [Axis.Rail.take, Fintype.sum_bool]
  cases mode
  · obtain ⟨he, hz⟩ := h.spot rfl
    rw [he, hz]
    simpa [T, atS, wT, sample] using changeVars hf h.left h.now
  · have hs := h.switch.mono (Set.subset_univ small)
    have hu : LiftsOn (fun x => (1 - r.switch x) • f x) small :=
      (.sub (.const _) hs : LiftsOn _ _).smul hf
    rw [Sweep.left (hs.smul hf) h.now h.left h.stretch h.lo ?_,
      boxZ_symm_k (hu.mono (fun _ => uIcc_price h.now h.right)),
      Sweep.right hu h.now h.right h.stretch h.hi ?_, ← integralZ_neg]
    · simp [T, atS, wT, sample, smul_smul, ← neg_smul, ← mul_neg]
    · intro x hx; rw [(h.post rfl _ hx).1, sub_self, zero_smul]
    · intro x hx; rw [(h.pre rfl _ hx).1, zero_smul]

end

theorem support {b t} (hw : C G mode r b t ≠ 0 ∨ T G mode r b t ≠ 0) :
    atS G mode r b t ∈ Set.uIcc r.now r.left ∪ Set.uIcc r.now r.right := by
  cases mode
  · left; cases b
    · rw [Set.uIcc_comm]; exact along_mem ..
    · exact Set.right_mem_uIcc
  cases b
  · have hx := along_mem r.now (r.now+G) t
    rw [Set.uIcc_of_le (le_add_of_nonneg_right h.nonneg)] at hx
    right; refine Set.mem_uIcc.mpr (.inl ⟨hx.1, le_of_not_gt fun hc => ?_⟩)
    have ⟨h₁, h₂⟩ := h.post rfl _ hc.le
    simp [C, T, h₁, h₂, wT, wC] at hw
  · have hx := along_mem (r.now-G) r.now t
    rw [Set.uIcc_of_le (sub_le_self _ h.nonneg)] at hx
    left; refine Set.mem_uIcc.mpr (.inr ⟨le_of_not_gt fun hc => ?_, hx.2⟩)
    have ⟨h₁, h₂⟩ := h.pre rfl _ hc.le
    simp [C, T, h₁, h₂, wT, wC] at hw

end Fit

variable {G l s : K} {mode : Bool}

theorem price_sample (hg : Price 0 G) (hl : Price 0 l) (hs : Price 0 s) (b t) :
    Price 0 (sample G mode b l s t) := by
  cases mode <;> cases b
  · exact uIcc_price hl hs (along_mem ..)
  · exact hl
  · exact uIcc_price hs (hs.add hg) (along_mem ..)
  · exact uIcc_price (hs.sub hg) hs (along_mem ..)

theorem fixed (b t s) :
    sample G true b l s t - s = sample G true b l 0 t := by
  cases b <;> simp [sample, along]
  abel

theorem width (b t) :
    Hol (fun x => sample G mode b l x t) (disc 0 s) ∧
      ∀ (v : ℝ), 0 ≤ v → ∀ x ∈ disc v s,
        sample G mode b l x t ∈ disc v (sample G mode b l s t) := by
  cases mode
  · cases b
    · refine ⟨?_, fun v _ x hx => ?_⟩
      · exact .add (.const _) (.mul (.sub .id (.const _)) (.const _))
      · have hc : Price 0 (clamp t) := Price.one.of_le (clamp_nonneg t) (clamp_le t)
        change High v (_ - _)
        simpa [sample, along, ← sub_mul] using High.mul_price (a := x-s) hx hc
    · exact ⟨.const _, fun _ _ _ _ => mem_disc_self⟩
  · generalize e : sample G true b l 0 t = z
    have he (x) : sample G true b l x t = z + x :=
      sub_eq_iff_eq_add.mp ((fixed ..).trans e)
    simp only [he]
    refine ⟨.add (.const _) .id, fun _ _ x hx => ?_⟩
    change High _ (_ - _)
    rwa [add_sub_add_left_eq_sub]

theorem weight {sw sl : K → K}
    (h : ∀ x, Hol sw (disc 0 x) ∧ Hol sl (disc 0 x)) (b t s) :
    Hol (fun x => wC G mode b (sl (sample G mode b l x t))) (disc 0 s) ∧
    Hol (fun x => wT G mode b l x (sw (sample G mode b l x t))) (disc 0 s) := by
  cases mode
  · cases b
    · exact ⟨.const _, .sub .id (.const _)⟩
    · exact ⟨.const _, .const _⟩
  · obtain ⟨hw, hd⟩ := width (mode := true) (s := s) (G := G) (l := l) b t
    have hsw := (h _).1.comp hw (fun _ => hd _ le_rfl _)
    refine ⟨.mul (.const _) ((h _).2.comp hw (fun _ => hd _ le_rfl _)), ?_⟩
    cases b
    · exact .mul (.const _) (.sub hsw (.const _))
    · exact .mul (.const _) hsw

/-! ### Lift rules -/

variable {A R : Type} [Reps A R] {U : Set A} {m : A → Bool}

omit [Zoom] in
open Ultra in
theorem choose {B S : Type} [Reps B S] {f g : A → B}
    (hm : LiftsOn m U) (hf : LiftsOn f U) (hg : LiftsOn g U) :
    LiftsOn (fun z => if m z then f z else g z) U := by
  refine ⟨fun x => if hm.model x then hf.model x else hg.model x, fun z hz x hx => ?_⟩
  have h : Ev (hm.model x = m z) := hm.models hz hx
  beta_reduce
  split
  · rename_i h₁; exact (hf.models hz hx).congr (h.mono fun e => (ite_eq_left (e.trans h₁)).symm)
  · rename_i h₁
    exact (hg.models hz hx).congr (h.mono fun e => (ite_eq_right (fun hh => h₁ (e.symm.trans hh))).symm)

variable {L v y : A → K}

private theorem along_lifts (h : LiftsOn L U) (k : LiftsOn v U) (t : LiftsOn y U) :
    LiftsOn (fun z => along (L z) (v z) (y z)) U :=
  h.add ((k.sub h).mul (.min (.const _) (.max (.const _) t)))

theorem sample_lifts (hm : LiftsOn m U) (h : LiftsOn L U)
    (k : LiftsOn v U) (t : LiftsOn y U) (b) :
    LiftsOn (fun z => sample G (m z) b (L z) (v z) (y z)) U := by
  unfold sample
  refine choose hm (choose (.const _) (along_lifts (k.sub (.const _)) k t)
    (along_lifts k (k.add (.const _)) t)) (choose (.const _) h (along_lifts h k t))

theorem wC_lifts (hm : LiftsOn m U) (t : LiftsOn y U) (b) :
    LiftsOn (fun z => wC G (m z) b (y z)) U :=
  choose hm (.mul (.const _) t) (.const _)

theorem wT_lifts (hm : LiftsOn m U) (h : LiftsOn L U)
    (k : LiftsOn v U) (t : LiftsOn y U) (b) :
    LiftsOn (fun z => wT G (m z) b (L z) (v z) (y z)) U :=
  choose hm (.mul (.const _) (choose (.const _) t (t.sub (.const _))))
    (choose (.const _) (.const _) (k.sub h))

end Sweep
end

section
namespace Showtime
open scoped KArith

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}

/-!
## From today's seat toward a birth hinge

A hinge at a node may be spread over a small interval. Here we specify
a radius for spreading such that depth anywhere within the hinge is
fuzzy-equivalent to birth depth; it has price zero both ways, allowing
smooth spreading at no width cost.

Travel toward the hinge along a ray, using *constant ruling* in cell
coordinates. The starting seat is no deeper (up to fuzz) than birth
depth. By concavity, the travel segment is therefore no shallower
(up to fuzz) than starting depth. We show the whole segment thus lies
in the ray strip.
-/

section

variable {c : a.Cell} {n : Node b.page} {r : Ray b.page} {q : KV 4} {s t : K}

def guard (a : Atlas b) (c : a.Cell) : K :=
  max 1 (max |(a.lensAt c).α| (max |(a.lensAt c).κ| |(a.lensAt c).β|))

def radius (a : Atlas b) (c : a.Cell) :=
  (a.stretch * guard a c)⁻¹

theorem guard_one : 1 ≤ guard a c := le_max_left ..

theorem guard_pos : 0 < guard a c := zero_lt_one.trans_le guard_one

theorem guard_α : |(a.lensAt c).α| ≤ guard a c :=
  le_max_of_le_right (le_max_left ..)

theorem guard_κ : |(a.lensAt c).κ| ≤ guard a c :=
  le_max_of_le_right (le_max_of_le_right (le_max_left ..))

theorem guard_β : |(a.lensAt c).β| ≤ guard a c :=
  le_max_of_le_right (le_max_of_le_right (le_max_right ..))

namespace Rig
variable (h : Rig a)
include h

omit h [Request] [Design] [Forecast] in
private theorem exact_max {x y : K} (p : ExactPrice 0 x) (q : ExactPrice 0 y) :
    ExactPrice 0 (max x y) :=
  (le_total x y).elim (fun l => (max_eq_right l).symm ▸ q) (fun l => (max_eq_left l).symm ▸ p)

theorem guard_rate (c : a.Cell) : ExactPrice 0 (guard a c) :=
  exact_max .one (exact_max (h.tariff.α c).abs
    (exact_max (h.tariff.κ c).abs (h.tariff.β c).abs))

theorem lifts_guard : Lifts (guard a) :=
  .max (.const 1) (h.view.α.abs.max (h.view.κ.abs.max h.view.β.abs))

theorem radius_pos (c : a.Cell) : 0 < radius a c :=
  inv_pos.mpr (mul_pos h.pos guard_pos)

theorem radius_rate (c : a.Cell) : ExactPrice 0 (radius a c) := by
  simpa only [add_zero, neg_zero] using! (h.tariff.stretch.mul (h.guard_rate c)).inv

theorem lifts_radius_cell : Lifts (radius a) :=
  ((LiftsOn.const _).mul h.lifts_guard).inv (fun _ _ => (mul_pos h.pos guard_pos).ne')

private theorem tiny {x y z : K} (m : |z| ≤ radius a c)
    (p : x ≺ₖ a.stretch) (q : |y| ≤ guard a c) : x * y * z ≺ₖ 1 := by
  have q' : y ≲ₖ guard a c := .of_abs_le (q.trans (le_abs_self _))
  have m' : z ≲ₖ radius a c := .of_abs_le (m.trans (le_abs_self _))
  have g := (p.mul_bound q' guard_pos.ne').mul_bound m' (h.radius_pos c).ne'
  rwa [radius, mul_inv_cancel₀ (mul_pos h.pos guard_pos).ne'] at g

theorem locus {z : K} (m : |z| ≤ radius a c) : z ≺ₖ 1 := by
  simpa using h.tiny m h.long (show |(1:K)| ≤ guard a c by rw [abs_one]; exact guard_one)

theorem short (w : a.works c n.job) : a.s c n ≺ₖ a.stretch :=
  (h.center_seats w).2.1

theorem hinge_short (w : a.works c n.job) (m : |s - a.s c n| ≤ radius a c) :
    s ≺ₖ a.stretch :=
  strict_step (h.short w) ((h.locus m).trans h.long)

theorem price_short {x : K} (m : x ≺ₖ a.stretch) : Price 0 x :=
  price_iff_kbound.mpr (m.bound.up.trans (price_iff_kbound.mp h.stretch))

/-! ### Birth depth on the hinge -/

theorem D_pos : 0 < a.lamp.D := h.tariff.δ_pos.trans_le h.δ_le

theorem D_bound : a.lamp.D ≲ₖ b.δ := by
  refine kbound_iff.mpr ⟨2, by karith, ?_⟩
  rw [abs_of_pos h.D_pos, abs_of_pos h.tariff.δ_pos, map_ofNat]
  exact h.D_le.trans (mul_le_mul_of_nonneg_right (by karith) h.tariff.δ_pos.le)

private theorem tiny_space (w : a.works c r.node.job)
    (m : |q 3 - a.s c r.node| ≤ radius a c)
    (v : High 0 (a.intercept c r q)) :
    (a.lensAt c).α * (q 2 - a.x c r.node) ≺ₖ 1 := by
  have i : (a.lensAt c).α * a.intercept c r q ≺ₖ 1 :=
    strict (by simpa using (h.tariff.α c).price.mul_high v) ExactPrice.one.low
  have t := i.add (h.tiny m ((h.gap w).slope rfl) guard_α)
  rw [mul_comm (a.line c r).vX, mul_assoc, ← mul_add, h.intercept w (.inl rfl),
    sub_add_cancel] at t
  exact t

theorem hinge_pair (w : a.works c r.node.job)
    (m : |q 3 - a.s c r.node| ≤ radius a c)
    (v : High 0 (a.intercept c r q)) :
    Fuzzy (a.deep c q) (a.depth (a.birth c r.node)) ∧
    Fuzzy (a.depth (a.birth c r.node)) (a.deep c q) := by
  apply fuzzy_pair
  have t := h.tiny m ((h.hinge_short w m).add (h.short w)) guard_κ
  rw [mul_comm _ (a.lensAt c).κ, mul_assoc] at t
  have i := (h.tiny_space w m v).sub t
  have k := i.mul_bound ((h.D_bound.pow 2).trans (h.tall_bound w)) (h.tall w).ne_zero
  rw [one_mul, mul_comm] at k
  rw [show a.deep c q - _ = a.deep c q - a.deep c (a.center c r.node)
    by rw [(h.turf w).depth rfl], deep_diff]
  exact k

theorem hinge_port (w : a.works c r.node.job) (p : q ∈ Glass.patch)
    (m : |q 3 - a.s c r.node| ≤ radius a c)
    (v : High 0 (a.intercept c r q)) :
    Fuzzy ((a.lensAt c).port q 2) (a.depth (a.birth c r.node)) ∧
    Fuzzy (a.depth (a.birth c r.node)) ((a.lensAt c).port q 2) :=
  have g := h.hinge_pair w m v
  have l := h.tall w
  have d := h.deep_high c p
  ⟨g.1.perturb l d, g.2.perturb_right l d⟩

end Rig

/-! ### Travel toward hinge -/

def ride (a : Atlas b) (c : a.Cell) (r : Ray b.page) (q : KV 4) (s : K) :=
  move a c r q (s-q 3)

theorem ride_now : ride a c r q (q 3) = q := by
  rw [ride, move, sub_self, zero_smul, add_zero]

theorem rideY : ride a c r q s 3 = s := by rw [ride, Rig.moveY, add_sub_cancel]

theorem ride_intercept :
    a.intercept c r (ride a c r q s) = a.intercept c r q :=
  Rig.move_intercept _

omit [Request] [Design] [Forecast] in
private theorem side {x y z : K} (i : z ∈ Set.uIcc x y) (d : K) :
    0 ≤ d*(z-x) ∨ 0 ≤ d*(z-y) := by
  have f {x y : K} (l : x ≤ z) (r : z ≤ y) : 0 ≤ d*(z-x) ∨ 0 ≤ d*(z-y) :=
    (le_total 0 d).imp (fun g => mul_nonneg g (sub_nonneg.mpr l))
      (fun g => mul_nonneg_of_nonpos_of_nonpos g (sub_nonpos.mpr r))
  rcases Set.mem_uIcc.mp i with h|h
  · exact f h.1 h.2
  exact (f h.1 h.2).symm

omit [Request] [Design] [Forecast] in
private theorem tangent {v α k s t : K}
    (p : 0 ≤ k) (d : 0 ≤ (α*v-k*(2*s))*(s-t)) :
    0 ≤ α*((s-t)*v) - k*((s+t)*(s-t)) := by
  karith [d, p * sq_nonneg (s-t)]

namespace Rig
variable (h : Rig a)
include h

private theorem rise
    (g : 0 ≤ ((a.lensAt c).α * (a.line c r).vX - (a.lensAt c).κ * (2*s)) * (s-t)) :
    a.deep c (ride a c r q t) ≤ a.deep c (ride a c r q s) := by
  rw [← sub_nonneg, deep_diff, rideY, rideY]
  apply mul_nonneg (sq_nonneg _)
  rw [ride, ride, moveX, moveX, add_sub_add_left_eq_sub, ← sub_mul,
    sub_sub_sub_cancel_right]
  exact tangent (by karith [(abs_le.mp (h.lit c).κ_bound).1]) g

private theorem slope_span (c : a.Cell) (r : Ray b.page) (i : s ∈ Set.uIcc (q 3) t) :
    a.deep c q ≤ a.deep c (ride a c r q s) ∨
    a.deep c (ride a c r q t) ≤ a.deep c (ride a c r q s) := by
  rcases side i ((a.lensAt c).α * (a.line c r).vX - (a.lensAt c).κ * (2*s)) with g|g
  · left
    simpa only [ride_now] using h.rise (q := q) g
  exact .inr (h.rise g)

theorem ride_price (w : a.works c r.node.job) (p : q ∈ Glass.patch) (ps : Price 0 s) :
    Price 0 (ride a c r q s - q) :=
  h.move_price w q (ps.sub p.2)

theorem birth_ride (w : a.works c r.node.job) (p : q ∈ a.rowSeats c r)
    (m : |s - a.s c r.node| ≤ radius a c) :
    let p' := (a.lensAt c).port (ride a c r q s)
    Fuzzy (p' 2) (a.depth (a.birth c r.node)) ∧
      Fuzzy (a.depth (a.birth c r.node)) (p' 2) :=
  have i := p.1.1.1
  have ps := h.price_short (h.hinge_short w m)
  h.hinge_port w (patch_step i (h.ride_price w i ps))
    (by rwa [rideY]) (by rw [ride_intercept]; exact p.2)

omit h [Request] [Design] [Forecast] in
private theorem price_span {x y : K} (px : Price 0 x) (py : Price 0 y)
    (i : s ∈ Set.uIcc x y) : Price 0 s := by
  have g : |s| ≤ |x| ∨ |s| ≤ |y| := by
    rcases Set.mem_uIcc.mp i with f|f
    · exact le_max_iff.mp (abs_le_max_abs_abs f.1 f.2)
    exact (le_max_iff.mp (abs_le_max_abs_abs f.1 f.2)).symm
  exact g.elim px.of_abs_le py.of_abs_le

private theorem deep_span (w : a.works c r.node.job) (p : q ∈ a.rowSeats c r)
    (m : |t - a.s c r.node| ≤ radius a c) (i : s ∈ Set.uIcc (q 3) t) :
    Fuzzy ((a.lensAt c).port q 2) (a.deep c (ride a c r q s)) := by
  rcases h.slope_span c r i with g|g
  · exact (h.deep_pair p.1.1).2.trans_right g
  refine (h.born w p.1.1 p.2).2.trans (Fuzzy.trans_right ?_ g)
  exact (h.hinge_pair w (q := ride a c r q t)
    (by rwa [rideY]) (by rw [ride_intercept]; exact p.2)).2

theorem runway (w : a.works c r.node.job) (p : q ∈ a.rowSeats c r)
    (m : |t - a.s c r.node| ≤ radius a c) (i : s ∈ Set.uIcc (q 3) t) :
    let q' := ride a c r q s
    let port := (a.lensAt c).port
    q' ∈ a.rowSeats c r ∧ Price (0.8*b.d) (port q'-port q) ∧
      Fuzzy (port q 2) (port q' 2) := by
  have a₀ := p.1.1.1
  have d := h.ride_price w a₀ (price_span a₀.2 (h.price_short (h.hinge_short w m)) i)
  have a₁ := patch_step a₀ d
  obtain ⟨base, _, l⟩ := depth p.1.1.2
  have f := (h.deep_span w p m i).perturb_right l (h.deep_high c a₁)
  exact ⟨(h.born w (h.stalls_make a₁ (base.trans f))
    (by rw [ride_intercept]; exact p.2)).1, h.diameter c a₀ d, f⟩

end Rig

end

/-!
## Gluing inside masks

Suppose we use some cells (a liftable decision) and read values on
their screens. Assume agreement on overlaps. If any nonzero value
can be read through some used screen inside a mask not much larger
than required by the ray strips, then joint liftability at screen
readings suffices globally. Here is the gluing lemma.

Working via the pocket chart, we have a definite, detectable margin
in both spatial coordinates to play with, depending liftably on the
cell. Indeed the mask bounds and expansion to pocket coordinates give
a margin, and we use absolute radius tests from the angle pull.
-/

section

namespace Rig

private def margin (a : Atlas b) (c : a.Cell) (v : K) :=
  a.stretch * (v * (guard a c * a.stretch^2))

private def mx (a : Atlas b) (c : a.Cell) := margin a c (a.lamp.D^2)
private def my (a : Atlas b) (c : a.Cell) := margin a c a.lamp.D

variable (h : Rig a) {c : a.Cell}
include h

private theorem lifts_margin (v) : Lifts (fun c => margin a c v) :=
  (LiftsOn.const _).mul ((LiftsOn.const _).mul (h.lifts_guard.mul (.const _)))

private theorem cushion_pos (c : a.Cell) {v} (p : 0 < v) :
    0 < v * (guard a c * a.stretch^2) :=
  mul_pos p (mul_pos guard_pos (pow_pos h.pos _))

private theorem mx_pos (c : a.Cell) : 0 < mx a c :=
  mul_pos h.pos (h.cushion_pos c (pow_pos h.D_pos _))

private theorem my_pos (c : a.Cell) : 0 < my a c :=
  mul_pos h.pos (h.cushion_pos c h.D_pos)

private theorem margin_rate (c : a.Cell) {d : ℝ} {v} (p : ExactPrice d v) :
    ExactPrice d (margin a c v) := by
  simpa only [mul_zero, add_zero, zero_add] using!
    h.tariff.stretch.mul (p.mul ((h.guard_rate c).mul (exact_sq h.tariff.stretch)))

private theorem twice (c : a.Cell) {d : ℝ} {v x} (p : ExactPrice d v)
    (m : |x| < 2 * margin a c v) : Price d x := by
  have k := (exact_two.mul (h.margin_rate c p)).price
  rw [zero_add] at k
  exact k.of_abs_le (m.le.trans (le_abs_self _))

private theorem inside {d : ℝ} {v x y} (pv : 0 < v) (p : ExactPrice d v)
    (err : High d (x-y)) (m : y ≲ₖ v * (guard a c * a.stretch^2)) :
    |x| ≤ margin a c v := by
  have k := h.cushion_pos c pv
  have s : y ≺ₖ margin a c v :=
    (one_mul y) ▸ h.long.mul_bound m k.ne'
  have g := (strict_step s (strict err (h.margin_rate c p).low)).lt
  rw [margin, abs_of_pos (mul_pos h.pos k)] at g
  exact g.le

private theorem protected_port {q} (c : a.Cell) (m : q ∈ Glass.patch)
    (x : q 2 ≲ₖ a.stretch^2) (y : q 3 ≲ₖ a.stretch) :
    |(a.lensAt c).port q 2| ≤ mx a c ∧
    |(a.lensAt c).port q 3 - a.y c| ≤ my a c := by
  have bnd {z} (p : |z| ≤ guard a c) : z ≲ₖ guard a c :=
    .of_abs_le (p.trans (le_abs_self _))
  constructor
  · refine h.inside (pow_pos h.D_pos _) (exact_sq h.tariff.dilation) (h.deep_high c m) ?_
    exact (.mul .rfl (((bnd guard_α).mul x).sub ((bnd guard_κ).mul (y.pow 2))))
  · obtain ⟨job⟩ := (inferInstance : Nonempty (Job b.page))
    refine h.inside h.D_pos h.tariff.dilation
      ((h.write c job m).angle.high (by karith [h.d])) ?_
    rw [mul_assoc]
    have g := h.long.bound.mul y
    rw [one_mul, ← sq] at g
    exact .mul .rfl ((bnd guard_β).mul g)

private def gate (a : Atlas b) (z : KV 4 × a.Cell) : Prop :=
  |z.1 2| < 2 * mx a z.2 ∧ |a.pull z.2 z.1 3 - a.y z.2| < 2 * my a z.2

private def exclusion (a : Atlas b) (z : KV 4 × a.Cell) : Prop :=
  mx a z.2 < |z.1 2| ∨ my a z.2 < |a.pull z.2 z.1 3 - a.y z.2|

private theorem gates : DetectOn Set.univ (gate a) ∧ DetectOn Set.univ (exclusion a) := by
  have x : Lifts (fun z : KV 4 × a.Cell => |z.1 2|) := (LiftsOn.id.fst.apply 2).abs
  have y : Lifts (fun z : KV 4 × a.Cell => |a.pull z.2 z.1 3 - a.y z.2|) :=
    (LiftsOn.id.snd.pair LiftsOn.id.fst).post h.lifts_radius
  have u : Lifts (fun z : KV 4 × a.Cell => mx a z.2) :=
    LiftsOn.id.snd.post (h.lifts_margin _)
  have v : Lifts (fun z : KV 4 × a.Cell => my a z.2) :=
    LiftsOn.id.snd.post (h.lifts_margin _)
  exact ⟨.and (.lt x ((LiftsOn.const _).mul u)) (.lt y ((LiftsOn.const _).mul v)),
    .or (.lt u x) (.lt v y)⟩

private theorem open_gate {p} (g : gate a (p, c)) : a.pull c p ∈ a.window c := by
  refine ⟨?_, h.twice c h.tariff.dilation g.2⟩
  rw [pull_at (by decide)]
  exact h.twice c (exact_sq h.tariff.dilation) g.1

private theorem gates_cover {z} (n : ¬exclusion a z) : gate a z := by
  simp only [exclusion, not_or, not_lt] at n
  exact ⟨n.1.trans_lt (lt_two_mul_self (h.mx_pos _)),
    n.2.trans_lt (lt_two_mul_self (h.my_pos _))⟩

private theorem near {p q} (mp : p ∈ b.orifice) (mq : q ∈ Glass.patch)
    (e : a.screen c q = b.ann.pocketChart p)
    (x : q 2 ≲ₖ a.stretch^2) (y : q 3 ≲ₖ a.stretch) :
    ¬exclusion a (p, c) := by
  obtain ⟨u, v⟩ := h.pull_same mp (h.into c mq) e.symm
  rw [pull_at (by decide)] at u
  simp only [exclusion, not_or, not_lt, u, v]
  exact h.protected_port c mq x y

private def enter (a : Atlas b) (z : KV 4 × a.Cell) :=
  (a.lensAt z.2).back (a.pull z.2 z.1)

private theorem entrance {p} (mp : p ∈ b.orifice) (g : gate a (p, c)) :
    enter a (p, c) ∈ Glass.patch ∧
    a.screen c (enter a (p, c)) = b.ann.pocketChart p := by
  refine ⟨h.into_back c (h.open_gate g), ?_⟩
  simp only [Atlas.screen, enter]
  rw [h.right c (h.open_gate g)]
  exact (h.pull mp c).2

private theorem enter_lift : LiftsOn (enter a) {z | gate a z} := by
  have l : LiftsOn (fun z => a.pull z.2 z.1) {z : KV 4 × a.Cell | gate a z} :=
    h.lifts_pull.comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
      (fun _ g => (h.open_gate g).2.mono (by karith [h.d]))
  exact h.view.back.comp (LiftsOn.id.snd.pair l) (fun _ g => h.open_gate g)

theorem mask_descent [Geo.Locate] {A R B S : Type} [Reps A R] [Reps B S] [Zero B]
    {U : Set A} {useCell : A → a.Cell → Prop} {F : A → KV 4 → B}
    (useLift : LiftsOn (Function.uncurry useCell) (U ×ˢ Set.univ))
    (readable : ∀ i ∈ U, ∀ X, F i X ≠ 0 → ∃ c, useCell i c ∧
        ∃ q ∈ Glass.patch, a.screen c q = X ∧ q 2 ≲ₖ a.stretch^2 ∧ q 3 ≲ₖ a.stretch)
    (screen : LiftsOn (fun z : A × a.Cell × KV 4 => F z.1 (a.screen z.2.1 z.2.2))
      {z | z.1 ∈ U ∧ useCell z.1 z.2.1 ∧ z.2.2 ∈ Glass.patch}) :
    LiftsOn (Function.uncurry F) (U ×ˢ Set.univ) := by
  apply h.aperture.descent
  · intro i hi X hf
    obtain ⟨c, _, q, m, rfl, _⟩ := readable i hi X hf
    have w := h.into c m
    rw [Atlas.screen, h.level (h.win_here w)]
    exact w.1
  have use' : LiftsOn (fun z => useCell z.1.1 z.2) ((U ×ˢ b.orifice) ×ˢ Set.univ) :=
    useLift.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ hz => ⟨hz.1.1, trivial⟩)
  refine glue_zone 0 (.and use'.detect (h.gates.1.comp (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)
    (fun _ _ => trivial))) (.or use'.not.detect (h.gates.2.comp
    (LiftsOn.id.fst.snd.pair LiftsOn.id.snd) (fun _ _ => trivial))) ?_ ?_ ?_
  · exact fun _ _ _ => or_iff_not_imp_right.mpr fun k =>
      ⟨not_not.mp (fun g => k (.inl g)), h.gates_cover (fun g => k (.inr g))⟩
  · rintro ⟨i, p⟩ ⟨hi, mp⟩ hf
    obtain ⟨c, u, q, m, e, x, y⟩ := readable i hi _ hf
    exact ⟨c, not_or.mpr ⟨not_not.mpr u, h.near mp m e x y⟩⟩
  · refine (screen.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.pair
      (h.enter_lift.comp (LiftsOn.id.fst.snd.pair LiftsOn.id.snd) ?_))) ?_).congr ?_
    · exact fun _ g => g.2.2
    · exact fun _ g => ⟨g.1.1, g.2.1, (h.entrance g.1.2 g.2.2).1⟩
    · exact fun _ g => congrArg _ (h.entrance g.1.2 g.2.2).2

end Rig

end

/-! Masks and floor taper. -/

section

variable [ElemTheory]

omit [Request] [Design] [Forecast] in
theorem hol_switch (l : K) {d : ℝ} {r : K} (p : Low d r) (x : K) :
    Hol (fun y => K.smoothTransition ((y-l)/r)) (disc d x) := by
  refine (hol_smoothTransition ((x-l)/r)).comp ?_ ?_
  · simp only [div_eq_mul_inv]
    exact (Hol.id.sub (.const _)).mul (.const _)
  · intro y hy
    change High 0 (_ - _)
    rw [← sub_div, sub_sub_sub_cancel_right]
    simpa only [sub_self] using High.div hy p

/-- Turn on between baseboard and twice baseboard, well short of stepup. -/
theorem taper (b : Book) : ∃ f, b.Taper f := by
  have bp := Floor.base_pos b
  refine ⟨fun x => K.smoothTransition ((x-b.baseboard) / b.baseboard),
    ((LiftsOn.id.sub (.const _)).div (.const _) (fun _ _ => bp.ne')).smoothTransition,
    hol_switch _ (Floor.base_low b), fun _ => .smoothTransition _, ?_, ?_⟩
  · exact fun {_} hf => .of_le (le_of_not_gt fun g =>
      hf (K.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g.le) bp.le)))
  · intro x f
    have e : b.stepup = 10 * b.baseboard := by
      unfold Book.stepup Book.baseboard
      karith
    rw [e] at f
    have p := f.nonneg (mul_nonneg (by norm_num) bp.le)
    exact K.smoothTransition.one_of_one_le ((le_div_iff₀ bp).mpr (by karith [bp, f.two_mul p]))

namespace Mask

omit [Request] [Design] [Forecast]
variable {t r x : K}

private def half (t r x : K) := K.smoothTransition ((x - (-(t*r)))/r)
private def bump (t r x : K) := half t r x * half t r (-x)

omit [ElemTheory] in
private theorem inside (p : 0 < r) (h : bump t r x ≠ 0) : |x| ≤ t*r := by
  have v {y} (hy : half t r y ≠ 0) : -(t*r) ≤ y :=
    le_of_not_gt fun g => hy (K.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g.le) p.le))
  exact abs_le.mpr ⟨v (left_ne_zero_of_mul h), neg_le_neg_iff.mp (v (right_ne_zero_of_mul h))⟩

omit [ElemTheory] in
private theorem one (p : 0 < r) (h : |x| ≤ (t-1)*r) : bump t r x = 1 := by
  obtain ⟨l, u⟩ := abs_le.mp h
  have v {y} (hy : -((t-1)*r) ≤ y) : half t r y = 1 :=
    K.smoothTransition.one_of_one_le ((le_div_iff₀ p).mpr (by karith [hy]))
  rw [bump, v l, v (neg_le_neg u), mul_one]

omit [ElemTheory] in
private theorem one_inner (p : 0 < r) (h : x ≺ₖ r) : bump 2 r x = 1 := by
  apply one p
  have u := h.lt.le
  rw [abs_of_pos p] at u
  karith [u]

omit [ElemTheory] in
private theorem nest (p : 0 < r) (h : bump 2 r x ≠ 0) : bump 3 r x = 1 :=
  one p (by karith [inside p h])

omit [ElemTheory] in
private theorem outer (p : 0 < r) (h : bump 3 r x ≠ 0) : x ≲ₖ r := by
  rw [kbound_iff]
  refine ⟨3, by norm_num, ?_⟩
  rw [abs_of_pos p, map_ofNat]
  exact inside p h

omit [ElemTheory] in
private theorem lifts (t r : K) : Lifts (bump t r) := by
  have l : Lifts (half t r) := by
    unfold half
    simp only [div_eq_mul_inv]
    exact ((LiftsOn.id.sub (.const _)).mul (.const _)).smoothTransition
  exact l.mul (LiftsOn.id.neg.post l)

private theorem hol (t : K) (p : Low 0 r) (i : Fin 4) (q : KV 4) :
    Hol (fun v => bump t r (v i)) (disc 0 q) := by
  refine Hol.mul ((hol_switch _ p (q i)).comp (.apply .id i) ?_)
    ((hol_switch _ p (- q i)).comp (Hol.id.apply i).neg ?_)
  · exact fun _ h => High.apply h i
  · intro v h
    change High 0 (- v i - - q i)
    rw [neg_sub_neg, ← neg_sub]
    exact (High.apply h i).neg

end Mask

namespace Rig
open Mask

private def veil (a : Atlas b) (t : K) (_ : a.Cell) (q : KV 4) :=
  bump t (a.stretch^2) (q 2) * bump t a.stretch (q 3)

theorem mask [Geo.Locate] (h : Rig a) : ∃ f g, a.Mask f g := by
  have p := h.pos
  have p2 := pow_pos p 2
  have low := h.tariff.stretch.low
  have low2 := (exact_sq h.tariff.stretch).low
  rw [mul_zero] at low2
  have lift (t) : LiftsOn (Function.uncurry (veil a t)) (Set.univ ×ˢ Glass.patch) :=
    ((LiftsOn.id.snd.apply 2).post (lifts _ _)).mul ((LiftsOn.id.snd.apply 3).post (lifts _ _))
  have whole (t c q) : Hol (veil a t c) (disc 0 q) :=
    (hol t low2 2 q).mul (hol t low 3 q)
  refine ⟨veil a 2, veil a 3, lift _, lift _, ?_, ?_, ?_,
    fun _ => ⟨whole _ _ _, whole _ _ _⟩, ?_⟩
  · intro c q m
    rw [veil, one_inner p m.2.1, one_inner p2 m.2.2, mul_one]
  · intro c q _ g
    rw [veil, nest p2 (left_ne_zero_of_mul g), nest p (right_ne_zero_of_mul g), mul_one]
  · intro c q _ t z
    simp only [veil, slideX, slideY, and_self]
  · intro _ _ _ _ _ _ _ _ _ _ u read sc
    refine h.mask_descent u ?_ sc
    intro i hi X hf
    obtain ⟨c, g, q, m, e, n⟩ := read i hi X hf
    exact ⟨c, g, q, m, e, outer p2 (left_ne_zero_of_mul n), outer p (right_ne_zero_of_mul n)⟩

end Rig

end

/-!
## A schedule of hinges

Using the radius certified for spreading, here we build the actual
switches and schedules. The switches are jointly liftable and locally
analytic at price zero. The slope estimates are just Cauchy. This
takes care of all the licensing conditions. Readiness of the resulting
rails is treated next.
-/

section

open Classical in
def mode {m : Menu} (n : Node m) : Bool := decide (n.kind = .cut ∨ n.kind = .star)

def spanHalf (wide : Bool) (r : K) := if wide then r else 0

def hinge (a : Atlas b) (c : a.Cell) (n : Node b.page) : Hinge where
  left := a.s c n - spanHalf (mode n) (radius a c)
  right := a.s c n + spanHalf (mode n) (radius a c)
  switch x := if mode n then K.smoothTransition
    ((x - (a.s c n - radius a c/2)) / radius a c) else 0

def sample (a : Atlas b) (p : Bool) (c : a.Cell) (n : Node b.page) : K → K → K :=
  Sweep.sample a.stretch (mode n) p (hinge a c n).left

def plan (a : Atlas b) : Schedule a where
  hinge := hinge a
  sample := sample a
  weightC p c n x t :=
    Sweep.wC a.stretch (mode n) p ((hinge a c n).slope (sample a p c n x t))
  weightT p c n x t :=
    Sweep.wT a.stretch (mode n) p (hinge a c n).left x
      ((hinge a c n).switch (sample a p c n x t))

omit [Zoom] in
theorem mode_iff {m : Menu} {n : Node m} :
    mode n = true ↔ n.kind = .cut ∨ n.kind = .star := by
  simp only [mode, decide_eq_true_eq]

variable {c : a.Cell} {n : Node b.page} {x : K}

theorem spot (m : mode n = false) (c : a.Cell) :
    (hinge a c n).left = a.s c n ∧ (hinge a c n).right = a.s c n ∧
    (hinge a c n).switch = fun _ => 0 := by
  simp [hinge, m, spanHalf]

theorem price_switch (c : a.Cell) (n : Node b.page) (x : K) :
    Price 0 ((hinge a c n).switch x) := by
  simp only [hinge]
  split
  · exact .smoothTransition _
  · exact Price.zero

namespace Rig
variable (h : Rig a)
include h

theorem spread (m : mode n) (c : a.Cell) : (hinge a c n).left < (hinge a c n).right := by
  simp only [hinge, spanHalf, m, ite_true]
  karith [h.radius_pos c]

theorem ends (c : a.Cell) (n : Node b.page) :
    (hinge a c n).left ≤ (hinge a c n).right := by
  cases m : mode n
  · rw [(spot m c).1, (spot m c).2.1]
  exact (h.spread m c).le

theorem fits (m : x ∈ (plan a).interval c n) : |x - a.s c n| ≤ radius a c := by
  have t : spanHalf (mode n) (radius a c) ≤ radius a c := by
    unfold spanHalf
    split
    · exact le_rfl
    exact (h.radius_pos c).le
  apply le_trans _ t
  exact abs_sub_le_iff.mpr ⟨(sub_le_iff_le_add').mpr m.2, (sub_le_comm).mp m.1⟩

theorem fits_left (c : a.Cell) (n : Node b.page) :
    |(hinge a c n).left - a.s c n| ≤ radius a c :=
  h.fits ⟨le_rfl, h.ends _ _⟩

theorem fits_right (c : a.Cell) (n : Node b.page) :
    |(hinge a c n).right - a.s c n| ≤ radius a c :=
  h.fits ⟨h.ends _ _, le_rfl⟩

private theorem buffer {x y} (c : a.Cell) (d : High 0 (y-x)) :
    |y-x| ≤ radius a c/2 := by
  have l := ((h.radius_rate c).div exact_two).low
  rw [sub_self] at l
  have g := d.abs_lt l
  rw [abs_of_pos (half_pos (h.radius_pos c))] at g
  exact g.le

omit h [Request] [Design] [Forecast] in
private theorem flat {w : Hinge} {k : K} (e : ∀ y ∈ disc 0 x, w.switch y = k) :
    w.switch x = k ∧ w.slope x = 0 :=
  ⟨e _ mem_disc_self, (difZ_congr (g := fun _ => k) ⟨0, fun _ => e _⟩ 1).trans (difZ_const ..)⟩

theorem pre (m : mode n) (l : x ≤ (hinge a c n).left) :
    (hinge a c n).switch x = 0 ∧ (hinge a c n).slope x = 0 := by
  refine flat fun y d => ?_
  simp only [hinge, spanHalf, m, ite_true] at l ⊢
  refine K.smoothTransition.zero_of_nonpos ((div_le_iff₀ (h.radius_pos c)).mpr ?_)
  karith [l, (abs_le.mp (h.buffer c d)).2]

theorem post (m : mode n) (l : (hinge a c n).right ≤ x) :
    (hinge a c n).switch x = 1 ∧ (hinge a c n).slope x = 0 := by
  refine flat fun y d => ?_
  simp only [hinge, spanHalf, m, ite_true] at l ⊢
  refine K.smoothTransition.one_of_one_le ((le_div_iff₀ (h.radius_pos c)).mpr ?_)
  karith [l, (abs_le.mp (h.buffer c d)).1]

variable [ElemTheory]

theorem switch_hol (c : a.Cell) (n : Node b.page) (x) :
    Hol (hinge a c n).switch (disc 0 x) := by
  simp only [hinge]
  cases mode n
  · exact .const _
  exact hol_switch _ (h.radius_rate c).low x

variable [ArcTheory]

private theorem holo (c : a.Cell) (n : Node b.page) (x) :
    Hol (hinge a c n).switch (disc 0 x) ∧ Hol (hinge a c n).slope (disc 0 x) :=
  have t := h.switch_hol c n x
  ⟨t, t.hol_difZ_const (.disc ..) _⟩

private theorem price_slope (c : a.Cell) (n : Node b.page) (x : K) :
    Price 0 ((hinge a c n).slope x) := by
  simpa only [add_zero, sub_zero] using! (h.switch_hol c n x).price_difZ_disc
    (fun _ _ => price_switch ..) mem_disc_self Price.one

theorem licensed (w : a.works c n.job) : (plan a).Licensed c n where
  ends := h.ends _ _
  locus m := h.locus (h.fits m)
  hol := h.holo c n
  price x := ⟨price_switch .., h.price_slope c n x⟩
  spot p := spot ((Bool.not_eq_true _).mp (mt mode_iff.mp p)) c
  spread p :=
    have m := mode_iff.mpr p
    ⟨h.spread m c, fun _ l => (h.pre m l).1, fun _ l => (h.post m l).1⟩
  sample_price p _ t g :=
    Sweep.price_sample h.stretch (h.price_short (h.hinge_short w (h.fits_left _ _))) g p t
  sample_width p t _ _ := Sweep.width p t
  weight p t s _ := Sweep.weight (h.holo c n) p t s
  fixed f p t s := by
    simp only [plan, sample, mode_iff.mpr f]
    exact Sweep.fixed p t s

end Rig

/-! ### Joint liftability -/

namespace Rig
variable {A R : Type} [Reps A R]
  {e : A → a.Cell} {e' : A → Node b.page} {f g : A → K}
  (h : Rig a) (u : Lifts e) (v : Lifts e')
include h u v

private theorem span_lifts : Lifts (fun z => spanHalf (mode (e' z)) (radius a (e z))) :=
  Sweep.choose (v.standard mode) (u.post h.lifts_radius_cell) (.const 0)

theorem left_lifts : Lifts (fun z => (hinge a (e z) (e' z)).left) :=
  (look (u.post h.read.s) v).sub (h.span_lifts u v)

theorem right_lifts : Lifts (fun z => (hinge a (e z) (e' z)).right) :=
  (look (u.post h.read.s) v).add (h.span_lifts u v)

theorem switch_lifts (F : Lifts f) : Lifts (fun z => (hinge a (e z) (e' z)).switch (f z)) :=
  have l := u.post h.lifts_radius_cell
  have k := (look (u.post h.read.s) v).sub (l.div (.const 2) (by intros; norm_num))
  Sweep.choose (v.standard mode)
    ((F.sub k).div l (fun _ _ => (h.radius_pos _).ne')).smoothTransition (.const _)

theorem sample_lifts (F : Lifts f) (G : Lifts g) (p) :
    Lifts (fun z => sample a p (e z) (e' z) (f z) (g z)) :=
  Sweep.sample_lifts (v.standard mode) (h.left_lifts u v) F G p

theorem weightT_lifts (F : Lifts f) (G : Lifts g) (p) :
    Lifts (fun z => (plan a).weightT p (e z) (e' z) (f z) (g z)) :=
  Sweep.wT_lifts (v.standard mode) (h.left_lifts u v) F
    (h.switch_lifts u v (h.sample_lifts u v F G p)) p

variable [ElemTheory] [TransferTheory] [FilterTheory]

theorem slope_lifts (F : Lifts f) : Lifts (fun z => (hinge a (e z) (e' z)).slope (f z)) := by
  refine LiftsOn.difZ_family ?_ (fun _ _ => h.switch_hol ..) F (.const 1)
  exact (h.switch_lifts (LiftsOn.id.fst.post u) (LiftsOn.id.fst.post v)
    LiftsOn.id.snd).mono (Set.subset_univ _)

theorem weightC_lifts (F : Lifts f) (G : Lifts g) (p) :
    Lifts (fun z => (plan a).weightC p (e z) (e' z) (f z) (g z)) :=
  Sweep.wC_lifts (v.standard mode) (h.slope_lifts u v (h.sample_lifts u v F G p)) p

end Rig

end

/-!
## The scheduled rails

We can now validate readiness. The runway lemma verifies the spanning,
extent and birth conditions. The rails fit within a sweep at stretch
radius since the hinge lies well within that stretch. This gives the
sample condition and integral formulas. Finally, the goodness assumptions
for the primitive are direct to check.
-/

section

namespace Rig
variable {c : a.Cell} {r : Ray b.page} {q : KV 4}
  (h : Rig a) (w : a.works c r.node.job) (m : q ∈ a.rowSeats c r)
include h w m

private theorem travel {s} (i : s ∈ (plan a).span c r.node (q 3)) :
    let q' := ride a c r q s
    let port := (a.lensAt c).port
    q' ∈ a.rowSeats c r ∧ Price (0.8*b.d) (port q'-port q) ∧
      Fuzzy (port q 2) (port q' 2) :=
  i.elim (h.runway w m (h.fits_left ..)) (h.runway w m (h.fits_right ..))

private theorem travel_near {s} (d : High 0 (s - q 3)) :
    ride a c r q s ∈ a.rowSeats c r := by
  refine h.layout.wide r w m ?_
  rw [ride, move, add_sub_cancel_left]
  simpa using d.smul_price (h.ruling w)

omit w m in
private theorem within {x y : K} (p : x ≺ₖ a.stretch) (t : y ≺ₖ a.stretch) :
    x - y ≤ a.stretch := by
  have g := (p.sub t).lt
  rw [abs_of_pos h.pos] at g
  exact (le_abs_self _).trans g.le

variable [ElemTheory] [TransferTheory] [FilterTheory]

private theorem fit :
    Sweep.Fit a.stretch (mode r.node) ((plan a).rail c r q) := by
  have l := h.hinge_short w (h.fits_left ..)
  have u := h.hinge_short w (h.fits_right ..)
  have t := m.1.2.1
  exact {
    stretch := h.stretch
    nonneg := h.pos.le
    left := h.price_short l
    right := h.price_short u
    now := h.price_short t
    switch := h.switch_lifts (.const c) (.const r.node) .id
    slope := h.slope_lifts (.const c) (.const r.node) .id
    spot := fun g =>
      ⟨(spot g c).2.1.trans (spot g c).1.symm, (spot g c).2.2⟩
    pre := fun g _ => h.pre g
    post := fun g _ => h.post g
    lo := sub_le_comm.mp (h.within t l)
    hi := sub_le_iff_le_add'.mp (h.within u t)
  }

variable [ArcTheory]

private theorem good (v : ℝ) (hv : 0 ≤ v) :
    ((plan a).rail c r q).Good v (a.rowSeats c r) q := by
  have f := h.fit w m
  have g := neg_nonpos.mpr hv
  exact {
    here := ride_now
    left := fun _ i => (h.travel w m (.inl (by rw [Set.uIcc_comm] at i; exact i))).1
    right := fun _ i => (h.travel w m (.inr (by rw [Set.uIcc_comm] at i; exact i))).1
    near := ⟨0, fun _ => h.travel_near w m⟩
    maps := fun _ i => i
    curve := (LiftsOn.const q).add ((LiftsOn.id.sub (.const _)).smul (.const _))
    switch := f.switch.mono (Set.subset_univ _)
    slope := f.slope.mono (Set.subset_univ _)
    hasDifZ := fun x _ => HolAt.hasDifZ ⟨_, h.switch_hol c r.node x⟩ 1
    price_left := (f.now.sub f.left).mono g
    price_right := (f.now.sub f.right).mono g
    price_switch := fun x _ => (price_switch c r.node x).mono g
  }

variable [IntegrationTheory]

private theorem rail_ready : (plan a).Ready c r q where
  good := h.good w m
  spans _ i := (h.travel w m i).1
  extent _ i := (h.travel w m i).2
  birth _ i := h.birth_ride w m (h.fits i)
  sample _ _ := (h.fit w m).support
  average _ := (h.fit w m).average
  take _ := (h.fit w m).take

omit w m

theorem schedule : (plan a).Valid where
  licensed _ _ := h.licensed
  ready _ _ w _ m := h.rail_ready w m
  left := h.left_lifts LiftsOn.id.fst LiftsOn.id.snd
  right := h.right_lifts LiftsOn.id.fst LiftsOn.id.snd
  switch := h.switch_lifts LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd
  slope := h.slope_lifts LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd
  sample := h.sample_lifts LiftsOn.id.fst LiftsOn.id.snd.fst
    LiftsOn.id.snd.snd.fst LiftsOn.id.snd.snd.snd
  weightC := h.weightC_lifts LiftsOn.id.fst LiftsOn.id.snd.fst
    LiftsOn.id.snd.snd.fst LiftsOn.id.snd.snd.snd
  weightT := h.weightT_lifts LiftsOn.id.fst LiftsOn.id.snd.fst
    LiftsOn.id.snd.snd.fst LiftsOn.id.snd.snd.snd

end Rig

end

end Showtime
end

/-!
## Show geometry: proof assembly

We have established the aperture lemma, seating and recognition results,
incidence layout and weather estimates, and designed all auxiliary masks
and schedules. Together these prove the show Geometry theorem, using just
a small part (`Rig`) of the atlas record.
-/

namespace Showtime

open ZoomCalc Place
variable [Request] [Design] [Forecast] [ElemTheory] [TransferTheory] [FilterTheory]
  [ArcTheory] [IntegrationTheory] [Geo.Locate]

theorem Rig.geometry [Zoom] {b : Book} {j : Jar b} (h : Rig j.a) : j.Geometry where
  aperture := h.aperture
  atlas := h.seating
  seating := h.jar
  weather := h.weather
  layout := h.layout
  move _ _ w _ m _ p := h.move_mark w m p
  taper := taper b
  mask := h.mask
  schedule := ⟨_, h.schedule⟩

theorem showtime [FrameTheory] : ShowtimeTheory where
  geometry := fun h => (Rig.of_record h).geometry

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Showtime.showtime

end Showtime

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
