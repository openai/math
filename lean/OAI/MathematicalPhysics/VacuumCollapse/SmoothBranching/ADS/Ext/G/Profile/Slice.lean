module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Signal projections

Algebraic rules of the signal decomposition and other angular projections.
Includes price estimates and commutation with physical-variable derivatives,
to use also with fields in the profile systems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option backward.split false

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastAdd

variable [Zoom]

open Classical

/-! ## Dependence on sets of angles -/

theorem Held.keep {s θ} (h : Held s θ) : keep s θ = θ := by
  funext i
  rw [keep_apply]
  split
  · rfl
  · exact (h i ‹_›).symm

theorem held_keep (s θ) : Held s (keep s θ) :=
  fun _ hi => (keep_apply ..).trans (ite_eq_right hi)

theorem cartInt_keep {k} (h : CartInt k) (s) : CartInt (keep s k) := by
  rw [cartInt_ang] at h ⊢
  intro i
  rw [keep_apply]
  split
  · exact h i
  · exact .zero

namespace Ignores

variable {B : Type} {s t : Set Pin} {f : Ang → B}

theorem eq (h : Ignores s f) {θ ρ} (e : ∀ i, i ∉ s → θ i = ρ i) :
    f θ = f ρ :=
  (congrArg f (add_sub_cancel ρ θ).symm).trans
    (h ρ (θ-ρ) (fun i hi => sub_eq_zero.mpr (e i hi)))

theorem mono (h : Ignores s f) (ht : t ⊆ s) : Ignores t f :=
  fun _ _ hu => h _ _ (fun _ hi => hu _ (mt (@ht _) hi))

theorem union (h : Ignores s f) (k : Ignores t f) : Ignores (s ∪ t) f := by
  intro θ δ hv
  refine Eq.trans (k.eq ?_) (h θ (keep s δ) (held_keep _ _))
  intro i hi
  simp only [Pi.add_apply, keep_apply]
  split
  · rfl
  · rw [hv i (by simp [*])]

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem proj (h : Ignores s f) (t) : Ignores s (proj t f) := by
  intro θ δ hv
  rw [← proj_translate, funext fun ρ => h ρ _ hv]

theorem slice (h : Ignores s f) (u) : Ignores s (slice u f) := by
  intro θ δ hv
  rw [← slice_translate, funext fun ρ => h ρ _ hv]

end Ignores

/-! ## Periodic fields -/

/-- Realizations of fields on the torus. -/
structure Torus {B R : Type} [Reps B R] (f : Ang → B) : Prop where
  lift : Lifts f
  periodic : PeriodicZ f

namespace Torus

section

variable {B R : Type} [Reps B R] {f : Ang → B}

theorem const (b : B) : Torus (fun _ => b) := ⟨.const b, fun _ _ _ => rfl⟩

theorem translate (h : Torus f) (δ) : Torus (fun θ => f (θ + δ)) where
  lift := h.lift.comp (.add .id (.const _)) (fun _ _ => trivial)
  periodic θ k hk := by
    simp only [add_right_comm θ k]
    exact h.periodic _ k hk

theorem pull (h : Torus f) (L : Ang →ₗ[K] Ang)
    (g : ∀ k, CartInt k → CartInt (L k)) :
    Torus (fun θ => f (L θ)) where
  lift := h.lift.comp (.linear .id L) (fun _ _ => trivial)
  periodic θ k hk := by
    simp only [map_add]
    exact h.periodic _ _ (g k hk)

theorem rewire (h : Torus f) (σ) : Torus (fun θ => f (rewire σ θ)) :=
  h.pull _ (fun _ hk => cartInt_rewire _ hk)

theorem swap (h : Torus f) : Torus (fun θ => f (swap θ)) := h.rewire _

theorem double (h : Torus f) : Torus (fun θ => f (double θ)) := h.rewire _

theorem keep (h : Torus f) (s θ) : Torus (fun δ => f (θ + keep s δ)) := by
  simpa only [add_comm _ θ] using
    (h.translate θ).pull (Profile.keep s) (fun _ hk => cartInt_keep hk _)

variable [AddCommGroup B]

theorem zero : Torus (0 : Ang → B) := .const _

variable [AddCommGroup R] [RepsGroup B R] {g : Ang → B}

theorem add (h : Torus f) (j : Torus g) : Torus (f + g) :=
  ⟨h.lift.add j.lift, fun θ k hk => by simp [h.periodic θ k hk, j.periodic θ k hk]⟩

theorem sub (h : Torus f) (j : Torus g) : Torus (f - g) :=
  ⟨h.lift.sub j.lift, fun θ k hk => by simp [h.periodic θ k hk, j.periodic θ k hk]⟩

theorem sum {ι : Type*} {s : Finset ι} {g : ι → Ang → B} (h : ∀ j ∈ s, Torus (g j)) :
    Torus (∑ j ∈ s, g j) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | cons j s _ ih =>
    rw [Finset.sum_cons]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

end
end Torus

section

variable {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {f : Ang → B}

theorem Torus.linear {C R : Type} [AddCommGroup C] [Module K C]
    [Reps C R] [AddCommGroup R] [SMul ℝ R] [RepsGroup C R] [RepsSMul K ℝ C R]
    (h : Torus f) (L : B →ₗ[K] C) :
    Torus (fun θ => L (f θ)) :=
  ⟨h.lift.linear L, fun _ _ hk => congrArg L (h.periodic _ _ hk)⟩

variable [IntegrationTheory]

theorem Torus.avg_translate (h : Torus f) (δ) : avg (fun θ => f (θ + δ)) = avg f :=
  unitZ_translate δ h.periodic h.lift

theorem Torus.slice_low (h : Torus f) : slice .low f = fun _ => avg f := by
  funext θ
  simp only [slice_low_apply, add_comm θ, h.avg_translate]

theorem Torus.ignores_proj (h : Torus f) (s) : Ignores s (proj s f) := by
  intro θ δ hd
  simpa only [proj_apply, map_add, hd.keep, add_comm _ δ, ← add_assoc] using
    (h.keep s θ).avg_translate δ

theorem Torus.proj_eq_iff (h : Torus f) (s) : proj s f = f ↔ Ignores s f :=
  ⟨fun e => e ▸ h.ignores_proj s, Ignores.proj_eq⟩

variable [GenericTheory]

/-! ## Price estimates -/

theorem price_avg (h : Lifts f) {p} (j : ∀ θ, Price p (f θ)) : Price p (avg f) := by
  rw [← zero_add p]
  exact price_integralZ_finite (by simp; exact .one)
    (h.mono (Set.subset_univ _)) (fun θ _ => j θ)

theorem price_proj (h : Lifts f) {p} (j : ∀ θ, Price p (f θ)) (s θ) :
    Price p (proj s f θ) :=
  price_avg (h.comp (.add (.const θ) (.linear .id (keep s))) (fun _ _ => trivial))
    (fun _ => j _)

theorem price_slice (h : Lifts f) {p} (j : ∀ θ, Price p (f θ)) (s θ) :
    Price p (slice s f θ) := by
  induction s using Signal.wf.induction with
  | h s ih =>
    rw [slice_eq_apply]
    exact (price_proj h j _ θ).sub (.sum (fun t ht => ih t (Finset.mem_filter.mp ht).2))

/-! ## Projection algebra -/

theorem Torus.projected (h : Torus f) (s) : Torus (proj s f) where
  lift := LiftsOn.integralZ_finite
    (h.lift.comp (.add LiftsOn.id.fst (.linear LiftsOn.id.snd _)) (fun _ _ => trivial))
  periodic θ k hk := by
    simp only [proj_apply, add_right_comm θ k, fun ρ => h.periodic ρ k hk]

theorem Torus.sliced (h : Torus f) (s) : Torus (slice s f) := by
  induction s using Signal.wf.induction with
  | h s ih =>
    rw [slice_eq]
    exact (h.projected _).sub (.sum (fun t ht => ih t (Finset.mem_filter.mp ht).2))

theorem proj_comm (h : Lifts f) (s t) : proj s (proj t f) = proj t (proj s f) := by
  funext θ
  simp only [proj_apply, avg_apply]
  rw [integralZ_swap_finite]
  · simp only [add_right_comm θ]
  · exact h.comp (.add (.add (.const θ) (.linear LiftsOn.id.fst _))
      (.linear LiftsOn.id.snd _)) (fun _ _ => trivial)

theorem Torus.proj_proj (h : Torus f) (s t) : proj s (proj t f) = proj (s ∪ t) f := by
  have g := h.ignores_proj (s ∪ t)
  have k := ((h.projected t).ignores_proj s).union ((h.ignores_proj t).proj s)
  rw [← k.proj_eq, proj_comm (h.projected t).lift, proj_comm h.lift,
    (g.mono Set.subset_union_right).proj_eq, (g.mono Set.subset_union_left).proj_eq]

theorem proj_slice_comm (h : Lifts f) (s t) : proj s (slice t f) = slice t (proj s f) := by
  refine Signal.of_sums (g := fun u => proj s (slice u f))
    (h := fun u => slice u (proj s f)) (fun u => ?_) t
  rw [← map_sum, sum_slice_le, sum_slice_le, proj_comm h]

omit [Zoom] [IntegrationTheory] [GenericTheory] in
theorem Signal.tail_inf (s t : Signal) : (s ⊓ t).tail = s.tail ∪ t.tail := by
  ext i
  change min (s i.leg) (t i.leg) < i.layer ↔ _
  exact min_lt_iff

theorem Torus.slice_proj (h : Torus f) (s t : Signal) :
    slice s (proj t.tail f) = if s ≤ t then slice s f else 0 := by
  refine Signal.of_sums (g := fun u => slice u (proj t.tail f))
    (h := fun u => if u ≤ t then slice u f else 0) (fun u => ?_) s
  rw [sum_slice_le, h.proj_proj, ← Signal.tail_inf, ← sum_slice_le,
    ← Finset.sum_filter, Finset.filter_filter]
  simp only [le_inf_iff]

theorem Torus.proj_slice (h : Torus f) (t s : Signal) :
    proj t.tail (slice s f) = if s ≤ t then slice s f else 0 := by
  rw [proj_slice_comm h.lift, h.slice_proj]

theorem Torus.slice_slice (h : Torus f) (s t) :
    slice s (slice t f) = if s = t then slice t f else 0 := by
  refine Signal.of_sums (g := fun u => slice u (slice t f))
    (h := fun u => if u = t then slice t f else 0) (fun u => ?_) s
  rw [sum_slice_le, h.proj_slice]
  simp

theorem Torus.slice_self (h : Torus f) (s) : slice s (slice s f) = slice s f := by
  rw [h.slice_slice, ite_eq_left rfl]

theorem Torus.avg_slice (h : Torus f) (s) :
    avg (slice s f) = if s = .low then avg f else 0 := by
  have e := congrFun (h.slice_slice .low s) 0
  rw [(h.sliced s).slice_low] at e
  by_cases h' : s = .low
  · subst s; rw [ite_eq_left rfl, h.slice_low, avg_const]
  · rw [ite_eq_right h']
    rw [ite_eq_right (Ne.symm h')] at e
    exact e

theorem Torus.ignores_iff (h : Torus f) (s : Signal) :
    Ignores s.tail f ↔ ∀ t, ¬ t ≤ s → slice t f = 0 := by
  refine (h.proj_eq_iff _).symm.trans ⟨?_, ?_⟩
  · intro e t ht
    rw [← e, h.slice_proj, ite_eq_right ht]
  intro hx
  rw [← sum_slice_le, Finset.sum_filter]
  refine Eq.trans ?_ (sum_slice _)
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split
  · rfl
  · exact (hx t ‹_›).symm

theorem Torus.ignores_slice (h : Torus f) (s : Signal) : Ignores s.tail (slice s f) := by
  rw [← (h.sliced s).proj_eq_iff, h.proj_slice, ite_eq_left le_rfl]

end

/-! ## Spacetime fields -/

section

variable {X B C : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {f g : Ang → X → B} {s : Signal} {D : Set X}

theorem map_sectionOf (L : B →ₗ[K] C) (s) (f : Ang → X → B) (θ x) :
    L (sectionOf s f θ x) = sectionOf s (fun ρ y => L (f ρ y)) θ x :=
  map_slice L s _ _

theorem sectionOf_eq (s) (f : Ang → X → B) (θ) :
    sectionOf s f θ = fun x => proj s.tail (fun ρ => f ρ x) θ -
      ∑ t with t < s, sectionOf t f θ x :=
  funext fun _ => slice_eq_apply ..

theorem sectionOf_const (s) (b : X → B) :
    sectionOf s (fun _ => b) = if s = .low then fun _ : Ang => b else 0 := by
  funext θ x
  rw [sectionOf_apply, slice_const]
  split <;> rfl

theorem sum_sectionOf_apply (f : Ang → X → B) (θ x) :
    ∑ s, sectionOf s f θ x = f θ x := sum_slice_apply _ _

namespace PureOn

theorem slice_eq (h : PureOn s f D) {x} (hx : x ∈ D) :
    slice s (fun θ => f θ x) = (fun θ => f θ x) := funext (h x hx)

theorem restrict (h : PureOn s f D) {E} (u : E ⊆ D) : PureOn s f E :=
  fun x hx => h x (u hx)

theorem congr (h : PureOn s f D) (e : ∀ θ, ∀ x ∈ D, f θ x = g θ x) :
    PureOn s g D := by
  intro x hx θ
  rw [← sectionOf_congr s (fun ρ => e ρ x hx), h x hx, e θ x hx]

theorem comp (h : PureOn s f D) {Y : Type} {E : Set Y} {j} (u : Set.MapsTo j E D) :
    PureOn s (fun θ x => f θ (j x)) E :=
  fun _ hx => h _ (u hx)

theorem zero : PureOn s (0 : Ang → X → B) D := by
  intro x hx θ
  rw [map_zero]

theorem const (b : X → B) : PureOn .low (fun _ => b) D := by
  intro x hx θ
  rw [sectionOf_const, ite_eq_left rfl]

theorem add (h : PureOn s f D) (j : PureOn s g D) : PureOn s (f+g) D := by
  intro x hx θ
  simp only [map_add, Pi.add_apply, h x hx, j x hx]

theorem sub (h : PureOn s f D) (j : PureOn s g D) : PureOn s (f-g) D := by
  intro x hx θ
  simp only [map_sub, Pi.sub_apply, h x hx, j x hx]

theorem map (h : PureOn s f D) (L : X → B →ₗ[K] C) :
    PureOn s (fun θ x => L x (f θ x)) D := by
  intro x hx θ
  rw [sectionOf_apply, ← map_slice, h.slice_eq hx]

end PureOn

variable [IntegrationTheory] {R : Type} [Reps B R] [AddCommGroup R]
  [Module ℝ R] [RepsCart B R] {x : X}

theorem sectionOf_low (h : Torus (fun θ => f θ x)) (θ) :
    sectionOf .low f θ x = average f x := congrFun h.slice_low θ

variable [GenericTheory]

theorem pureOn_sectionOf (h : ∀ x ∈ D, Torus (fun θ => f θ x)) (s) :
    PureOn s (sectionOf s f) D :=
  fun x hx θ => congrFun ((h x hx).slice_self s) θ

theorem sectionOf_sectionOf (h : Torus (fun θ => f θ x)) (s t θ) :
    sectionOf s (sectionOf t f) θ x = if s = t then sectionOf t f θ x else 0 := by
  simp only [sectionOf_apply]
  change slice s (slice t _) θ = _
  rw [h.slice_slice]
  split <;> rfl

theorem average_sectionOf (h : Torus (fun θ => f θ x)) (s) :
    average (sectionOf s f) x = if s = .low then average f x else 0 :=
  h.avg_slice s

theorem PureOn.section (h : PureOn s f D) (hx : x ∈ D)
    (u : Torus (fun θ => f θ x)) (t θ) :
    sectionOf t f θ x = if t = s then f θ x else 0 := by
  rw [← sectionOf_congr t (h x hx), sectionOf_sectionOf u, h x hx]

end

/-! ## Differentiating projections -/

section

variable [IntegrationTheory]
  {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {X : Type} [Arcs X]
  {f : Ang → X → B} {D : Set X}
variable (hf : ∀ θ, Hol (f θ) D) (hl : ∀ x ∈ D, Lifts (fun θ => f θ x))
include hf hl

theorem hol_average : Hol (average f) D :=
  hol_integralZ (fun θ _ => hf θ) (fun x hx => (hl x hx).integrableZ unitZ)

omit hf [IntegrationTheory] [Arcs X] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] in
private theorem lifts_shift (s θ) (x) (hx : x ∈ D) :
    Lifts (fun δ => f (θ + keep s δ) x) :=
  (hl x hx).comp (.add (.const _) (.linear .id _)) (fun _ _ => trivial)

theorem hol_proj (s θ) : Hol (fun x => proj s (fun ρ => f ρ x) θ) D :=
  hol_average (fun _ => hf _) (lifts_shift hl s θ)

theorem hol_sectionOf (s θ) : Hol (sectionOf s f θ) D := by
  induction s using Signal.wf.induction with
  | h s ih =>
    rw [sectionOf_eq]
    exact (hol_proj hf hl _ θ).sub (.sum (fun t ht => ih t (Finset.mem_filter.mp ht).2))

variable [AddCommGroup X] [Module K X] [Prices X] [Cart X] {x : X} (hx : NearZ x D)
include hx

theorem hasDifZ_average (v) :
    HasDifZ (average f) x v (avg (fun θ => difZ (f θ) x v)) :=
  hasDifZ_integralZ_finite_hol (fun θ _ => hf θ)
    (fun y hy => (hl y hy).mono (Set.subset_univ _)) hx v

theorem hasDifZ_proj (s θ v) :
    HasDifZ (fun y => proj s (fun ρ => f ρ y) θ) x v
      (proj s (fun ρ => difZ (f ρ) x v) θ) :=
  hasDifZ_average (fun _ => hf _) (lifts_shift hl s θ) hx v

theorem hasDifZ_sectionOf (s θ v) :
    HasDifZ (sectionOf s f θ) x v
      (sectionOf s (fun ρ y => difZ (f ρ) y v) θ x) := by
  induction s using Signal.wf.induction with
  | h s ih =>
    rw [sectionOf_apply, slice_eq_apply, sectionOf_eq]
    exact (hasDifZ_proj hf hl hx _ θ v).sub
      (.sum (fun t ht => ih t (Finset.mem_filter.mp ht).2))

end

/-! ## Specializations to profiles -/

section
open scoped RealArith

variable [Theory]
  {I I₀ : Type} [Reps I I₀]
  {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {P : Pad I} {M : Mesh X} {a : I → Prism X} {p : ℝ} {f : I → Ang → X → B}

omit [Theory] [AddCommGroup X] [Module K X] [Cart X] [AddCommGroup X₀]
    [Module ℝ X₀] [RepsCart X X₀] in
theorem Sound.space [Sub X] (u : Sound P M a) {x} (hx : x ∈ M.s) :
    disc ΛG x ⊆ M.s :=
  fun _ hd => u.cozy.sub hx (u.cozy.disc hx ((mem_disc.mp hd).mono (by rarith [u.cost])))

variable (h : Stitch P M a p f) (u : Sound P M a) {i : I} (hi : i ∈ P.s)
include h u hi

theorem Stitch.torus {x} (hx : x ∈ M.s) : Torus (fun θ => f i θ x) where
  periodic := h.periodic i hi x hx
  lift := (h.lift u).comp (.pair (.const _) (.pair .id (.const _))) (fun _ _ => ⟨hi,trivial,hx⟩)

private theorem Stitch.lifts_disc {x} (hx : x ∈ M.s) :
    ∀ y ∈ disc ΛG x, Lifts (fun θ => f i θ y) :=
  fun _ hy => (h.torus u hi (u.space hx hy)).lift

variable [IntegrationTheory]

theorem Stitch.difZ_average {x} (hx : x ∈ M.s) (v) :
    difZ (average (f i)) x v = avg (fun θ => difZ (f i θ) x v) :=
  (hasDifZ_average (fun θ => h.hol u hi θ hx) (h.lifts_disc u hi hx) (.disc ..) v).difZ

theorem Stitch.difZ_proj {x} (hx : x ∈ M.s) (s θ v) :
    difZ (fun y => proj s (fun ρ => f i ρ y) θ) x v =
      proj s (fun ρ => difZ (f i ρ) x v) θ :=
  (hasDifZ_proj (fun ρ => h.hol u hi ρ hx) (h.lifts_disc u hi hx) (.disc ..) s θ v).difZ

theorem Stitch.difZ_sectionOf {x} (hx : x ∈ M.s) (s θ v) :
    difZ (Profile.sectionOf s (f i) θ) x v =
      Profile.sectionOf s (fun ρ y => difZ (f i ρ) y v) θ x :=
  (hasDifZ_sectionOf (fun ρ => h.hol u hi ρ hx) (h.lifts_disc u hi hx) (.disc ..) s θ v).difZ

theorem Stitch.pure_diff {s} (j : PureOn s (f i) M.s) (v) :
    PureOn s (fun θ x => difZ (f i θ) x v) M.s := by
  intro x hx θ
  rw [← h.difZ_sectionOf u hi hx]
  exact difZ_congr ⟨ΛG,fun y hy => j y (u.space hx hy) θ⟩ _

theorem Stitch.pure_sectionOf [GenericTheory] (s) :
    PureOn s (Profile.sectionOf s (f i)) M.s :=
  pureOn_sectionOf (fun _ hx => h.torus u hi hx) s

omit hi

/-- The soft component has the width of the original mesh. -/
theorem Stitch.average :
    Fringe (P.prod M.pad) p (fun t => average (f t.1) t.2) := by
  have c : (P.prod M.pad).Map air.pad (fun _ => 0) := .const trivial
  exact ((h.sectionOf u .low).strip.comp (.pair .left (.pair c .right))).congr
    (fun _ ht => sectionOf_low (h.torus u ht.1 ht.2) _)

end

/-! ## Changing and forgetting legs -/

section

omit [Zoom]

namespace Signal

@[simp] theorem solo_self (l r) : solo l r l = r := by simp [solo]

@[simp] theorem solo_not (l r) : solo l r (!l) = .low := by simp [solo]

theorem le_solo (s : Signal) (l r) :
    s ≤ solo l r ↔ s l ≤ r ∧ s (!l) = .low := by
  have b (v : Layer) : v ≤ .low ↔ v = .low := le_bot_iff
  cases l <;> simp [Pi.le_def, solo, b, and_comm]

theorem eq_solo {s : Signal} {l} (h : s (!l) = .low) :
    s = solo l (s l) := by
  funext l'; cases l <;> cases l' <;> first | rfl | exact h

@[simp] theorem solo_low (l) : solo l .low = low := by
  funext; simp [low, solo]

theorem cases (s : Signal) :
    s = low ∨ (∃ l r, r ≠ .low ∧ s = solo l r) ∨ s.both := by
  by_cases h : s.both
  · exact .inr (.inr h)
  simp only [both, not_forall, not_not] at h
  obtain ⟨l,h⟩ := h
  have e : s = solo (!l) (s (!l)) := eq_solo (by simp [h])
  by_cases k : s (!l) = .low
  · left; exact e.trans (by rw [k, solo_low])
  · exact .inr (.inl ⟨_, _, k, e⟩)

@[simp] theorem swap_swap (s : Signal) : s.swap.swap = s := by
  funext; simp [swap]

@[simp] theorem swap_solo (l r) : (solo l r).swap = solo (!l) r := by
  funext l'
  cases l <;> cases l' <;> rfl

theorem swap_mono : Monotone swap := fun _ _ h _ => h _

theorem sum_swap_le {C : Type} [AddCommMonoid C] (f : Signal → C) (s : Signal) :
    ∑ t with t ≤ s, f t.swap = ∑ t with t ≤ s.swap, f t := by
  apply Finset.sum_bij' (fun t _ => t.swap) (fun t _ => t.swap)
  all_goals simp
  · exact fun _ ht => swap_mono ht
  · intro t h; simpa using swap_mono h

end Signal

namespace Pin

theorem layer_pos (i : Pin) : Layer.low < i.layer := by
  cases i <;> simp only [layer] <;> decide

def switch (i : Pin) := i.useLeg (!i.leg)

@[simp] theorem leg_switch (i : Pin) : i.switch.leg = !i.leg := by cases i <;> rfl

@[simp] theorem layer_switch (i : Pin) : i.switch.layer = i.layer := by cases i <;> rfl

@[simp] theorem switch_switch (i : Pin) : i.switch.switch = i := by
  cases i <;> simp [switch, leg, useLeg]

end Pin
end

theorem swap_apply (θ i) : swap θ i = θ i.switch := rfl

theorem swap_reindex : Cart.Reindex swap := by
  let j : Cart.Index Ang → Cart.Index Ang := fun i => ⟨i.1.switch, i.2⟩
  have h : Function.Involutive j := by
    rintro ⟨i,k⟩
    exact congrArg (fun e => (⟨e,k⟩ : Cart.Index Ang)) i.switch_switch
  exact ⟨⟨j,j,h,h⟩, fun _ _ => rfl⟩

theorem swap_keep (s : Signal) (θ) : swap (keep s.tail θ) = keep s.swap.tail (swap θ) := by
  funext i
  simp [swap_apply, keep_apply, Signal.tail, Signal.swap]

section

variable [IntegrationTheory]
  {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {f : Ang → B}

include B₀

theorem avg_swap (h : Lifts f) : avg (fun θ => f (swap θ)) = avg f :=
  unitZ_reindex swap_reindex (h.mono (Set.subset_univ _))

theorem slice_swap (h : Lifts f) (s θ) :
    slice s (fun ρ => f (swap ρ)) θ = slice s.swap f (swap θ) := by
  refine Signal.of_sums (g := fun t => slice t (fun ρ => f (swap ρ)) θ)
    (h := fun t => slice t.swap f (swap θ)) (fun t => ?_) s
  rw [Signal.sum_swap_le (fun u => slice u f (swap θ)), sum_slice_le_apply, sum_slice_le_apply]
  simp only [proj_apply, map_add, swap_keep]
  exact avg_swap (h.comp (.add (.const _) (.linear .id _)) (fun _ _ => trivial))

variable {X : Type} {g : Ang → X → B}

theorem sectionOf_swap {x} (h : Lifts (fun θ => g θ x)) (s θ) :
    sectionOf s (fun ρ => g (swap ρ)) θ x = sectionOf s.swap g (swap θ) x :=
  slice_swap h s θ

theorem PureOn.swapped {D s} (p : PureOn s g D)
    (h : ∀ x ∈ D, Lifts (fun θ => g θ x)) :
    PureOn s.swap (fun θ => g (swap θ)) D := by
  intro x hx θ
  rw [sectionOf_swap (h x hx), Signal.swap_swap, p x hx]

end

/-- Pins of one leg. -/
def side (l : Bool) : Set Pin := {i | i.leg = l}

omit [Zoom] in
theorem Signal.tail_solo (l) : (Signal.solo l .visit).tail = side (!l) := by
  ext i
  have b : ¬ Layer.visit < i.layer := not_top_lt
  simp only [tail, side, solo, Set.mem_ofPred]
  cases i.leg <;> cases l <;> simp [b, i.layer_pos]

theorem Ignores.double_eq {B : Type} {f : Ang → B} (h : Ignores (side false) f) (θ) :
    f (double θ) = f θ := by
  apply h.eq
  rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | (_|_)) <;>
    intros <;> first | rfl | exact False.elim (by contradiction)

theorem Ignores.double_swap {B : Type} {f : Ang → B} (h : Ignores (side true) f) (θ) :
    f (double θ) = f (swap θ) := by
  apply h.eq
  rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | (_|_)) <;>
    intros <;> first | rfl | exact False.elim (by contradiction)

section

variable [IntegrationTheory] [GenericTheory]
  {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {f : Ang → B}

theorem Torus.ignores_side_iff (h : Torus f) (l) :
    Ignores (side l) f ↔ ∀ s : Signal, s l ≠ .low → slice s f = 0 := by
  simpa [Signal.tail_solo, Signal.le_solo, show ∀ r : Layer, r ≤ .visit from fun _ => le_top] using
    h.ignores_iff (Signal.solo (!l) .visit)

theorem Torus.ignores_side (h : Torus f) {s : Signal} {l} (e : s l = .low) :
    Ignores (side l) (slice s f) :=
  (h.ignores_slice s).mono (fun i (hi : i.leg = l) => by
    change s i.leg < i.layer
    rw [hi, e]
    exact i.layer_pos)

theorem PureOn.ignores_side {X : Type} {g : Ang → X → B} {D s} (p : PureOn s g D)
    {x} (hx : x ∈ D) (h : Torus (fun θ => g θ x)) {l} (e : s l = .low) :
    Ignores (side l) (fun θ => g θ x) :=
  p.slice_eq hx ▸ h.ignores_side e

end

/-! ## Wall dependence -/

section

variable {X : Type}

theorem Prism.MatchHere.of_coords {a : Prism X} {x θ ρ}
    (plane : ∀ p, x ∈ a.lit p →
      clk p θ = clk p ρ ∧ key p θ = key p ρ ∧ tagAng p θ = tagAng p ρ)
    (see : ∀ l, x ∈ a.hosting l → visitor l θ = visitor l ρ) :
    a.MatchHere x θ ρ where
  clk_eq p hp := (plane p hp).1
  visitor_eq := see
  lock p hp _ _ := .inl (by simp [(plane p hp).2.1, (plane p hp).2.2])

/-- Sets of pins allowed at a point, before any mask restrictions. -/
def Prism.shining (a : Prism X) (x : X) : Set Pin := {i |
  match i with
  | .clk p | .key p _ | .tag p _ => x ∈ a.lit p
  | .visitor l => x ∈ a.hosting l}

theorem Prism.MatchHere.of_shining {a : Prism X} {x} {θ ρ : Ang}
    (e : ∀ i ∈ a.shining x, θ i = ρ i) :
    a.MatchHere x θ ρ :=
  .of_coords
    (fun p hp => ⟨e (.clk p) hp, funext fun j => e (.key p j) hp, funext fun j => e (.tag p j) hp⟩)
    (fun l hl => e (.visitor l) hl)

variable {X₀ : Type} [Arcs X] [Reps X X₀]
  {I I₀ : Type} [Reps I I₀]
  {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Reps B B₀]
  {P : Pad I} {M : Mesh X} {a : I → Prism X} {p : ℝ} {f : I → Ang → X → B}
  {i : I} {x : X}

theorem Stitch.ignores (h : Stitch P M a p f) (hi : i ∈ P.s) (hx : x ∈ M.s) :
    Ignores ((a i).shining x)ᶜ (fun θ => f i θ x) :=
  fun θ _ hv => h.permission i hi x hx _ _ (.of_shining fun _ h => by
    rw [Pi.add_apply, hv _ (not_not.mpr h), add_zero])

theorem Stitch.ignores_wall {w} (h : Stitch P M (fun i => (a i).wall w) p f)
    (hi : i ∈ P.s) (hx : x ∈ M.s) :
    Ignores (side false) (fun θ => f i θ x) := by
  refine (h.ignores hi hx).mono ?_
  intro j hj u
  change j.leg = false at hj
  have k : j.leg = true := by cases j <;> exact u.1
  simp [k] at hj

theorem Stitch.ignores_visitors (h : Stitch P M a p f)
    (hi : i ∈ P.s) (hx : x ∈ M.s) (e : ∀ l, x ∉ (a i).hosting l) :
    Ignores visitors (fun θ => f i θ x) := by
  refine (h.ignores hi hx).mono ?_
  intro j hj u
  cases j <;> cases hj
  exact e _ u

end

/-! ## The top sector (visitor on both legs)

Projection here commutes with multiplication by visitor-independent
operators, which is useful for isolating a mixed visitor sector
even after linearization around a non-constant profile.
-/

section
omit [Zoom]

theorem tail_visitors : Signal.tail (fun _ => .hard) = visitors := by
  ext i
  change Layer.hard < i.layer ↔ i.layer = .visit
  cases i.layer <;> decide

private def unvisit (l : Bool) : Signal := fun l' => if l' = l then .hard else .visit

private theorem tail_visit (l) : Signal.tail (unvisit l) = {Pin.visitor l} := by
  ext i
  change unvisit l i.leg < i.layer ↔ i = .visitor l
  cases i <;> simp [Pin.leg, Pin.layer, unvisit]
  · split <;> decide
  · split <;> decide
  · split <;> decide
  · split
    · simp [*, show Layer.hard < Layer.visit by decide]
    · simp only [lt_self_iff_false, false_iff]
      exact fun h => ‹¬ _ = l› (congrArg Pin.leg h)

theorem closed_visitors : Closed visitors := tail_visitors ▸ Signal.closed_tail _

theorem closed_visitor (l) : Closed {Pin.visitor l} :=
  tail_visit l ▸ Signal.closed_tail _

theorem Signal.le_hard (s : Signal) :
    s ≤ (fun _ => .hard) ↔ ∀ l, s l ≠ .visit := by
  rw [Pi.le_def]
  refine forall_congr' fun l => ?_
  cases s l <;> decide

end

omit [Zoom] in
private theorem le_unvisit (s : Signal) (l) : s ≤ unvisit l ↔ s l ≠ .visit := by
  have k : s l ≤ .hard ↔ s l ≠ .visit := by cases s l <;> decide
  rw [← k]
  refine ⟨fun h => by simpa [unvisit] using h l, ?_⟩
  intro h i
  by_cases e : i = l
  · simpa [unvisit, e]
  · rw [unvisit, ite_eq_right e]; exact le_top

omit [Zoom] in
theorem Signal.eq_top (s : Signal) : s = ⊤ ↔ ∀ l, s l = .visit := funext_iff

section

variable {B C : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

theorem slice_top (f : Ang → B) :
    slice ⊤ f = f - proj {.visitor false} f - proj {.visitor true} f + proj visitors f := by
  conv_rhs =>
    rw [← tail_visit false, ← tail_visit true, ← tail_visitors,
      ← sum_slice_le, ← sum_slice_le, ← sum_slice_le]
    arg 1; arg 1; arg 1
    rw [← sum_slice f]
  have lhs : slice ⊤ f = ∑ s : Signal, if s = ⊤ then slice s f else 0 := by simp
  rw [lhs]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases h : s false = .visit <;> by_cases j : s true = .visit <;>
    simp [Signal.eq_top, Signal.le_hard, le_unvisit, h, j]

theorem map_proj_ignores {t} {L : Ang → B →ₗ[K] C} (h : Ignores t L) (f : Ang → B) (θ) :
    L θ (proj t f θ) = proj t (fun ρ => L ρ (f ρ)) θ := by
  rw [map_proj]
  simp only [proj_apply, fun δ => h θ _ (held_keep t δ)]

theorem map_slice_top {L : Ang → B →ₗ[K] C} (h : Ignores visitors L)
    (f : Ang → B) (θ) :
    L θ (slice ⊤ f θ) = slice ⊤ (fun ρ => L ρ (f ρ)) θ := by
  have j (l) : Ignores {Pin.visitor l} L := h.mono (Set.singleton_subset_iff.mpr rfl)
  rw [slice_top, slice_top, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, map_add,
    map_sub, map_sub, map_proj_ignores h, map_proj_ignores (j false), map_proj_ignores (j true)]
  rfl

theorem Torus.ignores_visitors_iff {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R]
    [RepsCart B R] [IntegrationTheory] [GenericTheory] {f : Ang → B}
    (h : Torus f) :
    Ignores visitors f ↔ ∀ s : Signal, ∀ l, s l = .visit → slice s f = 0 := by
  simp only [← tail_visitors, h.ignores_iff, Signal.le_hard, not_forall,
    not_not, forall_exists_index]

end

/-! ## Computing grades -/

section

variable {k : Ang} {l : Bool}

theorem grade_visit : grade k l = .visit ↔ visitor l k ≠ 0 := by
  unfold grade
  split
  · exact iff_of_true rfl ‹_›
  · split_ifs <;> exact iff_of_false (by decide) ‹_›

theorem grade_hard : grade k l = .hard ↔ visitor l k = 0 ∧ ∃ b, Live (l,b) k := by
  simp only [grade, ite_eq_iff]
  simp

theorem grade_tick : grade k l = .tick ↔ visitor l k = 0 ∧
    (∀ b, ¬Live (l,b) k) ∧ ∃ b, clk (l,b) k ≠ 0 := by
  simp only [grade, ite_eq_iff]
  simp

theorem grade_low : grade k l = .low ↔ visitor l k = 0 ∧ ∀ b, ¬Active (l,b) k := by
  simp only [grade, ite_eq_iff]
  simp [Active, and_assoc, and_left_comm, and_comm]

theorem Active.grade_ne_low {p} (h : Active p k) : grade k p.1 ≠ .low :=
  fun e => (grade_low.mp e).2 p.2 h

theorem Live.le_grade {p} (h : Live p k) : Layer.hard ≤ grade k p.1 := by
  by_cases v : visitor p.1 k = 0
  · rw [grade_hard.mpr ⟨v,p.2,h⟩]
  · rw [grade_visit.mpr v]; decide

theorem layer_le_grade {i} (h : k i ≠ 0) : i.layer ≤ grade k i.leg := by
  cases i with
  | visitor l => simp [Pin.layer, Pin.leg, grade_visit.mpr (show visitor l k ≠ 0 from h)]
  | clk p =>
    have u : Active p k := .inl h
    change Layer.tick ≤ grade k p.1
    generalize he : grade k p.1 = r
    cases r
    · exact (u.grade_ne_low he).elim
    all_goals decide
  | key p j =>
    exact Live.le_grade (p := p) (.inl fun e => h (congrFun e j))
  | tag p j =>
    exact Live.le_grade (p := p) (.inr fun e => h (congrFun e j))

theorem exists_grade (h : grade k l ≠ .low) :
    ∃ i, k i ≠ 0 ∧ i.leg = l ∧ i.layer = grade k l := by
  cases e : grade k l with
  | low => contradiction
  | tick =>
    obtain ⟨b, hb⟩ := (grade_tick.mp e).2.2
    exact ⟨.clk (l,b), hb, rfl, rfl⟩
  | hard =>
    obtain ⟨b, hu | hu⟩ := (grade_hard.mp e).2
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
      exact ⟨.key (l,b) j, hj, rfl, rfl⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
      exact ⟨.tag (l,b) j, hj, rfl, rfl⟩
  | visit =>
    exact ⟨.visitor l, grade_visit.mp e, rfl, rfl⟩

theorem grade_le (s) : grade k ≤ s ↔ ∀ i, k i ≠ 0 → i.layer ≤ s i.leg := by
  refine ⟨fun h i hi => (layer_le_grade hi).trans (h _), ?_⟩
  intro h l
  by_cases e : grade k l = .low
  · rw [e]; exact bot_le
  obtain ⟨i,hi,rfl,hr⟩ := exists_grade e
  exact hr ▸ h i hi

theorem keep_tail_eq_zero (s : Signal) : keep s.tail k = 0 ↔ grade k ≤ s := by
  simp only [funext_iff, keep_apply, Pi.zero_apply, ite_eq_right_iff,
    Signal.tail, Set.mem_ofPred, grade_le]
  exact forall_congr' (fun _ => by rw [← not_lt]; exact (not_imp_not).symm)

theorem grade_eq_low : grade k = .low ↔ k = 0 := by
  change grade k = ⊥ ↔ _
  rw [← le_bot_iff, grade_le]
  exact ⟨fun h => funext fun i => not_not.mp fun hi => i.layer_pos.not_ge (h i hi),
    by rintro rfl; simp⟩

theorem grade_swap (k) : grade (swap k) = (grade k).swap := by
  funext l
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
