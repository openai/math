module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageUnity

/-! Test forms. Top degree projection. Extension through an open window. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}
variable {a b : M.Form} {c : N.Form}
variable {f : X → Y}

/-- Test form: smooth compactly supported. -/
structure Test (M : Stage X) (a : M.Form) : Prop where
  good (x : X) : M.Good a x
  compact : IsCompact (M.supp a)

theorem test_compact [CompactSpace X] (ha : ∀ x, M.Good a x) : M.Test a :=
  ⟨ha,(M.isClosed_supp _).isCompact⟩

theorem test_of_subset {K : Set X} (hk : IsCompact K) (hs : M.supp a ⊆ K)
    (ha : ∀ x ∈ K, M.Good a x) : M.Test a :=
  ⟨fun x => M.good_of_supp fun hx => ha x (hs hx), hk.of_isClosed_subset (M.isClosed_supp _) hs⟩

theorem test_zero (M : Stage X) : M.Test 0 :=
  ⟨fun _ => M.good_zero, by rw [supp_zero]; exact isCompact_empty⟩

namespace Test

theorem neg (ha : M.Test a) : M.Test (-a) :=
  ⟨fun x => (ha.good x).neg, by rw [supp_neg]; exact ha.compact⟩

theorem add (ha : M.Test a) (hb : M.Test b) : M.Test (a+b) :=
  test_of_subset (ha.compact.union hb.compact) (M.supp_add ..)
    (fun x _ => (ha.good x).add (hb.good x))

theorem sub (ha : M.Test a) (hb : M.Test b) : M.Test (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem smul (ha : M.Test a) (z : ℂ) : M.Test (z • a) :=
  test_of_subset ha.compact (M.supp_smul ..) (fun x _ => (ha.good x).smul z)

theorem real_smul (ha : M.Test a) (r : ℝ) : M.Test (r • a) := ha.smul (r : ℂ)

theorem mul_of_good (ha : M.Test a) (hb : ∀ x ∈ M.supp a, M.Good b x) : M.Test (a*b) :=
  test_of_subset ha.compact (M.supp_mul_left ..) (fun x h => (ha.good x).mul (hb x h))

theorem good_mul (hb : M.Test b) (ha : ∀ x ∈ M.supp b, M.Good a x) : M.Test (a*b) :=
  test_of_subset hb.compact (M.supp_mul_right ..) (fun x h => (ha x h).mul (hb.good x))

theorem mul (ha : M.Test a) (hb : M.Test b) : M.Test (a*b) :=
  ha.mul_of_good fun x _ => hb.good x

theorem smul_of_smooth (ha : M.Test a) {u : X → ℂ}
    (hu : ∀ x ∈ M.supp a, M.SmoothAt (Room ℂ) u x) : M.Test (u • a) := by
  rw [← M.fn_mul]
  exact ha.good_mul fun x h => (hu x h).good_fn

theorem smul_fn (ha : M.Test a) {u : X → ℂ} (hu : M.Smooth (Room ℂ) u) : M.Test (u • a) :=
  ha.smul_of_smooth fun x _ => hu x

theorem odd (ha : M.Test a) : M.Test (M.odd a) :=
  ⟨fun x => (ha.good x).odd, by rw [supp_odd]; exact ha.compact⟩

theorem bar (ha : M.Test a) : M.Test (M.bar a) :=
  ⟨fun x => (ha.good x).bar, by rw [supp_bar]; exact ha.compact⟩

theorem part (ha : M.Test a) (i : ℤ) : M.Test (M.part i a) :=
  test_of_subset ha.compact (M.supp_part ..) (fun x _ => (ha.good x).part i)

theorem d (ha : M.Test a) : M.Test (M.d a) :=
  test_of_subset ha.compact (M.supp_d ..) (fun x _ => (ha.good x).d)

theorem pull (hc : N.Test c) (hf : M.Smooth N f) (hk : IsCompact (f ⁻¹' N.supp c)) :
    M.Test (M.pull N f c) :=
  test_of_subset hk (M.supp_pull N hf.continuous _) (fun x _ => (hc.good _).pull (hf x))

end Test

theorem Smooth.test_fn {u : X → ℂ} (hu : M.Smooth (Room ℂ) u) (hc : HasCompactSupport u) :
    M.Test (M.fn u) :=
  ⟨fun x => (hu x).good_fn, by rw [supp_fn]; exact hc⟩

def tests (M : Stage X) : Submodule ℂ M.Form where
  carrier := {a | M.Test a}
  zero_mem' := M.test_zero
  add_mem' := Test.add
  smul_mem' := fun _ _ ha => Test.smul ha _

theorem mem_tests : a ∈ M.tests ↔ M.Test a := Iff.rfl

theorem test_sum {ι : Type*} {s : Finset ι} {a : ι → M.Form} (ha : ∀ i ∈ s, M.Test (a i)) :
    M.Test (∑ i ∈ s, a i) :=
  M.tests.sum_mem ha

/-- Top-degree projection allowing varying dimension. -/
def topPart (M : Stage X) : M.Form →ₗ[ℂ] M.Form where
  toFun a x := Blade.part (M.dim x) (a x)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => map_smul ..

theorem topPart_apply (M : Stage X) (a : M.Form) (x) :
    M.topPart a x = Blade.part (M.dim x) (a x) := rfl

theorem topPart_idem (M : Stage X) (a : M.Form) :
    M.topPart (M.topPart a) = M.topPart a :=
  funext fun _ => (Blade.deg_part _ _).eq

theorem bar_topPart (M : Stage X) (a : M.Form) :
    M.bar (M.topPart a) = M.topPart (M.bar a) :=
  funext fun _ => Blade.bar_part ..

theorem supp_topPart (M : Stage X) (a : M.Form) : M.supp (M.topPart a) ⊆ M.supp a :=
  M.supp_mono fun x e => by rw [topPart_apply,e,map_zero]

theorem agree_topPart (M : Stage X) (a : M.Form) (x) :
    M.Agree x (M.topPart a) (M.part (M.dim x) a) := by
  filter_upwards [M.eventually_dim x] with y hy
  rw [topPart_apply,part_apply,hy]

theorem Good.topPart (ha : M.Good a x) : M.Good (M.topPart a) x :=
  (ha.part _).congr (M.agree_topPart ..).symm

theorem Test.topPart (ha : M.Test a) : M.Test (M.topPart a) :=
  test_of_subset ha.compact (M.supp_topPart _) (fun x _ => (ha.good x).topPart)

theorem pull_topPart (hd : ∀ x, M.dim x = N.dim (f x)) (c : N.Form) :
    M.pull N f (N.topPart c) = M.topPart (M.pull N f c) := by
  funext x
  rw [pull_apply, topPart_apply, topPart_apply,pull_apply, hd,Blade.pull_part]

namespace Window

variable (w : M.Window N f)
include w

theorem pull_ext {d : N.Form} (h : M.pull N f c = M.pull N f d)
    (he : ∀ y ∉ range f, c y = d y) : c = d := by
  funext y
  by_cases hy : y ∈ range f
  · obtain ⟨x,rfl⟩ := hy
    obtain ⟨_,k⟩ := w.local x
    exact k.pull_eq_iff.mp (congrFun h x)
  exact he y hy

theorem supp_pull (c : N.Form) : M.supp (M.pull N f c) = f ⁻¹' N.supp c :=
  Set.ext fun x => (w.local x).choose_spec.mem_supp_pull

theorem test_pull (hc : N.Test c) (hs : N.supp c ⊆ range f) :
    M.Test (M.pull N f c) := by
  apply hc.pull w.smooth
  rw [w.openEmbedding.isEmbedding.isCompact_iff, image_preimage_eq_of_subset hs]
  exact hc.compact

open Classical in
/-- Extension by zero. -/
def push (_w : M.Window N f) : M.Form →ₗ[ℂ] N.Form where
  toFun a y := if h : y ∈ range f then
      letI : Nonempty X := ⟨h.choose⟩
      N.pull M (invFun f) a y
    else 0
  map_add' _ _ := by funext y; by_cases h : y ∈ range f <;> simp [-Set.mem_range,h]
  map_smul' _ _ := by funext y; by_cases h : y ∈ range f <;> simp [-Set.mem_range,h]

theorem push_zero (hy : y ∉ range f) (a) : w.push a y = 0 := by
  simp [push,hy]

theorem pull_push (a) : M.pull N f (w.push a) = a := by
  funext x
  let : Nonempty X := ⟨x⟩
  refine Eq.trans ?_ ((w.localIso x).pull_left a)
  rw [(w.localIso x).pull_eq_iff]
  simp [push]

theorem push_injective : Injective w.push := (show LeftInverse (M.pull N f) w.push from w.pull_push).injective

theorem pull_surjective : Surjective (M.pull N f) :=
  fun a => ⟨_,w.pull_push a⟩

theorem push_eq (h : M.pull N f c = a) (hs : N.supp c ⊆ range f) : w.push a = c :=
  w.pull_ext ((w.pull_push a).trans h.symm) fun _ hy =>
    (w.push_zero hy a).trans (N.eq_zero_of_notMem_supp (mt (@hs _) hy)).symm

theorem push_pull (hs : N.supp c ⊆ range f) : w.push (M.pull N f c) = c :=
  w.push_eq rfl hs

theorem push_apply {u : Y → X} (h : M.LocalIso N f u x) (a) :
    w.push a (f x) = N.pull M u a (f x) := by
  rw [← h.pull_eq_iff, w.pull_push, h.pull_left]

theorem good_push (a) (x) : N.Good (w.push a) (f x) ↔ M.Good a x := by
  rw [(w.local x).choose_spec.good_iff, w.pull_push]

theorem supp_push (a) : N.supp (w.push a) = closure (f '' M.supp a) := by
  have e (x) : f x ∈ N.supp (w.push a) ↔ x ∈ M.supp a := by
    simpa only [w.pull_push] using! Set.ext_iff.mp (w.supp_pull (w.push a)).symm x
  apply le_antisymm
  · apply N.supp_subset isClosed_closure
    intro y hy
    by_cases h : y ∈ range f
    · obtain ⟨x,rfl⟩ := h
      apply N.eq_zero_of_notMem_supp
      exact fun hx => hy (subset_closure ⟨x,(e x).mp hx,rfl⟩)
    exact w.push_zero h _
  · apply closure_minimal _ (N.isClosed_supp _)
    rintro _ ⟨x,hx,rfl⟩
    exact (e x).mpr hx

theorem supp_push_of_compact (ha : IsCompact (M.supp a)) :
    N.supp (w.push a) = f '' M.supp a := by
  let := N.t2
  rw [w.supp_push,(ha.image w.continuous).isClosed.closure_eq]

theorem test_push (ha : M.Test a) : N.Test (w.push a) := by
  apply test_of_subset (ha.compact.image w.continuous)
    (w.supp_push_of_compact ha.compact).subset
  rintro _ ⟨x,_,rfl⟩
  exact (w.good_push _ _).mpr (ha.good x)

theorem supp_push_subset (ha : M.Test a) : N.supp (w.push a) ⊆ range f := by
  rw [w.supp_push_of_compact ha.compact]
  exact image_subset_range _ _

theorem push_d (ha : M.Test a) : w.push (M.d a) = N.d (w.push a) := by
  apply w.push_eq _ ((N.supp_d _).trans (w.supp_push_subset ha))
  rw [← M.d_pull w.smooth (fun _ => (w.test_push ha).good _), w.pull_push]

theorem push_mul (a b) : w.push (a*b) = w.push a * w.push b := by
  apply w.pull_ext
  · rw [map_mul (M.pull N f), w.pull_push,w.pull_push,w.pull_push]
  intro y hy
  simp [w.push_zero hy]

theorem push_mul_pull (a c) : w.push (a * M.pull N f c) = w.push a * c := by
  apply w.pull_ext
  · rw [map_mul (M.pull N f), w.pull_push,w.pull_push]
  intro y hy
  simp [w.push_zero hy]

theorem push_pull_mul (c a) : w.push (M.pull N f c * a) = c * w.push a := by
  apply w.pull_ext
  · rw [map_mul (M.pull N f),w.pull_push,w.pull_push]
  intro y hy
  simp [w.push_zero hy]

theorem push_smul_fn (u : Y → ℂ) (a) :
    w.push ((fun x => u (f x)) • a) = u • w.push a := by
  apply w.pull_ext
  · rw [pull_smul_fn,w.pull_push,w.pull_push]
  intro y hy
  simp [w.push_zero hy]

theorem push_bar (a) : w.push (M.bar a) = N.bar (w.push a) := by
  apply w.pull_ext
  · rw [pull_bar,w.pull_push,w.pull_push]
  intro y hy
  simp [bar_apply,w.push_zero hy]

theorem push_odd (a) : w.push (M.odd a) = N.odd (w.push a) := by
  apply w.pull_ext
  · rw [pull_odd,w.pull_push,w.pull_push]
  intro y hy
  simp [odd_apply,w.push_zero hy]

theorem push_part (i a) : w.push (M.part i a) = N.part i (w.push a) := by
  apply w.pull_ext
  · rw [pull_part,w.pull_push,w.pull_push]
  intro y hy
  simp [part_apply,w.push_zero hy]

theorem push_topPart (a) : w.push (M.topPart a) = N.topPart (w.push a) := by
  apply w.pull_ext
  · rw [pull_topPart w.dim_eq,w.pull_push,w.pull_push]
  intro y hy
  simp [topPart_apply,w.push_zero hy]

theorem deg_push (i a) : N.Deg i (w.push a) ↔ M.Deg i a := by
  rw [deg_iff,deg_iff, ← w.push_part,w.push_injective.eq_iff]

theorem push_vanish_iff (a) (x) : w.push a (f x) = 0 ↔ a x = 0 := by
  simpa [w.pull_push] using
    ((w.local x).choose_spec.pull_eq_iff (c := w.push a) (e := 0)).symm

theorem push_trans {g : Y → Z} (v : N.Window P g) (a) :
    (w.trans v).push a = v.push (w.push a) := by
  apply (w.trans v).pull_ext
  · rw [(w.trans v).pull_push, ← w.smooth.pull_pull v.smooth, v.pull_push,w.pull_push]
  intro z hz
  rw [(w.trans v).push_zero hz]
  symm
  by_cases h : z ∈ range g
  · obtain ⟨y,rfl⟩ := h
    rw [v.push_vanish_iff]
    apply w.push_zero
    rintro ⟨x,rfl⟩
    exact hz ⟨x,rfl⟩
  exact v.push_zero h _

end Window

theorem push_cut (M : Stage X) (U : Opens X) (a) (x : U) :
    (M.window_cut U).push a x = a x := by
  have h := (M.window_cut U).pull_push a
  rw [pull_cut] at h
  exact congrFun h x

theorem Test.cut (ha : M.Test a) (U : Opens X) (hs : M.supp a ⊆ U) :
    (M.cut U).Test (fun x => a x) := by
  rw [← M.pull_cut]
  exact (M.window_cut U).test_pull ha (fun x hx => ⟨⟨x,hs hx⟩,rfl⟩)

theorem supp_external (M : Stage X) (N : Stage Y) (a c) :
    (M.prod N).supp ((M.prod N).pull M Prod.fst a * (M.prod N).pull N Prod.snd c)
      ⊆ M.supp a ×ˢ N.supp c := by
  intro p hp
  obtain ⟨h,k⟩ := (M.prod N).supp_mul _ _ hp
  exact ⟨(M.prod N).supp_pull M continuous_fst _ h,(M.prod N).supp_pull N continuous_snd _ k⟩

theorem Test.external (ha : M.Test a) (hc : N.Test c) :
    (M.prod N).Test ((M.prod N).pull M Prod.fst a * (M.prod N).pull N Prod.snd c) :=
  test_of_subset (ha.compact.prod hc.compact) (M.supp_external ..) (fun p _ =>
    ((ha.good _).pull (M.smooth_fst N p)).mul ((hc.good _).pull (M.smooth_snd N p)))

theorem Test.contDiff {a : E → Blade E} (ha : (Room E).Test a) : ContDiff ℝ ∞ a :=
  good_room_global_iff.mp ha.good

theorem Test.continuous {a : E → Blade E} (ha : (Room E).Test a) : Continuous a :=
  ha.contDiff.continuous

theorem Test.hasCompactSupport {a : E → Blade E} (ha : (Room E).Test a) :
    HasCompactSupport a := ha.compact

theorem test_room_iff {a : E → Blade E} :
    (Room E).Test a ↔ ContDiff ℝ ∞ a ∧ HasCompactSupport a :=
  ⟨fun h => ⟨h.contDiff,h.hasCompactSupport⟩, fun h => ⟨good_room_global_iff.mpr h.1,h.2⟩⟩

/-! Decomposing test forms; gluing linear functionals. -/

variable {ι : Type*}

theorem weight_ofReal (u : X → ℝ) (a : M.Form) :
    (fun x => (u x : ℂ)) • a = u • a := rfl

theorem weight_apply (u : X → ℝ) (a : M.Form) (x) :
    (u • a) x = u x • a x := rfl

theorem Good.weight (ha : M.Good a x) {u : X → ℝ}
    (hu : M.SmoothAt (Room ℝ) u x) : M.Good (u • a) x :=
  (ha.smul_fn (hu.linear Complex.ofRealCLM.toLinearMap) :)

theorem supp_weight (M : Stage X) (u : X → ℝ) (a : M.Form) :
    M.supp (u • a) ⊆ tsupport u ∩ M.supp a := by
  simpa [tsupport, support] using! M.supp_smul_fn (fun x => (u x : ℂ)) a

theorem Test.weight (ha : M.Test a) {u : X → ℝ} (hu : M.Smooth (Room ℝ) u) :
    M.Test (u • a) :=
  test_of_subset ha.compact ((M.supp_weight ..).trans inter_subset_right)
    (fun x _ => (ha.good x).weight (hu x))

theorem test_weight {u : X → ℝ} (hc : HasCompactSupport u)
    (hu : M.Smooth (Room ℝ) u) (ha : ∀ x ∈ tsupport u, M.Good a x) : M.Test (u • a) :=
  test_of_subset hc ((M.supp_weight ..).trans inter_subset_left)
    (fun x hx => (ha x hx).weight (hu x))

theorem pull_weight (M : Stage X) (N : Stage Y) (f : X → Y) (u : Y → ℝ) (c : N.Form) :
    M.pull N f (u • c) = (fun x => u (f x)) • M.pull N f c :=
  M.pull_smul_fn N f (fun y => (u y : ℂ)) c

theorem topPart_weight (M : Stage X) (u : X → ℝ) (a : M.Form) :
    M.topPart (u • a) = u • M.topPart a := by
  funext x
  rw [weight_apply,topPart_apply,topPart_apply,weight_apply,LinearMap.map_smul_of_tower]

theorem bar_weight (M : Stage X) (u : X → ℝ) (a : M.Form) :
    M.bar (u • a) = u • M.bar a := by
  funext x
  rw [weight_apply,bar_apply,bar_apply,weight_apply,map_smul]

namespace Unity

variable {r : ι → X → ℝ}

theorem finite_weight (h : M.Unity r) (ha : IsCompact (M.supp a)) :
    HasFiniteSupport (fun i => r i • a) := by
  apply (h.closedFinite.finite_nonempty_inter_compact ha).subset
  intro i hi
  change (tsupport (r i) ∩ M.supp a).Nonempty
  obtain ⟨x,hx⟩ : ∃ x, (r i • a) x ≠ 0 := by
    by_contra! hn
    exact hi (funext hn)
  exact ⟨x,M.supp_weight _ _ (subset_closure hx)⟩

theorem sum_weight (h : M.Unity r) {s : Finset ι} (hs : ∀ i, r i • a ≠ 0 → i ∈ s) :
    ∑ i ∈ s, r i • a = a := by
  funext x
  rw [Finset.sum_apply]
  simp only [weight_apply, ← Finset.sum_smul]
  by_cases hx : a x = 0
  · rw [hx,smul_zero]
  · rw [h.sum_of_active, one_smul]
    intro i hi
    exact hs i fun e => (smul_ne_zero hi hx) (congrFun e x)

theorem finsum_weight (h : M.Unity r) (ha : IsCompact (M.supp a)) :
    ∑ᶠ i, r i • a = a := by
  have hs : support (fun i => r i • a) ⊆ ((h.finite_weight ha).toFinset : Set ι) := by simp
  rw [finsum_eq_sum_of_support_subset _ hs]
  exact h.sum_weight fun _ hi => hs hi

theorem test_weight (h : M.Unity r) (ha : M.Test a) (i) : M.Test (r i • a) :=
  ha.weight (h.smooth i)
end Unity

/-- Reduce an additive goal on a fixed form to its products by smooth weights
in a sufficiently small neighborhood of each support point. -/
theorem localize_weight (ha : IsCompact (M.supp a)) (goal : M.Form → Prop)
    (zero : goal 0) (add : ∀ a b, goal a → goal b → goal (a+b))
    (step : ∀ x ∈ M.supp a, ∃ S ∈ 𝓝 x, ∀ u : X → ℝ, M.Smooth (Room ℝ) u →
      (∀ x, 0 ≤ u x) → tsupport u ⊆ S → goal (u • a)) :
    goal a := by
  have step' (x) : ∃ S, IsOpen S ∧ x ∈ S ∧ ∀ u : X → ℝ, M.Smooth (Room ℝ) u →
      (∀ x, 0 ≤ u x) → tsupport u ⊆ S → goal (u • a) := by
    by_cases hx : x ∈ M.supp a
    · obtain ⟨S,hs,h⟩ := step x hx
      obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hs
      exact ⟨V,ho,hx,fun u hu h0 e => h u hu h0 (e.trans hV)⟩
    · refine ⟨_,(M.isClosed_supp _).isOpen_compl,hx,fun u _ _ e => ?_⟩
      have ez : u • a = 0 := by
        funext y
        exact M.eq_zero_of_notMem_supp fun hy =>
          let h := M.supp_weight _ _ hy
          e h.1 h.2
      rwa [ez]
  choose U ho hx k using step'
  obtain ⟨r,h,hr⟩ := M.partition U ho fun x => ⟨x,hx x⟩
  rw [← h.finsum_weight ha]
  exact finsum_induction goal zero add fun i => k i _ (h.smooth i) (h.nonneg i) (hr i)

/-- Test-form induction, reducing to forms supported in arbitrarily small neighborhoods. -/
theorem localize_test (ha : M.Test a) (goal : M.Form → Prop)
    (zero : goal 0) (add : ∀ a b, M.Test a → M.Test b → goal a → goal b → goal (a+b))
    (step : ∀ x ∈ M.supp a, ∃ S ∈ 𝓝 x, ∀ c, M.Test c → M.supp c ⊆ S → goal c) :
    goal a := by
  refine (localize_weight ha.compact (fun b => M.Test b ∧ goal b) ⟨M.test_zero,zero⟩
    (fun _ _ h k => ⟨h.1.add k.1,add _ _ h.1 k.1 h.2 k.2⟩) ?_).2
  intro x hx
  obtain ⟨S,hs,h⟩ := step x hx
  refine ⟨S,hs,fun u hu _ e => ⟨ha.weight hu,h _ (ha.weight hu) ?_⟩⟩
  exact fun _ hy => e (M.supp_weight _ _ hy).1

theorem exists_extend_test (φ : M.Form → ℂ)
    (add : ∀ a b, M.Test a → M.Test b → φ (a+b) = φ a + φ b)
    (smul : ∀ z : ℂ, ∀ a, M.Test a → φ (z • a) = z • φ a) :
    ∃ L : M.Form →ₗ[ℂ] ℂ, ∀ a, M.Test a → L a = φ a := by
  let g : M.tests →ₗ[ℂ] ℂ := {
    toFun := fun a => φ a
    map_add' := fun a b => add _ _ a.2 b.2
    map_smul' := fun z a => smul z _ a.2
  }
  obtain ⟨L,h⟩ := g.exists_extend
  exact ⟨L,fun a ha => DFunLike.congr_fun h ⟨a,ha⟩⟩

/-- Compatible linear functionals on test forms on a cover glue. -/
theorem glue_test (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (L : ι → (M.Form →ₗ[ℂ] ℂ)) (h : ∀ i j a, M.Test a → M.supp a ⊆ U i →
      M.supp a ⊆ U j → L i a = L j a) :
    ∃ G : M.Form →ₗ[ℂ] ℂ, ∀ i a, M.Test a → M.supp a ⊆ U i → G a = L i a := by
  obtain ⟨r,hr,hs⟩ := M.partition U ho hc
  have fin (a) (ha : M.Test a) : HasFiniteSupport (fun i => L i (r i • a)) :=
    (hr.finite_weight ha.compact).subset
      fun i h₁ h₂ => h₁ ((congrArg (L i) h₂).trans (map_zero _))
  obtain ⟨G,hG⟩ := exists_extend_test (fun a => ∑ᶠ i, L i (r i • a))
    (by
      intro a b ha hb
      simp only [smul_add,map_add]
      exact finsum_add_distrib (fin a ha) (fin b hb))
    (by
      intro z a ha
      rw [smul_finsum]
      exact finsum_congr fun i => by rw [smul_comm (r i) z,map_smul])
  refine ⟨G, fun i a ha he => ?_⟩
  rw [hG a ha]
  have hL := map_finsum (L i) (hr.finite_weight ha.compact)
  rw [hr.finsum_weight ha.compact] at hL
  rw [hL]
  exact finsum_congr fun j => h j i _ (hr.test_weight ha _)
      (fun _ h => hs j (M.supp_weight _ _ h).1) (fun _ h => he (M.supp_weight _ _ h).2)

theorem Smooth.test_weight {u : X → ℝ} (hu : M.Smooth (Room ℝ) u)
    (hc : HasCompactSupport u) (ha : ∀ x ∈ tsupport u, M.Good a x) :
    M.Test (u • a) :=
  Stage.test_weight hc hu ha

theorem exists_test_agree {K S : Set X} (hk : IsCompact K)
    (ha : ∀ x ∈ K, M.Good a x) (hS : ∀ x ∈ K, S ∈ 𝓝 x) :
    ∃ b, M.Test b ∧ (∀ x ∈ K, M.Agree x a b) ∧ M.supp b ⊆ S ∩ M.supp a := by
  obtain ⟨u,hu,_,hc,hs,h⟩ := M.cutoff_compact (t := S ∩ {x | M.Good a x}) hk
    (fun x hx => inter_mem (hS x hx) (ha x hx).eventually)
  refine ⟨u • a,hu.test_weight hc (fun _ hx => (hs hx).2),fun x hx => ?_,fun y hy => ?_⟩
  · filter_upwards [h x hx] with y hy
    rw [weight_apply,hy,one_smul]
  · have e := M.supp_weight _ _ hy
    exact ⟨(hs e.1).1,e.2⟩

theorem Good.exists_test (ha : M.Good a x) {S : Set X} (hS : S ∈ 𝓝 x) :
    ∃ b, M.Test b ∧ M.Agree x a b ∧ M.supp b ⊆ S := by
  obtain ⟨b,hb,h,k⟩ := exists_test_agree (K := {x}) isCompact_singleton
    (fun _ e => (mem_singleton_iff.mp e).symm ▸ ha) (fun _ e => (mem_singleton_iff.mp e).symm ▸ hS)
  exact ⟨b,hb,h x rfl,k.trans inter_subset_left⟩

theorem exists_test_value (M : Stage X) {S : Set X} (hS : S ∈ 𝓝 x) (v : Blade (M.Tx x)) :
    ∃ a, M.Test a ∧ a x = v ∧ M.supp a ⊆ S := by
  obtain ⟨_,h,e⟩ := M.exists_good_value x v
  obtain ⟨a,ha,k,hS⟩ := h.exists_test hS
  exact ⟨a,ha,k.eq.symm.trans e,hS⟩

end Stage
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
