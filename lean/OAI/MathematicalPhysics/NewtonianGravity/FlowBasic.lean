module

public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.ODE.ExistUnique
import OAI.MathematicalPhysics.NewtonianGravity.Primitive

/-!
# Flow of a vector field

In the Banach-space setting we prove existence and uniqueness of ordinary motions,
group properties, smooth dependence on launch and time (to the exact same order as
the vector field, including real analyticity), open domain, lifetime and continuation
properties and the variational equation.

## Composition and uniqueness

A time belongs to `X.times x` iff a solution exists through `x` on the unordered
closed interval to that time. Uniqueness on intervals makes this definition useful:
solutions concatenate, and we get the flow addition law.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.VF

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : VF E)
variable {x : E} {a b s t : ℝ} {f g : ℝ → E} {I J : Set ℝ}

theorem contDiffAt_vec (hx : x ∈ X.dom) : ContDiffAt ℝ 1 X.vec x :=
  X.contDiff.contDiffAt (X.isOpen.mem_nhds hx)

theorem locallyLipschitzOn_vec : LocallyLipschitzOn X.dom X.vec := by
  intro x hx
  obtain ⟨K, u, hu, h⟩ := (X.contDiffAt_vec hx).exists_lipschitzOnWith
  exact ⟨K, u, mem_nhdsWithin_of_mem_nhds hu, h⟩

namespace SolvesOn

variable {X}

theorem continuousOn (hf : X.SolvesOn f I) : ContinuousOn f I :=
  fun _ ht => (hf.deriv ht).continuousWithinAt

theorem mapsTo (hf : X.SolvesOn f I) : MapsTo f I X.dom := hf.mem

theorem mono (hf : X.SolvesOn f I) (h : J ⊆ I) : X.SolvesOn f J where
  mem _ ht := hf.mem (h ht)
  deriv _ ht := (hf.deriv (h ht)).mono h

theorem congr (hf : X.SolvesOn f I) (h : EqOn g f I) : X.SolvesOn g I where
  mem _ ht := (h ht).symm ▸ hf.mem ht
  deriv t ht := by
    rw [h ht]
    exact (hf.deriv ht).congr_of_mem h ht

theorem hasDerivAt (hf : X.SolvesOn f I) (h : I ∈ 𝓝 t) :
    HasDerivAt f (X.vec (f t)) t :=
  (hf.deriv (mem_of_mem_nhds h)).hasDerivAt h

theorem shift (hf : X.SolvesOn f I) (a : ℝ) (h : MapsTo (fun t => t + a) J I) :
    X.SolvesOn (fun t => f (t + a)) J where
  mem _ ht := hf.mem (h ht)
  deriv t ht := by
    simpa only [one_smul, Function.comp_def] using (hf.deriv (h ht)).scomp t
      (((hasDerivAt_id' t).add_const a).hasDerivWithinAt) h

private theorem deriv_of_closed (hf : X.SolvesOn f I) (h : IsClosed I) (t : ℝ) :
    HasDerivWithinAt f (X.vec (f t)) I t := by
  by_cases ht : t ∈ I
  · exact hf.deriv ht
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have h' : t ∉ closure (I \ {t}) :=
      fun H => ht (closure_minimal sdiff_subset h H)
    rw [notMem_closure_iff_nhdsWithin_eq_bot.mp h']
    exact tendsto_bot

theorem union (hi : X.SolvesOn f I) (hj : X.SolvesOn f J)
    (hI : IsClosed I) (hJ : IsClosed J) : X.SolvesOn f (I ∪ J) where
  mem := hi.mapsTo.union hj.mapsTo
  deriv t _ := (hi.deriv_of_closed hI t).union (hj.deriv_of_closed hJ t)

theorem deriv_right (hf : X.SolvesOn f (Icc a b)) (t : ℝ) (ht : t ∈ Ico a b) :
    HasDerivWithinAt f (X.vec (f t)) (Ici t) t :=
  (hf.deriv (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin <|
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

theorem deriv_left (hf : X.SolvesOn f (Icc a b)) (t : ℝ) (ht : t ∈ Ioc a b) :
    HasDerivWithinAt f (X.vec (f t)) (Iic t) t :=
  (hf.deriv (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin <|
    mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right ht.2)

/-- Uniqueness with endpoint data: use the global Lipschitz argument on the compact
union of the two solution images. -/
private theorem uniqueIcc (hf : X.SolvesOn f (Icc a b)) (hg : X.SolvesOn g (Icc a b))
    (heq : f a = g a ∨ f b = g b) : EqOn f g (Icc a b) := by
  let K := f '' Icc a b ∪ g '' Icc a b
  have hK : K ⊆ X.dom := union_subset hf.mapsTo.image_subset hg.mapsTo.image_subset
  have hc : IsCompact K := (isCompact_Icc.image_of_continuousOn hf.continuousOn).union
    (isCompact_Icc.image_of_continuousOn hg.continuousOn)
  obtain ⟨L, hl⟩ := (X.locallyLipschitzOn_vec.mono hK).exists_lipschitzOnWith_of_compact hc
  rcases heq with h | h
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => X.vec) (s := fun _ => K)
      (fun _ _ => hl)
      hf.continuousOn hf.deriv_right (fun t ht => .inl ⟨_, Ico_subset_Icc_self ht, rfl⟩)
      hg.continuousOn hg.deriv_right (fun t ht => .inr ⟨_, Ico_subset_Icc_self ht, rfl⟩) h
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => X.vec) (s := fun _ => K)
      (fun _ _ => hl)
      hf.continuousOn hf.deriv_left (fun t ht => .inl ⟨_, Ioc_subset_Icc_self ht, rfl⟩)
      hg.continuousOn hg.deriv_left (fun t ht => .inr ⟨_, Ioc_subset_Icc_self ht, rfl⟩) h

/-- Uniqueness of ordinary motions agreeing at a point. -/
theorem unique (hf : X.SolvesOn f I) (hg : X.SolvesOn g I)
    (hI : I.OrdConnected) (ha : a ∈ I) (heq : f a = g a) : EqOn f g I := by
  intro b hb
  rcases le_total a b with h | h
  · have hsub := hI.out ha hb
    exact (hf.mono hsub).uniqueIcc (hg.mono hsub) (.inl heq) ⟨h, le_rfl⟩
  · have hsub := hI.out hb ha
    exact (hf.mono hsub).uniqueIcc (hg.mono hsub) (.inr heq) ⟨le_rfl, h⟩

end SolvesOn

theorem mem_source : x ∈ X.source t ↔ t ∈ X.times x := Iff.rfl
theorem mem_domain : (t, x) ∈ X.domain ↔ t ∈ X.times x := Iff.rfl

theorem mem_dom (ht : t ∈ X.times x) : x ∈ X.dom := by
  obtain ⟨f, hf, rfl⟩ := X.mem_times.mp ht
  exact hf.mem left_mem_uIcc

theorem flow_mem (ht : t ∈ X.times x) : X.flow t x ∈ X.dom := by
  obtain ⟨f, hf, _, he⟩ := X.flow_spec ht
  exact he.symm ▸ hf.mem right_mem_uIcc

@[simp] theorem zero_mem_times : 0 ∈ X.times x ↔ x ∈ X.dom := by
  refine ⟨X.mem_dom, fun hx => X.mem_times.mpr ⟨fun _ => x, ?_, rfl⟩⟩
  rw [uIcc_self]
  refine ⟨fun _ _ => hx, ?_⟩
  rintro t rfl
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]
  exact tendsto_bot

@[simp] theorem flow_zero (x : E) : X.flow 0 x = x := by
  by_cases h : 0 ∈ X.times x
  · obtain ⟨_, _, h0, he⟩ := X.flow_spec h
    exact he.trans h0
  · exact X.flow_of_notMem h

namespace SolvesOn

variable {X}

theorem flow_end (hf : X.SolvesOn f (uIcc 0 t)) (he : f 0 = x) :
    t ∈ X.times x ∧ X.flow t x = f t := by
  have h := X.mem_times.mpr ⟨f, hf, he⟩
  obtain ⟨g, hg, h0, hg'⟩ := X.flow_spec h
  exact ⟨h, hg'.trans (hg.unique hf ordConnected_uIcc left_mem_uIcc (h0.trans he.symm)
    right_mem_uIcc)⟩

/-- Any other solution through the launch is a restriction of the flow. -/
theorem flow (hf : X.SolvesOn f I) (hI : I.OrdConnected) (h0 : 0 ∈ I) (he : f 0 = x)
    (ht : t ∈ I) : t ∈ X.times x ∧ X.flow t x = f t :=
  (hf.mono (hI.uIcc_subset h0 ht)).flow_end he

theorem flow_sub (hf : X.SolvesOn f I) (hI : I.OrdConnected) (ha : a ∈ I) (hb : b ∈ I) :
    b - a ∈ X.times (f a) ∧ X.flow (b - a) (f a) = f b := by
  have hm : MapsTo (fun t => t + a) (uIcc 0 (b - a)) I :=
    (show Monotone (fun t => t + a) from fun _ _ h => add_le_add_left h _).mapsTo_uIcc.mono_right
      (hI.uIcc_subset (by simpa) (by simpa))
  simpa using (hf.shift a hm).flow_end (x := f a) (by simp)

/-- Joining solutions on overlapping closed intervals. -/
theorem glue (hf : X.SolvesOn f I) (hg : X.SolvesOn g J)
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hI' : IsClosed I) (hJ' : IsClosed J)
    (ha : a ∈ I ∩ J) (he : f a = g a) :
    ∃ k, X.SolvesOn k (I ∪ J) ∧ EqOn k f I ∧ EqOn k g J := by
  classical
  let k := I.piecewise f g
  have hi : EqOn k f I := fun _ ht => ite_eq_left ht
  have hij := (hf.mono inter_subset_left).unique (hg.mono inter_subset_right) (hI.inter hJ) ha he
  have hj : EqOn k g J := by
    intro t ht
    by_cases h : t ∈ I
    · exact (hi h).trans (hij ⟨h, ht⟩)
    · exact ite_eq_right h
  exact ⟨k, (hf.congr hi).union (hg.congr hj) hI' hJ', hi, hj⟩

end SolvesOn

theorem uIcc_subset_times (ht : t ∈ X.times x) : uIcc 0 t ⊆ X.times x := by
  obtain ⟨_, hf, h0⟩ := X.mem_times.mp ht
  exact fun _ h => (hf.flow ordConnected_uIcc left_mem_uIcc h0 h).1

theorem ordConnected_times (x : E) : (X.times x).OrdConnected where
  out' a ha b hb :=
    Icc_subset_uIcc.trans <| uIcc_subset_uIcc_union_uIcc.trans <|
    union_subset (by rw [uIcc_comm]; exact X.uIcc_subset_times ha) (X.uIcc_subset_times hb)

/-- Composition of solutions, with existence. -/
theorem flow_add_pair (ht : t ∈ X.times x) (hs : s ∈ X.times (X.flow t x)) :
    s + t ∈ X.times x ∧ X.flow (s + t) x = X.flow s (X.flow t x) := by
  obtain ⟨f, hf, h0, hf'⟩ := X.flow_spec ht
  obtain ⟨g, hg, hg0, hg'⟩ := X.flow_spec hs
  have hm : MapsTo (fun u => u + -t) (uIcc t (s + t)) (uIcc 0 s) := by
    have hm' : Monotone (fun u => u + -t) := fun _ _ h => add_le_add_left h _
    simpa using hm'.mapsTo_uIcc (a := t) (b := s + t)
  obtain ⟨k, hk, hi, hj⟩ := hf.glue (hg.shift _ hm) ordConnected_uIcc ordConnected_uIcc
    isClosed_Icc isClosed_Icc ⟨right_mem_uIcc, left_mem_uIcc⟩ (by simp [hg0, hf'])
  obtain ⟨h, e⟩ := (hk.mono uIcc_subset_uIcc_union_uIcc).flow_end
    ((hi left_mem_uIcc).trans h0)
  refine ⟨h, e.trans ((hj right_mem_uIcc).trans ?_)⟩
  simpa using hg'.symm

theorem neg_pair (ht : t ∈ X.times x) :
    -t ∈ X.times (X.flow t x) ∧ X.flow (-t) (X.flow t x) = x := by
  obtain ⟨f, hf, h0, e⟩ := X.flow_spec ht
  rw [e]
  simpa only [zero_sub, h0] using hf.flow_sub ordConnected_uIcc right_mem_uIcc left_mem_uIcc

theorem flow_neg (ht : t ∈ X.times x) : X.flow (-t) (X.flow t x) = x := (X.neg_pair ht).2

theorem mem_times_flow (ht : t ∈ X.times x) :
    s ∈ X.times (X.flow t x) ↔ s + t ∈ X.times x := by
  refine ⟨fun hs => (X.flow_add_pair ht hs).1, fun h => ?_⟩
  obtain ⟨h', e⟩ := X.neg_pair ht
  rw [← e] at h
  simpa using (X.flow_add_pair h' h).1

theorem flow_add (ht : t ∈ X.times x) (h : s + t ∈ X.times x) :
    X.flow (s + t) x = X.flow s (X.flow t x) :=
  (X.flow_add_pair ht ((X.mem_times_flow ht).mpr h)).2

theorem flow_sub_pair (ht : t ∈ X.times x) (hs : s ∈ X.times x) :
    s - t ∈ X.times (X.flow t x) ∧ X.flow (s - t) (X.flow t x) = X.flow s x := by
  have h : s - t + t ∈ X.times x := by simpa
  exact ⟨(X.mem_times_flow ht).mpr h, by simpa using (X.flow_add ht h).symm⟩

theorem bijOn_flow (t : ℝ) : BijOn (X.flow t) (X.source t) (X.source (-t)) := by
  refine ⟨fun _ h => (X.neg_pair h).1,
    ?_, fun x hx => ?_⟩
  · intro a ha b hb h
    simpa only [X.flow_neg ha, X.flow_neg hb] using congrArg (X.flow (-t)) h
  have ⟨h, e⟩ := X.neg_pair hx
  rw [neg_neg] at h e
  exact ⟨_, h, e⟩

end OAI.MathematicalPhysics.NewtonianGravity.VF

/-!
## Local flow near time zero

The construction solves the integral equation in rescaled time via implicit functions.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.VF
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : VF E)

/-- Average velocity (velocity of the whole phase-space trajectory). -/
@[expose] noncomputable def secant (t : ℝ) (x : E) : E :=
  if t = 0 then X.vec x else t⁻¹ • (X.flow t x - x)

@[simp] theorem secant_zero (x : E) : X.secant 0 x = X.vec x := ite_eq_left rfl

theorem flow_eq (t : ℝ) (x : E) : X.flow t x = x + t • X.secant t x := by
  by_cases ht : t = 0
  · simp [ht]
  rw [secant, ite_eq_right ht, smul_inv_smul₀ ht, add_sub_cancel]

open Set

variable {x : E} {t : ℝ}

/-- Identify flow values by solving the rescaled equation on the unit interval. -/
theorem flow_of_unit {f : ℝ → E} (hm : MapsTo f (Icc 0 1) X.dom)
    (hd : ∀ s ∈ Icc 0 1, HasDerivWithinAt f (t • X.vec (f s)) (Icc 0 1) s)
    (h0 : f 0 = x) : t ∈ X.times x ∧ X.flow t x = f 1 := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul] at hd
    have he := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (C := 0) (by simp) (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at he
    subst x
    exact ⟨X.zero_mem_times.mpr (hm hz), (X.flow_zero _).trans he⟩
  have h : MapsTo (fun s => s * t⁻¹) (uIcc 0 t) (Icc 0 1) := by
    rcases le_total 0 t⁻¹ with h | h
    · have h' : Monotone (fun s => s * t⁻¹) := fun _ _ h' => mul_le_mul_of_nonneg_right h' h
      simpa [ht] using h'.mapsTo_uIcc (a := 0) (b := t)
    · have h' : Antitone (fun s => s * t⁻¹) := fun _ _ h' => mul_le_mul_of_nonpos_right h' h
      simpa [ht] using h'.mapsTo_uIcc (a := 0) (b := t)
  have hs : X.SolvesOn (fun s => f (s * t⁻¹)) (uIcc 0 t) := by
    refine ⟨hm.comp h, fun s hs => ?_⟩
    simpa only [one_mul, inv_smul_smul₀ ht, Function.comp_def] using
      (hd _ (h hs)).scomp s ((hasDerivAt_id' s).mul_const t⁻¹).hasDerivWithinAt h
  simpa [ht] using hs.flow_end (x := x) (by simpa)

open scoped unitInterval
open _root_.ContinuousMap

variable [CompleteSpace E] {n : WithTop ℕ∞}

local notation "π" => projIcc (0 : ℝ) 1 zero_le_one

-- The integral equation solves for flow and secant values at once.
private theorem of_equation {u v : C(I, E)}
    (hm : ∀ s, u s ∈ X.dom) (hv : ∀ s, v s = X.vec (u s))
    (hu : u = const I x + t • primitiveL E v) :
    t ∈ X.times x ∧ X.secant t x = primitiveL E v 1 := by
  by_cases ht : t = 0
  · subst t
    rw [zero_smul, add_zero] at hu
    subst u
    refine ⟨X.zero_mem_times.mpr (hm 0), ?_⟩
    rw [secant_zero, primitiveL_congr (f := fun _ => X.vec x) hv]
    simp
  have h : t ∈ X.times x ∧ X.flow t x = u (π 1) := by
    apply X.flow_of_unit (f := fun s => u (π s)) (fun s _ => hm (π s))
    · intro s hs
      rw [← hv, hu]
      exact ((primitiveL_deriv v hs).const_smul t).const_add x
    · rw [hu, ContinuousMap.add_apply, ContinuousMap.smul_apply, show π 0 = 0 by ext; simp,
        primitiveL_zero, smul_zero, add_zero]
      rfl
  refine ⟨h.1, ?_⟩
  rw [secant, ite_eq_right ht, h.2, show π 1 = 1 by ext; simp, hu,
      ContinuousMap.add_apply, ContinuousMap.smul_apply]
  simp [ht]

private theorem solve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : F → F} {g : E → F} (hn : n ≠ 0) (hf : ContDiffAt ℝ n f (g x))
    (hg : ContDiffAt ℝ n g x) :
    ∃ u : ℝ × E → F, u (0, x) = g x ∧ ContDiffAt ℝ n u (0, x) ∧
      ∀ᶠ p in 𝓝 (0, x), u p = g p.2 + p.1 • f (u p) := by
  let G (q : (ℝ × E) × F) := q.2 - (g q.1.2 + q.1.1 • f q.2)
  have h : ContDiffAt ℝ n G ((0, x), g x) :=
    contDiffAt_snd.sub ((hg.comp _ contDiffAt_fst.snd).add
      (contDiffAt_fst.fst.smul (hf.comp (((0 : ℝ), x), g x) (f := Prod.snd) contDiffAt_snd)))
  have hi : (fderiv ℝ (fun y => G ((0, x), y)) (g x)).IsInvertible := by
    simp only [G, zero_smul, add_zero]
    change (fderiv ℝ (fun y => id y - g x) (g x)).IsInvertible
    rw [((hasFDerivAt_id (𝕜 := ℝ) (g x)).sub_const (g x)).fderiv]
    exact ⟨.refl _ _, rfl⟩
  obtain ⟨u, hu, hd, he, _⟩ := exists_implicit h hn (by simp [G]) hi
  exact ⟨u, hu, hd, he.mono fun _ h => sub_eq_zero.mp h⟩

private theorem secant_ne (hx : x ∈ X.dom) (hv : ContDiffAt ℝ n X.vec x) (hn : n ≠ 0) :
    X.domain ∈ 𝓝 (0, x) ∧ ContDiffAt ℝ n (Function.uncurry X.secant) (0, x) := by
  let f := primitiveL E ∘ superpose I X.vec
  have hf : ContDiffAt ℝ n f (const I x) :=
    (primitiveL E).contDiff.contDiffAt.comp _ (Superpose.contDiffAt fun _ => hv)
  obtain ⟨u, hu, hd, he⟩ := solve (g := const I) hn hf (ContDiffAt.cconst contDiffAt_id)
  have hm : ∀ᶠ p in 𝓝 (0, x), ∀ s, u p s ∈ X.dom := by
    refine hd.continuousAt.eventually (Superpose.eventually fun s => ?_)
    rw [hu]
    exact X.isOpen.mem_nhds hx
  let L : C(I, E) →L[ℝ] E := evalCLM ℝ 1
  have hb : ∀ᶠ p in 𝓝 (0, x), p ∈ X.domain ∧ X.secant p.1 p.2 = L (f (u p)) := by
    filter_upwards [hm, he] with p hm he
    exact X.of_equation hm (superpose_apply (fun s => (X.contDiffAt_vec (hm s)).continuousAt)) he
  rw [← hu] at hf
  exact ⟨hb.mono fun _ => And.left,
    (L.contDiff.contDiffAt.comp _ (hf.comp _ hd)).congr_of_eventuallyEq
      (hb.mono fun _ => And.right)⟩

theorem secant_local (hx : x ∈ X.dom) (hv : ContDiffAt ℝ n X.vec x) :
    X.domain ∈ 𝓝 (0, x) ∧ ContDiffAt ℝ n (Function.uncurry X.secant) (0, x) := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨hm, h⟩ := X.secant_ne hx (X.contDiffAt_vec hx) one_ne_zero
    exact ⟨hm, h.of_le bot_le⟩
  exact X.secant_ne hx hv hn

theorem smooth_zero (hx : x ∈ X.dom) (hv : ContDiffAt ℝ n X.vec x) :
    X.domain ∈ 𝓝 (0, x) ∧ ContDiffAt ℝ n (Function.uncurry X.flow) (0, x) := by
  obtain ⟨hm, h⟩ := X.secant_local hx hv
  exact ⟨hm, (contDiffAt_snd.add (contDiffAt_fst.smul h)).congr_of_eventuallyEq
    (.of_forall (fun _ => X.flow_eq _ _))⟩

end OAI.MathematicalPhysics.NewtonianGravity.VF

/-!
## Global regularity on the open flow domain

We give a general induction principle: a property of (time, launch) closed under
composition can be verified locally around time zero along a solution arc. This
propagates existence on a neighborhood and smooth (or analytic) dependence.

In particular the flow domain is open and each flow line is an ordinary motion on
the full maximal open interval `times`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.VF

open Set Filter Function
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : VF E)
variable {x : E} {t : ℝ}

/-- Induction by composition over a solution segment. -/
theorem flow_induction (P : ℝ → E → Prop) (ht : t ∈ X.times x)
    (hlocal : ∀ r ∈ uIcc 0 t, ∀ᶠ z : ℝ × E in 𝓝 (0, X.flow r x), P z.1 z.2)
    (hcomp : ∀ (a b : ℝ) (y : E), a ∈ X.times y → b ∈ X.times (X.flow a y) →
      P a y → P b (X.flow a y) → P (b + a) y) :
    P t x := by
  obtain ⟨f, hf, h0⟩ := X.mem_times.mp ht
  have hi (r s : ℝ) (hr : r ∈ uIcc 0 t) (hs : s ∈ uIcc 0 t) : P (s - r) (f r) := by
    refine ordConnected_uIcc.isPreconnected.induction₂' (fun a b => P (b - a) (f a)) ?_ ?_ hr hs
    · intro a ha
      have h := hlocal a ha
      rw [(hf.flow ordConnected_uIcc left_mem_uIcc h0 ha).2] at h
      have h₁ : Tendsto (fun b => (b - a, f a)) (𝓝[uIcc 0 t] a) (𝓝 (0, f a)) := by
        rw [← sub_self a]
        exact ((continuousWithinAt_id.sub continuousWithinAt_const).prodMk
          continuousWithinAt_const).tendsto
      have h₂ : Tendsto (fun b => (a - b, f b)) (𝓝[uIcc 0 t] a) (𝓝 (0, f a)) := by
        have hd : Tendsto (fun b => a - b) (𝓝[uIcc 0 t] a) (𝓝 0) := by
          rw [← sub_self a]
          exact (continuousWithinAt_const.sub continuousWithinAt_id).tendsto
        exact hd.prodMk_nhds (hf.continuousOn a ha)
      exact (h₁.eventually h).and (h₂.eventually h)
    · intro a b c ha hb hc hab hbc
      obtain ⟨hm, e⟩ := hf.flow_sub ordConnected_uIcc ha hb
      rw [← sub_add_sub_cancel c b a]
      exact hcomp _ _ _ hm (e.symm ▸ (hf.flow_sub ordConnected_uIcc hb hc).1) hab (e.symm ▸ hbc)
  simpa only [sub_zero, h0] using hi _ _ left_mem_uIcc right_mem_uIcc

variable [CompleteSpace E] {n : ℕ∞ω}

private theorem smooth_aux (hn : n ≠ ∞) (ht : t ∈ X.times x)
    (hv : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ n X.vec (X.flow r x)) :
    X.domain ∈ 𝓝 (t, x) ∧ ContDiffAt ℝ n (uncurry X.flow) (t, x) := by
  refine X.flow_induction (fun a y =>
    X.domain ∈ 𝓝 (a, y) ∧ ContDiffAt ℝ n (uncurry X.flow) (a, y)) ht ?_ ?_
  · intro r hr
    obtain ⟨hm, h⟩ := X.smooth_zero (X.flow_mem (X.uIcc_subset_times ht hr)) (hv r hr)
    exact (eventually_eventually_nhds.mpr hm).and (h.eventually hn)
  · rintro a b y _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    let A (z : ℝ × E) := (a, z.2)
    let B (z : ℝ × E) := (z.1 - a, uncurry X.flow (A z))
    have hA : ContDiffAt ℝ n A (b + a, y) := contDiffAt_const.prodMk contDiffAt_snd
    have hB : ContDiffAt ℝ n B (b + a, y) :=
      (contDiffAt_fst.sub contDiffAt_const).prodMk (ha'.comp (f := A) (g := uncurry X.flow) _ hA)
    have e : B (b + a, y) = (b, X.flow a y) := by
      simp only [B, A, uncurry, add_sub_cancel_right]
    rw [← e] at hb hb'
    have h : ∀ᶠ z in 𝓝 (b + a, y), z ∈ X.domain ∧ uncurry X.flow z = uncurry X.flow (B z) := by
      filter_upwards [hA.continuousAt.tendsto ha, hB.continuousAt.tendsto hb] with z hzA hzB
      change a ∈ X.times z.2 at hzA
      change z.1 - a ∈ X.times (X.flow a z.2) at hzB
      have := X.flow_add_pair hzA hzB
      rw [sub_add_cancel] at this
      exact this
    exact ⟨h.mono (fun _ => And.left),
      (hb'.comp _ hB).congr_of_eventuallyEq (h.mono (fun _ => And.right))⟩

/-- Smooth dependence, local version. -/
theorem contDiffAt_flow_of_arc (ht : t ∈ X.times x)
    (hv : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ n X.vec (X.flow r x)) :
    ContDiffAt ℝ n (uncurry X.flow) (t, x) := by
  by_cases hn : n = ∞
  · subst n
    refine contDiffAt_infty.mpr fun k =>
      (X.smooth_aux (by simp) ht (fun r hr => contDiffAt_infty.mp (hv r hr) k)).2
  · exact (X.smooth_aux hn ht hv).2

theorem contDiffAt_flow (hv : ContDiffOn ℝ n X.vec X.dom) (ht : t ∈ X.times x) :
    ContDiffAt ℝ n (uncurry X.flow) (t, x) :=
  X.contDiffAt_flow_of_arc ht (fun _ hr => hv.contDiffAt <|
    X.isOpen.mem_nhds <| X.flow_mem <| X.uIcc_subset_times ht hr)

theorem contDiffOn_flow (hv : ContDiffOn ℝ n X.vec X.dom) :
    ContDiffOn ℝ n (uncurry X.flow) X.domain :=
  fun _ h => (X.contDiffAt_flow hv h).contDiffWithinAt

theorem domain_mem_nhds (ht : t ∈ X.times x) : X.domain ∈ 𝓝 (t, x) :=
  (X.smooth_aux (n := 1) (by simp) ht (fun _ hr => X.contDiffAt_vec <|
    X.flow_mem <| X.uIcc_subset_times ht hr)).1

theorem isOpen_domain : IsOpen X.domain :=
  isOpen_iff_mem_nhds.mpr fun _ h => X.domain_mem_nhds h

theorem isOpen_times (x : E) : IsOpen (X.times x) :=
  X.isOpen_domain.preimage (continuous_id.prodMk (continuous_const (y := x)))

theorem isOpen_source (t : ℝ) : IsOpen (X.source t) :=
  X.isOpen_domain.preimage ((continuous_const (y := t)).prodMk continuous_id)

theorem continuousAt_flow (ht : t ∈ X.times x) :
    ContinuousAt (uncurry X.flow) (t, x) :=
  (X.contDiffAt_flow X.contDiff ht).continuousAt

theorem continuousOn_flow : ContinuousOn (uncurry X.flow) X.domain :=
  (X.contDiffOn_flow X.contDiff).continuousOn

theorem contDiffAt_flow_const (hv : ContDiffOn ℝ n X.vec X.dom) (ht : t ∈ X.times x) :
    ContDiffAt ℝ n (X.flow t) x :=
  (X.contDiffAt_flow hv ht).comp (g := uncurry X.flow) (f := fun y => (t, y)) x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem contDiffOn_flow_const (hv : ContDiffOn ℝ n X.vec X.dom) (t : ℝ) :
    ContDiffOn ℝ n (X.flow t) (X.source t) :=
  fun _ h => (X.contDiffAt_flow_const hv h).contDiffWithinAt

theorem continuousOn_flow_const (t : ℝ) : ContinuousOn (X.flow t) (X.source t) :=
  (X.contDiffOn_flow_const X.contDiff t).continuousOn

omit [CompleteSpace E] in
theorem solvesOn_flow_segment (ht : t ∈ X.times x) :
    X.SolvesOn (fun r => X.flow r x) (uIcc 0 t) := by
  obtain ⟨f, hf, h0⟩ := X.mem_times.mp ht
  exact hf.congr (fun _ hr => (hf.flow ordConnected_uIcc left_mem_uIcc h0 hr).2)

theorem hasDerivAt_flow (ht : t ∈ X.times x) :
    HasDerivAt (fun r => X.flow r x) (X.vec (X.flow t x)) t := by
  obtain ⟨a, b, ⟨hat, htb⟩, hn, hs⟩ :=
    exists_Icc_mem_subset_of_mem_nhds ((X.isOpen_times x).mem_nhds ht)
  have ha := hs (left_mem_Icc.mpr (hat.trans htb))
  have hb := hs (right_mem_Icc.mpr (hat.trans htb))
  have h := X.solvesOn_flow_segment ha
  rw [uIcc_comm] at h
  exact (h.union (X.solvesOn_flow_segment hb) isClosed_Icc isClosed_Icc).hasDerivAt
    (mem_of_superset hn
      (Icc_subset_uIcc.trans uIcc_subset_uIcc_union_uIcc))

theorem solvesOn_flow (x : E) : X.SolvesOn (fun t => X.flow t x) (X.times x) :=
  ⟨fun _ => X.flow_mem, fun _ ht => (X.hasDerivAt_flow ht).hasDerivWithinAt⟩

theorem analyticAt_flow (hv : AnalyticOnNhd ℝ X.vec X.dom) (ht : t ∈ X.times x) :
    AnalyticAt ℝ (uncurry X.flow) (t, x) :=
  (X.contDiffAt_flow (hv.contDiffOn X.isOpen.uniqueDiffOn) ht).analyticAt

theorem analyticOnNhd_flow (hv : AnalyticOnNhd ℝ X.vec X.dom) :
    AnalyticOnNhd ℝ (uncurry X.flow) X.domain :=
  fun _ h => X.analyticAt_flow hv h

theorem continuousAt_flow_const (ht : t ∈ X.times x) : ContinuousAt (X.flow t) x :=
  (X.contDiffAt_flow_const X.contDiff ht).continuousAt

end OAI.MathematicalPhysics.NewtonianGravity.VF

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter
open scoped Topology ENNReal

/-! ## End filters and orientation -/

namespace Side

variable (s : Side)

@[simp] theorem time_zero : s.time 0 = 0 := by cases s <;> simp
@[simp] theorem time_time (t : ℝ) : s.time (s.time t) = t := by cases s <;> simp
@[simp] theorem time_neg (t : ℝ) : s.time (-t) = -s.time t := by cases s <;> rfl

theorem time_add (a b : ℝ) : s.time (a + b) = s.time a + s.time b := by
  cases s
  · rfl
  · exact neg_add a b

theorem time_sub (a b : ℝ) : s.time (a - b) = s.time a - s.time b := by
  rw [sub_eq_add_neg, time_add, time_neg, sub_eq_add_neg]

@[simp] theorem flip_future : future.flip = past := rfl
@[simp] theorem flip_past : past.flip = future := rfl
@[simp] theorem flip_flip : s.flip.flip = s := by cases s <;> rfl
@[simp] theorem time_flip (t : ℝ) : s.flip.time t = -s.time t := by cases s <;> simp

@[fun_prop] theorem continuous_time : Continuous s.time := by
  cases s
  · exact continuous_id
  · exact continuous_id.neg

end Side

variable {T : ℝ≥0∞}

@[simp] theorem endFilter_top : endFilter ⊤ = atTop := ite_eq_left rfl

theorem endFilter_of_ne_top (h : T ≠ ⊤) : endFilter T = 𝓝[<] T.toReal := ite_eq_right h

instance instNeBotEndFilter (T : ℝ≥0∞) : (endFilter T).NeBot := by
  unfold endFilter
  split <;> infer_instance

theorem tendsto_ofReal_endFilter (T : ℝ≥0∞) : Tendsto ENNReal.ofReal (endFilter T) (𝓝 T) := by
  rcases eq_or_ne T ⊤ with rfl | h
  · rw [endFilter_top]; exact ENNReal.tendsto_ofReal_atTop
  · rw [endFilter_of_ne_top h]
    have h' := (ENNReal.continuous_ofReal.continuousAt (x := T.toReal)).tendsto
    rw [ENNReal.ofReal_toReal h] at h'
    exact h'.mono_left nhdsWithin_le_nhds

theorem eventually_pos_endFilter (h : 0 < T) :
    ∀ᶠ t in endFilter T, 0 < t ∧ ENNReal.ofReal t < T := by
  rcases eq_or_ne T ⊤ with rfl | hne
  · rw [endFilter_top]
    exact (eventually_gt_atTop 0).mono fun _ ht => ⟨ht, ENNReal.ofReal_lt_top⟩
  · rw [endFilter_of_ne_top hne]
    filter_upwards [Ioo_mem_nhdsLT (ENNReal.toReal_pos h.ne' hne)] with t ht
    exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le hne).mpr ht.2⟩

/-- Convergence of nonnegative times from below. -/
theorem tendsto_endFilter_iff {α : Type*} {l : Filter α} {f : α → ℝ} (h : 0 < T) :
    Tendsto f l (endFilter T) ↔
      Tendsto (fun x => ENNReal.ofReal (f x)) l (𝓝 T) ∧ ∀ᶠ x in l, ENNReal.ofReal (f x) < T := by
  refine ⟨fun hf => ⟨(tendsto_ofReal_endFilter T).comp hf,
    hf.eventually ((eventually_pos_endFilter h).mono (fun _ => And.right))⟩, ?_⟩
  rintro ⟨hf, hlt⟩
  have hp : ∀ᶠ x in l, 0 < f x :=
    (hf.eventually (lt_mem_nhds h)).mono fun _ => ENNReal.ofReal_pos.mp
  rcases eq_or_ne T ⊤ with rfl | hne
  · rw [endFilter_top]
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hp, hf.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := a)))]
      with x hx hax
    exact ((ENNReal.ofReal_lt_ofReal_iff hx).mp hax).le
  · rw [endFilter_of_ne_top hne, tendsto_nhdsWithin_iff]
    constructor
    · exact ((ENNReal.tendsto_toReal hne).comp hf).congr'
        (hp.mono fun _ hx => ENNReal.toReal_ofReal hx.le)
    · filter_upwards [hp, hlt] with x hx hx'
      exact (ENNReal.ofReal_lt_iff_lt_toReal hx.le hne).mp hx'

namespace VF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : VF E)
variable {x : E} {t : ℝ} {s : Side}

@[simp] theorem dom_reverse : X.reverse.dom = X.dom := rfl
@[simp] theorem vec_reverse : X.reverse.vec = -X.vec := rfl

theorem SolvesOn.reverse {X : VF E} {f : ℝ → E} {I J : Set ℝ}
    (hf : X.SolvesOn f I) (h : MapsTo Neg.neg J I) :
    X.reverse.SolvesOn (fun t => f (-t)) J where
  mem _ ht := hf.mem (h ht)
  deriv t ht := by
    simpa only [neg_smul, one_smul, Function.comp_def, vec_reverse, Pi.neg_apply] using
      (hf.deriv (h ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt h

@[simp] theorem reverse_reverse : X.reverse.reverse = X := by
  cases X
  simp [reverse]

private theorem reverse_pair (ht : -t ∈ X.times x) :
    t ∈ X.reverse.times x ∧ X.reverse.flow t x = X.flow (-t) x := by
  obtain ⟨f, hf, h0, h⟩ := X.flow_spec ht
  rw [h]
  have hm : MapsTo Neg.neg (uIcc 0 t) (uIcc 0 (-t)) := by
    simpa using (show Antitone (Neg.neg : ℝ → ℝ) from fun _ _ h => neg_le_neg h).mapsTo_uIcc
      (a := 0) (b := t)
  exact (hf.reverse hm).flow_end (by simpa)

@[simp] theorem mem_times_reverse : t ∈ X.reverse.times x ↔ -t ∈ X.times x := by
  refine ⟨fun h => ?_, fun h => (X.reverse_pair h).1⟩
  simpa only [reverse_reverse] using
    (X.reverse.reverse_pair (t := -t) (by simpa using h)).1

@[simp] theorem flow_reverse (t : ℝ) (x : E) : X.reverse.flow t x = X.flow (-t) x := by
  by_cases ht : -t ∈ X.times x
  · exact (X.reverse_pair ht).2
  · rw [X.flow_of_notMem ht, X.reverse.flow_of_notMem (by simpa)]

@[simp] theorem life_reverse (s : Side) (x : E) :
    X.reverse.life s x = X.life s.flip x := by
  simp only [life_eq, mem_times_reverse, Side.time_flip]

@[simp] theorem orient_future : X.orient .future = X := rfl
@[simp] theorem orient_past : X.orient .past = X.reverse := rfl

@[simp] theorem dom_orient : (X.orient s).dom = X.dom := by cases s <;> rfl

@[simp] theorem mem_times_orient : t ∈ (X.orient s).times x ↔ s.time t ∈ X.times x := by
  cases s <;> simp

@[simp] theorem flow_orient (s : Side) (t : ℝ) (x : E) :
    (X.orient s).flow t x = X.flow (s.time t) x := by cases s <;> simp

theorem Tplus_orient (s : Side) (x : E) : (X.orient s).Tplus x = X.life s x := by
  cases s <;> simp [Tplus]

/-! ## Lifetimes -/

variable [CompleteSpace E]

theorem mem_times_iff_nonneg (ht : 0 ≤ t) :
    t ∈ X.times x ↔ ENNReal.ofReal t < X.Tplus x := by
  rw [Tplus, life_eq, lt_iSup_iff]
  simp only [lt_iSup_iff, Side.time_future, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
  constructor
  · intro hm
    have h := (X.isOpen_times x).mem_nhds hm
    obtain ⟨u, hu, hu'⟩ := (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (s := Ioi t) h)).exists
    exact ⟨u, hu', hu⟩
  · rintro ⟨u, hu, h⟩
    exact X.uIcc_subset_times hu (Icc_subset_uIcc ⟨ht, h.le⟩)

theorem time_mem_times (s : Side) (ht : 0 ≤ t) :
    s.time t ∈ X.times x ↔ ENNReal.ofReal t < X.life s x := by
  rw [← X.mem_times_orient, (X.orient s).mem_times_iff_nonneg ht, X.Tplus_orient]

theorem neg_mem_times (ht : 0 ≤ t) :
    -t ∈ X.times x ↔ ENNReal.ofReal t < X.Tminus x :=
  X.time_mem_times .past ht

theorem life_pos_iff : 0 < X.life s x ↔ x ∈ X.dom := by
  simpa using (X.time_mem_times (x := x) s (show (0 : ℝ) ≤ 0 from le_rfl)).symm

theorem life_pos (s : Side) (hx : x ∈ X.dom) : 0 < X.life s x :=
  X.life_pos_iff.mpr hx

theorem life_eq_zero_iff : X.life s x = 0 ↔ x ∉ X.dom := by
  simpa using not_congr (X.life_pos_iff (s := s) (x := x))

theorem mem_times_iff :
    t ∈ X.times x ↔ ENNReal.ofReal t < X.Tplus x ∧ ENNReal.ofReal (-t) < X.Tminus x := by
  rcases le_total 0 t with h | h
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), ← X.mem_times_iff_nonneg h]
    exact (and_iff_left_of_imp (fun ht => X.life_pos .past (X.mem_dom ht))).symm
  · rw [ENNReal.ofReal_of_nonpos h, ← X.neg_mem_times (neg_nonneg.mpr h), neg_neg]
    exact (and_iff_right_of_imp (fun ht => X.life_pos .future (X.mem_dom ht))).symm

theorem eventually_time_mem_times (s : Side) (hx : x ∈ X.dom) :
    ∀ᶠ t in X.endFilter s x, 0 < t ∧ s.time t ∈ X.times x :=
  (eventually_pos_endFilter (X.life_pos s hx)).mono fun _ ht =>
    ⟨ht.1, (X.time_mem_times s ht.1.le).mpr ht.2⟩

theorem life_top_iff : X.life s x = ⊤ ↔ ∀ t, 0 ≤ t → s.time t ∈ X.times x := by
  constructor
  · intro h t ht
    rw [X.time_mem_times s ht, h]
    exact ENNReal.ofReal_lt_top
  · intro h
    by_contra hne
    have := (X.time_mem_times s ENNReal.toReal_nonneg).mp
      (h (X.life s x).toReal ENNReal.toReal_nonneg)
    rw [ENNReal.ofReal_toReal hne] at this
    exact lt_irrefl _ this

theorem time_endpoint_notMem (hne : X.life s x ≠ ⊤) :
    s.time (X.life s x).toReal ∉ X.times x := by
  rw [X.time_mem_times s ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]
  exact lt_irrefl _

theorem time_mem_times_of_finite (hne : X.life s x ≠ ⊤) (ht : 0 ≤ t) :
    s.time t ∈ X.times x ↔ t < (X.life s x).toReal := by
  rw [X.time_mem_times s ht, ENNReal.ofReal_lt_iff_lt_toReal ht hne]

theorem life_flow_of_nonneg (ht : 0 ≤ t) (hm : s.time t ∈ X.times x) :
    X.life s (X.flow (s.time t) x) = X.life s x - ENNReal.ofReal t := by
  apply eq_of_forall_lt_iff
  intro r
  rcases eq_or_ne r ⊤ with rfl | hne
  · simp
  rw [← ENNReal.ofReal_toReal hne, lt_tsub_iff_right,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ht,
    ← X.time_mem_times s ENNReal.toReal_nonneg,
    ← X.time_mem_times s (add_nonneg ENNReal.toReal_nonneg ht), s.time_add, X.mem_times_flow hm]

theorem life_flow (s : Side) (hm : t ∈ X.times x) :
    X.life s (X.flow t x) + ENNReal.ofReal (s.time t) =
      X.life s x + ENNReal.ofReal (-s.time t) := by
  generalize ha : s.time t = a
  have : s.time a = t := by rw [← ha, s.time_time]
  subst t
  rcases le_total 0 a with h | h
  · rw [X.life_flow_of_nonneg h hm, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
    exact tsub_add_cancel_of_le ((X.time_mem_times s h).mp hm).le
  · rw [ENNReal.ofReal_of_nonpos h, add_zero]
    have hn : s.time (-a) ∈ X.times (X.flow (s.time a) x) := by
      rw [s.time_neg]
      exact (X.neg_pair hm).1
    have hl := X.life_flow_of_nonneg (neg_nonneg.mpr h) hn
    rw [s.time_neg, X.flow_neg hm] at hl
    rw [hl]
    exact (tsub_add_cancel_of_le ((X.time_mem_times s (neg_nonneg.mpr h)).mp hn).le).symm

theorem life_flow_eq_top (s : Side) (hm : t ∈ X.times x) :
    X.life s (X.flow t x) = ⊤ ↔ X.life s x = ⊤ := by
  simpa using Iff.of_eq (congrArg (· = ⊤) (X.life_flow s hm))

theorem toReal_life_flow (hne : X.life s x ≠ ⊤) (hm : t ∈ X.times x) :
    (X.life s (X.flow t x)).toReal = (X.life s x).toReal - s.time t := by
  have h := congrArg ENNReal.toReal (X.life_flow s hm)
  rw [ENNReal.toReal_add (mt (X.life_flow_eq_top s hm).mp hne) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h
  rcases le_total 0 (s.time t) with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), add_zero] at h
    exact eq_sub_of_add_eq h
  · rwa [max_eq_right ht, add_zero, max_eq_left (neg_nonneg.mpr ht), ← sub_eq_add_neg] at h

/-- Shift of elapsed times reindexes approaches to the end. -/
theorem map_endFilter (s : Side) (hm : t ∈ X.times x) :
    map (fun u => u + s.time t) (X.endFilter s (X.flow t x)) = X.endFilter s x := by
  unfold VF.endFilter
  rcases eq_or_ne (X.life s x) ⊤ with h | h
  · rw [(X.life_flow_eq_top s hm).mpr h, h, endFilter_top, map_add_atTop_eq]
  · rw [endFilter_of_ne_top (mt (X.life_flow_eq_top s hm).mp h), endFilter_of_ne_top h,
      X.toReal_life_flow h hm, map_add_right_nhdsLT, sub_add_cancel]

theorem lowerSemicontinuous_life (s : Side) : LowerSemicontinuous (X.life s) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  rcases eq_or_ne r ⊤ with rfl | h
  · simp
  have : X.life s ⁻¹' Ioi r = X.source (s.time r.toReal) := by
    ext y
    rw [X.mem_source, X.time_mem_times s ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h]
    rfl
  rw [this]
  exact X.isOpen_source _

theorem tendsto_life_flow (hx : x ∈ X.dom) (hne : X.life s x ≠ ⊤) :
    Tendsto (fun t => X.life s (X.flow (s.time t) x)) (X.endFilter s x) (𝓝 0) := by
  nth_rw 1 [show (0 : ℝ≥0∞) = X.life s x - X.life s x from (tsub_self _).symm]
  refine (ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_ofReal_endFilter _) (.inl hne)).congr' ?_
  filter_upwards [X.eventually_time_mem_times s hx] with t ht
  exact (X.life_flow_of_nonneg ht.1.le ht.2).symm

/-- At a finite endpoint a trajectory leaves each compact subset of the
vector field domain. -/
theorem eventually_notMem_compact {K : Set E} (hx : x ∈ X.dom) (hne : X.life s x ≠ ⊤)
    (hK : IsCompact K) (hKd : K ⊆ X.dom) :
    ∀ᶠ t in X.endFilter s x, X.flow (s.time t) x ∉ K := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨y, hy, hy'⟩ :=
    ((X.lowerSemicontinuous_life s).lowerSemicontinuousOn K).exists_isMinOn h hK
  filter_upwards [(X.tendsto_life_flow hx hne).eventually
    (gt_mem_nhds (X.life_pos s (hKd hy)))] with t ht
  exact fun hmem => not_le_of_gt ht (hy' hmem)

/-- A continuation criterion in the chosen direction `s`. -/
theorem time_mem_of_compact {K : Set E} (hx : x ∈ X.dom)
    (hK : IsCompact K) (hKd : K ⊆ X.dom) (ht : 0 ≤ t)
    (h : ∀ u ∈ Ioo 0 t, s.time u ∈ X.times x → X.flow (s.time u) x ∈ K) :
    s.time t ∈ X.times x := by
  rw [X.time_mem_times s ht]
  by_contra! hb
  have hne := (lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne
  obtain ⟨u, ⟨hu, hm⟩, hc⟩ := ((X.eventually_time_mem_times s hx).and
    (X.eventually_notMem_compact hx hne hK hKd)).exists
  exact hc (h u ⟨hu, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le).mp
    (lt_of_lt_of_le ((X.time_mem_times s hu.le).mp hm) hb)⟩ hm)

theorem mem_times_of_compact {K : Set E} (hx : x ∈ X.dom)
    (hK : IsCompact K) (hKd : K ⊆ X.dom)
    (h : ∀ u ∈ uIoo 0 t, u ∈ X.times x → X.flow u x ∈ K) :
    t ∈ X.times x := by
  rcases le_total 0 t with ht | ht
  · rw [uIoo_of_le ht] at h
    exact X.time_mem_of_compact (s := .future) hx hK hKd ht h
  · rw [uIoo_comm, uIoo_of_le ht] at h
    rw [← neg_neg t]
    exact X.time_mem_of_compact (s := .past) hx hK hKd (neg_nonneg.mpr ht)
      (fun u hu => h (-u) ⟨lt_neg.mpr hu.2, neg_lt_zero.mpr hu.1⟩)

end VF
end OAI.MathematicalPhysics.NewtonianGravity

namespace OAI.MathematicalPhysics.NewtonianGravity.VF
open Set Filter Function
open scoped Topology

/-! ## The variational equation -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : VF E)
variable [CompleteSpace E] {x : E} {s t : ℝ}

theorem differentiableAt_flow (ht : t ∈ X.times x) :
    DifferentiableAt ℝ (uncurry X.flow) (t, x) :=
  (X.contDiffAt_flow X.contDiff ht).differentiableAt one_ne_zero

theorem differentiableAt_flow_const (ht : t ∈ X.times x) :
    DifferentiableAt ℝ (X.flow t) x :=
  (X.contDiffAt_flow_const X.contDiff ht).differentiableAt one_ne_zero

theorem eventually_flow_add (ht : t ∈ X.times x) (h : s + t ∈ X.times x) :
    X.flow (s + t) =ᶠ[𝓝 x] X.flow s ∘ X.flow t := by
  filter_upwards [(X.isOpen_source _).mem_nhds ht, (X.isOpen_source _).mem_nhds h] with y hy hy'
  exact X.flow_add hy hy'

theorem fderiv_flow_add (ht : t ∈ X.times x) (h : s + t ∈ X.times x) :
    fderiv ℝ (X.flow (s + t)) x =
      fderiv ℝ (X.flow s) (X.flow t x) ∘L fderiv ℝ (X.flow t) x := by
  rw [(X.eventually_flow_add ht h).fderiv_eq]
  exact fderiv_comp x (X.differentiableAt_flow_const ((X.mem_times_flow ht).mpr h))
    (X.differentiableAt_flow_const ht)

/-- Variational equation, valid already in the C¹ case. We differentiate the average
velocity spatially; this gives the time difference quotient for the spatial derivative. -/
theorem hasDerivAt_fderiv_flow (ht : t ∈ X.times x) :
    HasDerivAt (fun r => fderiv ℝ (X.flow r) x)
      (fderiv ℝ X.vec (X.flow t x) ∘L fderiv ℝ (X.flow t) x) t := by
  have hy := X.flow_mem ht
  let f (h : ℝ) := X.secant h ∘ X.flow t
  have hcd : ContDiffAt ℝ 1 (uncurry f) (0, x) := by
    exact (X.secant_local hy (X.contDiffAt_vec hy)).2.comp
      (g := uncurry X.secant) (f := fun z : ℝ × E => (z.1, X.flow t z.2)) _
      (contDiffAt_fst.prodMk ((X.contDiffAt_flow_const X.contDiff ht).comp
        (g := X.flow t) _ contDiffAt_snd))
  have hc : ContinuousAt (fun h => fderiv ℝ (f h) x) 0 :=
    (hcd.fderiv (g := fun _ => x) (m := 0) contDiffAt_const (by simp)).continuousAt
  have he : f 0 = X.vec ∘ X.flow t := funext fun _ => X.secant_zero _
  rw [← fderiv_comp x ((X.contDiffAt_vec hy).differentiableAt one_ne_zero)
    (X.differentiableAt_flow_const ht), ← he, hasDerivAt_iff_tendsto_slope_zero]
  refine hc.continuousWithinAt.tendsto.congr' ?_
  have ha : Tendsto (fun h => h + t) (𝓝[≠] 0) (𝓝 t) := by
    simpa using ((continuousWithinAt_id (s := {0}ᶜ) (x := (0 : ℝ))).fun_add
      (continuousWithinAt_const (b := t))).tendsto
  filter_upwards [ha ((X.isOpen_times x).mem_nhds ht), self_mem_nhdsWithin] with h hm hn
  change h ≠ 0 at hn
  have hf : f h =ᶠ[𝓝 x] (fun y => h⁻¹ • (X.flow (h + t) y - X.flow t y)) := by
    filter_upwards [X.eventually_flow_add ht hm] with y heq
    rw [heq]
    exact ite_eq_right hn
  change fderiv ℝ (f h) x = _
  have dh := X.differentiableAt_flow_const hm
  have dt := X.differentiableAt_flow_const ht
  rw [hf.fderiv_eq, fderiv_fun_const_smul (dh.fun_sub dt), fderiv_fun_sub dh dt, add_comm t h]

theorem hasDerivAt_fderiv_flow_apply (ht : t ∈ X.times x) (v : E) :
    HasDerivAt (fun r => fderiv ℝ (X.flow r) x v)
      (fderiv ℝ X.vec (X.flow t x) (fderiv ℝ (X.flow t) x v)) t := by
  exact (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t
    (X.hasDerivAt_fderiv_flow ht)

omit [CompleteSpace E] in
@[simp] theorem fderiv_flow_zero (x : E) :
    fderiv ℝ (X.flow 0) x = ContinuousLinearMap.id ℝ E := by
  rw [show X.flow 0 = id from funext X.flow_zero, fderiv_id]

theorem fderiv_flow_neg (ht : t ∈ X.times x) :
    fderiv ℝ (X.flow (-t)) (X.flow t x) ∘L fderiv ℝ (X.flow t) x =
      ContinuousLinearMap.id ℝ E := by
  rw [← X.fderiv_flow_add ht (by simpa using X.mem_dom ht), neg_add_cancel, X.fderiv_flow_zero]

theorem isInvertible_fderiv_flow (ht : t ∈ X.times x) :
    (fderiv ℝ (X.flow t) x).IsInvertible := by
  refine .of_inverse ?_ (X.fderiv_flow_neg ht)
  simpa only [neg_neg, X.flow_neg ht] using X.fderiv_flow_neg (X.neg_pair ht).1

/-- Total derivative. -/
theorem fderiv_uncurry_flow (ht : t ∈ X.times x) (w : ℝ × E) :
    fderiv ℝ (uncurry X.flow) (t, x) w =
      w.1 • X.vec (X.flow t x) + fderiv ℝ (X.flow t) x w.2 := by
  let L := fderiv ℝ (uncurry X.flow) (t, x)
  have h := (X.differentiableAt_flow ht).hasFDerivAt
  have h₁ : L (1, 0) = X.vec (X.flow t x) :=
    ((h.comp (f := fun r => (r, x)) (g := uncurry X.flow) t
      (hasFDerivAt_prodMk_left t x)).hasDerivAt).unique (X.hasDerivAt_flow ht)
  have h₂ : L (0, w.2) = fderiv ℝ (X.flow t) x w.2 := by
    have : fderiv ℝ (X.flow t) x = L ∘L ContinuousLinearMap.inr ℝ ℝ E :=
      (h.comp (f := fun y => (t, y)) (g := uncurry X.flow) x (hasFDerivAt_prodMk_right t x)).fderiv
    rw [this]
    rfl
  rw [← h₁, ← h₂, ← map_smul, ← map_add]
  have he : w.1 • ((1, 0) : ℝ × E) + (0, w.2) = w := by ext <;> simp
  rw [he]

/-- Vector field invariance. -/
theorem fderiv_flow_vec (ht : t ∈ X.times x) :
    fderiv ℝ (X.flow t) x (X.vec x) = X.vec (X.flow t x) := by
  have h0 := X.zero_mem_times.mpr (X.mem_dom ht)
  have hd : HasDerivAt (fun r => X.flow r x) (X.vec x) 0 := by
    simpa using X.hasDerivAt_flow h0
  have hf : HasDerivAt (fun r => X.flow t (X.flow r x)) _ 0 :=
    (show HasFDerivAt (X.flow t) (fderiv ℝ (X.flow t) x) (X.flow 0 x) from
      (X.flow_zero x).symm ▸ (X.differentiableAt_flow_const ht).hasFDerivAt).comp_hasDerivAt 0 hd
  apply hf.unique
  have h := X.hasDerivAt_flow (X.zero_mem_times.mpr (X.flow_mem ht))
  rw [X.flow_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(X.isOpen_times x).mem_nhds h0,
    (X.isOpen_times (X.flow t x)).mem_nhds (X.zero_mem_times.mpr (X.flow_mem ht))] with r hr hr'
  obtain ⟨hm, e⟩ := X.flow_add_pair ht hr'
  rw [add_comm] at hm e
  rw [← X.flow_add hr hm, e]

end OAI.MathematicalPhysics.NewtonianGravity.VF

namespace OAI.MathematicalPhysics.NewtonianGravity.VF
open Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (X : VF E)

theorem measurable_flow : Measurable (uncurry X.flow) := by
  classical
  have h : X.domain.piecewise (uncurry X.flow) Prod.snd = uncurry X.flow := by
    funext z
    by_cases hz : z ∈ X.domain
    · exact ite_eq_left hz
    · exact (ite_eq_right hz).trans (X.flow_of_notMem hz).symm
  exact h ▸ (X.continuousOn_flow.measurable_piecewise continuous_snd.continuousOn
    X.isOpen_domain.measurableSet)

theorem measurable_flow_const (t : ℝ) : Measurable (X.flow t) :=
  X.measurable_flow.comp (measurable_const.prodMk measurable_id)

theorem measurable_life (s : Side) : Measurable (X.life s) :=
  (X.lowerSemicontinuous_life s).measurable

end OAI.MathematicalPhysics.NewtonianGravity.VF
