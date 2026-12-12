module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DeligneAction

/-!
# Testing filtrations by limits

Convenient unified notation for a couple of cocharacters. Vector filtrations
can be read from orders of growth along them.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Filter Topology DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

def drip : Filter ℂˣ := comap Units.val (𝓝 0)

instance : drip.NeBot := by
  refine comap_neBot_iff.mpr fun t ht => ?_
  obtain ⟨z,hz,hne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (s := {0}ᶜ) (eventually_mem_set.mpr ht)).and self_mem_nhdsWithin).exists
  exact ⟨Units.mk0 z hne,hz⟩

lemma drip_val : Tendsto Units.val drip (𝓝 0) := tendsto_comap

lemma drip_pow {n : ℤ} (hn : 0 ≤ n) :
    Tendsto (fun t : ℂˣ => (t : ℂ)^n) drip (𝓝 (0^n)) := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn
  simpa using drip_val.pow n

structure FiltrationLimits where
  path : ℂˣ → SDel
  cut : DeligneAction.HodgeIndex → ℤ
  test (i : DeligneAction.HodgeIndex) (t : ℂˣ) :
    char i.1 i.2 (path t) = (t : ℂ)^cut i

namespace FiltrationLimits

@[reducible] def hodge : FiltrationLimits where
  path t := (t⁻¹,1)
  cut i := i.1
  test := by simp [char]

@[reducible] def weight : FiltrationLimits where
  path t := (t,t)
  cut i := -(i.1+i.2)
  test i t := by simp only [char, neg_add, zpow_add₀ t.ne_zero]

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (c : FiltrationLimits) (s : DeligneAction V)

abbrev step (d : ℤ) := part s.piece (fun i => d ≤ c.cut i)

lemma weight_step (d : ℤ) : weight.step s d = s.W (-d) := by
  unfold step DeligneAction.W
  congr 1
  ext
  dsimp only [weight]; omega

lemma hodge_step (p : ℤ) : hodge.step s p = s.F p := rfl

lemma piece {i : DeligneAction.HodgeIndex} {x} (hx : x ∈ s.piece i) (t : ℂˣ) :
    s.act (c.path t) x = ((t : ℂ)^c.cut i) • x := by
  rw [s.mem_piece.mp hx _, c.test]

lemma piece_inv {i : DeligneAction.HodgeIndex} {x} (hx : x ∈ s.piece i) (t : ℂˣ) :
    s.act (c.path t)⁻¹ x = ((t : ℂ)^(-c.cut i)) • x := by
  rw [s.mem_piece.mp hx _, ← DeligneAction.color_val, map_inv, Units.val_inv_eq_inv_val,
    DeligneAction.color_val, c.test, _root_.zpow_neg]

variable [FiniteDimensional ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V]

omit [FiniteDimensional ℂ V] [T2Space V] in
lemma tendsto {d : ℤ} {x} (hx : x ∈ c.step s d) :
    ∃ y, Tendsto (fun t : ℂˣ => ((t : ℂ)^(-d)) • s.act (c.path t) x)
      drip (𝓝 y) := by
  refine part_induction hx ?_ ?_ ?_
  · intro i hi v hv
    simp_rw [c.piece s hv, smul_smul, ← zpow_add₀ (Units.ne_zero _)]
    exact ⟨_, (drip_pow (by omega)).smul tendsto_const_nhds⟩
  · exact ⟨0, by simp [tendsto_const_nhds]⟩
  · intro u v hu hv
    obtain ⟨_,hu⟩ := hu
    obtain ⟨_,hv⟩ := hv
    exact ⟨_, by simp_rw [map_add,smul_add]; exact hu.add hv⟩

lemma detect_proj {d : ℤ} {x y} (i : DeligneAction.HodgeIndex) (hi : c.cut i ≤ d)
    (h : Tendsto (fun t : ℂˣ => ((t : ℂ)^(-d)) • s.act (c.path t) x)
      drip (𝓝 y)) :
    s.proj i x = ((0 : ℂ)^(d + -c.cut i)) • s.proj i y := by
  refine tendsto_nhds_unique tendsto_const_nhds
    (((drip_pow (by omega)).smul (((s.proj i).continuous_of_finiteDimensional.continuousAt).tendsto.comp h)).congr ?_)
  intro t
  dsimp only [Function.comp_apply]
  rw [map_smul, s.proj_act, c.test, smul_smul, smul_smul,
    ← zpow_add₀ t.ne_zero, ← zpow_add₀ t.ne_zero]
  simp

lemma detect {d : ℤ} {x y}
    (h : Tendsto (fun t : ℂˣ => ((t : ℂ)^(-d)) • s.act (c.path t) x)
      drip (𝓝 y)) :
    x ∈ c.step s d := by
  refine s.internal.mem_part.mpr (fun i hi => ?_)
  simpa [_root_.zero_zpow _ (show d + -c.cut i ≠ 0 by omega)] using
    c.detect_proj s i (by omega) h

lemma detect_zero {d : ℤ} {x}
    (h : Tendsto (fun t : ℂˣ => ((t : ℂ)^(-d)) • s.act (c.path t) x)
      drip (𝓝 0)) :
    x ∈ c.step s (d+1) := by
  refine s.internal.mem_part.mpr (fun i hi => ?_)
  simpa using c.detect_proj s i (by omega) h

variable {V' : Type} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    [TopologicalSpace V'] [IsTopologicalAddGroup V'] [ContinuousSMul ℂ V'] [T2Space V']

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] in
lemma filtered_iff (s' : DeligneAction V') (f : V →ₗ[ℂ] V') :
    (∀ n x, x ∈ c.step s n → f x ∈ c.step s' n) ↔
    ∀ x, ∃ y, Tendsto (fun t => s'.act (c.path t) (f (s.act (c.path t)⁻¹ x)))
      drip (𝓝 y) := by
  constructor
  · intro h x
    refine s.internal.induction x ?_ ?_ ?_
    · intro i v hv
      simp_rw [c.piece_inv s hv, map_smul]
      have lle : s.piece i ≤ c.step s (c.cut i) := le_part _ i le_rfl
      exact c.tendsto s' (h _ _ (lle hv))
    · exact ⟨0, by simp⟩
    · rintro u v ⟨_,hu⟩ ⟨_,hv⟩
      simp_rw [map_add]
      exact ⟨_,hu.add hv⟩
  · intro h n
    suffices hh : c.step s n ≤ (c.step s' n).comap f from fun _ v => hh v
    refine part_le fun i hi v hv => ?_
    have mono : c.step s' (c.cut i) ≤ c.step s' n :=
      part_mono _ (fun _ hj => le_trans hi hj)
    obtain ⟨y,hy⟩ := h v
    simp_rw [c.piece_inv s hv, map_smul] at hy
    exact mono (c.detect s' hy)
