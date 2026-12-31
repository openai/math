module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Strip separators

A little plane topology used twice in shooting, analogous to the
regular-value argument near the end of [V] C5.3. We need only a
continuous path, not necessarily escaping at infinity.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false

open Set Filter Topology
open scoped unitInterval

private abbrev Circle := AddCircle (1 : ℝ)

/-- If both horizontal edges map to zero on the circle and the vertical
at zero winds once then every vertical has nonconstant image. -/
private theorem winds (g : I × ℝ → Circle) (hg : Continuous g)
    (g₀ : ∀ t, g (0, t) = 0) (g₁ : ∀ t, g (1, t) = 0)
    (f : I → ℝ) (hf : Continuous f) (f₀ : f 0 = 0) (f₁ : f 1 = 1)
    (h : ∀ s, g (s, 0) = ↑(f s)) (t : ℝ) : ∃ s, g (s, t) ≠ 0 := by
  let p : ℝ → Circle := (↑)
  have cov : IsCoveringMap p := AddCircle.isCoveringMap_coe 1
  have p₀ : p 0 = 0 := rfl
  have p₁ : p 1 = 0 := AddCircle.coe_period 1
  let G : C(I × ℝ, Circle) := ⟨g, hg⟩
  let F := ContinuousMap.const ℝ (0 : ℝ)
  have base : ∀ t, G (0, t) = p (F t) := g₀
  let L := cov.liftHomotopy G F base
  have proj (x) : p (L x) = g x := congrFun (cov.liftHomotopy_lifts ..) x
  have bot (x) : L (0, x) = 0 := cov.liftHomotopy_zero ..
  have slice (x : ℝ) : Continuous (fun s => L (s, x)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have vert : (fun s => L (s, 0)) = f :=
    cov.eq_of_comp_eq (slice 0) hf
      (funext fun s => (proj _).trans (h s)) 0 ((bot _).trans f₀.symm)
  have top : (fun u => L (1, u)) = fun _ => 1 :=
    cov.eq_of_comp_eq (L.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const
      (funext fun u => (proj _).trans ((g₁ u).trans p₁.symm))
      0 ((congrFun vert 1).trans f₁)
  by_contra! hconst
  have end_ : (fun s => L (s, t)) = fun _ => 0 :=
    cov.eq_of_comp_eq (slice t) continuous_const
      (funext fun s => (proj _).trans ((hconst s).trans p₀.symm)) 0 (bot _)
  exact one_ne_zero ((congrFun top t).symm.trans (congrFun end_ 1))

local instance : LocallyPathConnectedSpace (I × ℝ) := by
  let f (x : I × ℝ) := ((x.1 : ℝ), x.2)
  let g (x : ℝ × ℝ) : I × ℝ := (projIcc 0 1 zero_le_one x.1, x.2)
  have eq : g ∘ f = id := by ext <;> simp [f, g]
  apply IsQuotientMap.locallyPathConnectedSpace (f := g)
  refine .of_comp (f := f) (by unfold f; fun_prop)
    ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd) ?_
  rw [eq]
  exact .id

variable {S K : Set (I × ℝ)}

/-- Union of components of S meeting K over zero. -/
private def core (S K : Set (I × ℝ)) :=
  {x | ∃ a, (a, 0) ∈ K ∧ JoinedIn S (a, 0) x}

-- Circle map from f mod 1. We can null it out off core and retain
-- continuity and winding one.

private theorem reaches (ho : IsOpen S) (hk : IsClosed K) (h : K ⊆ S)
    {f : I × ℝ → ℝ} (hf : Continuous f)
    (h₀ : ∀ t, f (0, t) = 0) (h₁ : ∀ t, f (1, t) = 1)
    (off : ∀ x ∉ K, f x = 0 ∨ f x = 1) (t : ℝ) :
    ∃ b, (b, t) ∈ core S K := by
  classical
  let F x : Circle := ↑(f x)
  let g x := if x ∈ core S K then F x else 0
  have zero {x} (e : f x = 0 ∨ f x = 1) : F x = 0 ∧ g x = 0 := by
    have e' : F x = 0 := by
      rcases e with e | e <;> simp [F, e, AddCircle.coe_period]
    exact ⟨e', by simp [g, e']⟩
  have eq s : g (s, 0) = F (s, 0) := by
    by_cases k : (s, 0) ∈ K
    · exact ite_eq_left (show (s, 0) ∈ core S K from ⟨s, k, JoinedIn.refl (h k)⟩)
    · exact (zero (off _ k)).2.trans (zero (off _ k)).1.symm
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x ∈ K
    · have carries {y z} (e : JoinedIn S y z) : y ∈ core S K → z ∈ core S K
        | ⟨a, ha, hy⟩ => ⟨a, ha, hy.trans e⟩
      have loc : ∀ᶠ y in 𝓝 x, JoinedIn S x y := pathComponentIn_mem_nhds (ho.mem_nhds (h hx))
      by_cases dx : x ∈ core S K
      · have c : Continuous F := (AddCircle.continuous_mk' 1).comp hf
        exact c.continuousAt.congr (loc.mono fun _ e => (ite_eq_left (carries e dx)).symm)
      · exact continuousAt_const.congr (loc.mono fun _ e => (ite_eq_right (mt (carries e.symm) dx)).symm)
    · exact continuousAt_const.congr
        ((hk.isOpen_compl.eventually_mem hx).mono fun _ k => (zero (off _ k)).2.symm)
  obtain ⟨b, hb⟩ := winds g cg
    (fun u => (zero (.inl (h₀ u))).2) (fun u => (zero (.inr (h₁ u))).2)
    (fun s => f (s, 0)) (hf.comp (continuous_id.prodMk continuous_const))
    (h₀ 0) (h₁ 0) eq t
  exact ⟨b, by_contra fun e => hb (ite_eq_right e)⟩

-- Thus a single component (one accumulating such meetings) reaches
-- arbitrarily far.

private theorem common (ho : IsOpen S) (hk : IsClosed K) (h : K ⊆ S)
    (reach : ∀ t, ∃ b, (b, t) ∈ core S K) :
    ∃ z, Ici 0 ⊆ Prod.snd '' (pathComponentIn S z) := by
  choose b hb using reach
  choose a ha hj using fun t => show ∃ i, (i, 0) ∈ K ∧ JoinedIn S (i, 0) (b t, t) from hb t
  let base (i : I) := (i, (0 : ℝ))
  have cb : Continuous base := continuous_id.prodMk continuous_const
  obtain ⟨i, hi, c⟩ := (hk.preimage cb).isCompact.exists_mapClusterPt (f := atTop) (u := a)
    (le_principal_iff.mpr (mem_map.mpr (univ_mem' ha)))
  have j : JoinedIn S (base i) (base i) := JoinedIn.refl (h hi)
  have loc : ∀ᶠ z in 𝓝 (base i), JoinedIn S (base i) z :=
    pathComponentIn_mem_nhds (ho.mem_nhds (h hi))
  refine ⟨base i, fun t ht => ?_⟩
  obtain ⟨u, hu, he⟩ := frequently_atTop.mp (c.frequently (cb.continuousAt.eventually loc)) t
  exact (isPathConnected_pathComponentIn (h hi)).isConnected.isPreconnected.intermediate_value
    j (he.trans (hj u)) continuous_snd.continuousOn ⟨ht, hu⟩

-- Paste excursions to reach horizontal coordinate n at natural parameter n.

private theorem excursions {z : I × ℝ} (reach : Ici 0 ⊆ Prod.snd '' pathComponentIn S z) :
    ∃ f : ℝ → I × ℝ, Continuous f ∧ (∀ x, f x ∈ S) ∧ ∀ n : ℕ, (f n).2 = n := by
  choose p hp ep using fun n : ℤ => reach (show (0:ℝ) ≤ n.toNat from Nat.cast_nonneg _)
  choose γ hγ using fun n => show JoinedIn S z (p n) from hp n
  let g (n : ℤ) (x : ℝ) := (γ n).extend (1 - 4*|x-n|)
  let f x := g (round x) x
  have agrees (n : ℤ) (x : ℝ) (h : |x-n| < 3/4) : g n x = f x := by
    by_cases e : n = round x
    · subst n; rfl
    have hΔ : (1 : ℝ) ≤ |x-n| + |x-round x| :=
      calc 1 ≤ |(n : ℝ) - round x| := by
              exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr e)
           _ ≤ |(n : ℝ)-x| + |x-round x| := abs_sub_le ..
           _ = _ := by rw [abs_sub_comm (n : ℝ)]
    have dead (m : ℤ) : g m x = z :=
      (γ m).extend_of_le_zero (by linarith only [hΔ, h, round_le x m])
    exact (dead n).trans (dead _).symm
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    let n := round x
    have c : Continuous (fun y : ℝ => |y-n|) :=
      (continuous_id.sub continuous_const).abs
    have hx : |x-n| < 3/4 := (abs_sub_round x).trans_lt (by norm_num)
    have cg : Continuous (g n) := (γ n).continuous_extend.comp
      (continuous_const.sub (continuous_const.mul c))
    refine cg.continuousAt.congr ?_
    exact (c.continuousAt.eventually (gt_mem_nhds hx)).mono (agrees n)
  have e (n : ℤ) : f n = p n := by
    unfold f g
    rw [round_intCast, sub_self, abs_zero, mul_zero, sub_zero, Path.extend_one]
  exact ⟨f, cf, fun _ => hγ _ _, fun n => by simpa using (congrArg Prod.snd (e n)).trans (ep n)⟩

/-- Path through a strip separator. Hypothesis: the closed K inside
open S blocks passage from edge to edge, witnessed by a continuous function
taking only values 0 and 1 off K, with opposite edge values.
Then there's a continuous path in S projecting
onto at least the nonnegative half-line. More precisely, the second
coordinate is n at each natural n. -/
public theorem separator (ho : IsOpen S) (hk : IsClosed K) (h : K ⊆ S)
    {g : I × ℝ → ℝ} (hg : Continuous g)
    (h₀ : ∀ t, g (0, t) = 0) (h₁ : ∀ t, g (1, t) = 1)
    (off : ∀ x ∉ K, g x = 0 ∨ g x = 1) :
    ∃ f : ℝ → I × ℝ, Continuous f ∧ (∀ x, f x ∈ S) ∧ ∀ n : ℕ, (f n).2 = n := by
  obtain ⟨_, reach⟩ := common ho hk h (reaches ho hk h hg h₀ h₁ off)
  exact excursions reach

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
