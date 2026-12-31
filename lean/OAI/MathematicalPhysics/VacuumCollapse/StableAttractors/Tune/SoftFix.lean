module

public import Mathlib.Analysis.Normed.Module.Convex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFixedPoint

/-!
# An approximate degree lemma

The control maps used in tuning only need to be stable at negligible
resolution, not continuous. See Thread.3.

We choose a selector already in the standard world; it lies in the
closed convex hull of the image in every neighborhood of itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune

set_option autoImplicit false

open Set Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def upper (s : Set E) (f : E → E) (x : E) : Set E :=
  {y | y ∈ s ∧ ∀ U : Set E, IsOpen U → x ∈ U →
    ∀ b : Set E, IsClosed b → Convex ℝ b → MapsTo f (U ∩ s) b → y ∈ b}

/-- Generalized fixed point, selected in compact convex s. -/
public def softFix (s : Set E) (f : E → E) :=
  Classical.epsilon fun x => x ∈ s ∧ x ∈ upper s f x

private theorem softFix_spec {s : Set E} {f : E → E}
    (hne : s.Nonempty) (hc : IsCompact s) (hv : Convex ℝ s) (hf : MapsTo f s s) :
    softFix s f ∈ s ∧ softFix s f ∈ upper s f (softFix s f) := by
  apply Classical.epsilon_spec (p := fun x => x ∈ s ∧ x ∈ upper s f x)
  apply kakutani hne hc hv
  · intro x hx
    refine ⟨⟨f x, hf hx, fun _ _ hxU _ _ _ hm => hm ⟨hxU, hx⟩⟩, fun y h => h.1, ?_⟩
    intro y hy z hz a b ha hb hab
    exact ⟨hv hy.1 hz.1 ha hb hab, fun u ho hxU B hB hC hm =>
      hC (hy.2 u ho hxU B hB hC hm) (hz.2 u ho hxU B hB hC hm) ha hb hab⟩
  · rw [isClosed_iff_frequently]
    intro p hp
    refine ⟨hc.isClosed.mem_of_frequently_of_tendsto (hp.mono fun q h => h.1)
      (continuous_fst.tendsto p),
      hc.isClosed.mem_of_frequently_of_tendsto (hp.mono fun q h => h.2.1)
      (continuous_snd.tendsto p), ?_⟩
    intro u ho hu b hcl hcv hm
    refine hcl.mem_of_frequently_of_tendsto ?_ (continuous_snd.tendsto p)
    exact (hp.and_eventually ((continuous_fst.tendsto p).eventually (ho.mem_nhds hu))).mono
      fun q h => h.1.2.2 u ho h.2 b hcl hcv hm

private theorem tiny_negl (K : Scale) : K.Negl (K.val ^ (-(Cur.n : ℝ))) := by
  intro b c _
  evt [Ev.le_n ⌈-c⌉₊] with h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le <|
    neg_le.mpr <| (Nat.le_ceil _).trans (Nat.cast_le.mpr h)

/-- Approximate Brouwer under stability, at arbitrary dimensions. -/
public theorem softFix_negl
    (K : Scale) {F : ℋ (Type*)}
    [∀ [Cur], NormedAddCommGroup F] [∀ [Cur], NormedSpace ℝ F]
    {s : ℋ (Set F)} {f : ℋ (F → F)}
    (hne : Ev s.Nonempty) (hc : Ev (IsCompact s)) (hv : Ev (Convex ℝ s))
    (hf : ∀ x : ℋ F, Ev (x ∈ s) → Ev (f x ∈ s))
    (hstable : ∀ x y : ℋ F, Ev (x ∈ s) → Ev (y ∈ s) →
      K.Negl (x - y) → K.Negl (f x - f y)) :
    Ev (softFix s f ∈ s) ∧ K.Negl (softFix s f - f (softFix s f)) := by
  let z : ℋ F := softFix s f
  have hm : Ev (MapsTo f s s) :=
    Ev.forall_dep.mpr fun x => Ev.imp_iff.mpr (hf x)
  have hs : Ev (z ∈ s ∧ z ∈ upper s f z) := by
    evt [hne, hc, hv, hm]
    exact softFix_spec hne hc hv hm
  obtain ⟨hz, hu⟩ := Ev.and_iff.mp hs
  refine ⟨hz, ?_⟩
  intro b c hbc
  let d : ℋ ℝ := K.val ^ (-(Cur.n : ℝ))
  have hl : Ev (MapsTo f (ball z d ∩ s) (closedBall (f z) (K.val ^ c))) := by
    refine Ev.forall_dep.mpr fun y => Ev.imp_iff.mpr fun h => ?_
    obtain ⟨hyz, hy⟩ := Ev.and_iff.mp h
    have hn : K.Negl (y - z) := by
      intro a e hae
      evt [hyz, tiny_negl K a e hae] with hyz h
      exact ((mem_ball_iff_norm.mp hyz).le.trans (le_abs_self _)).trans h
    evt [hstable y z hy hz hn b c hbc] with h
    exact mem_closedBall_iff_norm.mpr h
  evt [hu, hl]
  exact mem_closedBall_iff_norm.mp
    (hu.2 _ isOpen_ball (mem_ball_self (Real.rpow_pos_of_pos K.pos _)) _
      isClosed_closedBall (convex_closedBall _ _) hl)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune
