module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KBrokerCarry

/-!
# Rolling a polynomial dial through a score

On a slice of scenarios (`ℕ` → scenarios), successively:

* `vac`: twist the vacuum solver by the input twists.
* `initial`: thus the initial optical series is also twisted.
* `route`: optical operators along the slice are constant and linear
  on admitted profiles. Thus twist persists, by the `Route` lemma and
  optical persistence theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Hall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Logic ZoomCalc

variable [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ]

/-- A roll of the dial through a score. -/
structure Roll (H : Hall σ β ρ) (L : Lines t σ β ρ) (G : Cuts t σ β ρ) (k : Inputs t σ β ρ)
    (τ : Dial σ) (D : Set (MI σ)) (v : ℕ → Cases β ρ) : Prop where
  played : H.Played L G k
  down : MI.Down D
  through : D ⊆ H.D
  port (n) : H.Ω (v n) = H.Ω (v 0)
  lambda (n) : H.Λ (v n) = H.Λ (v 0)
  pilot (a n) : (L a).pilot (v n) = (L a).pilot (v 0)
  star (n) : k.lead (v n) = k.lead (v 0)
  bed : TwistMat τ D (fun n => k.meter (v n))
  seed (a) : TwistMat τ D (fun n => k.seed (v n) a)

namespace Roll

variable {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
  {k : Inputs t σ β ρ} {τ : Dial σ} {D : Set (MI σ)} {v : ℕ → Cases β ρ}
  (r : H.Roll L G k τ D v)

include r

omit [Finite σ] in
theorem same_score (n) : H.score L (v n) = H.score L (v 0) := by
  simp only [score, r.lambda, r.pilot]

variable [Finite ρ] [Theory]

theorem vac :
    Turnstile (H.vac L (G ∅)) (H.looms L) k.meter k.seed τ D v where
  ready := r.played.correct.ready
  through := r.through
  down := r.down
  loom n := congrArg Score.loom (r.same_score n)
  zone n := by
    funext a
    change (L a).zone _ = (L a).zone _
    rw [Line.zone, Line.zone, r.pilot]
  scales a := by
    have h := (r.played.chain.fit a.packet a.idx).scaled (v 0)
    exact ⟨fun c => h.smulF c, fun c => h.smulY c, fun c => h.T_smul c, fun c => h.C_smul c⟩
  star n := congrArg inert (r.star n)
  bed := r.bed
  seeds := r.seed

theorem route : (H.opt (G ∅)).Route (H.rigs L) (L.guards H) k.q D v where
  armed := r.played.correct.armed
  linear a := (r.played.chain.fit a.packet a.idx).linear (v 0)
  through := r.through
  down := r.down
  rig n := congrArg Score.rig (r.same_score n)
  guards n := by
    funext a θ
    change (L a).guard H _ _ = (L a).guard H _ _
    rw [Line.guard, Line.guard, r.pilot, r.port]
  port := r.port

variable [ArcTheory] [RawTheory] [Logic.Theory]

theorem h (u) : TwistMat τ D (fun n => (H.score L (v n)).h (k (v n)) u) :=
  r.vac.fabric.before r.down (w := H.w)
    (fun _ _ hd => uniform_matrix.mpr fun _ _ =>
      (r.played.chain.guided.vac isLowerSet_empty).uniform (r.through hd)
        (r.played.correct.logic.fabric_ok (r.through hd) _ _) _) u

theorem e (u) : TwistMat τ D (fun n => (H.score L (v n)).e (k (v n)) u) :=
  r.vac.dens.before r.down (w := H.w)
    (fun _ _ hd => uniform_matrix.mpr fun _ _ =>
      (r.played.chain.guided.vac isLowerSet_empty).uniform (r.through hd)
        (r.played.correct.logic.dens_ok (r.through hd) _ _) _) u

theorem initial :
    (H.opt (G ∅)).Sway τ D v (fun b => principal ((H.score L b).fabric (k b))) := by
  let M (n) := upper ((H.score L (v n)).fabric (k (v n)))
  let f (i j : Fin 4) (n : ℕ) : Series σ (GO t.key) := ⟨fun d z =>
    M n d (z.1,z.2.1) i j * (z.2.2 i : KC) * (z.2.2 j : KC)⟩
  let U : Set (Clocks t.key × OpticK.Phase 4) := Avg.over (H.Ω (v 0))
  have t : Twist τ D U (∑ i, ∑ j, f i j) := by
    refine Twist.sum fun i _ => Twist.sum fun j _ => ?_
    have hp (l : Fin 4) : Raw.PriceOn U (-(H.ow / 100)) (fun z => (z.2.2 l : KC)) :=
      fun z hz => (r.played.chain.ok.momentum _ z.2 hz l).ofK
    exact (((r.vac.upper i j).comp (mapsTo_univ (fun z => (z.1, z.2.1)) U)).weigh
        r.down (hp i)).weigh r.down (hp j)
  refine t.congr r.down fun n d _ z _ => ?_
  simp only [Finset.sum_apply, Series.sum_apply]
  rfl

theorem ham [Avg.PersistTheory] {u} (hu : IsLowerSet u) :
    Twist τ D (Avg.over (H.Ω (v 0)))
      (fun n => (H.score L (v n)).ham (k (v n)) u) :=
  r.route.persistent.cuts r.route.armed r.played.correct.start
    isLowerSet_empty hu (empty_subset _) (subset_univ _) (by
      simp only [Avg.Rig.cut_empty]
      exact r.initial)

end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Hall
