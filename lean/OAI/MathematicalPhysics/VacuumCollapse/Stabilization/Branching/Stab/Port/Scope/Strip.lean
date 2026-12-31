module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Quiet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Matching a square to its interpolation

We gather here exactly what we'll need from low stability of the
compactified Hamiltonian construction, on one square of a deformation.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Port.Beat SmoothBranching.Generic
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped ContDiff

variable {θ : Turf} {e : Env} {n : ℕ} {b : Scope e n}

open SmoothBranching.Stab.Port.Grid (axes)

lemma paint_rapid {X E : Type} [NormedAddCommGroup X] [NormedAddCommGroup E]
    [NormedSpace ℝ X] [NormedSpace ℝ E]
    {x : HC (X → E)} {g : X → E} {z : Hy X} {p : Hy Param} {j k l : ℕ}
    (cd : Ev (∀ d ∈ dirs, ContDiff ℝ k (coef d x)))
    (high : ∀ d ∈ dirs, jnorm l (coef d x) z ≺[poly] 1)
    (base : Ev (vertex ∅ x = g))
    (jk : j ≤ k) (jl : j ≤ l) (m) (np : Near (𝓝 0) p) :
    jnorm j (paint m x p - g) z ≺[poly] 1 := by
  let good (f : Hy (X → E)) := Ev (ContDiffAt ℝ j f z) ∧ jnorm j f z ≺[poly] 1
  have each d (hd : d ∈ dirs) : good (tone d p • pen m d x) := by
    have a := cd.mono fun h => ((h d hd).of_le (Nat.cast_le.mpr jk)).contDiffAt (x := z)
    simp only [pen,smul_smul]
    have c := real_cost (np.map (tone_cd d).continuous.continuousAt)
    have one : Ev (1 ≤ (K^m)^d.card) :=
      .of_forall (one_le_pow₀ (one_le_pow₀ K_one))
    have q := (Budget.Bound.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (jnorm_mono jl))).trans_strict
      (high d hd)
    exact ⟨a.mono (fun h => h.const_smul (tone d p * ((K^m)^d.card)⁻¹)), by
      ugrow [q,c,one,a.mono fun h => jnorm_const_smul (tone d p * ((K^m)^d.card)⁻¹) h]⟩
  have sum (s : Finset (Finset ℕ)) (hs : s ⊆ dirs) :
      good (∑ d ∈ s, tone d p • pen m d x) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨.of_forall contDiffAt_const,by
        change jnorm j (fun _ => (0:E)) z ≺[poly] 1
        simp only [jnorm_const,norm_zero]; ugrow []⟩
    | insert _ _ n ih =>
      simp only [Finset.sum_insert n]
      obtain ⟨h,l⟩ := each _ (hs (Finset.mem_insert_self ..))
      obtain ⟨a,c⟩ := ih (Finset.Subset.trans (Finset.subset_insert ..) hs)
      exact ⟨(h.and a).mono (fun e => e.1.add e.2),
        (Budget.Bound.of_le (.of_forall (jnorm_nonneg ..))
          ((h.and a).mono (fun e => jnorm_add e.1 e.2))).trans_strict (l.add c)⟩
  refine (Budget.Bound.of_ev_eq ?_).trans_strict (sum _ (Finset.Subset.refl _)).2
  exact base.mono fun e => by rw [paint,e]; simp

lemma node_near (m d) : Near (𝓝 0) (vertex d (node m)) := by
  have h : Near (𝓝 0) (K^m*step) := near_zero_iff.mpr (by ugrow [K_poly.pow m,step_tiny])
  have a (i : ℕ) : Near (𝓝 0) (if i ∈ d then K^m*step else 0) := by
    split_ifs
    · exact h
    · exact .const _
  exact (a 0).prodMk (a 1)

variable [SiteCore] [Tracks] [Cusp.Engine]

/-- An interpolated square valid up to a named time. -/
structure Strip (b : Scope e n) (v : V n) (T : ℝ) (Y : HC (Sky → ℝ)) (G : Hy (Grid Met))
    (f : Hy (Film e.θ)) (m : ℕ) : Prop extends Ripe b v T f where
  hear {z} : z ∈ b.recv → z.t < T → ∀ {y : Hy Sky}, Near (𝓝 z) y →
    Ev (OnCube axes (f.hear b.dimRate T (node m,y) = Y y))
  evening {z r} : z ∈ b.recv → z.t < T → r < 0 → b.Seal G z r →
    ∀ {p : Hy Param}, Near (𝓝 0) p → Evening b v T r z f p

variable [Stage]
namespace Weave

variable {σ : Hy (Grid (Scope e n))} (h : Weave b σ)
include h

variable (i j : Bool) {m : ℕ} {p : Hy Param}

lemma slot_gap (np : Near (𝓝 0) p) (u : Hy ℝ) :
    ‖paint m (Grid.cube i j σ).slots p u - b.slots u‖ ≺[poly] 1 := by
  have s := paint_rapid (j := 0) (l := 1) (g := b.slots) (z := u)
    ((h.cd i j).mono fun e d hd => (e d hd).2)
    (fun d hd => h.deform.quiet u d (dirs_spec hd).1 (dirs_spec hd).2 i j)
    (h.base.mono fun e => congrArg slots e) (Nat.zero_le _) (Nat.zero_le _) m np
  simp only [jnorm_zero] at s
  exact s

lemma metric_gap {z : Hy (V 4)} {k l : ℕ} (np : Near (𝓝 0) p)
    (q : Grid.Quiet l (siteGrid (shows σ)) z) (a : k ≤ level e.θ) (le : k ≤ l) :
    jnorm k (paint m (Grid.cube i j σ).g p - b.g) z ≺[poly] 1 :=
  paint_rapid ((h.cd i j).mono fun e d hd => (e d hd).1)
    (fun d hd => q d (dirs_spec hd).1 (dirs_spec hd).2 i j)
    (h.base.mono fun e => congrArg Scope.g e) a le m np

variable {v : V n} {T : ℝ} {w : HC (V n)}

lemma evening (ripe : Ripe b v T (b.spool (Grid.cube i j σ) w m))
    {z r} (hz : z ∈ b.recv) (lt : z.t < T) (neg : r < 0)
    (s : b.Seal (siteGrid (shows σ)) z r) (np : Near (𝓝 0) p) :
    Evening b v T r z (b.spool (Grid.cube i j σ) w m) p where
  toRipe := ripe
  screen := ⟨ripe.spire,hz,lt,neg⟩
  near := np
  fixed := .of_forall rfl
  slot_gap := h.slot_gap i j np
  red_gap {_ u} _ := by
    have q := h.deform.red u
    simp_rw [ripe.pod.hut.red] at q
    exact h.metric_gap i j np q (by unfold level; omega) (by omega)
  seal_gap {y} ny d hd := by
    have q := h.metric_gap i j (m := m) np (s y ny d hd) (Nat.zero_le _) (Nat.zero_le _)
    simp only [jnorm_zero] at q
    exact q

variable [LawAPI] [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]
    [InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI] [Frame.ZoomAPI]

theorem strip (hv : SmoothBranching.Generic.Regular axes w) (base : Ev (vertex ∅ w = v)) (T : ℝ) :
    ∃ f m, Strip b v T ((Grid.cube i j σ).yRecv w) (siteGrid (shows σ)) f m := by
  obtain ⟨m,g⟩ := (h.gentle i j hv base T).exists
  have r := g.ripe (h.refit none none).spire
  refine ⟨_,m,r,?_,fun hz lt neg s _ np => h.evening i j r hz lt neg s np⟩
  intro z hz lt y ny
  have recv : Ev (∀ a b, y ∈ (σ a b).recv) :=
    eventually_all.mpr fun a => eventually_all.mpr fun c => (h.refit a c).recv hz ny
  simp only [onCube_iff,← Finset.mem_powerset]
  refine (eventually_all_finset _).mpr fun d hd => ?_
  filter_upwards [h.legs i j, recv, r.hear_match hz lt (node_near m d) ny]
    with _ l re eq
  have sub := Finset.mem_powerset.mp hd
  have mt := spool_match (v := w) (b := b) (m := m)
    (c := Grid.cube i j σ) (fun _ e => (l e).2.1)
  exact eq _ (l.vertex sub).1 (re _ _) _ (mt.vertex sub)

end Weave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
