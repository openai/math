module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Field
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Tame

/-!
# Interior compactness from conormal bounds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff
open SmoothBranching.Ultra

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {β : ℝ}

theorem jnorm_bound_bnorm2 {z : V 4} {y : Hy (V 4)} {f : Hy (V 4 → F)}
    (hz : x z ∈ Ioo 0 2) (hy : Near (𝓝 z) y)
    (hf : Ev (ContDiffAt ℝ (k + 2) f y)) :
    jnorm (k+2) f y ≲ bnorm2 k β f y := by
  obtain ⟨a, ha, ha'⟩ := exists_between hz.1
  obtain ⟨b, hb', hb⟩ := exists_between hz.2
  obtain ⟨C, -, h⟩ := exists_jnorm_le_bnorm2 (E := F) k β ha hb
  refine Bound.trans (Bound.of_le (Ev.of_forall (jnorm_nonneg ..)) ?_) (Bound.const_mul C .rfl)
  filter_upwards [hf,
    (hy.map_nhds continuous_x.continuousAt).mem (Icc_mem_nhds ha' hb')] with _ hf hy
  exact h hy hf

theorem smoothAt_ofTame [FiniteDimensional ℝ F] (θ : Quad)
    {D : Set (V 4)} {g : Hy (Four → V 4 → F)}
    (op : IsOpen D) (band : ∀ z ∈ D, x z ∈ Ioo 0 2)
    {h : V 4 → F} (ch : ∀ z ∈ D, ContDiffAt ℝ (k+2) h z)
    {δ : ℝ}
    (cg : Ev (∀ a z, z ∈ D → ContDiffAt ℝ (k+2) (g a) z ∧ bnorm2 k β (g a - h) z ≤ δ))
    (tame : θ.Tame (fun g g' d => ∀ z ∈ D, bnorm2 k β (g-g') z ≤ d) g)
    (calm : θ.Calm D g) {z} (hz : z ∈ D) :
    θ.SmoothAt (k+1) g (Quad.limitFn g) z := by
  refine Quad.FieldBounds.smoothAt ⟨?_, ?_⟩ ((op.eventually_mem hz).mono calm)
  · intro a y hy
    have u := (cg.and (hy.mem (op.mem_nhds hz))).mono fun t => t.1 a y t.2
    have c := (hy.mem (op.mem_nhds hz)).mono fun t => ch _ t
    have j := jnorm_bound_bnorm2 (β := β) (band z hz) hy
      ((u.left.and c).mono fun t => t.1.sub t.2)
    have d := j.trans (Bound.of_le (Ev.of_forall (bnorm2_nonneg ..)) u.right)
    obtain ⟨C, -, hb⟩ := (hy.map_nhds
      (ContDiffAt.continuousAt_jnorm (k := k+2) (ch z hz))).bounded
    have e : jnorm (k+2) h y ≲ 1 := bound_one_iff.mpr ⟨C, hb.mono fun t => t.le⟩
    refine ⟨u.left, Bound.trans (Bound.of_le (Ev.of_forall (jnorm_nonneg ..)) ?_)
      ((d.trans (Bound.const δ)).add e)⟩
    filter_upwards [u,c] with _ t c
    simpa only [sub_add_cancel] using! jnorm_add (f := g a - h) (t.1.sub c) c
  · intro i y hy
    obtain ⟨d, pace, hd⟩ := tame (i,true) (i,false)
    have m := hy.mem (op.mem_nhds hz)
    refine (jnorm_bound_bnorm2 (β := β) (band z hz) hy ?_).trans
      ((Bound.of_le (Ev.of_forall (bnorm2_nonneg ..))
        ((hd.and m).mono fun t => t.1 _ t.2)).trans (pace.same rfl))
    exact (cg.and m).mono fun t => (t.1 _ _ t.2).1.sub (t.1 _ _ t.2).1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
