module

public import OAI.DifferentialTopology.Handles.SublevelBoundary
public import OAI.DifferentialTopology.ThickeningOperations

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {x : X} {f : X → ℝ} {u v : ℝ × X → X}

/-- A smooth shift of f-value by the time variable, locally at (0,x). -/
structure TransverseFlow (f : X → ℝ) (u : ℝ × X → X) (x : X) : Prop where
 smoothAt : SmoothAt u (0, x)
 initial : (fun x => u (0,x)) =ᶠ[𝓝 x] id
 shiftsLevel : f ∘ u =ᶠ[𝓝 (0,x)] fun z => z.1 + f z.2

def LocalLevelShift (f : X → ℝ) (u : ℝ × X → X) (x : X) :=
 SmoothAt u (0,x) ∧ (fun x => u (0,x)) =ᶠ[𝓝 x] id ∧
    differential (f ∘ u) (0, x) (1, 0) = 1

lemma TransverseFlow.localLevelShift (a : TransverseFlow f u x) (s : SmoothAt f x) :
    LocalLevelShift f u x :=
    ⟨a.smoothAt, a.initial, by rw [differential_congrNear a.shiftsLevel]; simp [differentialProc, tangentProjection_eq_id]⟩

variable {K L : Set X}

lemma exists_local_level_shift (s : ∀ x, SmoothAt f x) (k : IsCompact K)
    (a : ∀ x ∈ K, SurjectiveDifferential f x) :
 ∃ u : ℝ × X → X, ∀ x ∈ K, LocalLevelShift f u x := by
 by_cases d : Nonempty X
 swap
 · exact ⟨Prod.snd, fun x => (d ⟨x⟩).elim⟩
 let P (x : X) := {v | differential f x v = 1}
 obtain ⟨p, c, e⟩ := exists_smooth_selection k (P := P)
      (by intro x _ v hv w hw m n _ _ h
          show differential f x (m • v + n • w) = 1
          erw [map_add, map_smul, map_smul,
             show differential f x v = _ from hv, show differential f x w = _ from hw]
          simpa [smul_eq_mul])
      (by
         intro x hx
         obtain ⟨w, r⟩ := SurjectiveDifferential.iff_surjective_of_vectorTarget.mp (a _ hx) 1
         have h : SmoothAt (fun y => differential f y w) x := (s x).differential_smooth.clm (.const x w)
         have n : differential f x w ≠ 0 := r ▸ one_ne_zero
         refine ⟨fun y => (differential f y w)⁻¹ • w, by fun_prop,?_⟩
         filter_upwards [(h.continuousAt.eventually_ne n).filter_mono nhdsWithin_le_nhds] with y d
         change differential f y (_ • _) = 1
         erw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ d)

 let q := fun z : ℝ × X => embed z.2 + z.1 • p z.2
 refine ⟨retract ∘ q, fun x hx => ?_⟩
 have w := c x
 have r : SmoothAt q (0, x) := by unfold q; fun_prop
 have i (x) : q (0, x) = embed x := by simp [q]
 have j : SmoothAt retract (q (0, x)) := (i x).symm ▸ .smooth_retract _
 refine ⟨r.thenComp j,.of_eq (funext fun x => by simp [i]),?_⟩
 rw [differential_apply_comp (r.thenComp j) (s _), differential_apply_comp r j]
 simp [i, d_retract]
 simpa [q, differentialProc, tangentProjection_split, tangentProjection_eq_id, (s x).differential_project] using (show differential f x (p x) = 1 from e x hx)

lemma LocalLevelShift.interpolate {b : ℝ × X → ℝ} (a : LocalLevelShift f u x)
    (c : LocalLevelShift f v x)
   (s : ∀ x, SmoothAt f x) (p : SmoothAt b (0, x)) :
   LocalLevelShift f (fun z => interpolatePoints (b z) (u z) (v z)) x := by
 let e : u (0, x) = v (0, x) := a.2.1.eq_of_nhds.trans c.2.1.eq_of_nhds.symm
 let i := mix_at a.1 c.1 e p
 have h := a.2.2
 have k := c.2.2
 rw [differential_apply_comp a.1 (s _)] at h
 rw [differential_apply_comp c.1 (s _)] at k
 refine ⟨i,?_,?_⟩
 · filter_upwards [a.2.1, c.2.1] with z r t
   rw [r, t, interpolatePoints_same]
 · rw [differential_apply_comp i (s _), differential_apply_mix_at a.1 c.1 e p]
   rw [e] at h
   simp [e, h, k]

lemma TransverseFlow.near (a : TransverseFlow f u x) : ∀ᶠ y in 𝓝 x, TransverseFlow f u y := by
 have c : ContinuousAt (fun y => ((0 : ℝ), y)) x := continuousAt_const.prodMk continuousAt_id
 filter_upwards [c.eventually a.smoothAt.eventually,
    eventually_eventuallyEq_nhds.mpr a.initial, c.eventually (eventually_eventuallyEq_nhds.mpr a.shiftsLevel)]
    with y b d e
 exact ⟨b, d, e⟩

lemma exists_relative_shift (s : ∀ x, SmoothAt f x) (k : IsCompact K)
    (a : ∀ x ∈ K, SurjectiveDifferential f x)
    (l : IsCompact L) (r : ∀ x ∈ L, TransverseFlow f v x) :
 ∃ u : ℝ × X → X, (∀ x ∈ K, LocalLevelShift f u x) ∧ ∀ x ∈ L, u =ᶠ[𝓝 (0,x)] v := by
 obtain ⟨w, h⟩ := exists_local_level_shift s k a
 obtain ⟨b, c, d, i⟩ := exists_smooth_cutoff l (p := fun x => TransverseFlow f v x) fun x t => (r x t).near
 let u := fun z => interpolatePoints (b z.2) (w z) (v z)
 refine ⟨u, fun x m => ?_, fun x t => ?_⟩
 · by_cases n : x ∈ tsupport b
   · exact LocalLevelShift.interpolate (h x m) ((i x n).localLevelShift (s x)) s ((SmoothAt.snd _).thenComp (c.smoothAt x))
   have e : u =ᶠ[𝓝 (0,x)] w :=
     (continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.mp n)).mono
       fun z y => by simp [u, show b z.2 = 0 from y]
   have p := h x m
   exact ⟨p.1.congrOfEqOnNhd e,
       (e.comp_tendsto (continuousAt_const.prodMk continuousAt_id)).trans p.2.1,
       by rw [differential_congrNear (e.fun_comp f)]; exact p.2.2⟩
 · exact (continuousAt_snd.eventually (d.filter_mono (nhds_le_nhdsSet t))).mono
      fun z y => by simp [u, y]

def levelChange (f : X → ℝ) (u : ℝ × X → X) (z : ℝ × X) :=
   (f (u z) - f z.2, z.2)
lemma LocalLevelShift.initial_levelChange (a : LocalLevelShift f u x) :
     (fun y => levelChange f u (0,y)) =ᶠ[𝓝 x] (fun y => (0,y)) := by
 filter_upwards [a.2.1] with y e
 simp [levelChange, e]

lemma LocalLevelShift.localDiffeoAt_levelChange (a : LocalLevelShift f u x) (s : ∀ x, SmoothAt f x) :
    LocalDiffeoAt (levelChange f u) (0, x) := by
 have i := a.1
 have w := a.initial_levelChange.eq_of_nhds
 have c : SmoothAt (levelChange f u) (0, x) := by unfold levelChange; fun_prop
 have d : differential (levelChange f u) (0, x) (1, 0) = (1, 0) := by
    have h := a.2.2
    rw [differential_apply_comp i (s _)] at h
    unfold levelChange; simp [differentialProc, h]

 refine ImmersionAt.localDiffeoAt_of_dim_eq ⟨c,?_⟩ (by rw [w])
 rintro ⟨t, v⟩ h n
 have e : tangentProjection x v = v := tangentSpace_eq.mp (tangentSpace_split.mp h).2
 rw [differential_apply_sum c, differential_congrNear a.initial_levelChange] at n
 rw [differential_apply_left c, show (t, (0 : Ambient X)) = t • ((1 : ℝ), (0 : Ambient X)) by simp,
     map_smul, d] at n
 simpa [differentialProc, e] using n

lemma LocalLevelShift.reparametrize_to_transverseFlow {P : ℝ × X → ℝ × X} (a : LocalLevelShift f u x)
    (d : InverseGerms (levelChange f u) P (0, x)) : TransverseFlow f (u ∘ P) x := by
 have h := d.rightInverseNear
 have m := d.inverseSmoothAt
 have n := d.leftInverse_apply
 have t := a.initial_levelChange.eq_of_nhds
 rw [t] at h m n
 refine ⟨m.thenComp (n.symm ▸ a.1),?_,?_⟩
 · filter_upwards [a.initial_levelChange,
        d.leftInverseNear.comp_tendsto (continuousAt_const.prodMk continuousAt_id),
        a.2.1] with y e q w
   change P (levelChange f u (0, y)) = (0, y) at q
   rw [e] at q
   rwa [comp_apply, q]
 · filter_upwards [h] with z e
   have j := congr_arg Prod.snd e
   have k := congr_arg Prod.fst e
   simp only [levelChange, comp_apply, id_eq] at j k ⊢
   rw [j] at k
   exact sub_eq_iff_eq_add.mp k

theorem exists_relative_transverse_flow (s : ∀ x, SmoothAt f x) (k : IsCompact K)
    (a : ∀ x ∈ K, SurjectiveDifferential f x)
    (l : IsCompact L) (sub : L ⊆ K) (r : ∀ x ∈ L, TransverseFlow f v x) :
 ∃ u : ℝ × X → X, (∀ x ∈ K, TransverseFlow f u x) ∧ ∀ x ∈ L, u =ᶠ[𝓝 (0,x)] v := by
 by_cases n : Nonempty X
 swap
 · exact ⟨v, fun x => (n ⟨x⟩).elim, fun _ _ => .rfl⟩
 obtain ⟨u, h, j⟩ := exists_relative_shift s k a l r
 have p : DiffeoOn (levelChange f u) ({0} ×ˢ K) := by
    refine ⟨?_,?_⟩
    · rintro ⟨_, x⟩ ⟨rfl, n⟩
      exact (h x n).localDiffeoAt_levelChange s
    · rintro ⟨_, x⟩ ⟨rfl, p⟩ ⟨_, y⟩ ⟨rfl, b⟩
      rw [(h x p).initial_levelChange.eq_of_nhds, (h y b).initial_levelChange.eq_of_nhds]
      exact id
 obtain ⟨P, b⟩ := p.embeddingOn.exists_leftInverseGerms (isCompact_singleton.prod k)

 refine ⟨u ∘ P, fun x m => (h x m).reparametrize_to_transverseFlow ((b (0, x) ⟨rfl, m⟩).inverseGerms_of_dim_eq ((h _ m).localDiffeoAt_levelChange s).same),
    fun x m => ?_⟩
 filter_upwards [j x m, (b (0, x) ⟨rfl, sub m⟩).leftInverseNear, (r x m).shiftsLevel] with z i k e
 have t : levelChange f u z = z :=
    Prod.ext (by simp only [levelChange, i, show f (v z) = _ from e, add_sub_cancel_right]) rfl
 have y : P z = z := (congr_arg P t.symm).trans k
 exact (congr_arg u y).trans i

theorem exists_transverse_flow (s : ∀ x, SmoothAt f x) (k : IsCompact K)
    (a : ∀ x ∈ K, SurjectiveDifferential f x) :
 ∃ u : ℝ × X → X, ∀ x ∈ K, TransverseFlow f u x :=
 (exists_relative_transverse_flow s k a isCompact_empty (empty_subset _) (v := Prod.snd) (by simp)).imp fun _ => And.left

lemma TransverseFlow.localDiffeoAt_track (a : TransverseFlow f u x) : LocalDiffeoAt (track u)
    (0, x) :=
    LocalDiffeoAt.track ((InverseGerms.identity x).localDiffeoAt.congrNear a.initial) a.smoothAt

theorem transverseFlow_diffeoOn (s : ∀ x ∈ K, TransverseFlow f u x) :
    DiffeoOn (track u) ({0} ×ˢ K) := by
 refine ⟨?_,?_⟩
 · rintro ⟨_, x⟩ ⟨rfl, n⟩
   exact (s _ n).localDiffeoAt_track
 · rintro ⟨_, x⟩ ⟨rfl, n⟩ ⟨_, y⟩ ⟨rfl, m⟩
   simp [track, (s x n).initial.eq_of_nhds, (s y m).initial.eq_of_nhds]

end DifferentialTopology.Handles

end

end

end OAI
