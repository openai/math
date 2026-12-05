module

public import OAI.DifferentialTopology.Thickenings
public import OAI.DifferentialTopology.Homotopies

namespace OAI

@[expose] public section

/-! Operations on thickenings. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section
variable {x : X} {f : X → Y} {j : X×E → Y}

def changeNormalFrame (j:X×E→Y)(M:X→F→L[ℝ] E) (p:X×F) : Y:=j (p.1, M p.1 p.2)
omit [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] in
@[simp] lemma changeNormalFrame_zero (M:X→F→L[ℝ] E)(x:X): changeNormalFrame j M (x,0)=j (x,0):=by simp[changeNormalFrame]

namespace ThickeningAt
variable (a:ThickeningAt j f x){M:X→F→L[ℝ] E}(m:SmoothAt M x)
include a

lemma frameTransition_changeNormalFrame (M:X→F→L[ℝ] E): frameTransition
    (DifferentialTopology.changeNormalFrame j M) j x=M x:=by
 apply ContinuousLinearMap.ext; intro v
 rw[frameTransition_eq, verticalDifferential]
 have s := a.smoothAt.right
 show normalCoordinate j x (differential ((fun u => j (x, u)) ∘ M x) 0 v) = M x v
 rw[differential_apply_comp (SmoothAt.lin (M x) 0) (by rw[map_zero]; exact s), map_zero]
 simp only [differentialProc]
 exact a.normalCoordinate_verticalDifferential _

include m
lemma tilt (u : (M x).IsInvertible) : ThickeningAt
    (DifferentialTopology.changeNormalFrame j M) f x := by
 apply a.relative
 · have p := a.smoothAt
   unfold DifferentialTopology.changeNormalFrame
   exact SmoothAt.comp (by simpa using p) (by fun_prop)
 · simp; exact a.agreesOnZero
 rw [a.frameTransition_changeNormalFrame]; exact u
end ThickeningAt

lemma mix_at {g : X → Y} {b : X → ℝ}
    (a : SmoothAt f x) (d : SmoothAt g x) (e : f x = g x) (q : SmoothAt b x) :
    SmoothAt (fun x => interpolatePoints (b x) (f x) (g x)) x :=
 ((q.mk a).mk d).thenComp (g := interpolateTriple) (by simpa only [e] using mix_smoothAt (g x) (b x))

lemma differential_apply_mix_at {g : X → Y} {b : X → ℝ}
    (a : SmoothAt f x) (d : SmoothAt g x) (e : f x = g x) (q : SmoothAt b x) (v : Ambient X) :
    differential (fun x => interpolatePoints (b x) (f x) (g x)) x v =
    differential f x v+b x • (differential g x v-differential f x v) := by
 have : Nonempty Y := ⟨f x⟩
 let p (x : X) : Ambient Y := embed (f x)+b x • (embed (g x)-embed (f x))
 have s : SmoothAt p x := by unfold p; fun_prop
 have i : p x = embed (f x) := by simp[p, e]
 change differential (retract (X := Y) ∘ p) x v = _
 rw[differential_apply_comp s (by rw[i]; exact SmoothAt.smooth_retract (f x)), i, d_retract]
 simp only[p, differentialProc, a.project_differential, map_add, map_smul, map_sub]
 rw[e, d.project_differential v, sub_self, smul_zero, add_zero]
 rw[d.project_differential]

/-- Interpolating thickenings with compatible normal coordinates. -/
lemma ThickeningAt.combine {h l : X×F → Y} {b : X×F → ℝ}
    (a : ThickeningAt j f x) (c : ThickeningAt h f x) (d : ThickeningAt l f x)
    (e : frameTransition h j x = frameTransition l j x) (q : SmoothAt b (x, 0)) :
    let g := fun z => interpolatePoints (b z) (h z) (l z)
    ThickeningAt g f x ∧ frameTransition g j x = frameTransition h j x := by
 intro g
 have i : h (x, 0) = l (x, 0) := c.apply_zero.trans d.apply_zero.symm
 have s : SmoothAt g (x, 0) := mix_at c.smoothAt d.smoothAt i q
 have r : frameTransition g j x = frameTransition h j x := by
   apply ContinuousLinearMap.ext; intro v
   rw[frameTransition_eq, verticalDifferential_eq s]
   unfold g
   rw[differential_apply_mix_at c.smoothAt d.smoothAt i q,←verticalDifferential_eq c.smoothAt,←verticalDifferential_eq d.smoothAt, map_add, map_smul, map_sub,
      ←frameTransition_eq,←frameTransition_eq, e, sub_self, smul_zero, add_zero]
 exact ⟨a.relative s
       (by filter_upwards[c.agreesOnZero, d.agreesOnZero] with y m n using
            show interpolatePoints _ _ _ = _ from by rw[m, n, interpolatePoints_same])
       (r.symm ▸ c.invert a), r⟩
end

section
variable {x : X} {f : X → Y} {K L : Set X} {j : X×E → Y} {h g : X×F → Y}

omit [SmoothRetract X] in
lemma verticalDifferential_congrNear (e:h =ᶠ[𝓝 (x,0)] g) :
    verticalDifferential h x=verticalDifferential g x:=
 differential_congrNear (e.comp_tendsto (continuousAt_const.prodMk continuousAt_id))

lemma frameTransition_congr_left (e:h =ᶠ[𝓝 (x,0)] g)(j:X×E→Y):
    frameTransition h j x=frameTransition g j x:=by
 rw[frameTransition, frameTransition, verticalDifferential_congrNear e]

/-- Extend a prescribed thickening, given extension in GL. -/
lemma thickeningAt_extend (k : IsCompact K) (l : IsCompact L)
    (a:∀x∈K, ThickeningAt j f x) (c:∀x∈L,ThickeningAt h f x)
    {M:X→F→L[ℝ] E} (d:ContinuousOn M K) (u:MapsTo M K (isomorphismLocus F E))
    (t : EqOn M (frameTransition h j) (K ∩ L)) :
    ∃w, (∀x∈K, ThickeningAt w f x) ∧ (∀x∈L, w =ᶠ[𝓝 (x,0)] h) ∧
        HomotopicOn M (frameTransition w j) K (isomorphismLocus F E) L := by
 have r := frequently_smooth_with_prescribed_germ k (k.inter l) d (h := frameTransition h j)
    (fun _ i => (c _ i.2).frameTransition_smoothAt (a _ i.1)) (fun _ i => (t i.1).symm)
 obtain ⟨n, ⟨y, z⟩, v⟩ := (r.and_eventually (compactOpenNhds_rel k d isomorphismLocus_open u)).exists

 have s:= fun x (m:x∈K∩L)=>show n=ᶠ[𝓝 x] frameTransition h j from nhds_le_nhdsSet m z
 have q := v (fun x m => (y x m).continuousAt.continuousWithinAt) L
   (t.trans (fun x m => (s x m).eq_of_nhds.symm))
 obtain ⟨b, B, i, p⟩ := exists_smooth_cutoff l (p := fun x => x ∈ K → ThickeningAt h f x ∧ n x = frameTransition h j x) (by
   intro x m; by_cases h : x ∈ K
   · filter_upwards[(c x m).near, s x ⟨h, m⟩] with _ g j _ using ⟨g, j⟩
   filter_upwards[k.isClosed.compl_mem_nhds h] with _ g j using (g j).elim)

 let w (v : X×F) := interpolatePoints (b v.1) (changeNormalFrame j n v) (h v)
 have A (x : X) (m : x ∈ K) : ThickeningAt w f x ∧ frameTransition w j x = n x := by
   have g := (a _ m).tilt (y _ m) (q.swap.maps m)
   by_cases r : x ∈ tsupport b
   · obtain ⟨g', d⟩ := p _ r m
     obtain ⟨u, v⟩ := (a _ m).combine g g' (((a _ m).frameTransition_changeNormalFrame _).trans d)
         ((SmoothAt.fst (x, 0)).thenComp (B.smoothAt _))
     exact ⟨u, v.trans ((a _ m).frameTransition_changeNormalFrame _)⟩

   have e: w =ᶠ[𝓝 (x,0)] changeNormalFrame j n:=by
     filter_upwards[(continuousAt_fst (p := (x, (0 : F)))).eventually
        ((isClosed_tsupport b).isOpen_compl.eventually_mem r)] with v d
     simp[w, image_eq_zero_of_notMem_tsupport d]
   exact ⟨g.congrNear e, (frameTransition_congr_left e _).trans ((a _ m).frameTransition_changeNormalFrame _)⟩

 refine ⟨w, fun _ m => (A _ m).1,?_, q.congrNear (fun _ _ => rfl) (fun _ m => (A _ m).2)⟩
 intro x m
 filter_upwards[((continuousAt_fst (p := (x, (0 : F)))).tendsto.mono_right
     (nhds_le_nhdsSet m)).eventually i] with _ u
 simp[w, u]
end

end DifferentialTopology

end

end

end OAI
