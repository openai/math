module

public import OAI.DifferentialTopology.SmoothPerturbations

/-! Sard's theorem gives generic parameters for which the perturbed map is immersive. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z S E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {R:E→L[ℝ] Ambient X}{M:Ambient Y→L[ℝ] F}{f:X→Y}
    {n:X→S→L[ℝ] Ambient Y}{b:X→ℝ}{s:S}{x:X}{v:E}

/-- Local dimension is locally constant. -/
lemma eventually_dimension_eq (x:X):∀ᶠy in 𝓝 x, localDim y=localDim x:=by
 obtain ⟨p, q, e⟩ := inverseGerms_coordinate x
 exact e.near.mono fun _ a => a.localDiffeoAt.same.trans (localDim_eq_finrank _)

lemma SurjectiveDifferential.of_slice {g : X×Y → Z} {u : X} {v : Y}
    (a : SmoothAt g (u, v)) (h : SurjectiveDifferential (fun t => g (t, v)) u) :
    SurjectiveDifferential g (u, v) := by
 intro w m; obtain ⟨l, d⟩ := h w m
 exact ⟨(l, 0), (differential_apply_left a _).symm.trans d⟩

lemma SurjectiveDifferential.injective_of_dim_le {g:X→E→L[ℝ]F}
    (a : SmoothAt (fun u : X×E => g u.1 u.2) (x, v))
    (h : SurjectiveDifferential (fun u : X×E => g u.1 u.2) (x, v))
    (k : localDim (x, v) ≤ finrank ℝ F)
    (i : g x v = 0) :
    v = 0 := by
 have e : localDim (x, v) = localDim (g x v) :=
    le_antisymm (k.trans (localDim_eq_finrank (g x v)).symm.le) (h.localDim_le a)
 have L := (injective_iff_surjective_of_dim_eq a e).mpr h
 exact congrArg Prod.snd (L (0, v) (tangentSpace_split.mpr ⟨zero_mem _, mem_tangentSpace_vector ..⟩)
    ((differential_apply_right a _).symm.trans ((differential_apply_lin (g x) v v).trans i)))

lemma generic_local_injectivity (R:E→L[ℝ]Ambient X)(v:E)
    (p : RegularPerturbation f n b s x) (d : PerturbationFamily n) (l : b x ≠ 0)
    (r : localDim (x, v) ≤ finrank ℝ F)
    (e : tangentProjection x (R v) ≠ 0)
    (M:Ambient Y→L[ℝ]F)
    (i :∀ w : F,∃ z ∈ tangentSpace (perturbedMap f n b s x), M z = w) :
    ∃U∈𝓝 (s,x,v),∀ᶠt in genericParameters S,∀y:X,∀w:E,
        (t, y, w) ∈ U → differential (perturbedMap f n b t) y (R w) = 0 → w = 0 := by
   let G (z : S×X×E) := M (differential (perturbedMap f n b z.1) z.2.1 (R z.2.2))
   have A : SmoothAt G (s, x, v) := by
      have p1 : SmoothAt (fun z : S×X×E => (z.1, z.2.1)) (s, x, v) := by fun_prop
      have p2 : SmoothAt (fun z : S×X×E => R z.2.2) (s, x, v) := by fun_prop
      exact ((p1.thenComp p.tilt_smoothAt).clm p2).thenComp (.lin M _)
   have T : SurjectiveDifferential G (s, x, v) := by
      apply SurjectiveDifferential.of_slice A
      intro w _
      obtain ⟨_, H, K⟩ := i w
      obtain ⟨z, q⟩ := p.prescribe_mixed_differential d l _ e H
      use z
      let L := fun t => differential (perturbedMap f n b t) x (R v)
      have j : SmoothAt L s := p.tilt_smoothAt.left.clm (SmoothAt.const ..)
      show differential (M ∘ L) s z = w
      rw [differential_apply_comp j (SmoothAt.lin M _), differential_apply_lin, q]
      exact K
   have U := ((continuousAt_snd (p := (s, x, v))).eventually (eventually_dimension_eq _)).and (A.eventually.and (T.near A))
   refine ⟨_, U, (generic_regular_slices G).mono ?_⟩
   rintro t h y w ⟨u, j, k⟩ o
   have l : localDim (y, w) ≤ finrank ℝ F := u.trans_le r
   have Z : G (t, y, w) = 0 := by dsimp only [G]; rw[o, map_zero]
   have e := h _ l Z j k
   exact SurjectiveDifferential.injective_of_dim_le (g := fun x => M.comp ((differential (perturbedMap f n b t) x).comp R)) j.right e l Z

/-- Generic injectivity along a prescribed subspace of perturbation directions. -/
lemma generic_injectivity_on_subspace (f:X→Y)(d:PerturbationFamily n)(b:X→ℝ)(R:E→L[ℝ]Ambient X):
    ∀ᶠs in genericParameters S,∀x:X,∀v:E,
      (RegularPerturbation f n b s x) → b x ≠ 0 →
        localDim x + finrank ℝ E ≤ localDim (perturbedMap f n b s x) →
        differential (perturbedMap f n b s) x (R v) = 0 → tangentProjection x (R v) = 0 := by

 let B := {z : S×X×E|RegularPerturbation f n b z.1 z.2.1 ∧ b z.2.1 ≠ 0 ∧
        localDim (z.2) ≤ localDim (perturbedMap f n b z.1 z.2.1) ∧
        differential (perturbedMap f n b z.1) z.2.1 (R z.2.2) = 0 ∧ tangentProjection z.2.1 (R z.2.2) ≠ 0}
 have h := genericParameters_avoid B (by
   rintro ⟨s, x, v⟩ ⟨p, l, r, _, e⟩
   let M := projectTangent (perturbedMap f n b s x)
   obtain ⟨V, a, c⟩ := generic_local_injectivity R v p d l r e M (fun w => ⟨w, w.property, Subtype.ext (tangentSpace_eq.mp w.property)⟩)
   refine ⟨B ∩ V, inter_mem_nhdsWithin _ a, c.mono ?_⟩
   rintro t h ⟨y, w⟩ ⟨⟨_, _, _, o, m⟩, k⟩
   have := h _ _ k o
   apply m
   simp [this])
 exact h.mono fun _ w x v m n l g => by_contra fun e => w (x, v)
    ⟨m, n, by rwa [localDim_split, localDim_eq_finrank], g, e⟩

def SpansTangent (x:X) (R:E→L[ℝ]Ambient X):Prop:= ∀w∈tangentSpace x,∃v:E,tangentProjection x (R v)=w

lemma spansTangent_near {x:X}(a:SpansTangent x R):∀ᶠy in 𝓝 x,SpansTangent y R:=by
 have : Nonempty X := ⟨x⟩
 let f (u : X×E) : X := retract (embed u.1+R u.2)
 have h (y : X) : SmoothAt f (y, 0) := by
    exact (show SmoothAt (fun u => embed u.1+R u.2) (y, 0) from by fun_prop).thenComp (by simpa using SmoothAt.smooth_retract y)
 have t (y : X) : SurjectiveDifferential (fun w => f (y, w)) 0 ↔ SpansTangent y R := by
    have g (v : E) : differential (fun w => f (y, w)) 0 v = tangentProjection y (R v) := by
       have b : SmoothAt (retract (X := X)) (embed y+R 0) := by simpa using SmoothAt.smooth_retract y
       have i : SmoothAt (fun (w : E) => embed y+R w) 0 := by fun_prop
       rw [show (fun w => f (y, w)) = retract ∘ (fun w => embed y+R w) from rfl, differential_apply_comp i b]
       simp [differentialProc, d_retract]
    show (∀ w ∈ tangentSpace (f (y, 0)), ∃ v, _) ↔ _
    simp only [SpansTangent, g, show f (y, 0) = y by simp[f]]
 have k := (track_surjectiveDifferential (h x)).2 ((t x).2 a)
 filter_upwards[(continuousAt_id.prodMk continuousAt_const).eventually (k.near (h x).track)]
     with y c using (t y).mp ((track_surjectiveDifferential (h y)).1 c)

lemma genericParameters_immersionAt (f : X → Y) (d : PerturbationFamily n) (b : X → ℝ) :
    ∀ᶠs in genericParameters S,∀x, RegularPerturbation f n b s x→
       2*localDim x ≤ localDim (perturbedMap f n b s x) →
       b x ≠ 0 → ImmersionAt (perturbedMap f n b s) x := by
 apply genericParameters_local
 rintro ⟨t, x⟩
 let R:tangentSpace x→L[ℝ] Ambient X :=(tangentSpace x).subtypeL
 have T : SpansTangent x R := fun v h => ⟨⟨v, h⟩, tangentSpace_eq.mp h⟩
 refine ⟨_, continuousAt_snd.eventually ((spansTangent_near T).and (eventually_dimension_eq x)), (generic_injectivity_on_subspace f d b R).mono ?_⟩
 rintro s A y ⟨T, Z⟩ u i j
 refine ⟨u.smooth_perturbedMap,?_⟩
 intro v h k
 obtain ⟨w, z⟩ := T v h
 rw [←z, u.smooth_perturbedMap.differential_project] at k
 rw[←z, A _ _ u j _ k]
 change localDim y = localDim x at Z
 rw [two_mul, Z] at i
 rw [Z]; exact i

lemma genericParameters_track_immersionAt
    (f:Z×X→Y){n:Z×X→S→L[ℝ]Ambient Y}(d:PerturbationFamily n)(b:Z×X→ℝ):
    ∀ᶠs in genericParameters S,∀m:Z×X, RegularPerturbation f n b s m→
       localDim m + localDim m.2 ≤ localDim (perturbedMap f n b s m) →
       b m ≠ 0 → ImmersionAt (track (perturbedMap f n b s)) m := by
 apply genericParameters_local
 rintro ⟨t, z, x⟩
 let R:tangentSpace x→L[ℝ] Ambient X :=(tangentSpace x).subtypeL
 let M:tangentSpace x→L[ℝ] Ambient (Z×X):= (0:tangentSpace x→L[ℝ]Ambient Z).prod R
 have T : SpansTangent x R := fun v h => ⟨⟨v, h⟩, tangentSpace_eq.mp h⟩
 refine ⟨_, continuousAt_snd.snd.eventually ((spansTangent_near T).and (eventually_dimension_eq x)), (generic_injectivity_on_subspace f d b M).mono ?_⟩
 rintro s A ⟨z, y⟩ ⟨T, Z⟩ u i j
 refine ImmersionAt.track ?_ u.smooth_perturbedMap
 refine ⟨u.smooth_perturbedMap.right,?_⟩
 intro v h k
 obtain ⟨w, c⟩ := T v h
 rw[←c, u.smooth_perturbedMap.right.differential_project, differential_apply_right u.smooth_perturbedMap] at k
 have l : localDim (z, y) + finrank ℝ (tangentSpace x) ≤ localDim (perturbedMap f n b s (z, y)) := by
    rw [Z] at i; exact i
 rw [←c]
 have h := A _ _ u j l k
 rw [tangentProjection_split] at h
 exact congrArg Prod.snd h

end DifferentialTopology

end

end

end OAI
