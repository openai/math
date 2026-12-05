module

public import OAI.DifferentialTopology.AmbientIsotopies

/-! Compactly supported deformation starting at identity. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {S X : Type}
 [TopologicalSpace S] [SmoothRetract S] [TopologicalSpace X] [SmoothRetract X]

structure CompactDeformation (p : S×X → X) (s : S) (K : Set X) : Prop where
 smoothAt :∀ x, SmoothAt p (s, x)
 initial :∀ x, p (s, x) = x
 identityOutside :∀ t,∀ x ∉ K, p (t, x) = x
 compact : IsCompact K

variable {p : S×X → X} {s : S} {K : Set X}

lemma CompactDeformation.diffeoOn_track_at_base (a : CompactDeformation p s K) (L : Set X) :
    DiffeoOn (track p) ({s} ×ˢ L) := by
 refine ⟨?_,?_⟩
 · rintro ⟨t, x⟩ ⟨rfl, h⟩
   refine LocalDiffeoAt.track ?_ (a.smoothAt _)
   exact (InverseGerms.identity x).localDiffeoAt.congrNear (Filter.Eventually.of_forall a.initial)
 rintro ⟨t, x⟩ ⟨rfl, _⟩ ⟨z, w⟩ ⟨rfl, _⟩ e
 simpa[track, a.initial] using e

lemma CompactDeformation.diffeo (a : CompactDeformation p s K) :
    ∀ᶠt in 𝓝 s, IsDiffeomorphism (fun x=>p (t,x))∧∀x,SmoothAt p (t,x):=by
 obtain ⟨V, o, h, d⟩ := (a.diffeoOn_track_at_base K).extends_to_open (isCompact_singleton.prod a.compact)
 have v (x : X) (m : x ∈ K) : V ∈ 𝓝 (s, x) := o.mem_nhds (h ⟨rfl, m⟩)
 have b := a.compact.eventually_uniform_on_compact (q := fun t x => (t, x) ∈ V ∧ track p (t, x) ∈ V ∧ (t, x) ∈ range (track p))
    (by
       intro x m
       have i := d.localDiffeoAt (s, x) (h ⟨rfl, m⟩)
       have e : track p (s, x) = (s, x) := Prod.ext rfl (a.initial _)
       exact (o.eventually_mem (h (a := (s, x)) ⟨rfl, m⟩)).and
        ((i.smoothAt.continuousAt.eventually (e.symm ▸ v x m)).and (e ▸ (mem_of_superset (i.image_mem_nhds (v x m)) (image_subset_range ..)))) )
 filter_upwards[b] with t y
 have j (x) : LocalDiffeoAt (track p) (t, x) := by
    by_cases m : x ∈ K
    · exact d.localDiffeoAt _ (y _ m).1
    exact (InverseGerms.identity _).localDiffeoAt.congrNear (((continuousAt_snd (p := (t, x))).eventually (a.compact.isClosed.isOpen_compl.eventually_mem m)).mono
       (fun _ g => Prod.ext rfl (a.identityOutside _ _ g)))
 refine ⟨⟨fun x => (j x).of_track,?_,?_⟩, fun _ => (j _).smoothAt.thenComp (SmoothAt.snd _)⟩
 · have i :∀ x ∈ K,∀ u, p (t, x) = p (t, u) → x = u := by
      intro x m u e
      have l : (t, u) ∈ V := by
         by_cases n : u ∈ K
         · exact (y _ n).1
         rw [←a.identityOutside t u n,←e]; exact (y _ m).2.1
      exact Prod.mk.inj (d.injOn (y _ m).1 l (Prod.ext rfl e)) |>.2
   intro x w e
   by_cases m : x ∈ K
   · exact i _ m _ e
   by_cases n : w ∈ K
   · exact (i _ n _ e.symm).symm
   simpa[a.identityOutside _ _ m, a.identityOutside _ _ n] using e
 · intro x
   by_cases m : x ∈ K
   · obtain ⟨⟨u, w⟩, e⟩ := (y _ m).2.2
     exact ⟨w, by rw [←(show u = t from Prod.mk.inj e|>.1)]; exact Prod.mk.inj e|>.2⟩
   exact ⟨x, a.identityOutside _ _ m⟩

lemma exists_time_cutoff :∃ b : ℝ → ℝ, SmoothCutoff b ∧ b 0 = 0 ∧ b 1 = 1 := by
 obtain ⟨b, c, w, j⟩ := exists_smooth_cutoff (isCompact_singleton (x := (1 : ℝ))) (p := fun x => x ≠ 0)
                         (by simp [eventually_ne_nhds])
 exact ⟨b, c, by_contra fun m => j _ (subset_closure (mem_support.2 m)) rfl, w.self_of_nhdsSet _ rfl⟩

lemma CompactDeformation.ambientIsotopy {U : Set X} (a : CompactDeformation p s K) (u : K ⊆ U) :
   ∀ᶠt in 𝓝 s,∃e:X≃ₜX,IsAmbientIsotopyEnd e U∧∀x,e x=p (t,x):=by
 obtain ⟨V, v, g⟩ := eventually_iff_exists_mem.mp a.diffeo
 have h := isCompact_Icc.eventually_uniform_on_compact
   (K := Icc (0 : ℝ) 1) (y := s) (q := fun t r => SmoothAt interpolateTriple ((r, s), t) ∧ interpolatePoints r s t ∈ V)
   (fun r _ => by
      have j := mix_smoothAt s r
      have c : ContinuousAt (fun u : S×ℝ => ((u.2, s), u.1)) (s, r) := by fun_prop
      exact c.eventually <|j.eventually.and <|j.continuousAt.eventually <|(
        show V ∈ 𝓝 (interpolateTriple ((r, s), s)) by simpa [interpolateTriple]))
 obtain ⟨b, k, y, z⟩ := exists_time_cutoff
 filter_upwards [a.diffeo, h] with t T w
 let q (l) := interpolatePoints (b l) s t
 have e :∀ l, SmoothAt q l := fun l =>
     (((k.smoothAt _).mk (SmoothAt.const ..)).mk (SmoothAt.const ..)).thenComp (w _ (k.values l)).1
 have i := fun l => g _ (w (b l) (k.values l)).2
 have R := IsDiffeomorphism.track
     (h := fun d : ℝ×X => p (q d.1, d.2))
     (fun l => (i l).1)
     (fun x => (((SmoothAt.fst _).thenComp (e _)).mk (SmoothAt.snd _)).thenComp ((i _).2 _))
 refine ⟨T.1.toHomeomorph, ⟨_, R,?_,?_, K, a.compact, u, fun _ _ m => a.identityOutside _ _ m⟩, fun _ => rfl⟩
 · simp [q, y, a.initial]
 intro; simp [q, z]
 rfl

end DifferentialTopology

end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {S X : Type}
 [TopologicalSpace S] [SmoothRetract S] [TopologicalSpace X] [SmoothRetract X]

variable {K U P : Set X} {s : S} {g : S×X → X}

/-- A deformation near K whose germs along P remain stationary. -/
structure LocalDeformation (g : S×X → X) (s : S) (K P : Set X) : Prop where
 smoothAt :∀ x ∈ K, SmoothAt g (s, x)
 initial:(fun x=>g (s,x))=ᶠ[𝓝ˢ K] id
 fixesNear:∀x∈K,∀ᶠz in 𝓝 (s,x),z.2∈P→g z=z.2

/-- Uniform convergence of the deformation on K. -/
lemma LocalDeformation.exists_compact_deformation (a : LocalDeformation g s K P)
    (k : IsCompact K) (u : U ∈ 𝓝ˢ K) :
    ∃ p : S×X → X, ∃ B ⊆ U, CompactDeformation p s B ∧
        (∀ᶠx in 𝓝ˢ K,∀t:S, p (t,x)=g (t,x)) ∧
        ∀ᶠt in 𝓝 s,EqOn (fun x=>p (t,x)) id P:=by
 let q(x):=x∈U ∧ g (s,x)=x ∧ SmoothAt g (s,x) ∧ ∀ᶠz in 𝓝 (s,x),z.2∈P→g z=z.2
 have b:∀x∈K,∀ᶠy in 𝓝 x,q y:=by
    intro x m
    have h : ContinuousAt (fun x => (s, x)) x := by fun_prop
    exact (show ∀ᶠy in 𝓝 x,y∈U from nhds_le_nhdsSet m u).and
       ((a.initial.filter_mono (nhds_le_nhdsSet m)).and ((h.eventually (a.smoothAt x m).eventually).and
       (h.eventually (eventually_eventually_nhds.2 (a.fixesNear x m)))))
 obtain ⟨r, c, h, i⟩ := exists_smooth_cutoff k b
 let p (z : S×X) := interpolatePoints (r z.2) z.2 (g z)
 have off (t : S) (x : X) (n : x ∉ tsupport r) : p (t, x) = x := by
    have e : r x = 0 := by_contra fun m => n (subset_closure (mem_support.2 m))
    simp[p, e]
 refine ⟨p, tsupport r, fun _ m => (i _ m).1,
    ⟨?_,?_, off, c.compactSupport⟩,?_,?_⟩
 · intro x
   by_cases m : x ∈ tsupport r
   · have b := i x m
     exact ((((SmoothAt.snd _).thenComp (c.smoothAt _)).mk (SmoothAt.snd _)).mk b.2.2.1).thenComp
        (show SmoothAt interpolateTriple ((r x, x), g (s, x)) by rw[b.2.1]; exact mix_smoothAt ..)
   apply (SmoothAt.snd _).congrOfEqOnNhd
   filter_upwards[(continuousAt_snd (p := (s, x))).eventually
      ((isClosed_tsupport r).isOpen_compl.eventually_mem m)] using fun _ t => off _ _ t
 · intro x; by_cases m : x ∈ tsupport r
   · simp[p, (i _ m).2.1]
   exact off _ _ m
 · exact h.mono fun _ e _ => by simp[p, e]
 filter_upwards[c.compactSupport.isCompact.eventually_uniform_on_compact (q := fun s x => x ∈ P → g (s, x) = x) (y := s)
    (fun x m => (i _ m).2.2.2)] with t j
 intro x m
 by_cases y : x ∈ tsupport r
 · simp [p, j x y m]
 exact off _ _ y

lemma LocalDeformation.ambientIsotopy (a : LocalDeformation g s K P) (k : IsCompact K)
    (u : U ∈ 𝓝ˢ K) :
    ∀ᶠt in 𝓝 s, ∃e:X≃ₜX, IsAmbientIsotopyEnd e U ∧
       EqOn ⇑e id P ∧ (⇑e)=ᶠ[𝓝ˢ K] (fun x=>g (t,x)):=by
 obtain ⟨p, r, v, d, w, j⟩ := a.exists_compact_deformation k u
 filter_upwards[d.ambientIsotopy v, j] with t b i
 obtain ⟨e, h, y⟩ := b
 exact ⟨e, h, fun _ m => (y _).trans (i m), w.mono fun _ z => (y _).trans (z _)⟩
end DifferentialTopology

end

end

end OAI
