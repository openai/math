module

public import OAI.DifferentialTopology.Handles.SurfaceSpine.TowerCompression

/-! Isotopies supported in strips. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

variable {X : Type}[TopologicalSpace X][SmoothRetract X]

variable {O W A : Set complexTwoSpace} {f : ℝ×X → complexTwoSpace} {M H : Set X} {d : ℝ}

/-- A product family of strips reaching past the outer edge of the compactum. -/
lemma exists_oriented_chart_into (o : IsOpen O) (k : IsCompact M) (l : d ≤ 1)
    (s : DiffeoOn f (Icc d 1 ×ˢ M))
    (i : MapsTo f (Icc d 1 ×ˢ M) O)
    (h:∀z∈Icc d 1×ˢM, ∀ᶠ y in 𝓝 z, f y∈A↔y.1≤1∧y.2∈H)
    (b : A\W ⊆ f '' (Ioc d 1 ×ˢ M)) :
     ∃ q : SmoothHomeomorph complexTwoSpace, q.SupportedIn O ∧ MapsTo (⇑q) A W := by

 let T := {y|f y ∈ O ∧ (f y ∈ A ↔ y.1 ≤ 1 ∧ y.2 ∈ H)}
 have t : Icc d 1 ×ˢ M ⊆ interior T := fun z j => mem_interior_iff_mem_nhds.mpr
   (((s.localDiffeoAt _ j).smoothAt.continuousAt.eventually (o.eventually_mem (i j))).and (h z j))

 obtain ⟨U, u, n, v⟩ := s.extends_to_open (isCompact_Icc.prod k)
 let G := U ∩ interior T
 have e : Icc d 1 ×ˢ M ⊆ G := subset_inter n t
 have V := u.inter (isOpen_interior (s := T))
 obtain ⟨D, R, a, m, w, y, c⟩ := generalized_tube_lemma
   isCompact_Icc k V e

 obtain ⟨r, jr, shine, zr⟩ := exists_smooth_cutoff k (fun x g => m.eventually_mem (y g))
 let D' := connectedComponentIn D d
 have n': Icc d 1 ⊆ D' := isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, l⟩ w
 obtain ⟨p, K, j, g, d', v', ρ⟩ := exists_supported_vertical_isotopy (W := R)
    (a.connectedComponentIn (x := d)) isPreconnected_connectedComponentIn
    (n' ⟨l, le_rfl⟩) (n' ⟨le_rfl, l⟩) jr zr

 have mono (x : X) : StrictMono (fun t => (p (1, t, x)).1) := by
    have hc : Continuous (fun t => (p (1, t, x)).1) := continuous_iff_continuousAt.mpr
       (fun t => ((d'.jointlySmooth 1 one_mem_timeInterval (t, x)).continuousAt.comp
         (f := fun t => (1, t, x)) (by fun_prop)).fst)
    rcases hc.strictMono_of_inj (fun s t i => show s = t from congrArg Prod.fst
       ((d'.diffeo _ one_mem_timeInterval).bijective.injective
        (show p (1, s, x) = p (1, t, x) from Prod.ext i (by rw[ρ, ρ])))) with h'|h'
    · exact h'
    obtain ⟨t, w⟩ := (j.image continuous_fst).bddAbove
    have a' r (h : t<r) : p (1, r, x) = (r, x) := d'.supported _ _ (fun n => not_le.mpr h
       (w (mem_image_of_mem _ n)))
    specialize h' (by linarith : t+1<t+2)
    simp only[a' (t+1) (by linarith), a' (t+2) (by linarith)] at h'
    exfalso; linarith

 have g': K ⊆ G := g.trans ((Set.prod_mono (connectedComponentIn_subset _ _) Subset.rfl).trans c)
 obtain ⟨_, _, J, J',-⟩ := d'.transfer (v.mono inter_subset_left) V j g'
 obtain ⟨q, y', qq⟩ := J _ one_mem_timeInterval
 obtain ⟨F, lF, hF, eqF⟩ := y'.trim
 refine ⟨⟨q, fun x => (y'.localDiffeoAt x).flat⟩, ⟨F, hF.trans (image_subset_iff.mpr
       fun _ m => (show _ ∈ T from interior_subset m.2).1), lF, eqF⟩,?_⟩
 intro x jx
 suffices ∀ z ∈ G, f z = x → q x ∈ W by
    by_cases kx : x ∈ f '' G
    · obtain ⟨z, vz, u⟩ := kx; exact this z vz u
    rw [show (SmoothHomeomorph.homeomorph {homeomorph := q, regularAt := fun x => (y'.localDiffeoAt x).flat}) x = x from
       y'.fixed_outside x kx]
    exact by_contra fun wx => kx (image_mono ((Set.prod_mono Ioc_subset_Icc_self
        Subset.rfl).trans e) (b ⟨jx, wx⟩))

 rintro ⟨a, r'⟩ i rfl
 obtain ⟨j', u'⟩ := (show _ ∈ T from interior_subset i.2).2.mp jx

 let z := p (1, a, r')
 have jz : z ∈ G := by
    by_cases c : (a, r') ∈ K
    · exact g' (d'.maps _ one_mem_timeInterval c)
    rwa [show z = _ from d'.supported 1 _ c]
 rw[qq, J' _ one_mem_timeInterval _ i]

 have pz : z.1 ≤ 1+r r'*(d-1) := calc
    _ ≤ (p (1, 1, r')).1 := (mono r').monotone j'
    _ = _ := by simp[v']
 have zs : z.2 = r' := ρ ..
 have fz : f z ∈ A := (show z ∈ T from interior_subset jz.2).2.mpr
      ⟨pz.trans (by nlinarith[(jr.values r').1]), zs ▸ u'⟩
 by_contra wx
 obtain ⟨α, m, eα⟩ := b ⟨fz, wx⟩
 have hm : α = z := v.injOn (n ⟨⟨m.1.1.le, m.1.2⟩, m.2⟩) jz.1 eα
 rw [show r r'= 1 from EventuallyEq.self_of_nhdsSet (g := fun _ => 1) shine (((congrArg Prod.snd hm).trans zs) ▸ m.2)] at pz
 exact not_lt.mpr (by linarith) ((show d<α.1 from m.1.1).trans_eq (congrArg Prod.fst hm))

variable {K : Set complexTwoSpace}

lemma compression_of_radial_parametrization
 (k : IsCompact A) (j : IsCompact K) (v : K ⊆ A)
 (s : DiffeoOn f (Ioc 0 1 ×ˢ M))
 (h:∀z∈Ioc 0 1×ˢM, ∀ᶠ y in 𝓝 z, f y∈A↔y.1≤1∧y.2∈M)
 (b : f '' (Ioc 0 1 ×ˢ M) = A\K) :
   Compression A K := by

 refine ⟨k, j, v,?_⟩
 intro O W o w t i
 let D := Ioc (0 : ℝ) 1 ×ˢ M
 let C := A\W
 by_cases n :¬ C.Nonempty
 · exact ⟨_, SmoothHomeomorph.supported_identity, fun _ u => by_contra fun d => n ⟨_, u, d⟩⟩
 push Not at n
 have u : SurjOn f D C := (sdiff_subset_sdiff Subset.rfl t).trans b.ge
 have : Nonempty (ℝ×X) := let ⟨_, m⟩ := n; let ⟨x, _⟩ := u m; ⟨x⟩
 let g := f.invFunOn D
 have r : ContinuousOn g C := by
    intro y e a d
    have z := u.mapsTo_invFunOn e
    rw [mem_map]
    have m : {p|f p ∈ A ↔ p ∈ D} ∈ 𝓝 (g y) := by
       have p : 0<(g y).1 := z.1.1
       filter_upwards[h _ z, continuousAt_fst.eventually (lt_mem_nhds p)] with p b c
       exact b.trans ⟨fun j => ⟨⟨c, j.1⟩, j.2⟩, fun j => ⟨j.1.2, j.2⟩⟩

    have D': f '' _ ∈ 𝓝 y := u.rightInvOn_invFunOn e ▸
       (s.localDiffeoAt _ z).image_mem_nhds (inter_mem m d)
    filter_upwards[self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds D']
    rintro _ h ⟨p, ⟨j, l⟩, rfl⟩
    change g (f p) ∈ a
    rw [show g (f p) = p from s.injOn.leftInvOn_invFunOn (j.mp h.1)]
    exact l

 obtain ⟨x, l, min⟩ := (k.diff w).exists_isMinOn n r.fst
 have g0 := u.mapsTo_invFunOn l
 obtain ⟨δ, d, e⟩ := exists_between (show 0 < (g x).1 from g0.1.1)
 have cm : image (Prod.snd ∘ g) C ⊆ M := image_subset_iff.mpr fun _ h => (u.mapsTo_invFunOn h).2
 have w' := Set.prod_mono (Icc_subset_Ioc_left d (b := 1)) cm
 refine exists_oriented_chart_into o ((k.diff w).image_of_continuousOn r.snd) (e.le.trans g0.1.2)
    (s.mono w') ((mapsTo_iff_image_subset.mpr (b.le.trans i)).mono_left w')
    (fun _ y => h _ (w' y)) ?_
 intro y m
 exact ⟨_, ⟨⟨e.trans_le (min m), (u.mapsTo_invFunOn m).1.2⟩, mem_image_of_mem _ m⟩,
     u.rightInvOn_invFunOn m⟩

section
variable {D : Set X} {a : X → complexTwoSpace}
lemma eventually_mem_image_iff (s : DiffeoOn a D) (k : IsCompact D) {x : X} (m : x ∈ D) :
    ∀ᶠy in 𝓝 x,a y∈a '' D ↔ y∈D:=by
 obtain ⟨U, o, n, t⟩ := s.extends_to_open k
 exact (o.eventually_mem (n m)).mono (fun _ h => t.injOn.mem_image_iff n h)
end

open TowerModel (collarFootprint)
abbrev angularParameters := ℝ × (ℂ × unitCircle)
def normalPolarMap (z : angularParameters) : complexTwoSpace := (z.2.1, fromPolar (z.2.2, z.1))
def unitCylinder : Set (ℂ×unitCircle) := {p|‖p.1‖= 1}

lemma diffeoOn_normalPolarMap : DiffeoOn normalPolarMap (Ioc 0 1 ×ˢ unitCylinder) := by
 let g : complexTwoSpace → angularParameters := fun x => (‖x.2‖, x.1, radialDirection x.2)
 have v (x : angularParameters) (h : 0<x.1) : g (normalPolarMap x) = x := Prod.ext (norm_fromPolar h.le)
    (Prod.ext rfl (radialDirection_fromPolar h))
 refine ⟨fun z h =>?_, LeftInvOn.injOn (f₁' := g) (fun _ h => v _ h.1.1)⟩
 have n : (normalPolarMap z).2 ≠ 0 := fromPolar_ne h.1.1
 exact (LeftInverseGerm.immersionAt (g := g)
    ⟨by unfold normalPolarMap; fun_prop, by unfold g; fun_prop,
      (continuousAt_fst.eventually (lt_mem_nhds h.1.1)).mono v⟩).localDiffeoAt_of_dim_eq
      (by simp[localDim_split, localDim_eq_finrank, size_unitCircle])

lemma mem_collarFootprint_iff {x : angularParameters} (v : 0<x.1) :
    normalPolarMap x ∈ collarFootprint ↔ x.1 ≤ 1 ∧ x.2 ∈ unitCylinder := by
 rw[mem_prod, mem_closedBall_zero_iff, normalPolarMap]
 simp [GeometricTopology.TorusEmbedding.unitCircle, norm_fromPolar (q := (x.2.2, x.1)) v.le, unitCylinder, and_comm]

lemma exists_collarCompression : CollarCompression := by
 intro p
 have c : attachingCircle ⊆ collarFootprint := fun _ h => GeometricTopology.TorusEmbedding.cap_in (TowerModel.collar_subset_cap h)

 have e : normalPolarMap '' Ioc 0 1 ×ˢ unitCylinder = collarFootprint \ attachingCircle := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, h, rfl⟩
      exact ⟨(mem_collarFootprint_iff h.1.1).mpr ⟨h.1.2, h.2⟩, fun m => fromPolar_ne h.1.1 (attachingCircle_iff.mp m).2⟩
    intro x h
    have t := mem_sphere_zero_iff_norm.mp h.1.1
    exact ⟨(‖x.2‖, x.1, radialDirection x.2), ⟨⟨norm_pos_iff.mpr
       (fun d => h.2 (attachingCircle_iff.mpr ⟨t, d⟩)), mem_closedBall_zero_iff.mp h.1.2⟩, t⟩, Prod.ext rfl (scale_radialDirection _)⟩
 have b := DiffeoOn.flat.mpr p.smooth_embedding
 refine compression_of_radial_parametrization (TowerModel.isCompact_roots _) (isCompact_attachingCircle.image_of_continuousOn (p.smooth_embedding.cont.mono c))
   (image_mono c)
   (diffeoOn_normalPolarMap.join b (mapsTo_iff_image_subset.mpr (e.le.trans sdiff_subset)))
   ?_ (by rw [image_comp, e, p.smooth_embedding.inj.image_sdiff_subset c]; rfl)

 intro z h
 have m : normalPolarMap z ∈ collarFootprint := (mem_collarFootprint_iff h.1.1).mpr ⟨h.1.2, h.2⟩
 filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h.1.1),
   (diffeoOn_normalPolarMap.smoothAt _ h).continuousAt.eventually (eventually_mem_image_iff b TowerModel.isCompact_collarFootprint m)] with y l t
 exact t.trans (mem_collarFootprint_iff l)

end DifferentialTopology.Handles.SurfaceSpine

end

end

end OAI
