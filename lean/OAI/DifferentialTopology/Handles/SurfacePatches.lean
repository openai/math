module

public import OAI.DifferentialTopology.Handles.TrivialTransport

/-! Local product charts for a sheet and the transport around a transverse meridian. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

structure ProductPatch (f : coordinatePlane×coordinatePlane → X) (U : Set X)
    (A B : Set coordinatePlane) : Prop where
 openBase : IsOpen A
 openFiber : IsOpen B
 convexBase : Convex ℝ A
 convexFiber : Convex ℝ B
 containsZero : (0 : coordinatePlane) ∈ B
 diffeoOn : DiffeoOn f (A ×ˢ B)
 zeroSection_iff : ∀ z ∈ A ×ˢ B, f z ∉ U ↔ z.2 = 0

def IsProductPatch (U W : Set X) : Prop :=∃ A B f, ProductPatch f U A B ∧ f '' (A ×ˢ B) = W

def puncturedProduct (A B : Set coordinatePlane) := A ×ˢ punctureOrigin B
def patchImage (f : coordinatePlane×coordinatePlane → X) (A B : Set coordinatePlane) := f '' (A ×ˢ B)
def patchExterior (f : coordinatePlane×coordinatePlane → X) (A B : Set coordinatePlane)
    (U : Set X) := U ∩ patchImage f A B

variable {f : coordinatePlane×coordinatePlane → X} {A B : Set coordinatePlane} {W : Set X}

lemma IsProductPatch.isOpen (m : IsProductPatch U W) : IsOpen W := by
  obtain ⟨a, b, h, w, rfl⟩ := m
  refine isOpen_iff_mem_nhds.mpr (fun x n =>?_)
  obtain ⟨v, i, rfl⟩ := n
  exact (w.diffeoOn.localDiffeoAt v i).image_mem_nhds ((w.openBase.prod w.openFiber).mem_nhds i)

lemma ProductPatch.productPatch (m : ProductPatch f U A B) : IsProductPatch U
    (patchImage f A B) := ⟨_, _, _, m, rfl⟩

lemma puncturedProduct_sub : puncturedProduct A B ⊆ A ×ˢ B := prod_mono Subset.rfl sdiff_subset

lemma ProductPatch.image (m : ProductPatch f U A B) :
   MapsTo f (puncturedProduct A B) (patchExterior f A B U) :=
    fun _ i => ⟨not_not.mp (fun j => i.2.2 ((m.zeroSection_iff _ (puncturedProduct_sub i)).mp j)),
               mem_image_of_mem _ (puncturedProduct_sub i)⟩

structure PatchInverse (f : coordinatePlane×coordinatePlane → X) (U : Set X)
    (A B : Set coordinatePlane) (q : X → coordinatePlane×coordinatePlane) :
    Prop extends ProductPatch f U A B where
 mapsInto : ∀ x ∈ patchImage f A B, q x ∈ A ×ˢ B
 inverseGerms : ∀ z ∈ A ×ˢ B, InverseGerms f q z
 rightInverse :∀ x ∈ patchImage f A B, InverseGerms q f x

lemma ProductPatch.exists_patchInverse (m : ProductPatch f U A B) :
    ∃ q, PatchInverse f U A B q := by
   obtain ⟨e, s, rfl⟩ := m.diffeoOn.exists_partialHomeomorph (m.openBase.prod m.openFiber)
   let q :=⇑e.symm
   have d : e.target = patchImage ⇑e A B := by rw [patchImage,←s, e.image_source_eq_target]
   have w : DiffeoOn (⇑e) e.source := s.symm ▸ m.diffeoOn
   have v z i : InverseGerms ⇑e q z := ⟨⟨(w.localDiffeoAt z i).smoothAt,
       (w.symm.localDiffeoAt _ (e.mapsTo i)).smoothAt, e.eventually_left_inverse i⟩,
         e.symm.eventually_left_inverse (e.mapsTo i)⟩
   refine ⟨q, m, (d ▸ s ▸ e.symm.mapsTo), fun z i => v z (s.symm ▸ i),?_⟩
   rintro _ ⟨z, i, rfl⟩; exact (v z (s.symm ▸ i)).flip

variable {q : X → coordinatePlane×coordinatePlane}

lemma PatchInverse.mem_sheet_iff (n : PatchInverse f U A B q) {x} (u : x ∈ patchImage f A B) :
    x ∉ U ↔ (q x).2 = 0 := by
   have := n.zeroSection_iff _ (n.mapsInto x u)
   rwa [(n.rightInverse x u).toLeftInverseGerm.leftInverse_apply] at this

lemma PatchInverse.reversed (n : PatchInverse f U A B q) :
    MapsTo q (patchExterior f A B U) (puncturedProduct A B) :=
     fun _ i => ⟨(n.mapsInto _ i.2).1, (n.mapsInto _ i.2).2, fun z => (n.mem_sheet_iff i.2).mpr z i.1⟩

lemma PatchInverse.definingSubmersion (n : PatchInverse f U A B q) {x}
    (u : x ∈ patchImage f A B) (v : x ∉ U) :
    DefiningSubmersion U (Prod.snd ∘ q) x := by
   have z := n.rightInverse x u
   exact ⟨z.smoothAt.thenComp (SmoothAt.snd _), z.localDiffeoAt.surjectiveDifferential.join z.smoothAt (SmoothAt.snd _) (by
     intro w _
     exact ⟨((0, w) : coordinatePlane×coordinatePlane), by simp [differentialProc]; exact tangentSpace_eq.mp ‹w ∈ _›⟩),
     (n.mem_sheet_iff u).mp v,((show ∀ᶠy in 𝓝 x,y∈patchImage f A B from n.toProductPatch.productPatch.isOpen.mem_nhds u).mono
       fun _ i => n.mem_sheet_iff i)⟩

lemma IsProductPatch.definingSubmersion (m : IsProductPatch U W) {x} (u : x ∈ W)
    (v : x ∉ U) :∃ μ, DefiningSubmersion U μ x := by
   obtain ⟨A, B, f, a, rfl⟩ := m
   obtain ⟨q, n⟩ := a.exists_patchInverse
   exact ⟨_, n.definingSubmersion u v⟩

def transverseSlice (f : coordinatePlane×coordinatePlane → X) (d : coordinatePlane) := fun y => f (d, y)
variable {d : coordinatePlane}
lemma ProductPatch.puncturedSlice_mapsTo (m : ProductPatch f U A B) (j : d ∈ A) :
    ContinuousOn (Handles.transverseSlice f d) (punctureOrigin B) ∧
    MapsTo (Handles.transverseSlice f d) (punctureOrigin B) (patchExterior f A B U) :=
 ⟨(m.diffeoOn.cont.mono puncturedProduct_sub).comp (continuous_const.prodMk continuous_id).continuousOn
       (fun _ y => ⟨j, y⟩), fun _ y => m.image ⟨j, y⟩⟩

lemma PatchInverse.homotopicOn (m : PatchInverse f U A B q) (j : d ∈ A) :
    HomotopicOn id (Handles.transverseSlice f d ∘ Prod.snd ∘ q)
     (patchExterior f A B U) (patchExterior f A B U) := by
  let g : ℝ×X → coordinatePlane×coordinatePlane := fun s => ((1-s.1) • (q s.2).1 + s.1 • d, (q s.2).2)
  have n : MapsTo g (timeInterval ×ˢ patchExterior f A B U) (puncturedProduct A B) := by
     intro v i
     exact ⟨m.convexBase (m.reversed i.2).1 j (sub_nonneg.mpr i.1.2) i.1.1 (by ring),
       (m.reversed i.2).2⟩
  have v : ContinuousOn g (timeInterval ×ˢ patchExterior f A B U) := by
     intro y i
     have := (m.rightInverse _ i.2.2).smoothAt
     apply SmoothAt.continuousAt |> fun l => ContinuousAt.continuousWithinAt ∘ l
     unfold g; fun_prop
  exact ⟨f ∘ g, (m.diffeoOn.cont.mono puncturedProduct_sub).comp v n,
        m.toProductPatch.image.comp n,
        fun _ i => by simp[g, (m.rightInverse _ i.2).toLeftInverseGerm.leftInverse_apply],
        fun _ _ => by simp[g, Handles.transverseSlice, comp_def],
        fun _ _ _ _ i => i.elim⟩

lemma ProductPatch.trivialHolonomy (m : ProductPatch f U A B) (j : d ∈ A) (h : IsPathTransport U H)
    (a:∃ᶠr in 𝓝[>]0,H (Handles.transverseSlice f d ∘ localSquareLoop 0 r)=1):
    TrivialHolonomyOn H (patchExterior f A B U) := by
  obtain ⟨q, n⟩ := m.exists_patchInverse
  have l : IsPathTransport (punctureOrigin B) (fun p => H (Handles.transverseSlice f d ∘ p)) := h.pullback
    (m.puncturedSlice_mapsTo j).1 ((m.puncturedSlice_mapsTo j).2.mono (Subset.rfl) inter_subset_left)

  intro p i e
  obtain ⟨g,-, v⟩ := Quiver.conjugate_of_homotopy (h.restrict (R := patchExterior f A B U) inter_subset_left)
    (n.homotopicOn j) i e.symm
  have r : ContinuousInto ((Prod.snd ∘ q) ∘ p) (punctureOrigin B) := i.comp
    ((fun x (w : x ∈ patchExterior f A B U) => ((n.rightInverse _ w.2).smoothAt.thenComp (SmoothAt.snd _)).continuousAt.continuousWithinAt))
    (fun _ w => (n.reversed w).2)
  change H p = g ◩ H (Handles.transverseSlice f d ∘ ((Prod.snd ∘ q) ∘ p)) at v
  have k := Pin.trivialHolonomy m.openFiber m.containsZero m.convexFiber l a r (by simp [e])
  simp only at k
  rwa[k, map_one] at v

lemma eventually_mem_complement {U': Set X} {p : coordinatePlane → X} {z : coordinatePlane}
   (a:SmoothAt p z) (w:U∈𝓝 (p z)) (k:∀ᶠ t in 𝓝 z,p t∉U'→t=z):
   ∀ᶠr in 𝓝[>]0,ContinuousInto (p∘localSquareLoop z r) (U'∩U):=by
  let S := {t| SmoothAt p t ∧ p t ∈ U' ∩ U}
  have j : S ∈ 𝓝[≠]z := eventually_punctured_iff.mpr <| ((a.eventually.and (a.continuousAt.eventually w)).and k).mono fun _ v u =>
     ⟨v.1.1, not_not.mp <| mt v.2 u, v.1.2⟩
  exact (localSquareLoop_small j).mono fun _ i =>
     i.comp (fun _ v => v.1.continuousAt.continuousWithinAt) fun _ v => v.2

variable {p : coordinatePlane → X} {z : coordinatePlane}

lemma PatchInverse.meridian_power
 (m : PatchInverse f U A B q) (j : d ∈ A) (w : p z ∈ patchImage f A B) (n : p z ∉ U)
 (s : SmoothAt p z) (a : LocalDiffeoAt ((Prod.snd ∘ q) ∘ p) z)
 (h : IsPathTransport U H) :
 ∀ᶠr in 𝓝[>]0,
   ∃ g ∈ transportValues U H (p (localSquareLoop z r 0)) (f (d, localSquareLoop 0 r 0)),
       H (p ∘ localSquareLoop z r) = g ◩ ((H (transverseSlice f d ∘ localSquareLoop 0 r)) ^ (detSign (differential ((Prod.snd ∘ q) ∘ p) z) : ℤ)) := by
  have u := (m.toProductPatch.productPatch.isOpen).mem_nhds w
  have k := m.definingSubmersion w n
  obtain ⟨T, l, i⟩ := a.toImmersionAt.inj
  have v := eventually_mem_complement (U' := U) s u
    (((show ∀ᶠ w in 𝓝 z,w∈T from l).and (s.continuousAt.eventually k.exterior_iff)).mono fun _ y o=>
      i y.1 (mem_of_mem_nhds l) ((y.2.mp o).trans k.zero.symm))
  have c := (m.toProductPatch.puncturedSlice_mapsTo j).1
  have b := ((m.toProductPatch.puncturedSlice_mapsTo j).2).mono Subset.rfl inter_subset_left
  have e := localSquareLoop_detSign (h.pullback c b) (diff_singleton_mem_nhdsWithin (m.openFiber.mem_nhds m.containsZero)) a k.zero
  filter_upwards[v, e] with r w' l'
  obtain ⟨g, g', E⟩ := Quiver.conjugate_of_homotopy (h.restrict (R := patchExterior f A B U) inter_subset_left)
       (m.homotopicOn j) w' (by simp [localSquareLoop_closed])
  obtain ⟨t, t', K⟩ := l'
  exact ⟨g*t, h.chain (transportValues_mono (show patchExterior f A B U ⊆ U from inter_subset_left) g')
          (transportValues_place c b t'), E.trans ((congr_arg (MulAut.conj g) K).trans (conj_mul ..).symm)⟩

end DifferentialTopology.Handles

end

end

end OAI
