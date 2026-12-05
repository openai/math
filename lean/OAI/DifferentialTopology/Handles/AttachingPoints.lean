module

public import OAI.DifferentialTopology.Handles.TerminalDisks

/-! The regular locus of a sheet and local coordinates at an attaching point. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma _root_.OAI.DifferentialTopology.EmbeddingOn.eventually_mem_image_iff
    {X Y : Type}[TopologicalSpace X][SmoothRetract X][TopologicalSpace Y][SmoothRetract Y]
    {K : Set X} (k : IsCompact K) {x : X} (_m : x ∈ K) {f : X → Y}
    (c : ContinuousOn f K) (s : ImmersionAt f x) (i :∀ y ∈ K, f y = f x → y = x) :
    ∀ᶠy in 𝓝 x, f y∈ f '' K ↔ y∈K:=by
  obtain ⟨U, o, h, e'⟩ := _root_.mem_nhds_iff.mp s.inj.choose_spec.1
  let g := s.inj.choose_spec.2.mono o
  have d:∀ᶠy in 𝓝 x,f y∉ f '' (K\U):=
     s.smoothAt.continuousAt.eventually
      (((k.diff h).image_of_continuousOn (c.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds
        (by rintro ⟨y, w, e⟩; exact w.2 ((i y w.1 e).symm ▸ e')))
  filter_upwards[d, h.mem_nhds e'] with y t r
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨z, q, e⟩
  by_cases j : z ∈ U
  · rwa[←g j r e]
  exact (t ⟨z, ⟨q, j⟩, e⟩).elim

lemma frequently_outside {X : Type} [TopologicalSpace X][SmoothRetract X] {K : Set X} {t n : ℕ}
   (a : CountablyParametrized t K) (s : HasDimension X n) (d : t<n)
   (x : X) :
    ∃ᶠ y in 𝓝 x,y∉K:=by

 obtain ⟨v, b, c⟩ := a
 intro u
 obtain ⟨g, m, h, r⟩ := _root_.mem_nhds_iff.mp u
 obtain ⟨p, j, k⟩ := ((frequently_in_generalPosition (isCompact_singleton (x := (0 : Fin 0 → ℝ))) b
    (continuousOn_const (c := x))).and_eventually (compactOpenNhds_open isCompact_singleton Subset.rfl h (fun _ _ => r))).exists
 apply m (k <|mem_singleton 0)
 apply j.off c (mem_singleton _) (notMem_empty _)
 rw[s]; simpa[localDim_eq_finrank] using d

variable {W V K : Set complexTwoSpace} {x : complexTwoSpace}

def regularLocus (W : Set complexTwoSpace) : Set complexTwoSpace := {x|RegularSheetPoint W x}
lemma regularLocus_sub : regularLocus W ⊆ W := fun _ h => RegularSheetPoint.mem_support h
lemma RegularSheetPoint.congrNear (a : RegularSheetPoint W x)
    (t:∀ᶠy in 𝓝 x, y∈K ↔ y∈W):RegularSheetPoint K x:=by
  obtain ⟨f, z, rfl, m, d, e⟩ := a
  exact ⟨_, _, rfl, m, d, (m.smoothAt.continuousAt.eventually t).mp (e.mono fun _ i j => j.trans i)⟩
lemma RegularSheetPoint.eventually_regular(a:RegularSheetPoint W x):∀ᶠw in 𝓝 x, w∈W → RegularSheetPoint W w:=by
  obtain ⟨f, z, rfl, m, d, e⟩ := a
  filter_upwards [m.image_mem_nhds (m.near.and (eventually_eventually_nhds.mpr e))]; rintro _ ⟨w, ⟨h, u⟩, rfl⟩ b
  exact ⟨_, _, rfl, h, u.self_of_nhds.mp b, u⟩

lemma RegularSheetPoint.frequently_regular_outside (a : RegularSheetPoint W x)
    (h : CountablyParametrized 1 K) :
   ∃ᶠw in 𝓝 x,w∈regularLocus W ∧ w∉K:=by
  refine (Frequently.and_eventually ?_ a.eventually_regular).mono fun y (v : (y ∈ W ∧ y ∉ K) ∧ _) => ⟨v.2 v.1.1, v.1.2⟩
  obtain ⟨f, ⟨z, _⟩, rfl, m, rfl, e⟩ := a
  obtain ⟨g, d⟩ := m.inverseGerms
  let U := {x|SmoothAt g x}
  have j : CountablyParametrized 1 ((Prod.fst ∘ g) '' (K ∩ U)) := (h.subset inter_subset_left).image _
     fun _ i => (show SmoothAt _ _ from i.2).thenComp (SmoothAt.fst _)
  let p := (immersionAt_column z).smoothAt.continuousAt.tendsto
  have q := m.smoothAt.continuousAt.tendsto
  refine (q.comp p).frequently ?_
  exact ((frequently_outside j localDim_complex (by decide) z).and_eventually
     (((q.comp p).eventually d.inverseSmoothAt.eventually).and <| p.eventually (e.and d.leftInverseNear))).mono fun t h =>
     ⟨h.2.2.1.mpr rfl, fun u => h.1 ⟨_, ⟨u, h.2.1⟩, congrArg Prod.fst h.2.2.2⟩⟩

lemma FramedSurface.regularLocus (t : FramedSurface) : t.interiorImage ⊆ regularLocus t.image := by
 rw[t.interiorImage_eq_image]
 apply image_subset_iff.mpr
 intro x m
 -- chart near x
 obtain ⟨p, q, v⟩ := has_chart x ℂ (by rw[t.sites.surface_dimension _, Complex.finrank_real_complex])
 let f := Prod.map q (id : ℂ → ℂ)
 have m0 : (x, (0 : ℂ)) ∈ t.sites.zeroSection := ⟨m.1, rfl⟩
 have e : f (p x, (0 : ℂ)) = (x, 0) := Prod.ext v.leftInverse_apply rfl
 have j : LocalDiffeoAt f (p x, 0) := v.flip.localDiffeoAt.prodMap (.id _)
 let s := t.diffeoOn.localDiffeoAt _ m0
 refine ⟨_, _, congr_arg t.chart e, j.join (by rwa[e]), rfl,?_⟩
 have h := t.diffeoOn.embeddingOn.frame t.sites.isCompact_zeroSection m0
 rw[t.image_eq]
 exact j.smoothAt.continuousAt.eventually (p := fun z => (t.chart z ∈ t.chart '' t.sites.zeroSection ↔ z.2 = 0))
   (e.symm ▸ (h.and (continuousAt_fst.eventually (t.sites.isOpen_interior.mem_nhds m))).mono fun _ h =>
      h.1.trans <| and_iff_right h.2.1)

end DifferentialTopology.Handles

end

end

end OAI
