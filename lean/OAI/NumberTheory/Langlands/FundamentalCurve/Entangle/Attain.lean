module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Jet

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {I A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {l : Filter I}
variable {S : I → Set A} {T : I → Set B}

lemma isClosed_attained : IsClosed (attained l S) := by
  rw [←closure_subset_iff_isClosed]
  intro x hx V hV
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx (interior V) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hV)
  exact hy' V (mem_interior_iff_mem_nhds.mp hy)

lemma attained_closed_bound [l.NeBot] {C : Set A} (hc : IsClosed C)
    (h : ∀ᶠ i in l, S i ⊆ C) : attained l S ⊆ C := by
  intro x hx
  by_contra hn
  obtain ⟨i,h1,y,h2,h3⟩ := (h.and (hx _ (hc.isOpen_compl.mem_nhds hn))).exists
  exact h3 (h1 h2)

lemma attained_mono {R : I → Set A} (h : ∀ᶠ i in l, S i ⊆ R i) :
    attained l S ⊆ attained l R := by
  intro x hx V hV
  filter_upwards [hx V hV,h]
  rintro i ⟨y,h1,h2⟩ h3
  exact ⟨y,h3 h1,h2⟩

lemma attained_map {f : A → B} (hf : Continuous f)
    (h : ∀ᶠ i in l, MapsTo f (S i) (T i)) : MapsTo f (attained l S) (attained l T) := by
  intro x hx V hV
  filter_upwards [hx _ (hf.tendsto x hV),h]
  rintro i ⟨y,h1,h2⟩ h3
  exact ⟨f y,h3 h1,h2⟩

lemma attained_closure : attained l (fun i => closure (S i)) = attained l S := by
  apply Subset.antisymm _ (attained_mono (Eventually.of_forall fun _ => subset_closure))
  intro x hx V hV
  filter_upwards [hx _ (interior_mem_nhds.mpr hV)]
  rintro i ⟨y,h1,h2⟩
  obtain ⟨z,h3,h4⟩ := mem_closure_iff.mp h1 _ isOpen_interior h2
  exact ⟨z,h4,interior_subset h3⟩

lemma attained_prod {x y} (hx : x ∈ attained l S) (hy : y ∈ attained l T) :
    (x,y) ∈ attained l (fun i => S i ×ˢ T i) := by
  intro V hV
  rw [nhds_prod_eq] at hV
  obtain ⟨U,hU,W,hW,sub⟩ := mem_prod_iff.mp hV
  filter_upwards [hx U hU, hy W hW]
  rintro i ⟨u,h1,h2⟩ ⟨w,h3,h4⟩
  exact ⟨(u,w),⟨h1,h3⟩,sub ⟨h2,h4⟩⟩

lemma convex_attained [AddCommMonoid A] [Module ℝ A] [ContinuousAdd A]
    [ContinuousConstSMul ℝ A] (h : ∀ᶠ i in l, Convex ℝ (S i)) :
    Convex ℝ (attained l S) := by
  intro x hx y hy a b ha hb hab
  exact attained_map (f:=fun z => a • z.1 + b • z.2) (by fun_prop)
    (h.mono fun i hi _ hz => hi hz.1 hz.2 ha hb hab) (attained_prod hx hy)

lemma attained_limit {x} {f : I → A} (hx : Tendsto f l (𝓝 x))
    (hf : ∀ᶠ i in l, f i ∈ S i) : x ∈ attained l S := by
  intro V hV; filter_upwards [hx hV,hf] with i h1 h2 using ⟨_,h2,h1⟩

/-- Realize the set limit by actual limits on an enlarged index. -/
lemma attained_ul [l.NeBot] {x} (hx : x ∈ attained l S) :
    ∃ u : Ultrafilter (I × A),
      Tendsto Prod.fst (↑u : Filter (I × A)) l ∧ Tendsto Prod.snd (↑u : Filter (I × A)) (𝓝 x) ∧
      ∀ᶠ i in (↑u : Filter (I × A)), i.2 ∈ S i.1 := by
  let L := l ×ˢ 𝓝 x
  let G := {p : I × A | p.2 ∈ S p.1}
  let F := L ⊓ 𝓟 G
  have : F.NeBot := by
    rw [show F = L ⊓ 𝓟 G from rfl,inf_principal_neBot_iff]
    intro V hV
    obtain ⟨U,hU,W,hW,sub⟩ := mem_prod_iff.mp hV
    obtain ⟨j,hu,y,h2,h3⟩ := ((eventually_mem_set.mpr hU).and (hx W hW)).exists
    exact ⟨(j,y), sub ⟨hu,h3⟩,h2⟩
  have le := Ultrafilter.of_le F
  have le' : (↑(Ultrafilter.of F) : Filter (I × A)) ≤ L := le.trans inf_le_left
  exact ⟨_,tendsto_fst.mono_left le',tendsto_snd.mono_left le',
    le_principal_iff.mp (le.trans inf_le_right)⟩

lemma attained_ul_limit {u : Ultrafilter I} {x} {J : Type*} {v : Ultrafilter J}
    {p : J → I} {f : J → A} (hp : Tendsto p ↑v ↑u) (hx : Tendsto f ↑v (𝓝 x))
    (hf : ∀ᶠ i in (↑v : Filter _), f i ∈ S (p i)) : x ∈ attained ↑u S := by
  intro V hV
  have he : v.map p = u := Ultrafilter.coe_le_coe.mp hp
  rw [←he]
  change ∀ᶠ i in (↑v : Filter _), ∃ y ∈ S (p i), y ∈ V
  filter_upwards [hx hV,hf] with i h1 h2 using ⟨_,h2,h1⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] {K : Set V}

/-- Grading survives ultrafilter set limits. -/
lemma graded_attained (c : Cone K) {u : Ultrafilter I} {S : I → Set (State V)}
    (h : ∀ᶠ i in (↑u : Filter _), Graded K (S i)) : Graded K (attained ↑u S) where
  legal hs := by
    obtain ⟨v,hp,hl,hf⟩ := attained_ul hs
    exact legal_limit hl (((hp.eventually h).and hf).mono fun _ hi => hi.1.legal hi.2)
  refine {s x ε} hs hx he := by
    obtain ⟨v,hp,hl,hf⟩ := attained_ul hs
    have hr : ∀ᶠ i in (↑v : Filter (I × State V)), ∃ t ∈ S i.1, Refines K i.2 t ∧
        t.w x ≤ i.2.w x + ε ∧ t.r x ≤ ε := by
      filter_upwards [hp.eventually h,hf] with i hi h1 using hi.refine h1 hx he
    obtain ⟨P,hP,hPP⟩ := eventually_iff_exists_mem.mp hr
    choose! f hf using hPP
    have hr : ∀ᶠ i in (↑v : Filter (I × State V)), f i ∈ S i.1 ∧ Refines K i.2 (f i) ∧
        (f i).w x ≤ i.2.w x + ε ∧ (f i).r x ≤ ε := mem_of_superset hP hf
    have hw := (((State.w_cont x).tendsto _).comp hl).add_const ε
    obtain ⟨t,ht⟩ := state_ul_limit c (f := f) (u := v)
      (((hp.eventually h).and hr).mono fun _ hi => hi.1.legal hi.2.1)
      (((State.e_cont.tendsto _).comp hl).congr' (hr.mono fun _ hi => hi.2.1.e_eq))
      tendsto_const_nhds hx (((hw.eventually_lt_const (lt_add_one _)).and hr).mono
        fun _ hi => hi.2.2.2.1.trans hi.1.le)
    exact ⟨t,attained_ul_limit hp ht (hr.mono fun _ hi => hi.1),
      refines_limit hl ht (hr.mono fun _ hi => hi.2.1),
      le_of_tendsto_of_tendsto (((State.w_cont x).tendsto _).comp ht) hw
        (hr.mono fun _ hi => hi.2.2.1),
      le_of_tendsto (((State.r_cont x).tendsto _).comp ht) (hr.mono fun _ hi => hi.2.2.2)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
