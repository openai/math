module

public import OAI.DifferentialTopology.Handles.PunctureLoops
public import OAI.DifferentialTopology.GeneralPosition

/-! Transverse intersections with sets covered by codimension-two patches. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U V : Set X} {x : X}

structure DefiningSubmersion (U : Set X) (μ : X → coordinatePlane) (x : X) : Prop where
 smoothAt : SmoothAt μ x
 surjectiveDifferential : SurjectiveDifferential μ x
 zero : μ x = 0
 exterior_iff : ∀ᶠ y in 𝓝 x, y∉U ↔ μ y=0

lemma localDim_coordinatePlane (x : coordinatePlane) :
    localDim x = 2 := by rw[localDim_split, localDim_eq_finrank, localDim_eq_finrank, finrank_self]

def ParametrizedCodimTwo (U : Set X) (p : ParametrizedMap X) (x : X) : Prop :=
 ∃ a:p.source,p.map a=x∧2+localDim a=localDim x ∧ SmoothAt p.map a ∧ ∀ᶠv in 𝓝 a, p.map v∉U

variable {μ : X → coordinatePlane}

lemma DefiningSubmersion.locally_parametrized (h : DefiningSubmersion U μ x) :
    ∃p:ParametrizedMap X,∀ᶠy in 𝓝 x,y∉U→ParametrizedCodimTwo U p y:=by
 obtain ⟨l, a⟩ := h.surjectiveDifferential.slice h.smoothAt
 obtain ⟨m, i⟩ := a.inverseGerms
 let p := parametrizeMap (fun z => m (0, z))
 refine ⟨p,?_⟩
 filter_upwards[h.exterior_iff, i.near, eventually_eventually_nhds.mpr h.exterior_iff] with y b k r u
 have d := k.flip
 rw[b.mp u] at d
 have e : m (0, l y) = y := by simpa[b.mp u] using k.toLeftInverseGerm.leftInverse_apply
 refine ⟨l y, e,?_,?_,?_⟩
 · have v := k.localDiffeoAt.same
   rw[localDim_split] at v
   rw [←localDim_coordinatePlane (μ y), v]; rfl
 · exact (show SmoothAt (fun z => ((0 : coordinatePlane), z)) (l y) by fun_prop).thenComp d.smoothAt
 let j := show Tendsto (fun z => ((0 : coordinatePlane), z)) (𝓝 (l y)) (𝓝 (0, l y)) from
    continuousAt_const.prodMk_nhds continuousAt_id.tendsto
 filter_upwards[(d.smoothAt.continuousAt.tendsto.comp j).eventually (e.symm ▸ r), j.eventually d.leftInverseNear] with v c z
 exact c.mpr (congr_arg Prod.fst z)

structure ThinDifference (U V G : Set X) : Prop where
 innerOpen : IsOpen U
 outerOpen : IsOpen V
 subset : U ⊆ V
 regularPart :∀ x ∈ V\U, x ∈ G →∃ μ, DefiningSubmersion U μ x
 thinRemainder : ∃ n, CountablyParametrized n ((V \ U) \ G) ∧ ∀ x ∈ (V \ U) \ G, 2+n<localDim x

variable {R : Set X}

lemma ThinDifference.exists_countable_parametrizations (a : ThinDifference U V R) :
   ∃ A : Set (ParametrizedMap X), A.Countable ∧ ∀ x ∈ V\U, x ∈ R →∃ p ∈ A, ParametrizedCodimTwo U p x := by
   classical
   let W := (V\U) ∩ R
   choose p h using (show ∀x,∃p:ParametrizedMap X,x∈W→∀ᶠy in 𝓝 x,y∉U→ParametrizedCodimTwo U p y from by
      intro x; by_cases i : x ∈ W
      · obtain ⟨_, l⟩ := a.regularPart x i.1 i.2
        obtain ⟨p, d⟩ := l.locally_parametrized
        exact ⟨p, fun _ => d⟩
      exact ⟨parametrizeMap (id : X → X), by simp[i]⟩)
   obtain ⟨T, _, b, d⟩ := countable_cover_nhdsWithin (f := fun x => {y|y ∉ U → ParametrizedCodimTwo U (p x) y})
      (fun x (m : x ∈ W) => mem_nhdsWithin_of_mem_nhds (h x m))
   refine ⟨_, b.image p,?_⟩
   intro x v r
   obtain ⟨u, z, w⟩ := mem_iUnion₂.mp (d ⟨v, r⟩)
   exact ⟨_, mem_image_of_mem p z, w v.2⟩

structure TransversePuncture (U : Set X) (f : coordinatePlane → X) (z : coordinatePlane) : Prop where
 smoothAt : SmoothAt f z
 hasDefiningFunction : ∃ μ, DefiningSubmersion U μ (f z)
 transverse : ∀μ,DefiningSubmersion U μ (f z)→LocalDiffeoAt (μ∘f) z

variable {f : coordinatePlane → X} {z : coordinatePlane}

lemma ParametrizedCodimTwo.pierce {p : ParametrizedMap X} (u :∃ μ, DefiningSubmersion U μ (f z))
    (b : ParametrizedCodimTwo U p (f z))
    (m :∀ t : p.source, SmoothAt p.map t → localDim z+localDim t ≤ localDim (f z) → f z = p.map t → TransverseAt f p.map z t) :
    TransversePuncture U f z := by
    obtain ⟨t, r, h, a, c⟩ := b
    have B := m t a ((localDim_coordinatePlane z).symm ▸ h.le) r.symm
    refine ⟨B.smoothLeft, u,?_⟩
    intro μ j
    have d:μ∘p.map=ᶠ[𝓝 t]fun _=>μ (p.map t):=by
       filter_upwards[a.continuousAt.eventually (r.symm ▸ j.exterior_iff), c] with v s w
       exact (s.mp w).trans (r.symm ▸ j.zero.symm)
    have i := B.surjective_normal_projection j.smoothAt j.surjectiveDifferential d
    exact ⟨⟨B.smoothLeft.thenComp j.smoothAt, (injective_iff_surjective_of_dim_eq (B.smoothLeft.thenComp j.smoothAt) (by rw [localDim_coordinatePlane, localDim_coordinatePlane])).2 i⟩, i⟩

lemma TransversePuncture.isolated (a:TransversePuncture U f z): ∀ᶠy in 𝓝 z, f y∉U→y=z:=by
 obtain ⟨μ, u⟩ := a.hasDefiningFunction
 obtain ⟨T, l, j⟩ := (a.transverse _ u).toImmersionAt.inj
 filter_upwards[l, a.smoothAt.continuousAt.eventually u.exterior_iff] with y r s w
 exact j r (mem_of_mem_nhds l) ((s.mp w).trans u.zero.symm)

variable {K : Set coordinatePlane}
lemma ThinDifference.pierce (a : ThinDifference U V R) (k : IsCompact K) (b : MapsTo f K V)
    (c : ContinuousOn f K) :
   ∃ᶠg in compactOpenNhds K f, (∀ z∈K,SmoothAt g z) ∧ MapsTo g K V ∧
     ∀ z ∈ K, g z ∉ U → g z ∈ R ∧ TransversePuncture U g z := by
   obtain ⟨A, l, m⟩ := a.exists_countable_parametrizations
   obtain ⟨n, ⟨B, r, s⟩, u⟩ := a.thinRemainder
   refine ((frequently_in_generalPosition k (l.union r) c).and_eventually
     (compactOpenNhds_open k Subset.rfl a.outerOpen b)).mono ?_
   rintro g ⟨t, i⟩
   refine ⟨t.smoothAt, i,?_⟩
   intro z y p
   have v : g z ∈ V\U := ⟨i y, p⟩
   have h : g z ∈ R := by
    by_contra e
    have d := u _ ⟨v, e⟩
    obtain ⟨q, w, x, j, g, e₁⟩ := s _ ⟨v, e⟩
    have lt := lt_of_le_of_lt (add_le_add (localDim_coordinatePlane z).le g) d
    exact lt.not_ge (t.transverseFamily z y (by simp) q (.inr w) x j lt.le e₁.symm).size_le
   obtain ⟨q, d, j⟩ := m _ v h
   exact ⟨h, j.pierce (a.regularPart _ v h) (t.transverseFamily z y (by simp) q (.inl d))⟩

lemma finite_punctures (k : IsCompact K) (o : IsOpen U) (c : ContinuousOn f K)
  (z :∀ y ∈ K, f y ∉ U → TransversePuncture U f y) : {y| y ∈ K ∧ f y ∉ U}.Finite :=
 k.finite_of_locally_unique fun y l => by
   by_cases m : f y ∈ U
   · exact ((c y l).eventually (o.mem_nhds m)).mono fun _ w i => (i w).elim
   exact (z y l m).isolated.filter_mono nhdsWithin_le_nhds

lemma TransversePuncture.continuousInto (p:TransversePuncture U f z):∀ᶠr in 𝓝[>]0,ContinuousInto
    (f∘localSquareLoop z r) U:=by
   let B := {y|f y ∈ U ∧ SmoothAt f y}
   have W : B ∈ 𝓝[≠]z := eventually_punctured_iff.mpr ((p.isolated.and p.smoothAt.eventually).mono fun _ j k => ⟨not_not.mp (mt j.1 k), j.2⟩)
   exact (localSquareLoop_small W).mono fun _ h => h.comp (fun _ k => k.2.continuousAt.continuousWithinAt) fun _ i => i.1

end DifferentialTopology.Handles

end

end

end OAI
