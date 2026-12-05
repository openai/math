module

public import OAI.DifferentialTopology.DoublePoints

namespace OAI

@[expose] public section

/-! Transverse intersection of two maps. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {W X Y Z P : Type}
 [TopologicalSpace W] [SmoothRetract W] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace P] [SmoothRetract P]

structure TransverseAt (f : X → Z) (g : Y → Z) (x : X) (y : Y) : Prop where
 sameImage : f x = g y
 smoothLeft : SmoothAt f x
 smoothRight : SmoothAt g y
 spansTangent : ∀ w ∈ tangentSpace (f x),∃ u v, differential f x u - differential g y v = w

variable {f f': X → Z} {g g': Y → Z} {x : X} {y : Y}

lemma TransverseAt.transverseCoincidence_prod (a : TransverseAt f g x y) :
    TransverseCoincidence (fun u : X×Y => f u.1) (fun u : X×Y => g u.2) (x, y) := by
 refine ⟨a.sameImage, (SmoothAt.fst _).thenComp a.smoothLeft, (SmoothAt.snd _).thenComp a.smoothRight, fun w m =>?_⟩
 obtain ⟨u, v, t⟩ := a.spansTangent w m
 use (u, v)
 have h := a.smoothLeft; have i := a.smoothRight
 simp only [differentialProc]
 rw [a.smoothLeft.differential_project, a.smoothRight.differential_project]
 exact t

lemma TransverseCoincidence.transverse
    (a : TransverseCoincidence (fun u : X×Y => f u.1) (fun u => g u.2) (x, y)) :
    TransverseAt f g x y := by
 have h : SmoothAt f x := a.smoothLeft.left
 have i : SmoothAt g y := a.smoothRight.right
 refine ⟨a.sameImage, h, i, fun w m =>?_⟩
 obtain ⟨⟨u, v⟩, e⟩ := a.surjectiveDifference w m
 simp only [differentialProc] at e
 exact ⟨_, _, e⟩

lemma TransverseAt.swap (a : TransverseAt f g x y) : TransverseAt g f y x := by
 refine ⟨a.sameImage.symm, a.smoothRight, a.smoothLeft,?_⟩
 intro w m
 obtain ⟨u, v, t⟩ := a.spansTangent _ (neg_mem (a.sameImage.symm ▸ m))
 exact ⟨v, u, by rw [←neg_sub, t, neg_neg]⟩
lemma TransverseAt.size_le (a : TransverseAt f g x y) : localDim
    (f x) ≤ localDim x+localDim y := by rw [←localDim_split (x, y)]; exact a.transverseCoincidence_prod.size_le

lemma TransverseAt.join (a : TransverseAt f g x y) {p : Z → W} (h : SmoothAt p (f x))
    (k : SurjectiveDifferential p (f x)) :
    TransverseAt (p ∘ f) (p ∘ g) x y := TransverseCoincidence.transverse (a.transverseCoincidence_prod.join h k)

lemma TransverseAt.front {f : W → Z} {h : X → W} (a : TransverseAt f g (h x) y)
    (c : SmoothAt h x) (d : SurjectiveDifferential h x) :
    TransverseAt (f ∘ h) g x y := by
 refine ⟨a.sameImage, c.thenComp a.smoothLeft, a.smoothRight, fun w m =>?_⟩
 obtain ⟨u, v, t⟩ := a.spansTangent _ m
 obtain ⟨k, r⟩ := d _ (tangentSpace_eq.2 (tangentProjection_tangentProjection (h x) u))
 exact ⟨k, v, by rw [differential_apply_comp c a.smoothLeft, r, a.smoothLeft.differential_project, t]⟩

lemma TransverseAt.congr_firstJet (a : TransverseAt f g x y) (b : SmoothAt f' x)
    (h : f' x = f x) (i : differential f' x = differential f x) :
   TransverseAt f' g x y := by
 refine ⟨h.trans a.sameImage, b, a.smoothRight,?_⟩; rw [h, i]; exact a.spansTangent

lemma TransverseAt.congrNear (a:TransverseAt f g x y)(u:f'=ᶠ[𝓝 x] f)(v:g'=ᶠ[𝓝 y] g):
    TransverseAt f' g' x y :=
 ((a.congr_firstJet (a.smoothLeft.congrOfEqOnNhd u) u.eq_of_nhds (differential_congrNear u)).swap.congr_firstJet (a.smoothRight.congrOfEqOnNhd v) v.eq_of_nhds (differential_congrNear v)).swap

lemma transverseAt_localDiffeoAt (a : TransverseAt f g x y)
    (n : localDim x + localDim y = localDim (f x))
    {p : X×Y → Z} (b : SmoothAt p (x, y))
    (u:(fun x=>p (x,y))=ᶠ[𝓝 x] f)
    (v:(fun y=>p (x,y))=ᶠ[𝓝 y] g):
    LocalDiffeoAt p (x, y) := by
 have e : p (x, y) = f x := u.eq_of_nhds
 have d : SurjectiveDifferential p (x, y) := by
    unfold SurjectiveDifferential; rw [e]; intro w m; obtain ⟨q, r, t⟩ := a.spansTangent w m
    exact ⟨(q,-r), by rw[differential_apply_sum b, differential_congrNear u, differential_congrNear v, map_neg,←sub_eq_add_neg, t]⟩
 exact ⟨⟨b, (injective_iff_surjective_of_dim_eq b (by rw[localDim_split, e]; exact n)).2 d⟩, d⟩

lemma TransverseAt.exists_product_chart (a : TransverseAt f g x y)
    (n : localDim x + localDim y ≤ localDim (f x)) :
    ∃ p : X×Y → Z, LocalDiffeoAt p (x, y) ∧ (∀ t, p (t, y) = f t) ∧ (∀ t, p (x, t) = g t) := by
 have : Nonempty Z := ⟨f x⟩
 let w (q : X×Y) := embed (f q.1)+ embed (g q.2) - embed (f x)
 let p := retract (X := Z) ∘ w
 have j : SmoothAt p (x, y) := by
    have h := a.smoothLeft
    have i := a.smoothRight
    exact (show SmoothAt w (x, y) from by unfold w; fun_prop).thenComp (by simp [w,←a.sameImage]; exact SmoothAt.smooth_retract _)
 have u (t) : p (t, y) = f t := by simp[p, w, a.sameImage]
 have v (t) : p (x, t) = g t := by simp[p, w]
 exact ⟨p, transverseAt_localDiffeoAt a (le_antisymm n a.size_le) j (Eventually.of_forall u) (Eventually.of_forall v), u, v⟩

lemma TransverseAt.sep (a : TransverseAt f g x y) (n : localDim x+localDim y ≤ localDim (f x)) :
   ∀ᶠp:X×Y in 𝓝 (x,y), f p.1=g p.2→p=(x,y):=by
 obtain ⟨q, i, u, v⟩ := a.exists_product_chart n
 obtain ⟨l, k⟩ := i.toImmersionAt.exists_leftInverseGerm
 filter_upwards [
   (continuousAt_fst.prodMk continuousAt_const).eventually k.leftInverseNear,
   (continuousAt_const.prodMk continuousAt_snd).eventually k.leftInverseNear]
   with p j t h
 have J : l (f p.1) = (p.1, y) := by rw[←u]; exact j
 have K : l (g p.2) = (x, p.2) := by rw[←v]; exact t
 rw [h, K] at J
 have h := Prod.mk.inj J; exact Prod.ext h.1.symm h.2

lemma LocalDiffeoAt.axes {p : X×Y → Z} (a : LocalDiffeoAt p (x, y)) :
   TransverseAt (fun u => p (u, y)) (fun v => p (x, v)) x y := by
 refine ⟨rfl, a.smoothAt.left, a.smoothAt.right, fun w m =>?_⟩
 obtain ⟨⟨u, v⟩, e⟩ := a.surjectiveDifferential w m
 rw [differential_apply_sum a.smoothAt] at e
 exact ⟨u,-v, by rw[map_neg, sub_neg_eq_add, e]⟩

lemma transverseAt_axes {p : X×Y → Z} (a : LocalDiffeoAt p (x, y))
    (u:f=ᶠ[𝓝 x] (fun t=>p (t,y)))(v:g=ᶠ[𝓝 y] (fun t=>p (x,t))):
    TransverseAt f g x y := a.axes.congrNear u v

lemma TransverseAt.surjective_normal_projection {p : Z → W} (a : TransverseAt f g x y)
    (b:SmoothAt p (f x))(c:SurjectiveDifferential p (f x))(d:(p∘g)=ᶠ[𝓝 y] (fun _=>p (g y))):
    SurjectiveDifferential (p ∘ f) x := by
 intro w m
 obtain ⟨u, v, t⟩ := (a.join b c).spansTangent _ m
 rw [differential_congrNear d, differential_apply_const, sub_zero] at t
 exact ⟨u, t⟩

lemma _root_.OAI.DifferentialTopology.finite_of_locally_unique {X : Type}[TopologicalSpace X] {K : Set X}
    (k : IsCompact K)
    {p:X→Prop}(a:∀x∈K,∀ᶠw in 𝓝[K] x, p w→w=x):{x∈K|p x}.Finite:=by
 refine k.induction_on (p:=fun L=>{x∈L|p x}.Finite) (by simp) (fun _ _ h => fun d=> d.subset
    (fun _ m => ⟨h m.1, m.2⟩)) (fun s t b c => (b.union c).subset (by rintro x; simp only [mem_ofPred_eq, mem_union]; tauto)) ?_
 intro x m; exact ⟨_, a x m, (finite_singleton x).subset (fun _ h => h.1 h.2)⟩

lemma transverseAt_finite {K : Set X} {L : Set Y} (k : IsCompact K) (l : IsCompact L)
    (b:∀x∈K,SmoothAt f x)(c:∀y∈L,SmoothAt g y)
    (a:∀x∈K,∀y∈L,f x=g y→localDim x+localDim y ≤ localDim (f x)∧TransverseAt f g x y):
    {p ∈ K ×ˢ L|f p.1 = g p.2}.Finite := by
 refine finite_of_locally_unique (k.prod l) ?_
 rintro ⟨x, y⟩ ⟨m, n⟩; apply Eventually.filter_mono nhdsWithin_le_nhds
 by_cases e : f x = g y
 · exact (a _ m _ n e).2.sep (a _ m _ n e).1
 filter_upwards[(((b x m).continuousAt.comp continuousAt_fst).ne_iff_eventually_ne
    ((c y n).continuousAt.comp continuousAt_snd)).mp e] using fun _ d z => (d z).elim
lemma transverseAt_self_finite {K : Set X} (k : IsCompact K)
    (b :∀ x ∈ K, ImmersionAt f x)
    (a :∀ x ∈ K,∀ y ∈ K, x ≠ y → f x = f y → localDim x+localDim y ≤ localDim (f x) ∧ TransverseAt f f x y) :
    {p ∈ K ×ˢ K|p.1 ≠ p.2 ∧ f p.1 = f p.2}.Finite := by
 refine finite_of_locally_unique (k.prod k) ?_
 rintro ⟨x, y⟩ ⟨m, n⟩; apply Eventually.filter_mono nhdsWithin_le_nhds
 by_cases e : x = y
 · subst y
   obtain ⟨U, v, t⟩ := (b x m).inj
   filter_upwards[continuousAt_fst.preimage_mem_nhds v, continuousAt_snd.preimage_mem_nhds v]
     using fun _ j d w => (w.1 (t j d w.2)).elim
 by_cases h : f x = f y
 · have t := a _ m _ n e h
   exact (t.2.sep t.1).mono fun _ d w => d w.2
 filter_upwards[(((b x m).smoothAt.continuousAt.comp continuousAt_fst).ne_iff_eventually_ne
    ((b y n).smoothAt.continuousAt.comp continuousAt_snd)).mp h] using fun _ d z => (d z.2).elim
end DifferentialTopology

end

end

end OAI

namespace IsCompact

export OAI.DifferentialTopology (finite_of_locally_unique)

end IsCompact
