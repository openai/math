import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison
import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions

/-!
Extend representability and bijectivity of natural maps on morphisms from generators to their
perfect closure.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

variable {S T : Morita.BundledCategory}

section
variable {a b c : S}

private lemma opposite_comp {x : S.cohomology a b} {y : S.cohomology b c}
    (hx : Morita.Homogeneous 0 x) (hy : Morita.Homogeneous 0 y) :
    Morita.opposite S.underlying x ⋄ Morita.opposite S.underlying y = Morita.opposite S.underlying
      (y ⋄ x) :=
  ((S.underlying.compPair a b c).braided_H hy hx).trans (by rw [koszulSign_zero, one_smul]; rfl)

lemma iso_op (e : S.Isomorphic a b) : S.op.Isomorphic a b :=
  let h := e.some
  ⟨⟨_, (Morita.opposite S.underlying).map_degree h.inv_degree, _,
        (Morita.opposite S.underlying).map_degree h.degree,
    by rw [opposite_comp h.inv_degree h.degree,h.inverse_laws.1]; rfl,
    by rw [opposite_comp h.degree h.inv_degree,h.inverse_laws.2]; rfl⟩⟩

open OAI.CategoryTheory.DGCat

private lemma iso_of_op (e : S.op.Isomorphic a b) : S.Isomorphic a b :=
  ⟨(iso_op e).some.map (Morita.toQuasiFunctor (show S.op.op ⥤₀ S from fromDoubleOpposite
          (A := S.underlying.toCategory)))⟩

private lemma generated_op {P : S → Prop} (h : S.BuiltFrom P a) : S.op.BuiltFrom P a :=
  fun M k => h.left (M.transpose.resL (show S ⥤₀ S.op.op from toDoubleOpposite)) () k

private lemma represented_image_op (d : S.IsComplete) (v : S.op ⥤₀ T)
    (ff : (Morita.toQuasiFunctor v).FullyFaithful) (y : T) (h : T.BuiltFrom (Set.range v.obj) y) :
    ∃ x, T.Isomorphic y (v.obj x) := by
  let w : S ⥤₀ T.op := DGFunctor.comp (DGFunctor.op v) toDoubleOpposite
  have ff' : (Morita.toQuasiFunctor w).FullyFaithful := by
    intro i j
    have g := ff j i
    rw [funext (Morita.toQuasiFunctor_cohomology v j i)] at g
    rw [funext (Morita.toQuasiFunctor_cohomology w i j)]
    exact g
  obtain ⟨x, e⟩ := d.essential (F := StrictFunctor.toQuasiFunctor w) ff' (generated_op h)
  exact ⟨x, iso_of_op e⟩

attribute [local irreducible] Morita.Bimodule.realize

lemma represented_op_of_generated {P : T → Prop} {y}
    (d : S.IsComplete) (bld : T.BuiltFrom P y) (M : Morita.Bimodule T.underlying S.op.underlying)
    (h : ∀ i, P i → M.Represented i) : M.Represented y := by
  let r := M.realize
  have h : r.target.BuiltFrom (Set.range r.targetInclusion.obj) (r.sourceInclusion.obj y) := by
    refine bld.strictFunctor r.sourceInclusion fun i p => ?_
    obtain ⟨x, e⟩ := h i p
    exact (BuiltFrom.of (P := Set.range r.targetInclusion.obj) ⟨x, rfl⟩).isomorphic
      ((r.repr_iff i x).mp e)
  obtain ⟨x, e⟩ := represented_image_op d r.targetInclusion r.fullyFaithful _ h
  exact ⟨x, (r.repr_iff y x).mpr e.symm⟩

end

section
variable {M : Morita.Bimodule T.underlying S.underlying} {x : T} {y z : S}

private lemma represented_transfer {t : M.cohomology x y} (h : Morita.Bimodule.RepresentsRow t)
    (e : S.Iso y z) :
    Morita.Bimodule.RepresentsRow (t ◁ e.inv) := by
  refine ⟨zero_add (0 : Degree) ▸ h.gr.rightAction e.inv_degree, fun w => ?_⟩
  simp only [Morita.rightAction_assoc]
  exact (h.bij w).comp (e.symm.post_bijective w)

private lemma postcomp_bijective (M : Morita.Bimodule T.underlying S.underlying) (x : T)
    (e : S.Iso y z) :
    Bijective (fun t : M.cohomology x z => t ◁ e.val) :=
  bijective_iff_has_inverse.mpr
    ⟨fun t => t ◁ e.inv,
      fun _ => (Morita.rightAction_assoc ..).trans
        (by rw [e.inverse_laws.1, Morita.rightAction_one]),
      fun _ => (Morita.rightAction_assoc ..).trans (by rw [e.inverse_laws.2,Morita.rightAction_one])⟩

lemma represented_of_generators {I : Type*} (L : I → S)
    (dense : ∀ z, ∃ i, S.Isomorphic z (L i)) :
    M.Represented x ↔
      ∃ i, ∃ t : M.cohomology x (L i), Morita.Homogeneous 0 t ∧
        ∀ j, Bijective (fun f : S.cohomology (L j) (L i) => t ◁ f) := by
  constructor
  · rintro ⟨y, t, h⟩
    obtain ⟨i, ⟨e⟩⟩ := dense y
    exact ⟨i, _, (represented_transfer h e).gr, fun _ => (represented_transfer h e).bij _⟩
  · rintro ⟨i, t, g, h⟩
    refine ⟨_, t, g, fun y => ?_⟩
    obtain ⟨j, ⟨e⟩⟩ := dense y
    rw [← Bijective.of_comp_iff _ (e.pre_bijective (L i))]
    simp only [comp_def, ← Morita.rightAction_assoc]
    exact (postcomp_bijective M x e).comp (h j)

end

section Split
variable {V : Morita.BundledCategory} {p : V × S → T}
  (F : Morita.QuasiFunctor (V.underlying ⊠ S.underlying) T.underlying p)
variable {x : V} {y z : S} {o : T}

abbrev splitKernel (o : T) := F.bimodule.split o

def splitHom (o : T) (x : V) (y : S) :
    Morita.CohomologyMap (T.homComplex o (p (x, y))) ((splitKernel F o).c x y) :=
  F.column (x, y) o

lemma splitHom_bijective (o : T) (x : V) (y : S) : Bijective (splitHom F o x y) :=
  F.universal (x, y) o

lemma splitHom_right {u : T.cohomology o (p (x, y))} (g : Morita.Homogeneous 0 u)
    (f : S.cohomology y z) :
    splitHom F o x z (F.mapCohomology₂ (V.one x) f ⋄ u) = splitHom F o x y u ◁ Morita.opposite
      S.underlying f := by
  induction f using (S.homComplex y z).coh.cx.toGrading.induction with
  | A a b i j => unfold Morita.QuasiFunctor.mapCohomology₂ at *; simp only [map_add,LinearMap.add_apply,i,j]
  | H _ _ h =>
    rw [Morita.Bimodule.split_rightAction F.bimodule o h ((splitHom F o x y).map_degree g),
        koszulSign_zero, one_smul]
    change F.mark (x, z) ◁ (F.mapCohomology (Morita.crossProduct _ _) ⋄ u) = _ ▷ (F.mark (x, y) ◁ u)
    rw [← Morita.rightAction_assoc, F.lift_mark, Morita.actions_commute]

end Split

private lemma five_lemma {X Y Z X' Y' Z' : Cochain}
    {f : Morita.Cohomology X → Morita.Cohomology Y} {g : Morita.Cohomology Y → Morita.Cohomology Z}
      {h : Morita.Cohomology Z → Morita.Cohomology X}
    {f' : Morita.Cohomology X' → Morita.Cohomology Y'} {g' : Morita.Cohomology Y' →
        Morita.Cohomology Z'} {h' : Morita.Cohomology Z' → Morita.Cohomology X'}
    {r s t : Degree}
    (d : Morita.GradedExactTriangle r s t f g h) (e : Morita.GradedExactTriangle r s t f' g' h')
    (p : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology X')
      (q : Morita.Cohomology Y →ₗ[ℂ] Morita.Cohomology Y')
      (m : Morita.Cohomology Z →ₗ[ℂ] Morita.Cohomology Z')
    (F : ∀ x, q (f x) = f' (p x))
    (G : ∀ y, m (g y) = g' (q y))
    (K : ∀ z, p (h z) = h' (m z))
    (P : Bijective p) (Q : Bijective q) : Bijective m := by
  obtain ⟨h', rfl⟩ := e.hf.linear
  constructor
  · refine (injective_iff_map_eq_zero m).mpr fun z b => ?_
    obtain ⟨y, rfl⟩ := d.gh.lift (y := z) (P.1 (by rw [K, b, map_zero, map_zero]))
    rw [G] at b
    obtain ⟨x', j⟩ := e.fg.lift b
    obtain ⟨x, rfl⟩ := P.2 x'
    obtain rfl := Q.1 ((F x).trans j)
    exact d.fg.comp _
  · intro z'
    obtain ⟨x, u⟩ := P.2 (h' z')
    obtain ⟨z, rfl⟩ := d.hf.lift (y := x) (Q.1 (by rw [F, u, e.hf.comp, map_zero]))
    rw [K] at u
    obtain ⟨y', j⟩ := e.gh.lift (y := z' - m z) (by rw [map_sub, u, sub_self])
    obtain ⟨y, rfl⟩ := Q.2 y'
    exact ⟨g y + z, by rw [map_add, G, j, sub_add_cancel]⟩

variable (F : S ⥤ₕ T) (o : T) (x : S)

private lemma bijective_of_generated
    (p : ∀ y : S, T.cohomology (F.obj y) o →ₗ[ℂ] S.cohomology y x)
    (n : ∀ {y z : S} (f : S.cohomology y z) u, p y (u ⋄ F.mapCohomology f) = p z u ⋄ f)
    (P : S → Prop)
    (t : ∀ y, P y → Bijective (p y))
    {y} (b : S.Thick P y) : Bijective (p y) := by
  have split {y z : S} {i : S.cohomology y z} {r : S.cohomology z y}
      (e : r ⋄ i = S.underlying.one y)
      (h : Bijective (p z)) : Bijective (p y) := by
    constructor
    · intro u v eq
      have g : u ⋄ F.mapCohomology r = v ⋄ F.mapCohomology r := h.1 (by rw [n, n, eq])
      have k := congrArg (· ⋄ F.mapCohomology i) g
      beta_reduce at k
      rwa [Morita.cohomComp_assoc, Morita.cohomComp_assoc, ← F.underlying.mapCohomology_mul, e,
          F.underlying.mapCohomology_one, Morita.cohomComp_id, Morita.cohomComp_id] at k
    · intro u
      obtain ⟨v, hv⟩ := h.2 (u ⋄ r)
      exact ⟨v ⋄ F.mapCohomology i, by rw [n, hv, Morita.cohomComp_assoc, e, Morita.cohomComp_id]⟩
  induction b with
  | of h => exact t _ h
  | shift c _ ih => exact split c.cancel.1 ih
  | retract r _ ih => exact split r.id ih
  | zero h =>
    have k := F.zero h
    unfold one at h k
    constructor
    · intro u v _
      rw [← Morita.cohomComp_id u, ← Morita.cohomComp_id v, k, map_zero, map_zero]
    · intro u
      exact ⟨0, by rw [map_zero, ← Morita.cohomComp_id u, h, map_zero]⟩
  | cone e _ _ ih jh =>
    obtain ⟨a, b, c, k⟩ := e.perfectTriangle
    exact five_lemma ((k.map F).pre o) (k.pre x)
      (p _) (p _) (p _) (n a) (n c) (n b) jh ih

lemma bijective_of_generators {I K : Type*} (L : I → S) (a : K → I)
    (d : S.IsComplete) (g : S.Generates (fun k => L (a k)))
    (dense : ∀ y, ∃ i, S.Isomorphic y (L i))
    (p : ∀ i, T.cohomology (F.obj (L i)) o →ₗ[ℂ] S.cohomology (L i) x)
    (n : ∀ {i j} (f : S.cohomology (L i) (L j)) u, p i (u ⋄ F.mapCohomology f) = p j u ⋄ f)
    (t : ∀ k, Bijective (p (a k))) (i : I) : Bijective (p i) := by
  choose b e using dense
  let s y := (e y).some
  let q (y : S) : T.cohomology (F.obj y) o →ₗ[ℂ] S.cohomology y x :=
    (S.underlying.mul.flip (s y).val).comp
      ((p (b y)).comp (T.underlying.mul.flip (F.mapCohomology (s y).inv)))
  have defq y u :
      q y u = p (b y) (u ⋄ F.mapCohomology (s y).inv) ⋄ (s y).val := rfl
  have fromL (j : I) (y : S) (f : S.cohomology y (L j)) u :
      q y (u ⋄ F.mapCohomology f) = p j u ⋄ f := by
    rw [defq, Morita.cohomComp_assoc, ← F.underlying.mapCohomology_mul, n, Morita.cohomComp_assoc,
        Morita.cohomComp_assoc, (s y).inverse_laws.2, Morita.cohomComp_id]
  have nat {y z : S} (f : S.cohomology y z) u :
      q y (u ⋄ F.mapCohomology f) = q z u ⋄ f := by
    rw [defq z, Morita.cohomComp_assoc, ← fromL, Morita.cohomComp_assoc,
        ← F.underlying.mapCohomology_mul, ← Morita.cohomComp_assoc, (s z).inverse_laws.2,
        Morita.id_cohomComp]
  have same (j : I) : q (L j) = p j := by
    ext u
    have k := fromL j _ (S.underlying.one (L j)) u
    rwa [F.underlying.mapCohomology_one, Morita.cohomComp_id, Morita.cohomComp_id] at k
  rw [← same]
  refine bijective_of_generated F o x q nat _ ?_ (g.thick d (L i))
  rintro _ ⟨k, rfl⟩
  rw [same]
  exact t k

end Sweep.Stack

end

end OAI.Geometry.ExoticSphere
