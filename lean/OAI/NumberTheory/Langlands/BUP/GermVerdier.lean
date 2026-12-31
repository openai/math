module

public import OAI.NumberTheory.Langlands.BUP.UltraDef
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.Fractions.DGFractions
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
# Germ bridge for bounded ultraproducts

Supplemental. The BUP model uses direct quotient (negligible by mass)
without first going to the categorical ultraproduct on germs. We can also
present the quotient out of germs, via descent. Here the
argument keeping the ambient germ category abstract. Relative to a valid
BUP in which a.e.-zero on bulk implies negligible, we'll need:

* surjectivity on closed arrows (to lift cones and roofs);
* detection of a.e. zero objects.

We view the germ passage (on bulk objects) itself as a Verdier quotient:
surjective on cycles and objects already suffices (using the DG theory
on roofs).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open Filter DG CategoryTheory Limits

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} (K : BUP U C)
    {G : DGCat.{0}} (p : Strict (DGCat.pi C) G)

/-- Fresh object type recording a bounded family. -/
public structure GermObj where
  x : K.pre.Obj

/-- The full subcategory on germs of bounded families, indexed by
the bounded families themselves. -/
@[expose] public def germFull : DGCat.{0} :=
  G.reindex (fun o : K.GermObj => p.obj o.x.1)

/-- Projection. -/
@[expose] public def germProj : Strict K.pre (K.germFull p) where
  obj x := ⟨x⟩
  map := p.map
  map_id _ := p.map_id _
  map_comp g f := p.map_comp g f

@[expose] public def germKer (o : (K.germFull p).Obj) : Prop := K.kernel o.x

variable [∀ i, Stable (C i)]


/-- The desired bridge. -/
public structure ViaGerms : Prop where
  stable : Stable (K.germFull p)
  quotient : ∃ q : Enh (K.germFull p) K.cat, IsVerdier (K.germKer p) q ∧
    Nonempty (q.comp (K.germProj p).enh ≅ K.q)

section

variable {A B M : DGCat.{0}} (P : Strict A B)
   (surj : Function.Surjective P.obj)
   (cycles : ∀ X Y, Function.Surjective (@Strict.zmap _ _ P X Y))

include surj cycles in
private theorem stable [Stable A] : Stable B where
  zero := by
    obtain ⟨x,e⟩ := Stable.zero (C := A)
    exact ⟨P.obj x, by rw [← P.map_id,e,map_zero]⟩
  cone {x y} f := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨f,rfl⟩ := cycles x y f
    exact ⟨P.cone (A.cone f)⟩
  shift x n := by
    obtain ⟨x,rfl⟩ := surj x
    let s := A.shift x n
    exact ⟨{
      obj := P.obj s.obj
      to_ := P.map s.to_
      from_ := P.map s.from_
      to_deg := P.map.deg s.to_deg
      from_deg := P.map.deg s.from_deg
      d_to := by rw [P.map.d, s.d_to, map_zero]
      left_inv := by rw [← P.map_comp, s.left_inv, P.map_id]
      right_inv := by rw [← P.map_comp, s.right_inv, P.map_id]
    }⟩

variable [RoofLaw] [Stable A] [Stable B] [Stable M]

include surj cycles in
private theorem verdier : IsVerdier (fun x => IsZero (P.obj x)) P.enh := by
  have h : HasRoofs P.enh.h := by
    rw [P.enh_h]
    intro x y f
    obtain ⟨f,rfl⟩ := B.π_surjective f
    obtain ⟨f,rfl⟩ := cycles x y f
    refine ⟨x, 𝟙 _, A.π f, ?_, ?_⟩
    · rw [P.h.map_id]
      infer_instance
    · rw [P.h.map_id, Category.id_comp, P.h_map_π]
  apply Fractions.isVerdier
  apply HasRoofs.fractions (A := A.triCat) (B := B.triCat) h P.enh.exact (fun _ => .rfl)
  constructor
  intro x
  obtain ⟨x,rfl⟩ := surj x
  exact ⟨x, ⟨Iso.refl _⟩⟩

include surj cycles in
private theorem fact {neg : B.Obj → Prop}
    {F : Enh A M} (v : IsVerdier (fun x => neg (P.obj x)) F)
    (kill : ∀ x, IsZero (P.obj x) → neg (P.obj x)) :
    ∃ Q : Enh B M, IsVerdier neg Q ∧ Nonempty (Q.comp P.enh ≅ F) := by
  obtain ⟨Q, ⟨e⟩⟩ := (verdier P surj cycles).desc F
    (fun x z => v.isZero_iff.mpr (kill x z))
  refine ⟨Q, ?_, ⟨e⟩⟩
  have i : P.h ⋙ Q.h ≅ F.h := by
    rw [← P.enh_h, ← Q.comp_h]
    exact underlyingIso e
  have h : HasRoofs Q.h := by
    intro x y f
    change Function.Surjective P.h.obj at surj
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    change (P.h ⋙ Q.h).obj x ⟶ (P.h ⋙ Q.h).obj y at f
    obtain ⟨z,s,g,a,b⟩ := v.roof (i.inv.app x ≫ f ≫ i.hom.app y)
    refine ⟨P.h.obj z, P.h.map s, P.h.map g, ?_, ?_⟩
    · have w : (P.h ⋙ Q.h).map s = i.hom.app z ≫ F.h.map s ≫ i.inv.app x := by
        rw [i.inv.naturality, Iso.hom_inv_id_app_assoc]
      change IsIso ((P.h ⋙ Q.h).map s)
      rw [w]
      infer_instance
    · change (P.h ⋙ Q.h).map s ≫ f = (P.h ⋙ Q.h).map g
      rw [← cancel_epi (i.inv.app z), ← cancel_mono (i.hom.app y)]
      simpa only [i.inv.naturality_assoc, Category.assoc, i.hom.naturality, Iso.inv_hom_id_app_assoc] using b
  apply Fractions.isVerdier
  apply HasRoofs.fractions (A := B.triCat) (B := M.triCat) h Q.exact
  · intro x
    obtain ⟨x,rfl⟩ := surj x
    rw [← v.isZero_iff]
    exact ⟨fun z => z.of_iso (i.app x).symm, fun z => z.of_iso (i.app x)⟩
  · constructor
    intro x
    obtain ⟨y, ⟨j⟩⟩ := v.essSurj.mem_essImage x
    exact ⟨P.obj y, ⟨i.app y ≪≫ j⟩⟩

end

/-- Quotient after germs. -/
public theorem viaGerms [RoofLaw] (v : K.Valid)
    (neg : ∀ x : K.pre.Obj, (∀ᶠ i in U.f, IsZero (x.1 i)) → K.kernel x)
    (cycles : ∀ x y, Function.Surjective (@Strict.zmap _ _ p x y))
    (detect : ∀ x, IsZero (p.obj x) → ∀ᶠ i in U.f, IsZero (x i)) :
    K.ViaGerms p := by
  have := v.pre_stable
  have s : Function.Surjective (K.germProj p).obj := fun o => ⟨o.x, rfl⟩
  have c : ∀ x y, Function.Surjective (@Strict.zmap _ _ (K.germProj p) x y) :=
    fun x y => cycles x.1 y.1
  have := stable _ s c
  refine ⟨this, fact _ s c v.verdier ?_⟩
  intro x z
  apply neg x
  apply detect
  let j : Strict (K.germFull p) G := G.reindexι _
  exact j.h.map_isZero z

end OAI.NumberTheory.Langlands.BUP
