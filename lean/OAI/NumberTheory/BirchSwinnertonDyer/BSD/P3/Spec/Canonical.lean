module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity.Tests

/-!
# Rigidity on represented spells

Final step. Transfer actual comparison through formal interior
representations, by their lifting criteria.

Note: here avoiding the general Ind category theory in SharedCat:
we're working with an *arbitrary* abelian structure supplied on IP
and don't want chosen zeros to conflict.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Spec.Rigidity
open BSDSpec SAC Laurent Chronicle
open _root_.CategoryTheory CategoryTheory Limits

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}
    {R : Rig P w I} {W : World S} {A B : Chronicle R W}
    {a b : Shape I} {t : Set W.V} {d e : Chart w I} {r : ℝ}

section Spans

variable {X Y Z : P.IP}

lemma probe_ext {f g : X ⟶ Y}
    (h : ∀ Z (x : Ind.yoneda.obj Z ⟶ X), x ≫ f = x ≫ g) : f = g := by
  rw [← cancel_epi (Ind.colimitPresentationCompYoneda X).hom]
  apply colimit.hom_ext
  intro j
  rw [← Category.assoc, ← Category.assoc]
  exact h _ _

lemma probe_lift (f : X ⟶ Z) [Mono f] (p : Y ⟶ Z)
    (h : ∀ C (x : Ind.yoneda.obj C ⟶ Y), lifts f (x ≫ p)) : lifts f p := by
  have eq : p ≫ cokernel.π f = 0 := by
    apply probe_ext
    intro C x
    obtain ⟨u,hu⟩ := h C x
    rw [comp_zero, ← Category.assoc, ← hu, Category.assoc,
      cokernel.condition, comp_zero]
  exact ⟨Abelian.monoLift f p eq, by simp⟩

variable {X' Y' X'' Y'' : P.IP} {s : Span X Y} {s' : Span X' Y'} {s'' : Span X'' Y''}
    {f : X ⟶ X'} {g : Y ⟶ Y'}

attribute [local instance] Span.mono Span.epi

lemma induced_eq {g' : Y ⟶ Y'}
    (h : s.induces s' f g) (k : s.induces s' f g') : g = g' := by
  obtain ⟨u,hu,pu⟩ := h
  obtain ⟨z,hz,pz⟩ := k
  have eq := (cancel_mono s'.inc).mp (hu.symm.trans hz)
  rw [← cancel_epi s.proj, pu, pz, eq]

lemma induced_id (s : Span X Y) : s.induces s (𝟙 _) (𝟙 _) :=
  ⟨𝟙 _, by simp, by simp⟩

lemma induced_comp {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}
    (h : s.induces s' f g) (k : s'.induces s'' f' g') :
    s.induces s'' (f ≫ f') (g ≫ g') := by
  obtain ⟨u,hu,pu⟩ := h
  obtain ⟨z,hz,pz⟩ := k
  refine ⟨u ≫ z, ?_, ?_⟩
  · rw [← Category.assoc, hu, Category.assoc, Category.assoc, hz]
  · rw [← Category.assoc, pu, Category.assoc, Category.assoc, pz]

lemma induce (s : Span X Y) (s' : Span X' Y') (f : X ⟶ X')
    (parts : ∀ C (x : Ind.yoneda.obj C ⟶ X), lifts s.inc x → lifts s'.inc (x ≫ f))
    (desc : ∀ Z (x : Z ⟶ s.part) (x' : Z ⟶ s'.part),
      x ≫ s.inc ≫ f = x' ≫ s'.inc → x ≫ s.proj = 0 → x' ≫ s'.proj = 0) :
    ∃ g, s.induces s' f g := by
  obtain ⟨u,hu⟩ := probe_lift s'.inc (s.inc ≫ f) (by
    intro C x
    rw [← Category.assoc]
    exact parts C _ ⟨x,rfl⟩)
  have ker : kernel.ι s.proj ≫ u ≫ s'.proj = 0 := by
    rw [← Category.assoc]
    exact desc _ _ _ (by rw [← hu, Category.assoc]) (kernel.condition _)
  exact ⟨Abelian.epiDesc s.proj _ ker,u,hu.symm,by simp⟩

end Spans

variable {H K : Spell P W I (R.W d)} {f : Maps A B}

lemma transfer_depth (hf : Compares f) (v d a U k)
    {Z} (x : Z ⟶ P.inside.obj (A.L v d a U))
    (hx : lifts (P.inside.map (A.depth v d a U k).arrow) x) :
    lifts (P.inside.map (B.depth v d a U k).arrow)
      (x ≫ P.inside.map (f (.laur v) d a U)) := by
  let g := f (.laur v) d a U
  let X := A.depth v d a U k
  let Y := B.depth v d a U k
  have le : X ≤ Y.pull g := ge_of_eq (hf.depth ..)
  have eq : (X.arrow ≫ g) ≫ cokernel.π Y.arrow = 0 := by
    rw [Category.assoc]
    exact Subobject.push_le_iff.mp (Subobject.push_le_iff_le_pull.mpr le)
  obtain ⟨z,rfl⟩ := hx
  change lifts (P.inside.map Y.arrow) ((z ≫ P.inside.map X.arrow) ≫ P.inside.map g)
  refine ⟨z ≫ P.inside.map (Abelian.monoLift Y.arrow _ eq), ?_⟩
  rw [Category.assoc, Category.assoc, ← P.inside.map_comp, ← P.inside.map_comp]
  simp

lemma induce_component (hf : Compares f)
    (h : A.Represents d H) (k : B.Represents d K) (m a U) :
    ∃ g, (h.span m a U).induces (k.span m a U)
      (P.inside.map (f m d a.val U)) g := by
  cases m with
  | glob =>
    apply induce
    · intro C x hx
      apply ((k.meromorphic a U).2 _).mpr
      intro v
      obtain ⟨l,hl⟩ := ((h.meromorphic a U).2 x).mp hx v
      have eq : f .glob d a.val U ≫ B.expand v d a.val U =
          A.expand v d a.val U ≫ f (.laur v) d a.val U := hf.move ..
      refine ⟨l,?_⟩
      rw [Category.assoc, ← P.inside.map_comp, eq, P.inside.map_comp, ← Category.assoc]
      exact transfer_depth hf v d a.val U l _ hl
    · intro Z x y sq hx
      have := (h.meromorphic a U).1
      have := (k.span .glob a U).mono
      have x0 : x = 0 := by
        rw [← cancel_mono (h.span .glob a U).proj, zero_comp, hx]
      have y0 : y = 0 := by
        rw [← cancel_mono (k.span .glob a U).inc, ← sq, x0, zero_comp, zero_comp]
      rw [y0, zero_comp]
  | laur v =>
    apply induce
    · intro C x hx
      obtain ⟨l,hl⟩ := ((h.laurent v a U).1 x).mp hx
      exact ((k.laurent v a U).1 _).mpr
        ⟨l,transfer_depth hf v d a.val U l x hl⟩
    · intro Z x y sq hx
      apply ((k.laurent v a U).2 y).mpr
      intro l
      rw [← sq, ← Category.assoc]
      exact transfer_depth hf v d a.val U l _ (((h.laurent v a U).2 x).mp hx l)

lemma induces (hf : Compares f) (h : A.Represents d H) (k : B.Represents d K) :
    ∃! g, Induces f h k g := by
  choose g hg using induce_component hf h k
  refine ⟨g,hg,fun g' hg' => ?_⟩
  funext m a U
  exact induced_eq (hg' m a U) (hg m a U)

variable (ha : A.Rules) (hb : B.Rules) {h : A.Represents d H} {k : B.Represents d K}
    {g : Spell.Maps H K}

include ha hb in
lemma formal_inv {f' : Maps B A} (hf : Compares f) (hf' : Compares f')
    {g' : Spell.Maps K H} (hg : Induces f h k g) (hg' : Induces f' k h g') (m a U) :
    g m a U ≫ g' m a U = 𝟙 _ := by
  apply induced_eq (induced_comp (hg m a U) (hg' m a U))
  rw [← P.inside.map_comp, both_unique ha hb f hf, both_unique hb ha f' hf',
      both_inv, P.inside.map_id]
  exact induced_id _

include ha hb in
lemma formal (hf : Compares f) (hg : Induces f h k g) :
    Spell.Compares g where
  iso m a U := by
    have hf' := compares hb ha
    obtain ⟨g',hg',_⟩ := induces hf' k h
    exact ⟨g' m a U,formal_inv ha hb hf hf' hg hg' m a U,
      formal_inv hb ha hf' hf hg' hg m a U⟩
  move {m n a b} i l U := by
    apply induced_eq (induced_comp (hg m a U) (k.move a b i l U))
    rw [← P.inside.map_comp, hf.move, P.inside.map_comp]
    exact induced_comp (h.move a b i l U) (hg n b U)
  act m a U V p hp := by
    apply induced_eq (induced_comp (hg m a U) (k.act m a U V p hp))
    rw [← P.inside.map_comp, hf.act m d a U V p hp, P.inside.map_comp]
    exact induced_comp (h.act m a U V p hp) (hg m a V)
  tap m a U := by
    obtain ⟨z,iz,pz⟩ := hg m a U
    obtain ⟨x,ix,px⟩ := h.tap m a U
    obtain ⟨y,iy,py⟩ := k.tap m a U
    have := (k.span m a U).mono
    have eq : x ≫ z = y := by
      rw [← cancel_mono (k.span m a U).inc, Category.assoc, ← iz,
        ← Category.assoc, ix, ← P.inside.map_comp, hf.tap, iy]
    rw [← px, Category.assoc, pz, ← Category.assoc, eq, py]

end BSD.P3.Spec.Rigidity

namespace BSD.P3.Spec
open BSDSpec.Laurent Rigidity

/-- Merlin specification rigidity. -/
theorem canonical : Canonical := by
  intro P w I S R W A B ha hb
  refine ⟨actual ha hb, fun f hf _ _ _ h k =>
    ⟨induces hf h k, fun _ hg => formal ha hb hf hg⟩⟩

end BSD.P3.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
