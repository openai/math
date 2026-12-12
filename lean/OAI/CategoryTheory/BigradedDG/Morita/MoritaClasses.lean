import OAI.CategoryTheory.DG.MoritaMultimap

/-!
Composition and products descend to isomorphism classes of quasi-functors. Morita equivalences allow
descent of binary operations.
-/

/-!
## Unmarked arrow classes

`QuasiFunctorClass S T` = `BundledCategory` operations up to equivalence
(`DerivedEquivalence`).
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory DG

private def quasiFunctorSetoid (X Y : MarkedDG) : Setoid (X ⟶ Y) where
  r f g := ∃ p, MarkedDG.Comparison f g p
  iseqv := ⟨fun f => ⟨_, .refl f⟩,
    fun ⟨_, e⟩ => ⟨_, e.symm⟩,
    fun ⟨_, e⟩ ⟨_, d⟩ => ⟨_, e.trans d⟩⟩

def QuasiFunctorClass (S T : BundledCategory) : Type 1 :=
  Quotient (quasiFunctorSetoid S.underlying.indexed T.underlying.indexed)

variable {S T U V : BundledCategory}
variable {X Y Z : MarkedDG} {A B C : DG.DGCat}

def QuasiFunctorClass.marked (a : X ⟶ Y) : QuasiFunctorClass X.dg.bundled Y.dg.bundled :=
  Quotient.mk _ a

def QuasiFunctor.quasiFunctorClass (f : S ⥤ₕ T) : QuasiFunctorClass S T :=
  QuasiFunctorClass.marked f.underlying.markedMap

namespace QuasiFunctorClass

def strict (a : A ⟶ B) : QuasiFunctorClass A.bundled B.bundled :=
  marked (MarkedDG.strict a)

lemma marked_eq {a b : X ⟶ Y} :
    marked a = marked b ↔ ∃ p, MarkedDG.Comparison a b p :=
  Quotient.eq

lemma marked_rep {a : X ⟶ Y} :
    ((⟨_, a.rep⟩ : X.dg.bundled ⥤ₕ Y.dg.bundled)).quasiFunctorClass = marked a :=
  congrArg _ (MarkedDG.rep_marked a)

def rep (u : QuasiFunctorClass S T) : S ⥤ₕ T :=
  ⟨_, (Quotient.out u).rep⟩

lemma rep_quasiFunctorClass (u : QuasiFunctorClass S T) : u.rep.quasiFunctorClass = u :=
  marked_rep.trans (Quotient.out_eq _)

@[elab_as_elim]
lemma induction {p : QuasiFunctorClass S T → Prop} (x) (walk : ∀ u : S ⥤ₕ T,
      p u.quasiFunctorClass) :
    p x :=
  x.rep_quasiFunctorClass ▸ walk x.rep

variable {f g : S ⥤ₕ T}

lemma quasiFunctorClass_eq :
    f.quasiFunctorClass = g.quasiFunctorClass ↔ Nonempty
      (DerivedEquivalence f.underlying.bimodule g.underlying.bimodule) := by
  rw [QuasiFunctor.quasiFunctorClass, QuasiFunctor.quasiFunctorClass, marked_eq]
  simp only [MarkedDG.comparison_marked]
  constructor
  · rintro ⟨_, p, _, ⟨v⟩⟩
    exact ⟨v.eqv⟩
  · rintro ⟨d⟩
    exact ⟨_, (CohomologyNatIso.ofDerivedIso f g d).app, fun _ => rfl,
        ⟨⟨d, fun _ => (CohomologyNatIso.ofDerivedIso_mark d _).symm⟩⟩⟩

def cohomologyNatIso (e : f.quasiFunctorClass = g.quasiFunctorClass) : CohomologyNatIso f g :=
  .ofDerivedIso _ _ (quasiFunctorClass_eq.mp e).some

def seq (x : QuasiFunctorClass S T) (y : QuasiFunctorClass T U) : QuasiFunctorClass S U :=
  Quotient.lift₂ (fun a b => marked (a ≫ b)) (by
    rintro _ _ _ _ ⟨_, e⟩ ⟨_, d⟩
    exact marked_eq.mpr ⟨_, (e.post _).trans (d.pre _)⟩) x y

scoped infixr:80 " ≫ᵀ " => seq

lemma marked_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    marked (a ≫ b) = marked a ≫ᵀ marked b := rfl

lemma strict_comp (a : A ⟶ B) (b : B ⟶ C) :
    strict (a ≫ b) = strict a ≫ᵀ strict b :=
  congrArg marked (MarkedDG.strict_comp _ _)

lemma after_quasiFunctorClass (g : T ⥤ₕ U) (f : S ⥤ₕ T) :
    (g.after f).quasiFunctorClass = f.quasiFunctorClass ≫ᵀ g.quasiFunctorClass := rfl

lemma assoc (x : QuasiFunctorClass S T) (y : QuasiFunctorClass T U) (z : QuasiFunctorClass U V) :
    (x ≫ᵀ y) ≫ᵀ z = x ≫ᵀ y ≫ᵀ z := by
  induction x using induction with | walk f =>
  induction y using induction with | walk g =>
  induction z using induction with | walk h =>
  exact congrArg marked (Category.assoc f.underlying.markedMap g.underlying.markedMap
      h.underlying.markedMap)

open MonoidalCategory

def prod (x : QuasiFunctorClass S T) (y : QuasiFunctorClass U V) :
    QuasiFunctorClass (S.tensorProduct U) (T.tensorProduct V) :=
  Quotient.lift₂ (fun a b => marked (a ⊗ₘ b)) (by
    rintro _ _ _ _ ⟨_, e⟩ ⟨_, d⟩
    exact marked_eq.mpr ⟨_, e.tensor d⟩) x y

lemma marked_prod {X' Y' : MarkedDG} (a : X ⟶ Y) (b : X' ⟶ Y') :
    marked (a ⊗ₘ b) = (marked a).prod (marked b) := rfl

lemma strict_prod {A' B' : DG.DGCat} (a : A ⟶ B) (b : A' ⟶ B') :
    strict (a ⊗ₘ b) = (strict a).prod (strict b) :=
  congrArg marked (MarkedDG.strict_tensor _ _)

lemma tensor_quasiFunctorClass (f : S ⥤ₕ T) (g : U ⥤ₕ V) :
    (f.tensor g).quasiFunctorClass = f.quasiFunctorClass.prod g.quasiFunctorClass :=
  congrArg marked (MarkedDG.marked_box f.underlying g.underlying)

lemma prod_seq {S' T' U' : BundledCategory}
    (x : QuasiFunctorClass S T) (x' : QuasiFunctorClass S' T') (y : QuasiFunctorClass T U)
      (y' : QuasiFunctorClass T' U') :
    x.prod x' ≫ᵀ y.prod y' = (x ≫ᵀ y).prod (x' ≫ᵀ y') := by
  induction x using induction with | walk f =>
  induction x' using induction with | walk f' =>
  induction y using induction with | walk g =>
  induction y' using induction with | walk g' =>
  exact congrArg marked
    (tensorHom_comp_tensorHom f.underlying.markedMap f'.underlying.markedMap g.underlying.markedMap g'.underlying.markedMap)

end QuasiFunctorClass

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-! `QuasiFunctorClass` versions of Morita cancellation and extension. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctorClass

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory DG

variable {S T U V : BundledCategory}

def IsMoritaEquivalence (a : QuasiFunctorClass S T) : Prop :=
  ∃ x : S.marked ⟶ T.marked, MarkedDG.Morita x ∧ QuasiFunctorClass.marked x = a

lemma morita_marked {X Y : MarkedDG} {x : X ⟶ Y} :
    QuasiFunctorClass.IsMoritaEquivalence (QuasiFunctorClass.marked x) ↔ MarkedDG.Morita x :=
  ⟨by rintro ⟨_,h,e⟩; exact MarkedDG.EquivalentArrows.morita (marked_eq.mp e) h,
    fun h => ⟨_, h, rfl⟩⟩

lemma morita_strict {A B : DG.DGCat} {x : A ⟶ B} :
    QuasiFunctorClass.IsMoritaEquivalence (strict x) ↔ DGCat.MoritaEquivalence x :=
  morita_marked.trans (MarkedDG.Q_morita x)

lemma morita_dk {A B : DG.DGCat} {x : A ⟶ B} (h : DGCat.DKEquivalence x) :
    QuasiFunctorClass.IsMoritaEquivalence (strict x) :=
  morita_marked.mpr ((MarkedDG.dk_strict _).mpr h).morita

lemma morita_quasiFunctorClass {f : S ⥤ₕ T} :
    QuasiFunctorClass.IsMoritaEquivalence f.quasiFunctorClass ↔ f.underlying.FullyFaithful ∧ T.Generates f.obj :=
  morita_marked.trans
    ⟨fun h => ⟨h.qff, h.generates⟩, fun h => ⟨h.1, h.2⟩⟩

lemma morita_hull {I : Type} {A : IndexedCategory I} (h : PerfectHull A) :
    QuasiFunctorClass.IsMoritaEquivalence h.inclusionFunctor.quasiFunctorClass :=
  morita_quasiFunctorClass.mpr ⟨h.fullyFaithful, h.generates⟩

namespace IsMoritaEquivalence

variable {a : QuasiFunctorClass S T} {b c : QuasiFunctorClass T U} {f : S ⥤ₕ T}

lemma fullyFaithful (h : QuasiFunctorClass.IsMoritaEquivalence f.quasiFunctorClass) :
    f.underlying.FullyFaithful :=
  (morita_quasiFunctorClass.mp h).1

lemma ess (h : QuasiFunctorClass.IsMoritaEquivalence f.quasiFunctorClass) (d : S.IsComplete) (y : T) :
    ∃ x, T.Isomorphic (f.obj x) y := by
  obtain ⟨x, ⟨i⟩⟩ := d.essential h.fullyFaithful ((morita_quasiFunctorClass.mp h).2.builtFrom y)
  exact ⟨x, ⟨i.symm⟩⟩

lemma seq (ha : QuasiFunctorClass.IsMoritaEquivalence a) (hb : QuasiFunctorClass.IsMoritaEquivalence b) :
    QuasiFunctorClass.IsMoritaEquivalence (a ≫ᵀ b) := by
  obtain ⟨_, x, rfl⟩ := ha
  obtain ⟨_, y, rfl⟩ := hb
  exact morita_marked.mpr (x.comp y)

lemma right (ha : QuasiFunctorClass.IsMoritaEquivalence a) (h : QuasiFunctorClass.IsMoritaEquivalence (a ≫ᵀ b)) :
    QuasiFunctorClass.IsMoritaEquivalence b := by
  obtain ⟨_, x, rfl⟩ := ha
  induction b using induction with
  | walk f =>
    exact morita_marked.mpr (x.of_comp_right (morita_marked.mp h))

lemma cancel (ha : QuasiFunctorClass.IsMoritaEquivalence a) (e : a ≫ᵀ b = a ≫ᵀ c) : b = c := by
  obtain ⟨_, x, rfl⟩ := ha
  induction b using induction with | walk f =>
  induction c using induction with | walk g =>
  exact marked_eq.mpr (x.cancel (marked_eq.mp e))

lemma extend (ha : QuasiFunctorClass.IsMoritaEquivalence a) (d : U.IsComplete) (b : QuasiFunctorClass S U) :
    ∃ c : T ⥤ₕ U, a ≫ᵀ c.quasiFunctorClass = b := by
  obtain ⟨_, x, rfl⟩ := ha
  induction b using induction with
  | walk f =>
    obtain ⟨c, e⟩ := x.extend d f.marked
    refine ⟨c.modelOp, ?_⟩
    rw [marked_rep]
    exact marked_eq.mpr e

end IsMoritaEquivalence

lemma binary_descend {A B C P A' B' C' P' X Y Z : BundledCategory}
    {sep : QuasiFunctorClass P (A.tensorProduct B)} {fuse : QuasiFunctorClass P C}
    {a : QuasiFunctorClass A A'} {b : QuasiFunctorClass B B'} {c : QuasiFunctorClass C C'}
    {p : QuasiFunctorClass P P'} (hp : p.IsMoritaEquivalence)
    {sep' : QuasiFunctorClass P' (A'.tensorProduct B')} {fuse' : QuasiFunctorClass P' C'}
    {x : QuasiFunctorClass A X} {y : QuasiFunctorClass B Y} {z : QuasiFunctorClass C Z}
    {g : QuasiFunctorClass (X.tensorProduct Y) Z}
    {readA : QuasiFunctorClass A' X} {readB : QuasiFunctorClass B' Y}
      {readC : QuasiFunctorClass C' Z}
    (ha : a ≫ᵀ readA = x) (hb : b ≫ᵀ readB = y) (hc : c ≫ᵀ readC = z)
    (hs : sep ≫ᵀ a.prod b = p ≫ᵀ sep')
    (hf : fuse ≫ᵀ c = p ≫ᵀ fuse')
    (hg : fuse ≫ᵀ z = sep ≫ᵀ x.prod y ≫ᵀ g) :
    fuse' ≫ᵀ readC = sep' ≫ᵀ readA.prod readB ≫ᵀ g := by
  apply hp.cancel
  rw [← assoc, ← hf, assoc, hc, hg, ← assoc p sep', ← hs,
    assoc, ← assoc (a.prod b), prod_seq, ha, hb]

lemma binary_extend {A B C P X Y Z X' Y' Z' : BundledCategory}
    {sep : QuasiFunctorClass P (A.tensorProduct B)} {fuse : QuasiFunctorClass P C}
    {x : QuasiFunctorClass A X} {y : QuasiFunctorClass B Y} {z : QuasiFunctorClass C Z}
    {g : QuasiFunctorClass (X.tensorProduct Y) Z} {g' : QuasiFunctorClass (X'.tensorProduct Y') Z'}
    {i : QuasiFunctorClass X X'} {j : QuasiFunctorClass Y Y'} {k : QuasiFunctorClass Z Z'}
    (hf : fuse ≫ᵀ z = sep ≫ᵀ x.prod y ≫ᵀ g)
    (hg : i.prod j ≫ᵀ g' = g ≫ᵀ k) :
    fuse ≫ᵀ z ≫ᵀ k = sep ≫ᵀ (x ≫ᵀ i).prod (y ≫ᵀ j) ≫ᵀ g' := by
  rw [← assoc, hf, assoc, assoc, ← prod_seq, assoc, hg]

lemma unary_descend {A B A' B' X Y : BundledCategory}
    {a : QuasiFunctorClass A A'} {b : QuasiFunctorClass B B'} (h : a.IsMoritaEquivalence)
    {x : QuasiFunctorClass A X} {y : QuasiFunctorClass B Y}
    {u : QuasiFunctorClass A B} {v : QuasiFunctorClass A' B'} {w : QuasiFunctorClass X Y}
    {readA : QuasiFunctorClass A' X} {readB : QuasiFunctorClass B' Y}
    (ha : a ≫ᵀ readA = x) (hb : b ≫ᵀ readB = y)
    (hv : u ≫ᵀ b = a ≫ᵀ v) (hw : u ≫ᵀ y = x ≫ᵀ w) :
    v ≫ᵀ readB = readA ≫ᵀ w := by
  apply h.cancel
  rw [← assoc, ← assoc a, ha, ← hv, assoc, hb, hw]

lemma strict_rect {A B C D : DG.DGCat}
    {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D}
    (e : a ≫ b = c ≫ d) :
    strict a ≫ᵀ strict b = strict c ≫ᵀ strict d := by
  rw [← strict_comp, ← strict_comp, e]

lemma strict_isomorphic {A B C : DG.DGCat} {T : BundledCategory}
    {a : A ⟶ B} {b : B.bundled ⥤ₕ T} {c : A ⟶ C} {d : C.bundled ⥤ₕ T}
    (e : strict a ≫ᵀ b.quasiFunctorClass = strict c ≫ᵀ d.quasiFunctorClass) (x : A.Obj) :
    T.Isomorphic (b.obj (a.obj x)) (d.obj (c.obj x)) := by
  have h :
      MarkedDG.EquivalentArrows (MarkedDG.strict a ≫ b.marked) (MarkedDG.strict c ≫ d.marked) :=
    marked_eq.mp e
  exact h.obj_iso x

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctorClass
