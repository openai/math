module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Sings.Sled
public import OAI.NumberTheory.Langlands.Duct

/-!
# Sample squares for changes of factor cabin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

open LatticeModifications PIT Lab _root_.CategoryTheory DG _root_.Filter

variable {I J D ι : Type} [AddCommGroup D] {S : I → Type} {M : Machine J}
  {p : ∀ i, S i → J} {U : UFrame I}

open Venue Graph
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {E : Type} [AddCommGroup E] {N : Machine J} {L : Lab ι}
  {s : Sleigh U M p D ι} {t : Sleigh U N p E ι}
  {f : Away (s.front L) (t.front L)} {g : ∀ i, Away (s.rear L i) (t.rear L i)}
  {X : ∀ i, M.N i → N.N i}

/-- Also for guard reduction (via identity duct). -/
structure Sluice (d : Duct M N X) (h : Hedge M) (k : Hedge N) : Prop where
  grown {a} : h.Grown a → k.Grown (a.duct X)
  legal {a b} {x : Shoot M a b} : h.Legal x → k.Legal (d.shoot x)

def Sluice.graph {d : Duct M N X} {h k} (a : Sluice d h k) :
    h.grove.graph.Map k.grove.graph where
  obj x := ⟨_,a.grown x.property⟩
  map e := ⟨_,a.legal e.legal⟩

lemma Sluice.clear {d : Duct M N X} {h k} (a : d.Clear h k) : Sluice d h k :=
  ⟨a.grown,a.legal⟩

abbrev sameDuct (M : Machine J) : Duct M M (fun _ => id) where
  car _ _ _ _ x := x

lemma Sluice.widen (h : Hedge M) {g : Guard M} (a : g.Narrower h.guard h.st.U) :
    Sluice (sameDuct M) (h.withGuard g) h :=
  ⟨fun x => ⟨x.usage,x.width,x.bound⟩,fun x => Hedge.Legal.widen x a⟩

lemma Sings.square_sluice [BookLaw] [Price.InitialAPI] [SealLaw] [U.CI] [Finite ι]
    (hs : s.Sings L) (ht : t.Sings L)
    (k : (relief s.eff).Map (relief t.eff)) (d : Duct M N X)
    (a : Sluice d s.flat.hedge t.flat.hedge)
    (b : Direct (s.front L) (t.front L) (a.graph.box k) f)
    (r : ∀ᶠ i in U.f, ∃ h : Sluice (d.retake (p i)) (s.row i).hedge (t.row i).hedge,
      Direct (s.rear L i) (t.rear L i) (h.graph.box k) (g i)) :
    s.scan L ≫ mixMap U (s.chorus L) (t.chorus L) g = f ≫ t.scan L := by
  let z (x : s.clip.Clip) : t.clip.Clip := ⟨_,a.grown x.grown,x.width,
    (x.eligible.and r).mono fun _ ⟨e,h,_⟩ => h.grown e⟩
  let v : s.clip.grove.graph.Map t.clip.grove.graph :=
    ⟨z,fun e => ⟨_,a.legal e.legal⟩⟩
  refine hs.square ht b (v.box k) ?_ ?_
  · unfold Graph.Map.comp
    apply congrArg
    funext x y e
    cases e <;> rfl
  · refine r.mono ?_
    rintro i ⟨h,p⟩
    refine ⟨_,p,⟨⟨fun _ _ _ => Iso.refl _,?_⟩⟩⟩
    intro x y e _ _ _ _ _ _
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    cases e <;> rfl

lemma Sings.square_duct [BookLaw] [Price.InitialAPI] [SealLaw] [U.CI] [Finite ι]
    (hs : s.Sings L) (ht : t.Sings L)
    (k : (relief s.eff).Map (relief t.eff)) (d : Duct M N X)
    (a : d.Clear s.flat.hedge t.flat.hedge)
    (b : Direct (s.front L) (t.front L) (a.graph.box k) f)
    (r : ∀ᶠ i in U.f, ∃ h : (d.retake (p i)).Clear (s.row i).hedge (t.row i).hedge,
      Direct (s.rear L i) (t.rear L i) (h.graph.box k) (g i)) :
    s.scan L ≫ mixMap U (s.chorus L) (t.chorus L) g = f ≫ t.scan L :=
  hs.square_sluice ht k d (.clear a) b (r.mono fun _ ⟨h,t⟩ => ⟨.clear h,t⟩)

variable {R : M.Revision} {w : Sleigh U (M.revise R) p E ι}

/-- Equivalent form with row existence. -/
lemma Sings.square_loan [BookLaw] [Price.InitialAPI] [SealLaw] [U.CI] [Finite ι]
    (hs : s.Sings L) (hw : w.Sings L)
    (k : (relief s.eff).Map (relief w.eff))
    (a : s.flat.hedge.Includes w.flat.hedge)
    {f} (d : Direct (s.front L) (w.front L) (a.graph.box k) f)
    {g : ∀ i, Away (s.rear L i) (w.rear L i)}
    (r : ∀ᶠ i in U.f, ∃ h : s.clip.RowLoan w.clip i,
      Direct (s.rear L i) (w.rear L i) (h.graph.box k) (g i)) :
    s.scan L ≫ mixMap U (s.chorus L) (w.chorus L) g = f ≫ w.scan L :=
  hs.loan hw ⟨a,r.mono fun _ ⟨h,_⟩ => h⟩ k d (r.mono fun _ ⟨_,h⟩ _ => h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
