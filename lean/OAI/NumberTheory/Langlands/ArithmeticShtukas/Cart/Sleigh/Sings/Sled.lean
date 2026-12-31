module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Choir
public import OAI.NumberTheory.Langlands.LatticeModifications.ClipLoan

/-!
# Square criterion for direct sample motions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

open LatticeModifications PIT Lab _root_.CategoryTheory DG _root_.Filter

variable {I J D ι : Type} [AddCommGroup D] {S : I → Type} {M : Machine J}
  {p : ∀ i, S i → J} {U : UFrame I}

open Venue Graph

-- Control unfolding for scene models.
set_option backward.isDefEq.lazyProjDelta false

variable {E : Type} [AddCommGroup E] {N : Machine J} {L : Lab ι}
  {s : Sleigh U M p D ι} {t : Sleigh U N p E ι}
  {f : Away (s.front L) (t.front L)} {g : ∀ i, Away (s.rear L i) (t.rear L i)}

lemma Sings.square [BookLaw] [Price.InitialAPI] [SealLaw] [U.CI] [Finite ι]
    (hs : s.Sings L) (ht : t.Sings L)
    {u} (d : Direct (s.front L) (t.front L) u f)
    (v) (e : Map.comp v t.forget = s.forget.comp u)
    (r : ∀ᶠ i in U.f, ∃ w, Direct (s.rear L i) (t.rear L i) w (g i) ∧
      Nonempty (Dap.Overlap ((t.lift i).pre v) (s.lift i)
        (gens (t.rear L i)) ((gens (t.rear L i)).pre w))) :
    s.scan L ≫ mixMap U (s.chorus L) (t.chorus L) g = f ≫ t.scan L := by
  refine hs.out_unique ht.crew (r.mono fun _ a => a.choose_spec.1.toPassport)
    (Fare.trans d.toPassport ht.fare) ?_
  refine (ht.samples.restrict ht.crew.stock.inPrint.valid v ht.total hs.total
    (r.mono fun _ a => ⟨a.choose_spec.2.some.congr a.choose_spec.1.gen.some.symm⟩)).comp ?_
  change Nonempty (_ ≅ (gens (t.front L)).pre (v.comp t.forget))
  erw [e]
  exact ⟨Rep.isoPre d.gen.some s.forget⟩

variable {R : M.Revision} {w : Sleigh U (M.revise R) p E ι}

lemma Sings.loan [BookLaw] [Price.InitialAPI] [SealLaw] [U.CI] [Finite ι]
    (hs : s.Sings L) (hw : w.Sings L) (l : s.clip.Loan w.clip)
    (k : (relief s.eff).Map (relief w.eff))
    {f} (d : Direct (s.front L) (w.front L) (l.flat.graph.box k) f)
    {g : ∀ i, Away (s.rear L i) (w.rear L i)} (r : ∀ᶠ i in U.f, ∀ h : s.clip.RowLoan w.clip i,
      Direct (s.rear L i) (w.rear L i) (h.graph.box k) (g i)) :
    s.scan L ≫ mixMap U (s.chorus L) (w.chorus L) g = f ≫ w.scan L :=
  hs.square hw d (l.seeds k) (l.forget k)
    ((l.row.and r).mono fun _ a => ⟨_,a.2 a.1,⟨l.overlap k a.1 _⟩⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
