module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sheet
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Curtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll
public import OAI.NumberTheory.Langlands.DG.Post
public import OAI.NumberTheory.Langlands.Ac.Quiver.Presentation

/-!
# Board comparison API

A packet-testing curtain observes diagrams in DG coefficients. On a
sheet, we may match a representation with *positive* data (an abelian
diagram in some H, along a mint).

This file specifies the PP comparison principle: two such readings with
identical PP rank profiles admit comparison through a common source.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG LatticeModifications

variable {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
  {K : Shape}

namespace Sheet

variable (p : Sheet G T) (r : Rees.Curtain T K)

/-- Require resolution at individual and pairwise domains. -/
structure Clear [Linear ℚ T] : Prop where
  single (i) : r.Resolves (p.live i)
  both (i j) : r.Resolves (fun t => p.live i t ∧ p.live j t)

lemma clear [Linear ℚ T] {l : Filter T} (high : r.High l) (h : ∀ i, ∀ᶠ t in l, p.live i t) :
    p.Clear r where
  single i := high _ (h i)
  both i j := high _ ((h i).and (h j))

/-- Observe on the grid. -/
@[instance_reducible]
def window (D : DGCat.{0}) : G.Rep (Diag K D) ⥤ p.grid.Rep D.Obj :=
  Graph.Rep.postF (r.view D) ⋙ p.extractor

/-- The observations are given by a positive diagram (in H), realized
in enhanced coefficients via A. -/
def Draw {H : Heart} (Y : p.Q.cat H.C) (A : Mint H)
    (x : G.Rep (Diag K A.metal.C)) : Prop :=
  Nonempty ((p.window r _).obj x ≅ (p.plot Y).post A.up)

abbrev showAF {C D : Ac} (F : AF C D) : C ⥤ D where
  obj := F.obj
  map := F.map
  map_id := F.map_aid
  map_comp := F.map_seq

/-- To draw from roll data along an additive functor, give a frame. -/
lemma drawMap {H : Heart} {C : Ac} {R : Roll G T C}
    (F : AF C H.C)
    (live : ∀ i t, p.live i t → R.live i t) {A : Mint H}
    {x : G.Rep (Diag K A.metal.C)}
    (h : Nonempty ((R.post (showAF F ⋙ A.up)).Frame (x.post (r.view _)))) :
    p.Draw r (p.Q.map F (p.diagram R)) A x := by
  obtain ⟨f⟩ := h
  refine ⟨Graph.Rep.isoMk (fun v => (f.vertex v.i).iso v.t (live _ _ v.ok)) ?_⟩
  rintro _ _ (⟨i,k,hs,ht⟩|⟨e,t,hi,hj⟩)
  · exact (f.vertex i).naturality k (live _ _ hs) (live _ _ ht)
  · exact f.naturality e t (live _ _ hi) (live _ _ hj)

lemma draw {H : Heart} {R : Roll G T H.C}
    (live : ∀ i t, p.live i t → R.live i t) {A : Mint H}
    {x : G.Rep (Diag K A.metal.C)}
    (h : Nonempty ((R.post A.up).Frame (x.post (r.view _)))) :
    p.Draw r (p.diagram R) A x :=
  p.drawMap r (AF.id _) live h

end Sheet

/-- A stronger-witness version of numerical comparison: the
representations become isomorphic via a display fork. -/
def Agrees (u : ℝ) (M : Metal) (x : G.Rep (Diag K M.C))
    (N : Metal) (y : G.Rep (Diag K N.C)) : Prop :=
  ∃ (P : Metal) (_ : P.Good) (F : Enh M.C P.C) (L : Enh N.C P.C),
    (DMap.mk F).Shows M.price P.price u ∧
    (DMap.mk L).Shows N.price P.price 1 ∧
    Nonempty (x.post (F.post K).h ≅ y.post (L.post K).h)

/-- PP comparison. Profiles agreeing in `H`-units yields zigzags
with exact indicated scales. In particular for unit-scale mints,
any isomorphism invariant of such representations preserved by
display on coefficients agrees. -/
class BoardLaw : Prop where
  compare {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
    [Linear ℚ T] {K : Shape} {p : Sheet G T} {r : Rees.Curtain T K}
    (hp : p.Clear r)
    {H H' : Heart} {Y : p.Q.cat H.C} {Y' : p.Q.cat H'.C}
    (eq : p.Q.ranks Y = p.Q.ranks Y')
    {A : Mint H} {A' : Mint H'} {u u' : ℝ}
    (a : A.Good u) (a' : A'.Good u')
    {x : G.Rep (Diag K A.metal.C)} {x' : G.Rep (Diag K A'.metal.C)}
    (d : p.Draw r Y A x) (d' : p.Draw r Y' A' x') :
    ∃ (M : Metal) (_ : M.Good) (w : G.Rep (Diag K M.C)),
      Agrees u M w A.metal x ∧ Agrees u' M w A'.metal x'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
