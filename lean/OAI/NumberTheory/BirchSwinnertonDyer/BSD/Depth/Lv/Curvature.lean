module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Picture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.P3 Vol Germ Paired Potential Precision TopologicalSpace

namespace BSD.Depth.Lv

variable {S : Probe} [S.Saturated]

section
variable {C : Type*} [Category* C] [Abelian C] {A B : Pair C ℤ}

/-- The map on complexes is a homotopy equivalence. -/
def HE (a : A ⟶ B) : Prop :=
  ∃ e : HomotopyEquiv A.complex B.complex, e.hom = (Pair.complexFunctor _ _).map a
end

/-- Fixed-level and union Euler formulas. Use together with
`Charge.curvature`. -/
def Recount (g : ℂ → ℂ) (D : Disk) (F : Pair (Entire (Ban ℂ S)) ℤ)
    {i : Index} (A C : Pair (i.site S).RAb ℤ) : Prop :=
  Charge F →
  let m := (Jensen.potMass F.blocks.p).integral (countZeros g D)
  Euler A m ∧ Euler C m

variable {Q : Pair (EntCat (Ban ℂ S)) ℤ}
  {β : Slow} {s t : ℤ → Speed}
  {U : Opens ℂ} {g : ℂ → ℂ} (hg : Substitution U g)
  (i : Index) (D : Disk) (hD : D.set ⊆ U)

abbrev onto := Hol.sub hD hg.analytic

abbrev substitution : Entire (Ban ℂ S) ⥤ (i.site S).RAb :=
  (onto hg D hD).cone _ ⋙ reader i D

namespace Picture

variable {n : ∀ j, Nursery β (reader i D) (((onto hg D hD).coneCat _).obj (Q.R j))}
  (c : Taken (Q.map ((onto hg D hD).coneCat _)) n)

/-- Comparison and Euler formula, at compatible slower levels. -/
theorem slow (x : Picture Q β t) (ht : Plan Q β t) (hs : Plan Q linear s) :
    HE ((x.focus _).leg c) ∧
    Recount g D x.pair (x.pair.map (substitution hg i D hD)) c.pair := by
  have h : HE ((x.focus _).leg c) := by
    have e : x.focus (onto hg D hD) = (ht.focus _).fixed := Subsingleton.elim ..
    rw [e]
    exact (compare_levels (ht.focus _) (hs.focus _) c (reach_reader ..)).1 _ _
  refine ⟨h, fun k => ⟨k.euler hg i D hD, ?_⟩⟩
  exact (k.euler hg i D hD).transfer (fun j => h.choose.toHomologyIso j)

/-- Comparison and Euler formula, at exponential levels. -/
theorem fast (x : Picture Q linear s) (hs : Plan Q linear s) :
    HE (c.send (x.focus _) hs.nonneg) ∧
    Recount g D x.pair (x.pair.map (substitution hg i D hD)) c.pair := by
  have h : HE (c.send (x.focus _) hs.nonneg) := by
    have e : x.focus (onto hg D hD) = (hs.focus _).fixed := Subsingleton.elim ..
    rw [e]
    exact (compare_levels ((hs.focus _).temper β) (hs.focus _) c (reach_reader ..)).2.1 _ _
  refine ⟨h, fun k => ⟨k.euler hg i D hD, ?_⟩⟩
  exact (k.euler hg i D hD).transfer (fun j => h.choose.symm.toHomologyIso j)

end Picture
end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
