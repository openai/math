module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.World.Globe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sweep


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec.Deck.Optic.Repair.Mirror
open Rope P3.Paired

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
  {P : Config} {s : Script P} {W : World s C} {r : Radii} {K Cpt L : CochainComplex C ℤ}
  {D : Deck r W.cx K} {Q : D.Optic Cpt} {H : Head C} {S : Q.Repair L H}
  {f : W.F.complex ⟶ Cpt} {k : ℕ} (m : S.Mirror f k)

/-- Degree −1 row of the comparing homotopy. -/
def flare (i) : W.F.complex.X (i+1) ⟶ S.cx.X i :=
  W.F.sweep k (i+1) i ≫ (f ≫ S.patch).f i - W.q.f (i+1) ≫ m.cast.bypass i

lemma flare_works (ok : s.Wake W.F W.F.sweep) :
    ∃ G : Homotopy (f ≫ S.patch) (W.q ≫ m.cast.map),
      (∀ i, G.hom (i+1) i = m.flare i) ∧ G.hom 2 1 = 0 := by
  obtain ⟨g,h,r⟩ := ok W.realizes W.pred _ _ m.loc
  refine ⟨g.trans (m.cast.close.compLeft W.q).symm, ?_, ?_⟩
  · intro i
    change g.hom _ _ + -(W.q.f _ ≫ m.cast.close.hom (i+1) i) = _
    rw [h,m.cast.close_hom,flare,sub_eq_add_neg]
  · have hg : g.hom 2 1 = W.q.f 2 ≫ m.cast.bypass 1 := r _ _ _ m.first
    change g.hom 2 1 + -(W.q.f 2 ≫ m.cast.close.hom (1+1) 1) = _
    erw [hg,m.cast.close_hom,add_neg_cancel]

variable {W' : World s C} {K' Cpt' L' : CochainComplex C ℤ}
  {D' : Deck r W'.cx K'} {Q' : D'.Optic Cpt'} {H' : Head C} {S' : Q'.Repair L' H'}
  {f' : W'.F.complex ⟶ Cpt'} {k' : ℕ} (m' : S'.Mirror f' k')

/-- Data that must be intertwined for naturality. -/
structure Match (φ : W.Map W') (z : S.cx ⟶ S'.cx) : Prop where
  tier : k = k'
  patch : (f ≫ S.patch) ≫ z = φ.cube ≫ f' ≫ S'.patch
  tap i : S.tap m.w i ≫ z.f i = φ.cx.f i ≫ S'.tap m'.w i

namespace Match
variable {m m'} {φ : W.Map W'} {z : S.cx ⟶ S'.cx} (h : m.Match m' φ z)
include h

lemma slow (i) :
    m.cast.slow.f i ≫ z.f i = φ.cx.f i ≫ m'.cast.slow.f i := by
  have e := h.tier
  subst k'
  refine φ.delayed (m.u i) (m'.u i) _ ?_
  rw [← m.loc, ← m'.loc]
  exact congrArg (fun a => a.f i) h.patch

@[reassoc] lemma bypass (i) :
    m.cast.bypass i ≫ z.f i = φ.cx.f (i+1) ≫ m'.cast.bypass i := by
  rw [Casting.bypass, Casting.bypass, assoc]
  change _ ≫ S.tap m.w i ≫ _ = _
  rw [h.tap, h.tier, ← Pair.shiftIterHomotopy_naturality_assoc]
  rfl

lemma map :
    m.cast.map ≫ z = φ.cx ≫ m'.cast.map := by
  ext j
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by simp⟩
  simp only [HomologicalComplex.comp_f,Casting.map_f,add_comp,comp_add,assoc]
  rw [h.slow, h.bypass, φ.cx.comm_assoc, ← z.comm, h.bypass_assoc]

lemma flare (i) :
    m.flare i ≫ z.f i = φ.cube.f (i+1) ≫ m'.flare i := by
  simp only [Mirror.flare,sub_comp,comp_sub,assoc,h.bypass]
  have eq : (f ≫ S.patch).f i ≫ z.f i = φ.cube.f i ≫ (f' ≫ S'.patch).f i :=
    congrArg (fun a => a.f i) h.patch
  have eq' : W.q.f (i+1) ≫ φ.cx.f (i+1) = φ.cube.f (i+1) ≫ W'.q.f (i+1) :=
    congrArg (fun a => a.f (i+1)) φ.q
  rw [eq, reassoc_of% eq', h.tier, Rope.Expansion.sweep_naturality_assoc]

end Match
end BSD.P4.Rec.Deck.Optic.Repair.Mirror

end OAI.NumberTheory.BirchSwinnertonDyer
