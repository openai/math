module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.OpticAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.CompactKernel

/-!
# The bundled formal complex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

abbrev ghost := (B.optic J p).live y

abbrev mistI (p : Site) := Functor.whiskerRight (B.tideI J p) Pro.const

abbrev mistJ (p : Site) := Functor.whiskerRight (B.tideJ J p) Pro.const

section
variable [fl : Flooring p.cfg]

/-- The bundled face object. -/
@[instance_reducible] def wake : Trine (Finset ℝ ⥤ PIP C) where
  X := (B.foamX J y).diagram
  B := (B.foamB J y).diagram
  N := (B.foamN J y).diagram
  R := (B.raw J y).R
  i := B.foamMap p.guard y.good (B.mistI J p)
  j := B.foamMap p.guard y.good (B.mistJ J p)
  k := (B.ghost J y).read (B.foamX J y)

@[reassoc] lemma wake_probe (i) (s : B.Rim) (hs a ha) :
    (B.wake J y).k.app i ≫ (B.raw J y).probe (B.play p s) hs a ha =
      (B.foamX J y).proj s hs ≫ Pro.const.map ((B.ghost J y).tail s a) :=
  (B.ghost J y).read_probe (B.foamX J y) i s hs a ha

@[reassoc] lemma wake_cell (i) (s : B.Rim) (hs) {A} (f : Thick p.cfg.height s.val A) (hA) :
    (B.wake J y).k.app i ≫ (B.raw J y).RA.app i ≫
        (B.raw J y).cell A hA (hs.trans f.face.le) =
      (B.foamX J y).proj s hs ≫ Pro.const.map ((B.ghost J y).see s _) ≫
        PIP.const.map ((B.ashRaw J y).sight.showCell (s := B.play p s) f) :=
  (B.ghost J y).read_cell (B.foamX J y) i s hs f hA


@[instance_reducible] def wakeMap (f : Y ⟶ Z) :
    Trine.Hom (B.wake J y) (B.wake J z) where
  X := B.foamCoeff p.guard y.good z.good (B.tideX J p ⋙ Pro.const) f
  B := B.foamCoeff p.guard y.good z.good (B.tideB J p ⋙ Pro.const) f
  N := B.foamCoeff p.guard y.good z.good (B.tideN J p ⋙ Pro.const) f
  R := (B.raw J y).Rhom (B.raw J z) (B.rawMap J y z f)
  wi := (B.foamCoeff_foamMap p.guard y.good z.good (B.mistI J p) f).symm
  wj := (B.foamCoeff_foamMap p.guard y.good z.good (B.mistJ J p) f).symm
  wk := (B.ghost J y).nat_read (B.foamX J y)
    (B.ghost J z) (B.foamX J z) (B.rawMap J y z f)
    (B.rimXMap J y z f) ((B.optic J p).coeff y z f)


end

open scoped TopWeight

/-- The bundled formal complex. -/
@[instance_reducible] def bundle : Trine (CochainComplex (PIP C) ℤ) :=
  (B.wake J y).post B.reel

@[instance_reducible] def bundleMap (f : Y ⟶ Z) :
    Trine.Hom (B.bundle J y) (B.bundle J z) :=
  (B.wakeMap J y z f).post B.reel


section Projection
open P3.Paired Rope
variable {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]
variable {S : Set Nat.Primes} (x : Guarded S) (v : Entry S Y)
variable {F G : Restrict B.R S ⥤ D} [F.Additive] [G.Additive]
variable (he : (B.wrap x v F).Epic) (ge : (B.wrap x v G).Epic)
variable (T : Sums ((B.enter x v).map F).R) (T' : Sums ((B.enter x v).map G).R)

abbrev capeGive :=
  B.capeStep x v ≫ (B.give_in D₀ Y first).restrict

lemma project_wrap_one :
    (B.project x v F _ he T).f 1 =
      B.lip (B.foam x v F) 0 ≫ F.map (B.capeGive x v) ≫ (T 1).inr := by
  rw [project_one, ← assoc, B.wrap_lip x v F, assoc, capeGive]
  exact congrArg (_ ≫ ·) (F.map_comp_assoc _ _ _).symm

@[reassoc] lemma project_wrap_natural (τ : F ⟶ G) :
    B.project x v F _ he T ≫ Pair.complexMap' T T' ((Pair.mapNatTrans ℤ τ).app _) =
      B.reel.map (B.foamMap x v τ) ≫ B.project x v G _ ge T' := by
  rw [project_natural,B.wrap_map_reel]

end Projection

lemma wrapX_epic : (B.wrapX J y).Epic := by
  refine B.wrap_epic _ _ _ fun _ _ f h => ?_
  let := Restrict.waters_crest (Air.lee J) f h
  exact inferInstanceAs (Epi (Pro.const.map ((Restrict.waters (Air.lee J) _).map f)))

lemma wrapB_epic : (B.wrapB J y).Epic := by
  refine B.wrap_epic _ _ _ fun _ _ f h => ?_
  let := Restrict.mirror_crest (Air.lee J) f h
  exact inferInstanceAs (Epi (Pro.const.map ((Restrict.mirror (Air.lee J) _).map f)))

lemma wrapN_epic : (B.wrapN J y).Epic := by
  refine B.wrap_epic _ _ _ fun _ _ f h => ?_
  let := Restrict.bank_crest (Air.lee J) f h
  exact inferInstanceAs (Epi (Pro.const.map ((Restrict.bank (Air.lee J) _).map f)))

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
