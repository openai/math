import OAI.CategoryTheory.HorizontalBar.ExtensionOfScalars

/-!
Restoration compares partial and full horizontal composites through their marked inclusion maps and
base change squares.
-/

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho
open OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.HorizontalBar.BimoduleClass

variable [CategoryTheory.HorizontalBar.HasUniversalBars]

section

variable {A B C D E : CategoryTheory.HorizontalBar.BarAlgebra}
  {S T V W X Y Z : CategoryTheory.BigradedDG.Morita.DGAlgebra}
  {X' Y' Z' W' : CategoryTheory.BigradedDG.Morita.DGAlgebra}

def CategoryTheory.HorizontalBar.IsTripleComposite
    (r : CategoryTheory.HorizontalBar.BimoduleClass A B X)
      (s : CategoryTheory.HorizontalBar.BimoduleClass B.rev C Y)
      (t : CategoryTheory.HorizontalBar.BimoduleClass C.rev D Z)
    (w : CategoryTheory.HorizontalBar.BimoduleClass A D W)
    (i : DerivedHom X W) (j : DerivedHom Y W) (k : DerivedHom Z W) : Prop :=
  ∃ (V : CategoryTheory.BigradedDG.Morita.DGAlgebra) (v : CategoryTheory.HorizontalBar.BimoduleClass
      B.rev D V) (a : DerivedHom Y V) (b : DerivedHom Z V) (c : DerivedHom V W),
    CategoryTheory.HorizontalBar.IsComposite s t v a b ∧ CategoryTheory.HorizontalBar.IsComposite r
      v w i c ∧ a ≫ c = j ∧ b ≫ c = k

namespace CategoryTheory.HorizontalBar.IsTripleComposite

variable {r : BimoduleClass A B X} {s : BimoduleClass B.rev C Y} {t : BimoduleClass C.rev D Z}
  {w : BimoduleClass A D W}

lemma join
    {p : BimoduleClass B.rev E X'} {q : BimoduleClass E.rev C Y'}
    {u : BimoduleClass A E S} {v : BimoduleClass E.rev D T}
    {a : DerivedHom X' Y} {b : DerivedHom Y' Y} {c : DerivedHom X S} {d : DerivedHom X' S}
    {e : DerivedHom Y' T} {f : DerivedHom Z T} {g : DerivedHom S W} {h : DerivedHom T W}

    (m : IsComposite p q s a b) (x : IsComposite r p u c d)
    (y : IsComposite q t v e f) (z : IsComposite u v w g h) :
    ∃ j, IsTripleComposite r s t w (c ≫ g) j (f ≫ h) := by
  obtain ⟨_, _, _, _, st⟩ := IsComposite.exists_composite s t
  obtain ⟨_, pv, _, ff⟩ := m.rotate y st
  obtain ⟨_, rw, _, hh⟩ := x.rotate pv z
  exact ⟨_, _, _, _, _, _, st, rw, rfl, by rw [←ff, assoc, hh]⟩

lemma move [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
    {s' : BimoduleClass B.rev C Y'} {w' : BimoduleClass A D W'}
    {i : DerivedHom X W} {j : DerivedHom Y W} {k : DerivedHom Z W}
    {i' : DerivedHom X W'} {j' : DerivedHom Y' W'} {k' : DerivedHom Z W'}
    {f : DerivedHom Y Y'}
    (h : IsTripleComposite r s t w i j k) (h' : IsTripleComposite r s' t w' i' j' k')
    (g : IsClassMap s s' f) :
    ∃ u, IsClassMap w w' u ∧ DerivedBaseChange f j j' u ∧ i ≫ u = i' ∧ k ≫ u = k' := by
  obtain ⟨_, _, _, _, _, p, q, rfl, rfl⟩ := h
  obtain ⟨_, _, _, _, _, p', q', rfl, rfl⟩ := h'
  obtain ⟨_, a, b, c⟩ := p.move_left p' g
  obtain ⟨_, x, y, z⟩ := q.move_right q' a
  exact ⟨_, x, b.vertical y, z, by rw [assoc, ←y.comm, ←assoc, c]⟩

end CategoryTheory.HorizontalBar.IsTripleComposite
end

structure Geometry.ExoticSphere.HorizontalDescent.RestorationData
    (SA VA G L : CategoryTheory.BigradedDG.Morita.DGAlgebra) where
  source : CategoryTheory.HorizontalBar.BarAlgebra
  upperCorner : CategoryTheory.HorizontalBar.BarAlgebra
  lowerCorner : CategoryTheory.HorizontalBar.BarAlgebra
  target : CategoryTheory.HorizontalBar.BarAlgebra
  upperLeg : DerivedHom source upperCorner
  lowerLeg : DerivedHom source lowerCorner
  upperMap : DerivedHom upperCorner target
  lowerMap : DerivedHom lowerCorner target
  bridgeObj : CategoryTheory.BigradedDG.Morita.DGAlgebra
  bridgeClass : CategoryTheory.HorizontalBar.BimoduleClass upperCorner.rev lowerCorner bridgeObj
  comparison : DerivedHom bridgeObj (target.obj 1)
  comparisonSquare : CategoryTheory.HorizontalBar.ComparisonSquare upperLeg lowerLeg upperMap lowerMap bridgeClass comparison

  crossSource : CategoryTheory.HorizontalBar.BarAlgebra
  crossTarget : CategoryTheory.HorizontalBar.BarAlgebra
  crossMap : DerivedHom crossSource crossTarget
  exteriorLeft : CategoryTheory.HorizontalBar.BarAlgebra
  exteriorRight : CategoryTheory.HorizontalBar.BarAlgebra

  centralMiddle : CategoryTheory.BigradedDG.Morita.DGAlgebra
  centralClass : CategoryTheory.HorizontalBar.BimoduleClass exteriorLeft upperCorner SA
  centralTargetClass : CategoryTheory.HorizontalBar.BimoduleClass exteriorLeft target VA
  centralExtension : DerivedHom SA centralMiddle
  centralComparison : DerivedHom centralMiddle VA
  factors_central : CategoryTheory.HorizontalBar.FactorsThroughExtension (𝟙 _) upperMap centralClass centralTargetClass centralExtension centralComparison

  lowerSource : CategoryTheory.BigradedDG.Morita.DGAlgebra
  lowerMiddle : CategoryTheory.BigradedDG.Morita.DGAlgebra
  lowerTarget : CategoryTheory.BigradedDG.Morita.DGAlgebra
  lowerClass : CategoryTheory.HorizontalBar.BimoduleClass lowerCorner.rev crossSource lowerSource
  lowerTargetClass : CategoryTheory.HorizontalBar.BimoduleClass target.rev crossTarget lowerTarget
  lowerExtension : DerivedHom lowerSource lowerMiddle
  lowerComparison : DerivedHom lowerMiddle lowerTarget
  factors_lower : CategoryTheory.HorizontalBar.FactorsThroughExtension (CategoryTheory.HorizontalBar.reverseMap lowerMap) crossMap lowerClass lowerTargetClass lowerExtension lowerComparison

  upperObj : CategoryTheory.BigradedDG.Morita.DGAlgebra
  upperClass : CategoryTheory.HorizontalBar.BimoduleClass crossTarget.rev exteriorRight upperObj
  partialClass : CategoryTheory.HorizontalBar.BimoduleClass target.rev exteriorRight G
  includeLower : DerivedHom lowerTarget G
  includeUpper : DerivedHom upperObj G
  partialComposition : CategoryTheory.HorizontalBar.IsComposite lowerTargetClass upperClass partialClass includeLower includeUpper

  fullClass : CategoryTheory.HorizontalBar.BimoduleClass exteriorLeft exteriorRight L
  includeCentral : DerivedHom VA L
  restore : DerivedHom G L
  fullComposition : CategoryTheory.HorizontalBar.IsComposite centralTargetClass partialClass fullClass includeCentral restore

namespace Geometry.ExoticSphere.HorizontalDescent.RestorationData
variable {SA VA G L : CategoryTheory.BigradedDG.Morita.DGAlgebra} (s : RestorationData SA VA G L)

structure PartialComposition where
  partialSource : CategoryTheory.BigradedDG.Morita.DGAlgebra
  partialSourceClass : CategoryTheory.HorizontalBar.BimoduleClass s.lowerCorner.rev s.exteriorRight partialSource
  sourceLower : DerivedHom s.lowerSource partialSource
  sourceUpper : DerivedHom s.upperObj partialSource
  partialSource_isComposite : CategoryTheory.HorizontalBar.IsComposite s.lowerClass (s.upperClass.restrictLeft (CategoryTheory.HorizontalBar.reverseMap s.crossMap)) partialSourceClass sourceLower sourceUpper

  lowerMiddleClass : CategoryTheory.HorizontalBar.BimoduleClass s.target.rev s.crossTarget s.lowerMiddle
  isExtensionH : CategoryTheory.HorizontalBar.IsExtension (CategoryTheory.HorizontalBar.reverseMap s.lowerMap) s.crossMap s.lowerClass lowerMiddleClass s.lowerExtension
  isClassMapH : CategoryTheory.HorizontalBar.IsClassMap lowerMiddleClass s.lowerTargetClass s.lowerComparison
  partialMiddle : CategoryTheory.BigradedDG.Morita.DGAlgebra
  partialMiddleClass : CategoryTheory.HorizontalBar.BimoduleClass s.target.rev s.exteriorRight partialMiddle
  middleLower : DerivedHom s.lowerMiddle partialMiddle
  middleUpper : DerivedHom s.upperObj partialMiddle
  partialMiddle_isComposite : CategoryTheory.HorizontalBar.IsComposite lowerMiddleClass s.upperClass partialMiddleClass middleLower middleUpper

  extendPartial : DerivedHom partialSource partialMiddle
  splice : CategoryTheory.HorizontalBar.IsComposite (CategoryTheory.HorizontalBar.cographClass s.lowerMap) partialSourceClass partialMiddleClass partialMiddleClass.left extendPartial
  h_sourceLower : s.lowerExtension ≫ middleLower = sourceLower ≫ extendPartial
  h_sourceUpper : sourceUpper ≫ extendPartial = middleUpper

  comparePartial : DerivedHom partialMiddle G
  isClassMap : CategoryTheory.HorizontalBar.IsClassMap partialMiddleClass s.partialClass comparePartial
  bc : DerivedBaseChange s.lowerComparison middleLower s.includeLower comparePartial
  k_sourceUpper : middleUpper ≫ comparePartial = s.includeUpper

lemma has_partialComposition [CategoryTheory.HorizontalBar.RealizationBaseChange]
    [HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra] :
    Nonempty s.PartialComposition := by
  obtain ⟨_, _, _, _, zero⟩ :=
    CategoryTheory.HorizontalBar.IsComposite.exists_composite s.lowerClass
    (s.upperClass.restrictLeft (CategoryTheory.HorizontalBar.reverseMap s.crossMap))
  obtain ⟨t, push, c⟩ := s.factors_lower
  obtain ⟨_, _, _, _, one⟩ :=
    CategoryTheory.HorizontalBar.IsComposite.exists_composite t s.upperClass
  obtain ⟨_, u, _, _, r, l, e⟩ := show CategoryTheory.HorizontalBar.IsExtension _ _ _ _ _ from push

  obtain ⟨_, zp, i, _⟩ :=
    r.isComposite.rotate_left (CategoryTheory.HorizontalBar.IsComposite.graphClass s.upperClass
        s.crossMap) zero

  rw [id_comp] at zp
  obtain ⟨_, splice, j, hq⟩ := l.cographClass.rotate zp one
  rw [one.left] at splice
  obtain ⟨_, cast, bc, kq⟩ := one.move_left s.partialComposition c
  exact ⟨⟨_, _, _, _, zero, t, push, c, _, _, _, _, one, _, splice,
    by rw [←e,assoc,←j,←assoc,i],hq,_,cast,bc,kq⟩⟩

namespace PartialComposition
variable {s} [HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra]

lemma extendPartial_derivedBaseChange [CategoryTheory.HorizontalBar.RealizationBaseChange] (t : s.PartialComposition) :
    DerivedBaseChange (CategoryTheory.HorizontalBar.evalOne s.lowerMap) t.partialSourceClass.left
      t.partialMiddleClass.left t.extendPartial := by
  rw [←CategoryTheory.HorizontalBar.cographClass.right]
  exact t.splice.bc.flip

omit [HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra] in
lemma advance (t : s.PartialComposition) :
    t.sourceLower ≫ t.extendPartial ≫ t.comparePartial = s.lowerExtension ≫ s.lowerComparison ≫
      s.includeLower := by
  rw [← assoc, ←t.h_sourceLower, assoc, t.bc.comm]

omit [HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra] in
lemma advanceB (t : s.PartialComposition) :
    t.sourceUpper ≫ t.extendPartial ≫ t.comparePartial = s.includeUpper := by
  rw [← assoc, t.h_sourceUpper, t.k_sourceUpper]

end PartialComposition

structure FullComposition extends s.PartialComposition where
  source : CategoryTheory.BigradedDG.Morita.DGAlgebra
  sourceClass : CategoryTheory.HorizontalBar.BimoduleClass s.exteriorLeft s.exteriorRight source
  sourceCentral : DerivedHom SA source
  sourcePartial : DerivedHom partialSource source
  source_isComposite : CategoryTheory.HorizontalBar.IsComposite (s.centralClass.restrictRight s.upperLeg) (partialSourceClass.restrictLeft (CategoryTheory.HorizontalBar.reverseMap s.lowerLeg)) sourceClass sourceCentral sourcePartial

  centralMiddleClass : CategoryTheory.HorizontalBar.BimoduleClass s.exteriorLeft s.target s.centralMiddle
  isRightExtensionA : CategoryTheory.HorizontalBar.IsRightExtension s.upperMap s.centralClass centralMiddleClass s.centralExtension
  isClassMapA : CategoryTheory.HorizontalBar.IsClassMap centralMiddleClass s.centralTargetClass s.centralComparison

  middle : CategoryTheory.BigradedDG.Morita.DGAlgebra
  middleClass : CategoryTheory.HorizontalBar.BimoduleClass s.exteriorLeft s.exteriorRight middle
  middleCentral : DerivedHom s.centralMiddle middle
  middlePartial : DerivedHom partialMiddle middle
  middle_isComposite : CategoryTheory.HorizontalBar.IsComposite centralMiddleClass partialMiddleClass middleClass middleCentral middlePartial

  sourceBridge : DerivedHom s.bridgeObj source
  source_isTripleComposite : CategoryTheory.HorizontalBar.IsTripleComposite s.centralClass s.bridgeClass partialSourceClass sourceClass sourceCentral sourceBridge sourcePartial
  middleBridge : DerivedHom (s.target.obj 1) middle
  middle_isTripleComposite : CategoryTheory.HorizontalBar.IsTripleComposite s.centralClass (CategoryTheory.HorizontalBar.restrictedRegular s.upperMap s.lowerMap) partialSourceClass middleClass
    (s.centralExtension ≫ middleCentral) middleBridge (extendPartial ≫ middlePartial)

  target : CategoryTheory.BigradedDG.Morita.DGAlgebra
  targetClass : CategoryTheory.HorizontalBar.BimoduleClass s.exteriorLeft s.exteriorRight target
  targetCentral : DerivedHom VA target
  targetPartial : DerivedHom partialMiddle target
  target_isComposite : CategoryTheory.HorizontalBar.IsComposite s.centralTargetClass partialMiddleClass targetClass targetCentral targetPartial

  extendBridge : DerivedHom source middle
  isClassMap_extendBridge : CategoryTheory.HorizontalBar.IsClassMap sourceClass middleClass extendBridge
  bc_extendBridge : DerivedBaseChange s.comparison sourceBridge middleBridge extendBridge
  sourceCentral_extendBridge : sourceCentral ≫ extendBridge = s.centralExtension ≫ middleCentral
  sourcePartial_extendBridge : sourcePartial ≫ extendBridge = extendPartial ≫ middlePartial

  compareCentral : DerivedHom middle target
  isClassMap_compareCentral : CategoryTheory.HorizontalBar.IsClassMap middleClass targetClass compareCentral
  bc_compareCentral : DerivedBaseChange s.centralComparison middleCentral targetCentral compareCentral
  sourcePartial_compareCentral : middlePartial ≫ compareCentral = targetPartial

  compareLower : DerivedHom target L
  isClassMap_compareLower : CategoryTheory.HorizontalBar.IsClassMap targetClass s.fullClass compareLower
  bc_compareLower : DerivedBaseChange comparePartial targetPartial s.restore compareLower
  sourceCentral_compareLower : targetCentral ≫ compareLower = s.includeCentral

lemma has_fullComposition [CategoryTheory.HorizontalBar.RealizationBaseChange]
    [HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra] :
    Nonempty s.FullComposition := by
  obtain ⟨t⟩ := s.has_partialComposition
  obtain ⟨a, b, c⟩ := s.factors_central
  obtain ⟨_, _, _, _, start⟩ := CategoryTheory.HorizontalBar.IsComposite.exists_composite
    (s.centralClass.restrictRight s.upperLeg) (t.partialSourceClass.restrictLeft (CategoryTheory.HorizontalBar.reverseMap s.lowerLeg))
  obtain ⟨_, _, _, _, sharp⟩ :=
    CategoryTheory.HorizontalBar.IsComposite.exists_composite a t.partialMiddleClass
  obtain ⟨_, _, _, _, mix⟩ :=
    CategoryTheory.HorizontalBar.IsComposite.exists_composite s.centralTargetClass
      t.partialMiddleClass

  obtain ⟨_, zero⟩ :=
    CategoryTheory.HorizontalBar.IsTripleComposite.join s.comparisonSquare.isComposite
      (CategoryTheory.HorizontalBar.IsComposite.cographClass s.centralClass s.upperLeg)
    (CategoryTheory.HorizontalBar.IsComposite.graphClass t.partialSourceClass s.lowerLeg) start
  rw [id_comp, id_comp] at zero
  obtain ⟨_, one⟩ :=
    CategoryTheory.HorizontalBar.IsTripleComposite.join
      (CategoryTheory.HorizontalBar.restrictedRegular.isComposite s.upperMap s.lowerMap)
    b.pure.isComposite t.splice sharp

  obtain ⟨_, cu, bu, x, y⟩ := zero.move one s.comparisonSquare.isClassMap
  obtain ⟨_, cv, bv, w⟩ := sharp.move_left mix c
  obtain ⟨_, cz, bz, j⟩ := mix.move_right s.fullComposition t.isClassMap

  exact ⟨⟨t, _, _, _, _, start, _, b.pure, c, _, _, _, _, sharp,
    _, zero, _, one, _, _, _, _, mix,
    _, cu, bu, x, y, _, cv, bv, w, _, cz, bz, j⟩⟩

namespace FullComposition
variable {s} (o : s.FullComposition)

lemma via_compareCentral :
    o.sourcePartial ≫ o.extendBridge ≫ o.compareCentral = o.extendPartial ≫ o.targetPartial := by
  rw [←assoc, o.sourcePartial_extendBridge, assoc, o.sourcePartial_compareCentral]

lemma markedZigzag :
    o.extendPartial ≫ o.comparePartial ≫ s.restore = o.sourcePartial ≫ o.extendBridge ≫
      o.compareCentral ≫ o.compareLower := by
  rw [←assoc o.extendBridge, ←assoc o.sourcePartial, o.via_compareCentral, assoc,
      o.bc_compareLower.comm]

lemma advanceA :
    o.sourceCentral ≫ o.extendBridge ≫ o.compareCentral ≫ o.compareLower = s.centralExtension ≫
      s.centralComparison ≫ s.includeCentral := by
  rw [←assoc, o.sourceCentral_extendBridge, assoc, ←assoc o.middleCentral,
      ←o.bc_compareCentral.comm, assoc, o.sourceCentral_compareLower]

variable [CategoryTheory.HorizontalBar.RealizationBaseChange]

lemma preservesAdNilpotence_h :
    CategoryTheory.HorizontalBar.PreservesAdNilpotence o.extendPartial :=
  o.splice.preservesAdNilpotence_right

lemma preservesAdNilpotence_extendBridge :
    CategoryTheory.HorizontalBar.PreservesAdNilpotence (o.sourcePartial ≫ o.extendBridge) := by
  rw [o.sourcePartial_extendBridge]
  exact o.preservesAdNilpotence_h.comp o.middle_isComposite.preservesAdNilpotence_right

lemma preservesAdNilpotence_compareCentral :
    CategoryTheory.HorizontalBar.PreservesAdNilpotence (o.sourcePartial ≫ o.extendBridge ≫
        o.compareCentral) := by
  rw [o.via_compareCentral]
  exact o.preservesAdNilpotence_h.comp o.target_isComposite.preservesAdNilpotence_right

end FullComposition
end Geometry.ExoticSphere.HorizontalDescent.RestorationData

end

end OAI
