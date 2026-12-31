module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Atlas.System
public import OAI.NumberTheory.Langlands.LocalLaws
import OAI.NumberTheory.Langlands.LocalRam
import OAI.NumberTheory.Langlands.LocalArc.CorrectFinite
import OAI.NumberTheory.Langlands.LocalArc.FiniteExtension

/-!
# Finite local laws from an atlas
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Atlas K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : FinPlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

namespace Atlas

private lemma inW (x : P.D) : (x : ZF K ι) ∈ range P.locW ↔ x ∈ (chart P).S.W := by
  constructor
  · rintro ⟨y,hy⟩
    let y' : (chart P).S.W := y
    have : y'.val = x := Subtype.ext ((locW_eq P y').symm.trans hy)
    exact this ▸ y'.2
  · exact fun hx => ⟨_,locW_eq P ⟨x,hx⟩⟩

private lemma move : b.MovesFinite where
  weil_iff z := by
    have h (hz : z ∈ Q.D) := (inW (b.map ⟨z,hz⟩)).trans
      (((finite.moves b).weil ⟨z,hz⟩).trans (inW ⟨z,hz⟩).symm)
    simp only [b.coe_map] at h
    constructor
    · rintro ⟨y,hy⟩
      exact (h ((b.map_mem_iff z).mp (hy ▸ P.locFin_mem _))).mp ⟨y,hy⟩
    · rintro ⟨y,hy⟩
      exact (h (hy ▸ Q.locFin_mem _)).mpr ⟨y,hy⟩
  inner := by
    obtain ⟨t,ht⟩ := (finite.moves b).inner
    exact ⟨t,fun u => by rw [locSU_eq,locSU_eq,← b.coe_map]; exact congrArg Subtype.val (ht u)⟩

scoped instance : FullLocalMoveFinite K := ⟨move⟩


open UpperRam

private lemma proj (P : Prolong K ι v) (r) :
    (ram r).map ((LocalWeil.toGalois _).comp P.proj).toMonoidHom =
      AbsGal.upper v.Comp r := by
  have : (ram r).map P.proj.toMonoidHom = ram r := (chart P).image r
  rw [← LocalWeil.map_ram,← this,Subgroup.map_map]
  rfl

private lemma comap (r) :
    (ram r).comap b.mapW.toMonoidHom = ram (Ram.psi v.Comp w.Comp r) := by
  ext x
  let y : (chart Q).S.W := x
  let z : (chart P).S.W := b.mapW x
  have h : (z : P.D) = b.map y := by
    apply Subtype.ext
    exact (locW_eq P z).symm.trans
      ((b.locW_mapW x).trans ((congrArg b.a.map (locW_eq Q y)).trans (b.coe_map _).symm))
  refine ((chart P).layer_mem _ z).symm.trans (Iff.trans ?_ ((chart Q).layer_mem _ y))
  rw [h]
  exact (finite.moves b).layer _ _

variable [Ram.ExtensionLaws]

scoped instance : FullLocalRam K where
  proj := proj
  extension b := b.extension_of_ram (proj _) (comap b)

scoped instance : FullFiniteContact K where
  formula P := by
    obtain ⟨r,⟨c⟩⟩ := rat_arc P
    obtain ⟨c,h,-⟩ := c.exists_strictFinite
    exact c.finite_contact_extension h (FullLocalRam.extension c)
      c.absDegree_eq (finite.anchor r)

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Atlas
