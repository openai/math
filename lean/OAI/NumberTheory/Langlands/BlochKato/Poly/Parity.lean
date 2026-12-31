module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Peel
public import OAI.NumberTheory.Langlands.BlochKato.CentralParamBasic
public import OAI.NumberTheory.Langlands.BlochKato.CentralMultiplicity
public import OAI.NumberTheory.Langlands.Harmonic.Basic

import OAI.NumberTheory.Langlands.Param.FactorMap
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.Representative
import OAI.NumberTheory.Langlands.FRep.Unitary
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.AntiHom.Parity
import OAI.NumberTheory.Langlands.BlochKato.Poly.Real
import OAI.NumberTheory.Langlands.BlochKato.Poly.EvenPart.SquareParam

/-!
# Parity at a simple

If the simple geometric representation has a symmetric perfect
Tate form, then so does its central parameter (trivial multiplier).
Indeed its symmetric square contains 1. Thus it has real structure;
the quaternionic symmetry on harmonics then shows the order even.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open GlobalLanglandsGroup GaloisReciprocity

variable [PeriodRings] [GeoAPI]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [SatakeAPI K] [Weak K] [LiftAPI K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)}

open EvenPart

lemma square_contains_one
    (g : X.Geometric) (s : X.Simple)
    (h : Polarizable X (cycloPow F p 1) 1) :
    ∃ P, square (centralParam K e ι X) = P + 1 := by
  obtain ⟨f,hf⟩ := (polarization_iff X s _).mp h
  have d := (FRep.Hom.shortExact_ker f hf).ses
  have g₂ := (g.tensor g).of_embeds (embeds X)
  have sat := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.satake K e ι (g₂.of_subquotient d.isSubquotient_left)
  have t : Satake ι (FRep.line (cycloPow F p 1))
      ((1 : Param (ZF K e)).twist 1) := by
    have z := (Satake.one K e ι).tate 1
    rw [Int.cast_one] at z
    exact z.of_char (by ext; simp [FRep.tate])
  have eq := (EvenPart.satake (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.satake K e ι g)).right_unique
    ((sat.prod t).of_char (by rw [d.char,FRep.char_prod]))
  rw [centralParam,EvenPart.dual,EvenPart.twist,eq,show (-1/2 + -1/2 : ℂ) = -1 by norm_num,
    Param.add_twist,← Param.twist_add,add_neg_cancel,Param.twist_zero,
    Param.dual_add,Param.dual_one]
  exact ⟨_,rfl⟩

omit [PeriodRings] [GeoAPI] in
lemma recover {G : Type} [Group G] [TopologicalSpace G]
    (P Q : Param G) (s : Q.rep.Simple) (u : Q.rep.UNITARY)
    (eq : square Q = P + 1) : Polarizable Q.rep 1 1 := by
  obtain ⟨f,hf⟩ := embeds Q.rep
  have ss := (u.tensor u).semisimple.of_injective f hf
  let L : FRep ℂ G := FRep.line 1
  have t : L.Semisimple := (FRep.simple_line _).semisimple
  have iso := (ss.iso_iff_char_eq (P.semisimple_rep.prod t)).mpr (by
    have c : (evenPart Q.rep).char = (P + 1).char := by
      rw [← eq,square,FRep.char_toParam]
    rw [c]; ext; simp [L])
  obtain ⟨a⟩ := iso
  exact (polarization_iff _ s _).mpr
    ⟨(P.rep.snd L).comp a.toIntertwiningMap,
      (P.rep.shortExact_prod L).surjective.comp a.surjective⟩

public theorem simpleParity [LocalWDData]
    (H : Harmonic K) [CentralMultiplicity H.toHilbRep] : SimpleParity := by
  intro F _ _ p _ ι X g w s pol
  let e := ClosureHom.of (algebraMap ℚ F)
  let R := (centralParam K e ι X).rep
  have s₀ := (aut_simple_iff K e ι g).mpr s
  have sr : R.Simple := by
    change (centralParam K e ι X).Simple
    rwa [centralParam,Param.simple_dual,Param.simple_twist]
  have u : R.UNITARY := centralParam.unitary K e g w
  obtain ⟨P,eq⟩ := square_contains_one K e (ι := ι) g s pol
  obtain ⟨j,hi,hc⟩ := (recover P _ sr u eq).real sr u
  let c : R ≃ₗ⋆[ℂ] R := { j with invFun := j, left_inv := hi, right_inv := hi }
  rw [← (CentralMultiplicity.mult (H := H.toHilbRep) e g w R u
    (.inl (Param.char_rep _))).2]
  exact Even.natCast (AntiHom.even _ _ c H.quat.J.toLinearEquiv hc
    (fun g => H.commute _) hi H.quat.sq)

end OAI.NumberTheory.Langlands.BlochKato.Poly
