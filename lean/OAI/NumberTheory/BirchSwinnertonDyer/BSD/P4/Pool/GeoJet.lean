module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Pack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws

/-!
# Geometric maps on packed jet coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log Pack

variable {C : Context} (P : Pool C) (V W : Primary) (p : Nat.Primes)
    (f : Coeff.GeoMap V.obj W.obj) (x : V.dR p)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y : ι → W.dR p) (h : f.DRFormula x a y)
include h

lemma jetD_dmap :
    (P.jetD V p).col x ≫ (P.dmap V W f).finite p =
      ∑ i, (P.alphaHom (a i)).toFinite p ≫ (P.jetD W p).col (y i) := by
  apply (((P.has_jetD V p).col x).comp ((P.has_dmap V W f).finite p)).eq_of_eq
    ((armedFinite C p).sep P)
    (Patch.Has.sum _ (fun i _ => ((P.has_alphaHom (a i)).map (C.R.af p)).comp
      ((P.has_jetD W p).col (y i))))
  intro n
  rw [(P.trial n).jetD_dmap V W p f x a y h]
  exact Finset.sum_congr rfl (fun i _ => by rw [← Bead.alpha_jet _ _ (Or.inl rfl)])

lemma jetJ_jmap :
    (P.jetJ V p).col (V.tan p x) ≫ (P.jmap V W f).finite p =
      ∑ i, (P.alphaHom (a i)).toFinite p ≫ (P.jetJ W p).col (W.tan p (y i)) := by
  have sq := congrArg (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).map
    (P.projJ_jmap V W f)
  rw [Functor.map_comp,Functor.map_comp] at sq
  change (P.projJ V).finite p ≫ (P.jmap V W f).finite p =
    (P.dmap V W f).finite p ≫ (P.projJ W).finite p at sq
  rw [← jetD_projJ,Category.assoc,sq,← Category.assoc,P.jetD_dmap V W p f x a y h,
    Preadditive.sum_comp]
  simp only [Category.assoc, jetD_projJ]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
