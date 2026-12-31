module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.EvenPart.Square
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Satake
public import OAI.NumberTheory.Langlands.ParamTwist
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Newton

/-!
# Satake and symmetric squares
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly.EvenPart

open Extensions

section

variable {G : Type} [Group G] [TopologicalSpace G]

lemma cont (P : Param G) : (evenPart P.rep).IsContinuous :=
  (P.isContinuous_rep.tensor P.isContinuous_rep).of_embeds (embeds _)

def square (P : Param G) := (evenPart P.rep).toParam (cont P)

lemma character (P : Param G) (g) :
    (square P).char g = 2⁻¹ * (P.char g ^ 2 + P.char (g ^ 2)) := by
  rw [square,FRep.char_toParam,char,P.char_rep]

lemma dual [ContinuousInv G] (P : Param G) : square P.dual = (square P).dual := by
  ext
  simp [character]

open HasTime

lemma twist [HasTime G] (P : Param G) (s : ℂ) :
    square (P.twist s) = (square P).twist (s+s) := by
  ext g
  simp only [character,Param.char_twist,sq,time_mul,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  ring

end

open GlobalLanglandsGroup GaloisReciprocity

lemma satake {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal F)} {P : Param (ZF K e)}
    (h : Satake ι X P) :
    Satake ι (evenPart X) (square P) := by
  filter_upwards [h] with v hv
  have k (n : ℕ) := congrArg (Multiset.powerSum · n) hv
  simp only [Param.gFrobRoots,Param.roots,FRep.gFrobRoots,
    Multiset.powerSum_map,FRep.powerSum_roots,Param.char_rep] at k
  refine Multiset.eq_of_all_powerSum_eq _ _ (fun n => ?_)
  rw [Param.gFrobRoots,Param.roots,FRep.gFrobRoots,
    Multiset.powerSum_map,FRep.powerSum_roots,FRep.powerSum_roots,
    Param.char_rep,character,char,map_mul,map_inv₀,map_ofNat,map_add,map_pow,
    ← pow_mul,← pow_mul,k,k]

end OAI.NumberTheory.Langlands.BlochKato.Poly.EvenPart
