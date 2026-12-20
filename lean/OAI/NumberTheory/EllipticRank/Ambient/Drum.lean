module

public import OAI.NumberTheory.EllipticRank.Geo.Env
public import OAI.NumberTheory.EllipticRank.Inv.Scale
public import OAI.NumberTheory.EllipticRank.Oracle.Spec
public import OAI.NumberTheory.RankCircuits.Cash.L.NSA

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

namespace Drum

open Geo (N0)

def J := N0 ^ 6
def M := (2 : ℕˢ) ^ J
def H := (M : ℝˢ) ^ (J ^ 4)
@[trop_unfold] abbrev G := EjN 55
@[trop_unfold] abbrev l := EjN 15
@[trop_unfold] abbrev L := Ej 16
@[trop_unfold] abbrev B := Ej 1

theorem core :
    1 ≤ logHorizonCore ∧ logHorizonCore ≤ (N0 : ℝˢ)^5 := by
  refine ⟨by trop [logHorizonCore_pos,toLogHorizonCore (i := 0) (by decide)], ?_⟩
  have n : 1 ≤ (N0 : ℝˢ) := by trop
  unfold logHorizonCore
  lcash [Geo.hlog_N0_trigger,Geo.hlog_n_trigger]

@[trop_trigger hnatCast] theorem jtr : (J : ℝˢ) = (N0 : ℝˢ)^6 := hnatCast_pow _ _

theorem age : 1 ≤ logHorizonCore ∧ logHorizonCore ≺ (J : ℝˢ) := by
  rw [jtr]
  trop [core]

theorem width : Oracle.width ≤ (M : ℝˢ) := by
  unfold Oracle.width M J
  have n : 1000000 ≤ (N0 : ℝˢ) := by trop
  have h : 1 ≤ hlog horizonH ∧ hlog horizonH ≤ 2 * (N0 : ℝˢ)^5 := by
    have m : horizonH ≤ hexp logHorizonCore * 2 := by lcash [core,horizonH_bounds]
    constructor <;> lcash [core,horizonH_bounds]
  have h' : hexp (17/16 * hlog (hlog horizonH)) ≤ (N0 : ℝˢ)^6 / 2 := by lcash
  lcash

theorem logM : 0 < (M : ℝˢ) ∧ hlog M = (J : ℝˢ)*hlog 2 := by
  unfold M; constructor <;> lcash

theorem logH : 0 < H ∧ hlog H = (J : ℝˢ)^4 * hlog M := by
  have := logM.1
  unfold H; constructor <;> lcash

theorem large : Q 2000000000 ≤ (M : ℝˢ) ∧ (M : ℝˢ) ≤ H := by
  constructor
  · have a : 1 ≤ Q 2000000000 := by trop
    have b : hlog (Q 2000000000) ≤ (J : ℝˢ)/2 := by trop
    unfold M
    lcash
  · have e : hlog M ≤ hlog H := by trop [logM,logH,hlog_two]
    lcash [logH.1]

theorem gap : H^10000 ≤ hexp ((N0 : ℝˢ)^40) := by
  have e : 10000 * hlog H ≤ (N0 : ℝˢ)^40 := by trop [logM,logH,hlog_two]
  lcash [logH.1]

def On (I : Hy Inv.Scale) : Prop :=
  ★(I.J) = J ∧ ★(I.l) = l ∧ ★(I.G) = G ∧ ★(I.M) = M ∧ ★(I.B) = B ∧ ★(I.L) = L

theorem On.h {I} (h : On I) : ★(I.H) = H := by
  unfold H
  rw [←h.1,←h.2.2.2.1]
  standardize; rfl

theorem start : ∃ I, On I := by
  have a : 10^6 ≤ J := by exact_mod_cast (show (10 : ℝˢ)^6 ≤ J by trop)
  have b : J ≤ l := by exact_mod_cast (show (J : ℝˢ) ≤ l by trop)
  have c : (l : ℝˢ)^32 ≤ L := by trop
  have d : L^32 ≤ G := by trop
  have e : (G : ℝˢ)^64 ≤ M := by trop [large]
  have f : M ≤ 2^J := le_refl _
  have g : B ≤ l := by trop
  have h : 1 ≤ B := by trop
  unfold On
  standardize with a b c d e f g h
  exact ⟨⟨_,_,_,_,_,_,a,b,c,d,e,f,g,h⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Drum
end OAI.NumberTheory.EllipticRank.Casting
