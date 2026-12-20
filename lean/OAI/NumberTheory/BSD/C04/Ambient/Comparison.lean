module

public import OAI.NumberTheory.BSD.C04.Ambient.Model
public import OAI.NumberTheory.BSD.C04.Specified
public import OAI.NumberTheory.BSD.C04.Canon.Pair
public import OAI.NumberTheory.BSD.C04.RLim.FLim

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.C02

namespace OAI.NumberTheory.BSD.C04

/-- Closure hypotheses on a family of flag tests. -/
structure TestClosed {N : Type*} {L : N → Type*} [∀ n, RankLat (L n)]
    (Sp : (∀ n, F (L n)) → Prop) : Prop where
  zero : Sp (fun _ => 0)
  shift {f} : Sp f → ∀ t, Sp (fun n => shift (f n) t)
  dil {f} : Sp f → ∀ t, Sp (fun n => dil t (f n))
  sup {f g} : Sp f → Sp g → Sp (fun n => f n ⊔ g n)

class ComparisonGap : Prop where
  compare {I N : Type} {u : Ultrafilter I} [UFree u] {π : I → N} {K : N → NF}
    {A B : ∀ n, CA (K n)} (P : ∀ n, Pair (A n) (B n))
    {Sp : (∀ n, F (A n).L) → Prop} (hSp : TestClosed Sp)
    {s : I → ℝ} {C : ∀ i, (B (π i)).L}
    (hC : GoodCuts u (fun i => B (π i)) s C)
    (h : RestrictionOK u π (fun i x => dil (s i) ((P (π i)).G x)) C Sp)
    {m : ℝ} (hm : 0 < m)
    (M : FirstModel u (fun i => A (π i)) (fun _ => m))
    (T : SecondModel u (fun i => B (π i)) m s C) :
    ∃ S : SpecSet M.a.L,
      (∀ f, Sp f → RLim.FCapped u (fun i => f (π i)) →
        ∃ y, M.r₁.FLim2 (fun i => f (π i)) y ∧ S.flag y) ∧
      ∃ p : Match M.a T.a S, ∀ v, LocalMatch p v

end OAI.NumberTheory.BSD.C04
