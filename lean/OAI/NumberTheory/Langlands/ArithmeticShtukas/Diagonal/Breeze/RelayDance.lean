module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Relay
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra

/-!
# Dancing in the limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open Filter
open scoped Ac Topology

variable {N : Ac.{0}} [Tensor N] {I : Type} {U : UFrame I}
  {P Q : I → WireSys N} {D E : WireSys N}
  (u : WireSys.UL U P D) (v : WireSys.UL U Q E)
variable {S : Store.{0}} {B : ChartBook S} {M : PackOn B N}
  (A : ∀ i, (P i).Amplifier M (Q i))
variable {T : I → Store.{0}} (ρ : ∀ i, S.Hom (T i))

def hopUL (U : UFrame I) : S.Hom (U.store T) where
  region r := U.cls fun i => (ρ i).region r
  move m := U.cls fun i => (ρ i).move m
  bot := by ultra with i; exact (ρ i).bot
  inf r s := by ultra with i; exact (ρ i).inf r s
  sup r s := by ultra with i; exact (ρ i).sup r s
  tiny ht := by ultra with i; exact (ρ i).tiny ht
  one := by ultra with i; exact (ρ i).one
  mul m n := by ultra with i; exact (ρ i).mul m n
  act m r := by ultra with i; exact (ρ i).act m r
  agree h := by ultra with i; exact (ρ i).agree h

theorem relayDance
    {L : ∀ i X, Storage (T i) ((Q i).pred X)}
    (W : ∀ X, Storage (U.store T) (E.pred X))
    (move : ∀ X (m : ∀ i, (T i).Move) (p : ∀ i, (Q i).pred X),
      (W X).move (U.cls m) (v.cls p) = v.cls (fun i => (L i X).move (m i) (p i)))
    (h : ∀ i, (A i).Dances (ρ i) (L i)) :
    (relay u v A).Dances (hopUL ρ U) W where
  support {X} c p := by
    obtain ⟨p, rfl⟩ := u.surj p
    intro m n hm
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨n, rfl⟩ := U.cls_surjective n
    rw [relay_close, move, move]
    exact v.cls_congr (((U.store_agree T _ m n).mp hm).mono fun i hi =>
      (h i).support c (p i) hi)
  equiv {m a b} k X p := by
    obtain ⟨p, rfl⟩ := u.surj p
    change (W X).move (U.cls fun i => (ρ i).move m) _ = _
    rw [PackOn.relocate, ← u.cls_map, relay_close, relay_close, move]
    exact congrArg _ (funext fun i => (h i).equiv k (p i))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
