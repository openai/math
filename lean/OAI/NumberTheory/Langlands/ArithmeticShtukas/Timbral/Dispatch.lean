module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Shipment
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Charter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Address.Coin
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Measure

/-!
# Dispatch of coins through welcoming endpoints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open CategoryTheory.Langlands
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)
open Showroom
open scoped WindowOp
variable (v : t.Valid)
variable {I : Type} (U : UFrame I) (x : I → Host l y) (a : Host.Posts x)
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
open Supply
variable [VelocityKit.{0}]
variable (z : I → Badge → ℕ) (A : Badges)

variable {t U x a z A}

theorem Aura.dispatch {f : Face} {r : ℝ} (o : t.Aura U f x z A r)
    (c : m.Charter s)
    {w g₀} (welcome : Host.Welcomes U f x a w g₀) (fits : Terrain.Fits f g₀)
    {b : t.bids x z A} (on : ∀ᶠ i in U.f, t.YearOn (x i) (b i))
    (hb : t.Auth U x z A r b)
    {q : ActualCut x z A m}
    (hq : FAuth m (Host.era U x) (Host.floors x w) (fun j => z j.1) A r q)
    {d : I → ℝ} (wide : ∀ i, 1 ≤ d i) (pos : ∀ i, 0 < d i) :
    t.Arrives v U x a (dues x z A B) (t.coins x g z A d pos b) (wages x g z A d pos q) := by
  have paved i : ∃ ps,
      washYear (x i) v (fun j => a ⟨i,j⟩) (pos i) (genRed (d i) (b i)) = t.pave (x i) ps :=
    ((t.scene (x i).1.a (x i).2).single.onto
      (washYear (x i) v (fun j => a ⟨i,j⟩) (pos i) (genRed (d i) (b i)))).imp fun _ h => Eq.symm h
  choose ps hp using paved
  let k : ActualPass x z A d m := fun j => ps j.1 j.2
  have hm := o.ep v welcome fits on hb hq wide pos k (.of_forall hp)
  refine (t.arrives_distributed v U x a _ _ _ (tokens x g z A d pos k) ?_).mpr ?_
  · filter_upwards [on] with i hi
    have addr : t.Address v (x i).1.a (x i).2 (fun j => a ⟨i,j⟩) (pos i)
      (genRed (d i) (b i)) (ps i) := ⟨hi _ _, hp i⟩
    exact addr.coin (t.charter (x i) c).tuned c.tuned (A.withZoom (z i))
  · refine hm.congr (fun j => ?_)
    let h := (t.theater (x j.1).1.a).bright
    rw [cap, Shed.cap_unit]
    exact (m.dist_coin_div (t.back (x j.1).1.a).raw c.tuned (x j.1).1.base (z j.1) A
      (h.full (pos j.1) (k j)) (h.full _ (genRed _ (q j)))).symm

private def fee (a : Host.Posts x) (g : Foundry B S) (b : t.bids x z A) (q : ActualCut x z A m)
    (i : I) (w : {x : ℝ // 0 < x}) :=
    dist ((t.routes v x a i).wash.s.sp
      ((t.here (x i)).coin w.property g (A.withZoom (z i)) (genRed w (b i))))
      (sendSub m.A (x i).2.V w ((t.here (x i)).emb.op (basis z A g i))
        (fun j => m.coin w.property g (A.withZoom (z i)) (genRed w (q ⟨i,j⟩)))) /
      (w.val * dues x z A B i)

omit [QLinear B.N] [VelocityKit] in
private lemma criterion (a : Host.Posts x) (g : Foundry B S)
    (b : t.bids x z A) (q : ActualCut x z A m) (d : I → ℝ) (pos : ∀ i, 0 < d i) :
    t.Arrives v U x a (dues x z A B) (t.coins x g z A d pos b) (wages x g z A d pos q) ↔
      Tendsto (fun i => fee v a g b q i ⟨_,pos i⟩) U.f (𝓝 0) := Iff.rfl

theorem Aura.dispatch_ae {f : Face} {r : ℝ} (o : t.Aura U f x z A r)
    (c : m.Charter s)
    {w g₀} (welcome : Host.Welcomes U f x a w g₀) (fits : Terrain.Fits f g₀)
    {b : t.bids x z A} (on : ∀ᶠ i in U.f, t.YearOn (x i) (b i))
    (hb : t.Auth U x z A r b)
    {q : ActualCut x z A m}
    (hq : FAuth m (Host.era U x) (Host.floors x w) (fun j => z j.1) A r q)
    {d : I → ℝ} (wide : ∀ᶠ i in U.f, 1 ≤ d i) (pos : ∀ i, 0 < d i) :
    t.Arrives v U x a (dues x z A B) (t.coins x g z A d pos b) (wages x g z A d pos q) := by
  let D i := max 1 (d i)
  have hw : ∀ i, 1 ≤ D i := fun _ => le_max_left ..
  have pD i := zero_lt_one.trans_le (hw i)
  rw [criterion]
  have h := o.dispatch v c welcome fits on hb hq hw pD
  rw [criterion] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [wide] with i hi
  exact congrArg (fee v a g b q i) (show (⟨_,pD i⟩ : {x : ℝ // 0 < x}) = ⟨_,pos i⟩
    from Subtype.ext (max_eq_right hi))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
