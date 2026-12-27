module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Costs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Morphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Basis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.UnramCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Total

/-!
# The local trace calculations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common _root_.CategoryTheory CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

variable {p q : Nat.Primes} {V : Wheel E m}

lemma Step.tr_split {W : Wheel E n} (L : W.Step V) {v : Place ℚ} (hs : W.Split v) :
    Function.Surjective (L.tr.onPts v.Completion) :=
  L.tr_surj_of_split v.prolong hs

section Unram

local notation "K" => ℚ_[p]
local notation "R" => LocalInt K
local notation "B" => E.toGS.bc (algebraMap ℚ K)

lemma aug_unram (hu : W.Unram p) (G : GroupModel R B) (hg : W.GoodFor p G)
    (y : G.scheme.pts R) : ∃ x, W.aug.onPts K x = G.points y := by
  exact Local.aug_unram W hu G hg y

lemma aug_unram_of_coprime (hu : W.Unram p)
    (hc : n.Coprime (E.tamagawa (ratPlace p))) :
    Function.Surjective (W.aug.onPts K) := by
  exact Local.aug_unram_of_coprime W hu hc

lemma Step.tr_unram {W : Wheel E n} (L : W.Step V) (hu : W.Unram p)
    (hc : n.Coprime (E.tamagawa (ratPlace p))) (hn : IsPrimePow n ∨ n = 1) :
    Function.Surjective (L.tr.onPts K) := by
  exact Local.tr_unram L hu hc hn

lemma Window.cost_unram {W : Wheel E n} {P : Biext E.toGS E.toGS} {y z : E.pts ℚ}
    {h : (P.obj (algebraMap ℚ ℚ)).E}
    (F : W.Window P y z h)
    (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z)
    (hf : (P.obj (algebraMap ℚ ℚ)).fst h = y)
    (hs : (P.obj (algebraMap ℚ ℚ)).snd h = z)
    (hu : W.Unram p) (G : GroupModel R B) (hg : W.GoodFor p G)
    {H : GS R} (Q : Biext G.scheme H)
    {u : H.bc (algebraMap R K) ⟶ B}
    (M : (Q.bc (algebraMap R K)).Morphism (P.over K) G.generic u)
    (s : (Q.obj (algebraMap R R)).E)
    (hint : M.app (RingHom.id K) (Q.map (algebraMap R K) rfl s) =
      P.map (algebraMap ℚ K) rfl h) :
    F.cost (.finite (ratPlace p)) = 0 := by
  exact Local.cost_unram F hy hz hf hs hu G hg Q M s hint

end Unram

section Total

local notation "K" => ℚ_[q]

lemma aug_total (ht : W.Total q) (hg : E.GoodAt (ratPlace q)) (hn : ¬ q.val ∣ n)
    (y : E.pts K) :
    (∃ x, W.aug.onPts K x = y) ↔ ∃ t, n • t = y := by
  exact Local.aug_total W ht hg hn y

lemma diag_total (ht : W.Total q) (hg : E.GoodAt (ratPlace q)) {k : ℕ} (hk : ¬ q.val ∣ k)
    (y : W.X.pts K) : ∃ x y', W.diag.onPts K x + k • y' = y := by
  exact Local.diag_total W ht hg hk y

lemma stiff (ht : W.Total q) (hg : E.GoodAt (ratPlace q)) (hn : n < q.val - 1)
    (x : W.X.pts ℚ) (a : ℕ)
    (hx : IsOfFinAddOrder ((W.s ^ a).onPts ℚ x - x)) :
    (W.s ^ a).onPts ℚ x = x := by
  exact Local.stiff W ht hg hn x a hx

end Total


lemma symbol_unram (hu : W.Unram p) (a : ℚ_[p]ˣ) (ha : ‖(a : ℚ_[p])‖ = 1) :
    W.symbol (.finite (ratPlace p)) a = 0 := by
  exact Local.symbol_unram W hu a ha

section

/-- The slot action comes from the indicated prime-conductor character. -/
def Cyclo (χ : BSDSpec.Conductor.Character q n) : Prop :=
  ∀ σ, W.χ σ = χ.abs σ

namespace Cyclo
variable {W} {χ : BSDSpec.Conductor.Character q n}

lemma split (hc : W.Cyclo χ) :
    W.Split (.infinite ratInf) := by
  exact Local.split W χ hc

lemma unram (hc : W.Cyclo χ) (h : p ≠ q) : W.Unram p := by
  exact Local.unram W χ hc h

lemma total (hc : W.Cyclo χ) : W.Total q := by
  exact Local.total W χ hc

lemma symbol_unit (hc : W.Cyclo χ) (x : (LocalInt ℚ_[q])ˣ) (u : (ZMod q.val)ˣ)
    (hu : IsLocalRing.residue (LocalInt ℚ_[q]) x.val = ZMod.cast u.val) :
    W.symbol (.finite (ratPlace q))
      (Units.map (algebraMap (LocalInt ℚ_[q]) ℚ_[q]).toMonoidHom x) =
        -QModZ.ofZMod n (χ u) := by
  exact Local.symbol_unit W χ hc x u hu

lemma symbol_uniformizer (hc : W.Cyclo χ) (x : ℚ_[q]ˣ) (hx : x.val = q.val) :
    W.symbol (.finite (ratPlace q)) x = 0 := by
  exact Local.symbol_uniformizer W χ hc x hx

end Cyclo
end

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
