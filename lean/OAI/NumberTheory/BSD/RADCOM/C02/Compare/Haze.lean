module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Gets
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Price

/-!
# Dusk-tower horizon

For order estimates through the packet clock horizon.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.BSD.RADCOM.Rostrum OAI.NumberTheory.RankCircuits Filter

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Dusk

/-- Through the market horizon. -/
def Haze (S : Scene) (p : Nat.Primes) (α : Type) :=
  Fog horizon (fun _ => Ledger S p α)

variable {S : Scene} {p : Nat.Primes} {α β : Type}

instance : AddCommMonoid (Haze S p α) := by unfold Haze; infer_instance

instance : PartialOrder (Haze S p α) := by unfold Haze; infer_instance

instance : Purse (Haze S p α) := Fog.instPurse

instance : IsOrderedAddMonoid (Haze S p α) := Fog.instIsOrderedAddMonoid

/-- Families. -/
def blur : (Clock → Ledger S p α) → Haze S p α :=
  Fog.of _

/-- Constants. -/
def haze : Ledger S p α →+o Haze S p α where
  toFun x := blur fun _ => x
  map_zero' := Fog.of_zero
  map_add' _ _ := Fog.of_add ..
  monotone' _ _ h := Fog.mk_mono (.of_forall fun _ => h)

@[gcongr] lemma haze_mono {x y : Ledger S p α} (h : x ≤ y) : haze x ≤ haze y :=
  haze.monotone' h

@[simp] lemma haze_cash (c) : haze (cash c : Ledger S p α) = cash c :=
  Fog.of_cash ..

instance (x : Ledger S p α) [hx : Token x] : Token (haze x) :=
  hx.map _ haze.monotone'

lemma haze_free {x : Clock → Ledger S p α} {y : Ledger S p α} (h : Gets horizon x y) :
    Free (haze y) (blur x) :=
  Gets.iff_free.mp h

/-- Pull. -/
def Haze.pre (f : β → α) : Haze S p α →+o Haze S p β :=
  Fog.amap _ (fun _ => Dusk.pre f) (fun _ => pre_cash f)


@[simp] lemma Haze.pre_blur (f : β → α) (x : Clock → Ledger S p α) :
    Haze.pre f (blur x) = blur (fun j => Dusk.pre f (x j)) :=
  Fog.amap_of ..

@[simp] lemma Haze.pre_haze (f : β → α) (x : Ledger S p α) :
    Haze.pre f (haze x) = haze (Dusk.pre f x) :=
  Haze.pre_blur ..

@[simp] lemma Haze.pre_cash (f : β → α) (c) :
    Haze.pre f (cash c : Haze S p α) = cash c :=
  Fog.amap_cash ..

@[gcongr] lemma Haze.pre_mono (f : β → α) {x y : Haze S p α} (h : x ≤ y) :
    Haze.pre f x ≤ Haze.pre f y :=
  (Haze.pre f).monotone' h

lemma blur_sum {I : Type*} (s : Finset I) (f : Clock → I → Ledger S p α) :
    blur (fun j => ∑ i ∈ s, f j i) = ∑ i ∈ s, blur (fun j => f j i) :=
  Fog.of_sum _ _ (fun i j => f j i)

lemma blur_le {x y : Clock → Ledger S p α} :
    blur x ≤ blur y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in horizon, x j ≤ y j + cash ε :=
  Fog.le_iff

lemma blur_add (x y : Clock → Ledger S p α) :
    blur (fun j => x j + y j) = blur x + blur y :=
  Fog.of_add ..

lemma blur_const (x : Ledger S p α) :
    blur (fun _ => x) = haze x :=
  rfl

end OAI.NumberTheory.BSD.RADCOM.CT
