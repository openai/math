module

public import OAI.NumberTheory.BSD.C02.Chime.Market
public import OAI.NumberTheory.BSD.C02.Chime.Quote
public import OAI.NumberTheory.BSD.C02.Chime.Sensor
public import OAI.NumberTheory.BSD.C02.Fiscal.Device

/-!
## Encoding cash-payload configurations

For the hot quote we encode the configuration as a bell and take market cost.
The cold quote uses the same encoding tensors, with sectors based directly
on a cold price and passed to the temperature limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Transcendence.Tensor ExtendedRiemannHypothesis
open RankCircuits hiding Config
open RankCircuits.Bose Filter

variable {p : Nat.Primes} {α β : Type}
variable {K L : Type} [Field K] [Field L]

namespace Mill

abbrev Settle.record (L : Type) [Field L] (r : Record scene α) :
    Bell.Dev (α → L) :=
  Bell.Dev.atom r.site (fun _ => 0)
    (tokenDev L r.site (Quotient.mk r.eqv)).val

abbrev Settle.invoice (σ : K →+* L) (z : Invoice (.cash K) α) (t : ℕ+) :
    Bell.Dev (α → L) :=
  ⟨z.device t σ, Layout.finite_supp _⟩

abbrev Settle.sensor (σ : K →+* L) (z : Sensor K α) (t : ℕ+) :
    Bell.Dev (α → L) :=
  ⟨Lens.layout σ t z 0 id (scene.core z.plus) (scene.core z.minus),
    (((Set.finite_singleton _).subset (Layout.supp_atom ..)).union
    ((Set.finite_singleton _).subset (Layout.supp_atom ..))).subset
    (Layout.supp_prod ..)⟩

local notation "Tab" => Config (Objects.cash K) scene K


def settle (σ : K →+* L) (x : Tab α) (t : ℕ+) : Bell.Dev (α → L) :=
  (x.records.toList.map (Settle.record L) ++
    x.sensors.toList.map (fun z => Settle.sensor σ z t) ++
    x.matrices.toList.map (fun z => Settle.invoice σ z t)).foldr
    Bell.Dev.times (Bell.Dev.pure 1)

variable (v : K →+* Cp p)

/-- Hot encoding. -/
def enc (x : Tab α) : Bell p (α → Cp p) :=
  (x.records.map (fun r => Bell.mk p fun _ => Settle.record (Cp p) r)).prod *
  (x.sensors.map (fun z => Bell.mk p (Settle.sensor v z))).prod *
  (x.matrices.map (fun z => Bell.mk p (Settle.invoice v z))).prod

def offer (M : Bell.Market p) : Quote K where
  cost x := M.cost (enc v x)

@[simp] lemma enc_zero : enc v (0 : Tab α) = 1 := by simp [enc]

@[simp] lemma enc_add (x y : Tab α) :
    enc v (x+y) = enc v x * enc v y := by
  simp [enc]; ac_rfl

lemma enc_sum {ι : Type*} (s : Finset ι) (f : ι → Tab α) :
    enc v (∑ i ∈ s, f i) = ∏ i ∈ s, enc v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,enc_add,ih]


@[simp] lemma enc_record [Finite α] (x) (f : α → β) :
    enc v (Config.record x f) = Bell.record p f x := by
  simp [enc]
  exact Bell.record_congr p x (fun _ _ => Quotient.eq)

lemma enc_sensor (z : Sensor K α) :
    enc v (Config.sensor z) = Bell.mk p (Settle.sensor v z) := by simp [enc]

lemma enc_invoice (z : Invoice (.cash K) α) :
    enc v (Config.invoice z) = Bell.mk p (Settle.invoice v z) := by simp [enc]

end Mill

namespace Rot.Cold

open Mill

def offer (C : Rot.Cold K) : Quote K where
  cost x := limUnder divF fun t =>
    let D := settle (RingHom.id K) x t
    (C.price.sector D.loc D.w fun i => ∑ᶠ a, D.val i a).toReal

end Rot.Cold

end OAI.NumberTheory.BSD.C02
