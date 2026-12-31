module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed.StockEra
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mine
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Gold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed

open CategoryTheory.Langlands

open LatticeModifications Supply EN Lab
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {K : LabelKit} {R : RateAtlas K}

variable [GenericKit.{0}]
variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
variable [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

variable {ρ : ∀ i, KitRep K (FB (C i))}
variable (q : Gears) (x : ∀ i, Shed l y R (ρ i))
variable (z : I → Badge → ℕ) (A : Badges)

open Epic

variable {M : Type*} (site : ∀ i, (x i).Pose A.slots → M)

def mine : Mine (cap q x z A) M where
  tier i n := {v | moor x z A n i v}
  tag := site

variable {g : I → Mirror.Gear} {B : ∀ i, (g i).N}
variable {q x z A} {U : UFrame I} {r : ℝ}

lemma Sky.healthy [U.CI] (h : Sky q x z A U r) (hx : ∀ i, (x i).Sound)
    (m : Shipment g B (cap q x z A)) :
    (m.crate (mine q x z A site).store U).Healthy :=
  m.healthy_paid _ h.valid h.paid (tier_mono _ _ _ hx)
    (fun _ _ _ hx => hx.1)
    (fun i _ _ le _ => moor_mono _ _ _ hx le i _)

lemma Sky.auth_peak (h : Sky q x z A U r) {K} (hk : Auth q x z A U r K) :
    Shipment.Peak U (cap q x z A) (mine q x z A site).store K r :=
  peak_reserve h.paid (mine q x z A site).store (fun _ _ _ hv => hv.1) hk

lemma Sky.has_auth [U.CI] (h : Sky q x z A U r) (hx : ∀ i, (x i).Sound) :
    ∃ K, Auth q x z A U r K :=
  has_reserve h.valid h.paid (tier_mono _ _ _ hx)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed
