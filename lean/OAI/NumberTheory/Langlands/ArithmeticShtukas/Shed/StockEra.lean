module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox

/-!
D capsule and ordinary assay.
-/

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

def cap : Capsule C (fun i => (x i).Pose A.slots) where
  bundle i := shed_bundle S R (ρ i) (A.withZoom (z i))
  cut i := (x i).rect _
  mass i := (⊤ : Reserve).mass A (Terrain.lens (z i)).micro * (x i).t.sched.weight A
  unit i := (⊤ : Reserve).unit A q (x i).t.sched Badge.chip (Terrain.lens (z i)).micro
  mass_pos _ := by positivity
  unit_pos _ := by positivity

lemma cap_mass (i : I) : (cap q x z A).mass i = (A.withZoom (z i)).mass := by
  simp [cap, Sigils.mass_withZoom, Schedule.weight, Terrain.sched]

lemma cap_unit (i : I) : (cap q x z A).unit i = (x i).t.unit q (A.withZoom (z i)) := by
  simp [cap, Terrain.unit_withZoom]

def tier (n : ℕ) (i : I) (v : (x i).Pose A.slots) : Prop :=
  (x i).Allows (A.withZoom (z i)) n v

def moor (n : ℕ) (i : I) (v : (x i).Pose A.slots) : Prop :=
  tier x z A n i v ∧ (x i).Moored n v

structure Sky (U : UFrame I) (r : ℝ) : Prop where
  valid : (cap q x z A).Valid U
  efficient : (cap q x z A).Efficient U
  paid : (cap q x z A).Paid U (tier x z A) r

abbrev Auth (U : UFrame I) (r : ℝ) :=
  (cap q x z A).Award U (tier x z A) r

lemma tier_mono (h : ∀ i, (x i).Sound) : Monotone (tier x z A) :=
  fun _ _ hn i _ hx => (h i).allows_mono hx subset_rfl hn

lemma moor_mono (h : ∀ i, (x i).Sound) : Monotone (moor x z A) :=
  fun _ _ hn i v hx => ⟨tier_mono x z A h hn i v hx.1, (h i).moor_mono hx.2 hn⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed
