module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Host
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Tenant

/-! From leaf receipts to a shed -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open LatticeModifications Supply

variable [GenericKit.{0}] {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {K : LabelKit}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

abbrev needle (i : Sigil) := zoomMicro i.2

namespace Host

variable (x : Host l y)

abbrev Tenant := x.1.Tenant x.2

abbrev Cell (i : Sigil) := x.Tenant {i.1.slot}

abbrev LeafLab (S : FieldSetup F) (R : RateAtlas K) (i : Sigil) (s : (needle i).Leaf) :=
  S.chassis.leafLab R i.1.chip (needle i) s

abbrev Brocade (S : FieldSetup F) (R : RateAtlas K) :=
  S.chassis.brocade R Badge.chip needle ⊤

structure Helm (R : RateAtlas K) (ρ : KitRep K (FB C)) where
  leaf (i : Sigil) (b : x.Cell i) (s : (needle i).Leaf) :
    Sb (ρ.fiber.wire (LeafLab S R i s))

namespace Helm
variable {x} {R : RateAtlas K} {ρ : KitRep K (FB C)}
variable (r : x.Helm R ρ) {Z Z' : Finset ℕ}

def chip (i : Sigil) (b : x.Cell i) : Sb (ρ.fiber.wire (Brocade S R i)) :=
  ρ.fiber.sub.tuck (r.leaf i b)
    (((⊤ : Reserve).bits i.1).leaves (needle i))

def patch (b : x.Tenant Z) (i : Sigil) : Sb (ρ.fiber.wire (Brocade S R i)) :=
  if hi : i.1.slot ∈ Z then
    r.chip i (Vesper.restrict (Finset.singleton_subset_iff.mpr hi) b)
  else ⊥

def rect (w : Sigils) (b : x.Tenant Z) : shed_cut S R ρ w :=
  ρ.fiber.sub.tuck (r.patch b) w

@[instance_reducible]
def shed : Shed l y R ρ where
  t := x.1.base
  Pose := x.Tenant
  restrict := Vesper.restrict
  Allows w n _ := x.1.Allows x.2 w n
  Moored n _ := x.1.Moored x.2 n
  rect w _ := r.rect w

lemma sound : r.shed.Sound where
  restrict_refl _ := rfl
  allows_mono := Vesper.Allows.mono
  moor_mono := Vesper.Moored.mono
  allows_restrict h _ _ hp := Vesper.Allows.restrict hp h
  moor_restrict h _ hm := Vesper.Moored.restrict hm h
  rect_restrict h b w hw := by
    refine ρ.fiber.sub.tuck_congr (r.patch _) (r.patch _) w (fun i hi => ?_)
    have h' := hw (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem Prod.fst hi))
    rw [patch, patch, dite_eq_left h', dite_eq_left (h h')]
    rfl
  rect_merge h _ b := ρ.fiber.sub.tuck_merge (r.patch b) h

end Helm
end Host
end OAI.NumberTheory.Langlands.ArithmeticShtukas
