module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env}

/-- The cyclic grid; same as `Tone`. -/
abbrev Amp (E : EC.Env) := HZMod (masterN E)

/-- Replication length. -/
@[trop_unfold] abbrev num := Radio.echoes

/-- Wire addresses: lead, auxiliary, reserve. -/
@[internal] def Pin : Obj := ★[m := markerCount, n := num](Fin m ⊕ Fin m ⊕ Fin n)

instance : HFinite Pin := by standardize; infer_instance

@[internal] def lead (j : Marker) : Pin := ★(.inl j)
@[internal] def aux (j : Marker) : Pin := ★(.inr (.inl j))
@[internal] def row (j : HFin num) : Pin := ★(.inr (.inr j))

/-- Shuffling the packet factors to collect all wires. -/
def patch (M N A B C D : Type) :
    ((M → A) × B × C × D × (M → A) × (N → A)) ≃
    ((M ⊕ M ⊕ N → A) × B × C × D) where
  toFun | (x,b,c,d,y,z) => (Sum.elim x (Sum.elim y z),b,c,d)
  invFun | (x,b,c,d) => (fun j => x (.inl j),b,c,d,
    fun j => x (.inr (.inl j)),fun j => x (.inr (.inr j)))
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,b,c,d⟩
    refine Prod.ext ?_ rfl; funext i; rcases i with _|(_|_) <;> rfl

@[internal] def rackwire (E : EC.Env) :
    Packet E ⟶ᵢ Pin ⟶ᵢ Amp E :=
  ★(fun p => (patch _ _ _ _ _ _ p).1)

/-- One wire of the Packet. -/
@[internal] def wire (p : Packet E) (i : Pin) := rackwire E p i

theorem wire_lead (p : Packet E) (j : Marker) : wire p (lead j) = marks p j := by standardize; rfl

theorem rackwire_uniform : hUniform (rackwire E) := by
  standardize
  exact (Uniform.equiv (patch ..)).comp Uniform.fst

open Classical in
/-- Wire-swap recoding. -/
@[internal] def crossed (i j : Pin) : HPerm (Packet E) := ★(
  (patch ..).trans (((Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl _)).prodCongr
    (Equiv.refl _)).trans (patch ..).symm))

theorem wire_left (i j : Pin) (p : Packet E) : wire (crossed i j p) i = wire p j := by
  standardize
  simp [Equiv.arrowCongr]

theorem wire_right (i j : Pin) (p : Packet E) : wire (crossed i j p) j = wire p i := by
  standardize
  simp [Equiv.arrowCongr]

theorem wire_same (i j k : Pin) (p : Packet E) (a : k ≠ i) (b : k ≠ j) :
    wire (crossed i j p) k = wire p k := by
  standardize with a b
  simp [Equiv.arrowCongr,Equiv.swap_apply_of_ne_of_ne a b]

theorem card_pin :
    (hcard Pin:ℝˢ) = markerCount + (markerCount:ℝˢ) + num := by
  standardize
  simp [add_assoc]

@[brief] theorem terse_pin : ∀ i : Pin, Terse i :=
  terse_card (by brief) (by trop [card_pin])

@[brief] theorem terse_zone : ∀ s : IPred Pin, Terse s := by
  apply terse_info (by brief)
  rw [info_array,card_pin, show info (fixed Prop) = hlog 2 by standardize; simp]
  trop [hlog_two]
