module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Archive

/-!
# Planting self-description on the surface beside long rails
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

variable (c : Scale)

/-- Pages per tip. -/
@[oom_hint] def zones := c.P / c.q / c.T

/-- Exterior row slots per tip. -/
@[oom_inline] abbrev Strip := Fin (zones c) × Fin (per c)

/-- Pinning software instructions of one lane. -/
@[oom_inline] abbrev Chip := Pin (Row c → Instruction c)

/-- Exterior rows left per tip after software. -/
@[oom_hint] def tracks := Nat.card (Strip c) - Nat.card (Chip c)

/-- Rail length in bits. -/
@[oom_hint] def length := tracks c * c.H

lemma tracks_exact : tracks c + Nat.card (Chip c) = Nat.card (Strip c) :=
  Nat.sub_add_cancel (by oom)

lemma length_bound :
    length c ≤ c.E ∧ c.E ≤ length c + c.E / c.r ^ ⌜900⌝ := by
  let d := c.T ^ 2 / c.r ^ ⌜1000⌝
  have cover : Nat.card (Strip c) * c.H = zones c * (c.extFill * c.q) := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_assoc]
    congr 1
    rw [← per_mul, mul_assoc]
    congr 1
    oom
  have outer : Nat.card (Strip c) * c.H + zones c * (d * c.q) = c.E := by
    have a : c.extFill + d = c.T ^ 2 := Nat.sub_add_cancel (by oom)
    rw [cover, ← mul_add, ← add_mul, a]
    oom
  have total : Nat.card (Chip c) * c.H + zones c * (d * c.q) ≤ c.E / c.r ^ ⌜900⌝ := by oom
  rw [← tracks_exact, add_mul] at outer
  unfold length
  omega

/-- Reserve software slots per tip. -/
def splitStrip : Strip c ≃ (Fin (tracks c) ⊕ Chip c) :=
  (Finite.equivFin _).trans ((finCongr (by rw [Nat.card_sum, Nat.card_fin, tracks_exact])).trans
    (Finite.equivFin _).symm)

/-- Each tip sees a complete strip. -/
def surfaceLayout : Surface c ≃ Tip c.k × (Fin (tracks c) ⊕ Chip c) :=
  ((c.partition.prodCongr (.refl _)).trans (Equiv.prodAssoc ..)).trans
    ((Equiv.refl _).prodCongr (splitStrip c))

/-- Rail bits. -/
abbrev Rail := c.Lane → Bits (tracks c)

lemma rail_card : Nat.card (Rail c) = 2 ^ length c := by
  rw [Nat.card_fun, card_bits, c.card_lane, ← pow_mul]
  rfl

/-- Distinguished tip for software readout. -/
def center : Tip c.k := (false, ⟨0, by oom⟩)

/-- Fallback instruction. -/
def blankInstruction : Instruction c :=
  let i : Position c := (⟨0, by oom⟩, ⟨0, by oom⟩)
  ((i, i), fun _ _ => false)

variable {c}

/-- Rail bits on this lane for tip t. -/
def tracksAt (x : Surface c → Bool) (t : Tip c.k) : Bits (tracks c) :=
  fun i => x ((surfaceLayout c).symm (t, .inl i))

/-- Software on this lane, from center tip. -/
def chipAt (x : Surface c → Bool) : Row c → Instruction c :=
  receive (fun _ => blankInstruction c)
    (fun i => x ((surfaceLayout c).symm (center c, .inr i)))

/-- Read all rail bits. -/
def rails (u : c.Unlane) (x : c.Exterior) (t : Tip c.k) : Rail c :=
  fun l => tracksAt ((face u).symm x l) t

/-- Read whole software. -/
def software (u : c.Unlane) (x : c.Exterior) : Software c :=
  fun i => chipAt ((face u).symm x ((laneCode c).symm i.2)) i.1

/-- Part of the software for column i. -/
def stripeOf (p : Software c) (i : Col c) : Row c → Instruction c :=
  fun r => p (r, i)

/-- Plant software redundantly and rail bits tip-locally. -/
def plant (u : c.Unlane) (p : Software c) (f : Tip c.k → Rail c) : c.Exterior :=
  face u (fun l r =>
    let a := surfaceLayout c r
    Sum.elim (f a.1 l) (send (stripeOf p (laneCode c l))) a.2)

lemma rails_plant (u : c.Unlane) (p : Software c) (f : Tip c.k → Rail c) :
    rails u (plant u p f) = f := by
  funext t l i; simp [rails, plant, tracksAt]

lemma software_plant (u : c.Unlane) (p : Software c) (f : Tip c.k → Rail c) :
    software u (plant u p f) = p := by
  have A (i : Col c) :
      chipAt ((face u).symm (plant u p f) ((laneCode c).symm i)) = stripeOf p i := by
    apply receive_eq; simp [plant]
  funext j
  unfold software; rw [A]; rfl

lemma plant_local (u : c.Unlane) (p : Software c)
    {f g : Tip c.k → Rail c} (o : c.Outer)
    (h : f (c.partition o.1).1 = g (c.partition o.1).1) :
    plant u p f o = plant u p g o := by
  have h' : f (surfaceLayout c (ports c o).1).1 = g (surfaceLayout c (ports c o).1).1 := h
  funext i
  simp only [plant, face, chunks, Equiv.coe_fn_mk, h']

@[wire_rule] lemma rails_cost (G : Type) (u : c.Unlane) (t : Tip c.k) :
    Cost (start u (plaza c) G) (fun s => rails u s.1.1 t s.2) 0 := by
  change Cost _ (fun s => tracksAt (front u s) t) _
  wire [tracksAt]; oom

set_option synthInstance.maxSize 512 in
@[wire_rule] lemma software_cost (G : Type) (u : c.Unlane) :
    Cost (start u (plaza c) G)
      (fun s => stripeOf (software u s.1.1) (pid s)) (c.E / c.H) := by
  refine Cost.congr (x := fun s => chipAt (front u s)) ?_ ?_
  · wire [chipAt]; oom
  · intro s; funext; simp [stripeOf, software, pid, front]

end OAI.NumberTheory.HeckeWeil.Flats.Diag
