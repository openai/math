module
public import OAI.NumberTheory.RankCircuits.Igneous.Packet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq
open scoped Rack

namespace Radio

@[internal] def echoes : ℕˢ := ★[r := rack](r.radio.echoes)
@[internal] def flips : ℕˢ := ★[r := rack](r.radio.flips)
@[internal] def slips : ℕˢ := ★[r := rack](r.radio.slips)
@[internal] def rooms : ℕˢ := ★[r := rack](r.radio.rooms)
@[internal] def aepBatch : ℕˢ := ★[r := rack](r.radio.aepBatch)
@[internal] def replicas : ℕˢ := ★[r := rack](r.radio.replicas)
@[internal] def dirty : ℕˢ := ★[r := rack](r.radio.dirty)

theorem echoes_eq : echoes = QN 890 := by
  unfold echoes rack radioCfg; standardize; rfl
theorem flips_eq : flips = QN 975 := by
  unfold flips rack radioCfg; standardize; rfl
theorem slips_eq : slips = QN 1100000 := by
  unfold slips rack radioCfg; standardize; rfl
theorem rooms_eq : rooms = QN 995 := by
  unfold rooms rack radioCfg; standardize; rfl
theorem aepBatch_eq : aepBatch = QN 1400000 := by
  unfold aepBatch rack radioCfg; standardize; rfl
theorem replicas_eq : replicas = SlackN 690000000 := by
  unfold replicas rack radioCfg; standardize; rfl
theorem dirty_eq : dirty = QN 50000 := by
  unfold dirty rack radioCfg; standardize; rfl

@[trop_trigger hnatCast] theorem echoes_cast : (echoes : ℝˢ) = Q 890 := by
  rw [echoes_eq]; rfl
@[trop_trigger hnatCast] theorem flips_cast : (flips : ℝˢ) = Q 975 := by
  rw [flips_eq]; rfl
@[trop_trigger hnatCast] theorem slips_cast : (slips : ℝˢ) = Q 1100000 := by
  rw [slips_eq]; rfl
@[trop_trigger hnatCast] theorem rooms_cast : (rooms : ℝˢ) = Q 995 := by
  rw [rooms_eq]; rfl
@[trop_trigger hnatCast] theorem aepBatch_cast : (aepBatch : ℝˢ) = Q 1400000 := by
  rw [aepBatch_eq]; rfl
@[trop_trigger hnatCast] theorem replicas_cast : (replicas : ℝˢ) = Slack 690000000 := by
  rw [replicas_eq]; rfl
@[trop_trigger hnatCast] theorem dirty_cast : (dirty : ℝˢ) = Q 50000 := by
  rw [dirty_eq]; rfl

abbrev Dirt := HFin (2 ^ dirty)
abbrev Coin := HFin (2 ^ flips)
abbrev Bank := HFin slips ⟶ᵢ ((Coin ×ᵢ Coin) ×ᵢ (Coin ×ᵢ Coin))

instance : Nonempty Dirt := by standardize; infer_instance
instance : Nonempty Coin := by standardize; infer_instance

end Radio

variable (E : EC.Env)

abbrev Soundings := HFin Radio.echoes ⟶ᵢ HZMod (masterN E)
abbrev Annex := Marks E ×ᵢ Soundings E

namespace Radio

abbrev Feed := Packet E ×ᵢ Bank

@[internal] def Feedstock : Obj := ★[r := rack, u := job E](Rack.Radio.Feedstock r u)

set_option synthInstance.maxSize 4096 in
instance : HFinite (Feedstock E) := by standardize; infer_instance
instance : Nonempty (Feedstock E) := by standardize; infer_instance

@[internal] def wordLength : ℕˢ := ★[r := rack, u := job E](Rack.Radio.wordLength r u)

abbrev Button := HFin (wordLength E)
abbrev Blob := XTR.Packet (Button E)
abbrev Reel := XTR.Lane (Button E) replicas

variable {E}

@[internal] def feed (p : HPerm (Packet E)) : HPerm (Feedstock E) :=
  ★(Rack.Radio.feed _ _ p)

/-- Packet recoding pulled to reel. -/
@[internal] def hear (p : HPerm (Packet E)) : HPerm (Reel E) :=
  XTR.relay (XTR.AEP.hact (Feedstock E) (Blob E) aepBatch (feed p))

@[internal] def duo (d : Dirt) (ω : Reel E) : Pod E := ★((d, ω))
@[internal] def peel (b : Pod E) : Dirt ×ᵢ Reel E := ★(b)

theorem hearPod_duo (p : HPerm (Packet E)) (d : Dirt) (ω : Reel E) :
    hearPod p (duo d ω) = duo d (hear p ω) := by
  standardize; rfl

end Radio

end OAI.NumberTheory.RankCircuits.Igneous
