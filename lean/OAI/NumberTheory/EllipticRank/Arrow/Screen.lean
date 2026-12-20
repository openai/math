module
public import OAI.NumberTheory.EllipticRank.Ambient.Performance
public import OAI.NumberTheory.EllipticRank.Arrow.Raw
public import OAI.NumberTheory.EllipticRank.FQ.Wire

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

variable (z : Performance)

open Lean in
/-- Quote with shadow binder P mapped to capture z.p. -/
scoped macro:max "ℙᵖ(" t:term ")" : term => do
  let z := mkIdent `z
  `(★[$(mkIdent `P) := ($z).p]($t))

@[internal] def volume : ℝˢ := ℙᵖ((P.Stereo P.shard).vol)
@[internal] def width : ℝˢ := ℙᵖ(P.dial.width)
@[internal] def pad : ℕˢ := ℙᵖ(P.pad)
@[internal] def N : ℝˢ := ℙᵖ((P.dial.N : ℝ))
@[internal] def s : ℝˢ := ℙᵖ(P.dial.s)

/-- Moderate padded volume; enables both registers. -/
class Airy : Prop where
  live : z.G.Mod z.volume

theorem volume_eq : z.volume = z.pad * z.width := by
  pstd; exact P.stage.vol _

@[trop_trigger N] theorem N_size :
    0 ≤ z.N ∧ (1 ≺ₐ[z.G.v] z.N) := by
  have : 0 ≤ z.N ∧ z.input.Gbig ^ 10000 ≤ z.N := by
    pstd
    exact ⟨by positivity,P.dial.G_N⟩
  trop

@[trop_trigger s] theorem s_size :
    0 ≤ z.s ∧ (z.s ≺ₐ[z.G.v] 1) := by
  have : 0 < z.s ∧ z.N ≤ z.s⁻¹ := by
    pstd
    exact ⟨P.dial.s_pos, by lcash [P.dial.N_large,P.dial.N_n,P.dial.n_H,P.dial.H_s]⟩
  trop

@[internal] def Pad : NSA.Obj.{0} := ℙᵖ(P.Pad)
instance : Zero z.Pad := ⟨ℙᵖ(0)⟩

@[simp] theorem card_pad : hcard z.Pad = z.pad := by
  standardize; simp [Scenery.Pad]

instance : HFinite z.Pad := by standardize; exact inferInstance

variable [z.Airy]

@[trop_trigger volume, trop_trigger width, trop_trigger hnatCast]
theorem dimensions :
    1 ≤ (z.pad : ℝˢ) ∧ 1 ≤ z.width ∧ z.volume = z.pad * z.width ∧ z.G.Mod z.volume :=
  ⟨by pstd; exact P.stage.ratio_ge,
   by pstd; exact P.dial.width_ge, z.volume_eq, Airy.live⟩

instance : z.G.Small z.Pad where
  finite := inferInstance
  mod := by rw [card_pad]; trop

@[implicit_reducible] def padWire : z.input.Reg :=
  ⟨ℙᵖ(P.Stereo P.shard), by
    unfold FQ.Input.Active
    convert z.dimensions.2.2.2 using 1
    standardize; rfl⟩

@[implicit_reducible] def rawWire : z.input.Reg :=
  ⟨ℙᵖ(P.Raw P.shard), by
    unfold FQ.Input.Active
    convert (show z.G.Mod z.width by trop) using 1
    pstd; exact P.raw_vol _⟩

set_option allowUnsafeReducibility true
attribute [local reducible] padWire rawWire Pad FQ.Input.sz FQ.Input.reg

theorem pad_sz : z.input.sz z.padWire = z.volume := by standardize; rfl

theorem raw_sz : z.input.sz z.rawWire = z.width := by pstd; exact P.raw_vol _

open HX

@[internal] def Lane : NSA.Obj.{0} := ℙᵖ(P.stage.D → P.stage.D → ℤ)

@[internal] def Beam : NSA.Obj.{0} := ℙᵖ(P.Beam)

@[internal] def lane (a : z.Lane) : z.input.sig.Arr z.padWire z.padWire :=
  ℙᵖ(P.stage.laneMul P.shard a)

@[internal] def strut (M : z.Beam) : z.input.sig.Arr z.rawWire z.rawWire :=
  ℙᵖ(P.strut P.shard M)

@[internal] def pick (j : z.Pad) : z.input.sig.Arr z.padWire z.rawWire :=
  ℙᵖ(P.pick P.shard j)

@[internal] def poke (j : z.Pad) : z.input.sig.Arr z.rawWire z.padWire :=
  ℙᵖ(P.poke P.shard j)

theorem pick_poke (j) :
    (z.pick j).comp (z.poke j) = Knobs.id _ := by
  pstd; exact P.pick_poke ..

theorem block_lane (j k M) :
    ∃ a, z.lane a = (z.poke j).comp ((z.strut M).comp (z.pick k)) := by
  pstd; exact ⟨_, P.block_eq ..⟩

theorem proj_lane (j k) :
    ∃ a, z.lane a = (z.poke j).comp (z.pick k) := by
  pstd; classical
  have h := P.block_eq P.shard j k 1
  rw [P.strut_one, LinearMap.id_comp] at h
  exact ⟨_,h⟩

end OAI.NumberTheory.EllipticRank.Casting.Performance
