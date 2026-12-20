module
public import OAI.NumberTheory.EllipticRank.FQ.Frame
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.NSA.Named
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
set_option synthInstance.maxSize 4096

/-- FQ parameters including base frame. `G` is our working
scale, `A` gives depth budget (times standard constants). -/
structure Input where
  ready : Oracle.Ready
  f : Hy Frame
  G : Scale
  A : ℝˢ
  age : 1 ≤ A ∧ A ≺ ★((f.s.J : ℝ))
  width : Oracle.width ≤ ★((f.s.M : ℝ))
  L_mod : ★(f.s.L) ≼ₐ[G.v] 1
  g_large : 1 ≺ₐ[G.v] ★((f.s.G : ℝ))
  marks_light : G.Light (I := ★(f.Label)) ★(f.labels)
  places_test : Testable ★(f.K.V)

/-- Standardize, naming shadow of `z.f` by `F`. -/
scoped syntax &"fqstd" (" with" (ppSpace colGt ident)+)? : tactic
open Lean in
macro_rules
| `(tactic| fqstd $[with $hs:ident*]?) => do
  let z := Lean.mkIdent `z
  `(tactic| std_named [$(Lean.mkIdent `F) := ($z).f] $[with $hs*]?)

namespace Input

variable (z : Input)

@[internal] def g : Hy Grid := ★[f := z.f](f.g)
@[internal] def loc : NSA.Obj.{0} := ★[f := z.f](f.K.V)
@[internal] def P : NSA.Obj.{0} := ★[f := z.f](f.Label)
@[internal] def marks : HFinset z.P := ★[f := z.f](f.labels)
@[internal] def Ω : NSA.Obj.{0} := ★[f := z.f](f.roll.Ω)
@[internal] def J : ℝˢ := ★[f := z.f]((f.s.J : ℝ))
@[internal] def l : ℝˢ := ★[f := z.f]((f.s.l : ℝ))
@[internal] def Gbig : ℝˢ := ★[f := z.f]((f.s.G : ℝ))
@[internal] def M : ℝˢ := ★[f := z.f]((f.s.M : ℝ))
@[internal] def B : ℝˢ := ★[f := z.f](f.s.B)
@[internal] def L : ℝˢ := ★[f := z.f](f.s.L)

/-- Reduction depth. -/
@[internal] def D : ℝˢ := ★[f := z.f](f.depth)

/-- Discount. -/
@[internal] def d : ℝˢ := ★[f := z.f](f.s.disc)

instance : Testable z.loc := z.places_test
instance : z.G.Light z.marks := z.marks_light

@[trop_trigger A] theorem age_size : 1 ≤ z.A ∧ z.A ≺ z.J := z.age

@[trop_trigger J, trop_trigger l, trop_trigger L] theorem j_size :
    (1 ≺ z.J) ∧ 0 ≤ z.J ∧ z.J ≤ z.l ∧ z.l ≤ z.L ∧ z.G.Mod z.L := by
  have : z.J ≤ z.l ∧ z.l ^ 32 ≤ z.L := by
    fqstd; exact ⟨by exact_mod_cast F.s.J_le,F.s.l_le⟩
  have : 0 ≤ z.J := by standardize; positivity
  have : 1 ≺ z.J := by trop [z.age_size]
  refine ⟨‹_›, ‹_›, ?_, ?_, z.L_mod⟩ <;> trop

@[trop_trigger Gbig, trop_trigger M] theorem g_size :
    0 ≤ z.Gbig ∧ (1 ≺ₐ[z.G.v] z.Gbig) ∧ z.Gbig ≤ z.M := by
  have : 0 ≤ z.Gbig := by standardize; positivity
  have : 1 ≺ₐ[z.G.v] z.Gbig := z.g_large
  have : z.Gbig ^ 64 ≤ z.M := by fqstd; exact F.s.G_le
  trop

@[trop_trigger B, trop_trigger D] theorem d_size :
    1 ≤ z.B ∧ 0 ≤ z.D ∧ z.D ≤ z.B ∧ z.B ≤ z.l := by
  fqstd; exact ⟨F.s.B_ge,F.depth_nn,F.depth_le,F.s.B_le⟩

@[trop_trigger d] theorem d_eq : z.d = z.l⁻¹ := by standardize; rfl
