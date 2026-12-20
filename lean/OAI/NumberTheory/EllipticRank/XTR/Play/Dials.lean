module
public import OAI.NumberTheory.EllipticRank.XTR.FirstSpec
public import OAI.NumberTheory.EllipticRank.XTR.Output
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

class Deep (G : Scale) : Prop where
  high : ledgerD ≤ G

@[scoped trop_trigger Scale.v]
theorem tall {G : Scale} [Deep G] : Q 510000000 ≼ₐ[G.v] 1 := by
  trop [Deep.high (G:=G)]

/-- Main beam precision. `peak` within an HX. -/
abbrev polish := QS 509000000
variable (G : Scale)
abbrev peak := G.res polish.v
/-- Certificate accuracy (within an HX). -/
abbrev aim := G.res accuracy.v

/-- Signal cost scale. -/
abbrev price := G.res locPrice.v

/- Bank model, in increasing order -/

/-- Limit when seeking an empirical variance band. -/
abbrev catchMax := Q 502000000
/-- Temperature denominator and cutoff (also scale for choosing a variance band). -/
abbrev δ := Q 503500000
abbrev δz : ℤˢ := ↑(QN 503500000)
/-- Truncate here in empirical second moment. -/
abbrev clip := Q 504000000
abbrev clipZ : ℤˢ := ↑(QN 504000000)
/-- Replicas per bit. -/
abbrev J := QN 505000000
/-- Number of bits per bank. -/
abbrev N := QN 506000000
/-- Score units for base waves (`Deck.base` cooled by K⁻¹). -/
abbrev K := Q 507000000
abbrev Kz : ℤˢ := ↑(QN 507000000)

abbrev jGoal := G.res (Q 505000000)
abbrev nGoal := G.res (Q 506000000)
abbrev dGoal := G.res δ

abbrev rawRad : ℤˢ := ↑(QN 507100000)
abbrev atomRad : ℤˢ := ↑(QN 507200000)
abbrev pathRad : ℤˢ := ↑(QN 507300000)
abbrev maxRad : ℤˢ := ↑(QN 507400000)

attribute [scoped trop_unfold] accuracy certRadius locPrice locTier ledgerD rowCap
  polish peak aim price catchMax δ δz clip clipZ J N K Kz jGoal nGoal dGoal
  rawRad atomRad pathRad maxRad

abbrev Bank := HFin N
/-- Two banks, active (`live`) and reserve (`spare`). -/
abbrev Pairing := Bit ×ᵢ Bank
abbrev Reads := HFinset Pairing

example [Deep G] : G.res N ≼ₐ[nGoal G] 1 := by rtrop

scoped instance [Deep G] : G.Small Bank := Scale.small_hFin (by trop)
scoped instance : Nonempty Bank := by
  have : 0 < N := by xtrop +cash
  standardize with this
  exact Fin.pos_iff_nonempty.mp this

@[internal] def live : Bit := ★(false)
@[internal] def spare : Bit := ★(true)

@[internal] def plus : Bit := ★(false)
@[internal] def minus : Bit := ★(true)
@[internal] def rev (s : Bit) : Bit := ★(!s)
@[simp] theorem rev_rev (s) : rev (rev s) = s := by standardize; simp
@[simp] theorem rev_plus : rev plus = minus := by standardize; rfl
@[simp] theorem rev_minus : rev minus = plus := by standardize; rfl
@[simp] theorem signs_ne : plus ≠ minus := by standardize; decide
@[simp] theorem minus_ne : minus ≠ plus := signs_ne.symm
theorem signs (s : Bit) : s = plus ∨ s = minus := by standardize; cases s <;> simp
@[simp] theorem sides_ne : live ≠ spare := by standardize; decide
@[simp] theorem spare_ne : spare ≠ live := sides_ne.symm
theorem sides (s : Bit) : s = live ∨ s = spare := by standardize; cases s <;> simp

end OAI.NumberTheory.RankCircuits.XTR.Player
