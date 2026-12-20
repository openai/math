module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Find
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Slice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain Tally

/-- Positive normalized variance proxy. -/
structure Fuel where
  val : ℝˢ
  pos : 0 < val
  high : accuracy.Mod val
  low : ¬accuracy.Tiny val

@[scoped trop_trigger Fuel.val] theorem fuel_spec (f : Fuel) :
    0 < f.val ∧ accuracy.Mod f.val ∧ ¬accuracy.Tiny f.val :=
  ⟨f.pos,f.high,f.low⟩

def Fuel.constant (f : Fuel) (E : Lab C) : E.Ray := E.const f.val (by trop)

namespace Deck

/-- Good slice at spare variance: inverse fraction cost moderate at δ,
score window (normalized) narrow around appreciable fuel at accuracy. -/
structure Band (d : Deck E) where
  i : ℤˢ
  j : ℤˢ
  slice : Slice d.bay (d.raw plus) (d.raw (rev plus)) i j
  wide : (width (d.raw plus) i j)⁻¹ ≼ₐ[dGoal G] 1
  fuel : Fuel
  center : fuel.val = divisor.val*i
  narrow : divisor.val*j =ₐ[accuracy.v] fuel.val

@[local trop_unfold] private abbrev bins := QN 503500000

def grid (n : ℕˢ) : ℤˢ :=
  hfloor (((Q 2000)⁻¹ + 2*catchMax*(n / δ : ℝˢ))/divisor.val)

@[legal] theorem legal_grid : Legal grid := by unfold grid; legal

private theorem grid_floor (n) :
    divisor.val * grid n ≤ (Q 2000)⁻¹ + 2*catchMax*(n / δ : ℝˢ) ∧
    (Q 2000)⁻¹ + 2*catchMax*(n / δ : ℝˢ) < divisor.val * grid n + divisor.val := by
  unfold grid; xtrop +cash

private theorem grid_step (n : ℕˢ) :
    grid n ≤ grid (n+1) ∧
    divisor.val * grid (n+1) =ₐ[accuracy.v] divisor.val * grid n := by
  have k := grid_floor (n+1)
  rw [show ((n+1:ℕˢ):ℝˢ) = (n:ℝˢ)+1 by standardize; simp,
    add_div,mul_add] at k
  xtrop +cash only [k,grid_floor n]

variable {d : Deck E}

private theorem grid_drop (h : d.First) (p : d.Plays) :
    G.res catchMax⁻¹ < ((d.raw plus).cut (grid 0)).dim - ((d.raw plus).cut (grid bins)).dim := by
  have k := grid_floor bins
  rw [show (bins : ℝˢ) = δ from rfl,div_self (by trop),mul_one] at k
  apply h.drop p
  · xtrop +cash [grid_floor 0]
  · xtrop +cash [grid_floor 0]
  · trop
  · linarith only [k,show (Q 2000)⁻¹ ≤ catchMax by trop]

private theorem grid_band (n) (lt : n < bins)
    (gap : G.res (δ^2)⁻¹ < width (d.raw plus) (grid n) (grid (n+1))) :
    Nonempty (Band d) := by
  obtain ⟨le,narrow⟩ := grid_step n
  have b : (Q 2001)⁻¹ ≤ divisor.val * grid n ∧ divisor.val * grid n ≤ 3*catchMax := by
    constructor
    · xtrop +cash only [grid_floor n]
    · have : 2*catchMax*((n:ℝˢ)/δ) ≤ 2*catchMax :=
        mul_le_of_le_one_right (by trop) (by xtrop +cash only [lt,(show (bins:ℝˢ) = δ from rfl)])
      linarith only [this,grid_floor n,show (Q 2000)⁻¹ ≤ catchMax by trop]
  exact ⟨⟨_,_,⟨d.path_wave ..,le, by rtrop only [gap], by rtrop only [gap]⟩,
    by rtrop only [gap],⟨_,by trop only [b],by trop only [b],by trop only [b]⟩,rfl,narrow⟩⟩

/-- Some grid bin with sufficient mass. -/
theorem First.band (h : d.First) (p : d.Plays) : Nonempty (Band d) := by
  by_contra no
  let f (n) := ((d.raw plus).cut (grid n)).dim
  have lf : Legal f := by unfold f; legal
  have : G.Small (HFin bins) := Scale.small_hFin (by trop)
  have : Scale.sum (fun _ : HFin bins => -(G.res (δ^2)⁻¹)) ≤ f bins - f 0 := by
    rw [← Legal.sum_step lf]; focus_sum
    intro i
    have : ¬ G.res (δ^2)⁻¹ < f (hval i) - f (hval i+1) :=
      fun gap => no (grid_band (hval i) (by standardize; omega) gap)
    trop
  rw [Scale.sum_const] at this
  unfold f at this
  xrtrop only [this,grid_drop h p]

theorem Band.thick (b : Band d) :
    b.slice.tray.share⁻¹ ≼ₐ[dGoal G] 1 := by
  rw [b.slice.share]; exact b.wide

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
