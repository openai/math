module

public import OAI.NumberTheory.EllipticRank.FineBooth.View
public import OAI.NumberTheory.RankCircuits.VF.Cost
public import OAI.NumberTheory.RankCircuits.SQ.VerBill
public import OAI.NumberTheory.RankCircuits.SQ.Travel
public import OAI.NumberTheory.RankCircuits.WFlags.Degree

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA Growth ScaleSeq Arena Square HX HX.Obj VF

set_option synthInstance.maxSize 4096
variable {z : Archive} [PlaceAPI]

abbrev Slate (z : Archive) := (z.main.X hiSlot).Flag

@[trop_unfold] def toll (X : Slate z) : S.R :=
  S.res (max (-1) (min (Q 10) (highCost z X).val))

theorem toll_mono {X Y : Slate z} (p : highCost z X ≤ highCost z Y) : toll X ≤ toll Y := by rtrop

theorem toll_paid (X : Slate z) {cost : ℝ} (n : 0 ≤ cost) :
    toll X ≤ₐ[2] S.ofReal cost ↔ highCost z X ≤ₐ[2] z.main.G.ofReal cost := by
  have : 0 ≤ std cost := by standardize; assumption
  constructor <;> intro h <;> rtrop

private theorem toll_of_degree {X Y : Slate z}
    (e : (z.vf.body hiSlot 0).dg X ≤ₐ[z.main.G.res S.v] (z.vf.body hiSlot 0).dg Y) :
    toll Y ≤ toll X := by
  have c : highCost z Y ≤ₐ[z.main.G.res S.v] highCost z X := by
    unfold highCost
    rw [AlmostLE,← sub_div,neg_sub_neg]
    rtrop only [e]
  rtrop only [c]

private theorem shift_deg {X : Slate z} (b : X.box amplitude) (s : Shift z) :
    (z.vf.body hiSlot 0).dg X ≤ₐ[z.main.G.res S.v] (z.vf.body hiSlot 0).dg (s.pilot.move X) := by
  have m : z.main.u.Mod (z.main.price s.mat) := by trop only [s.price]
  have h := z.vf.slot_ver_price (s:=hiSlot) (by trop) z.main.u.mod_zero z.vf.ready_coat m
  rw [← s.hom] at h
  have e := h.dg_aut_lower b (by trop) (by trop)
  rtrop only [e,s.price]

omit [PlaceAPI] in
private theorem from_half {G : Scale} {a b c s t : G.R} (p : 2 ≤ s) (q : s ≤ t)
    (h : a ≤ₐ[s] b) (k : (1-1/2)*a + (1/2)*b ≤ₐ[t] c) :
    a ≤ₐ[s] c := by
  have u := (AlmostLE.refl ((1-1/2)*a)).add
    (h.mul_left_nonneg (z:=1/2) (by norm_num) (by trop))
  rw [show (1-1/2)*a + 1/2*a = a by ring] at u
  exact u.trans (by trop only [k,p,q])

/-- Enough convexity for pause: moving halfway toward a spectator shift does not hurt. -/
theorem toll_mid {X : Slate z} (b : X.box amplitude) (s : Shift z) :
    toll (X.seg (s.pilot.move X) (1/2)) ≤ toll X := by
  have e := (z.vf.body hiSlot 0).dg_seg (b.fits (by trop))
    (Flag.box.fits (b.move s.pilot) (by trop))
    (u := 1/2) (by trop) (by trop)
  have f : z.main.G.res (1/2) = 1/2 := by rtrop
  rw [f] at e
  apply toll_of_degree
  exact from_half (by rtrop) (by rtrop) (shift_deg b s) e
