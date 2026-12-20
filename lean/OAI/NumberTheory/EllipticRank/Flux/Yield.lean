module
public import OAI.NumberTheory.EllipticRank.Flux.Trial
public import OAI.NumberTheory.EllipticRank.Flux.Delivery

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Mix
variable {t : Template m.C}

open HX.Obj

variable (d : Menu p) (x : p.Slip t I)

private theorem sales_eq :
    sales d x = (d.D (p.deck I) x.1.hi - d.D (p.deck I) x.1.lo - 6*x.width) * d.denom := by
  unfold sales Slip.pay Menu.D
  simp_rw [show ∀ j, 6 * p.target j * x.width = (6*x.width) * p.target j by intro; ring]
  rw [Scale.sum_sub,Scale.sum_sub,Scale.sum_mul]
  · rw [← Menu.denom, sub_mul,sub_mul,
      div_mul_cancel₀ _ d.denom_pos.ne',div_mul_cancel₀ _ d.denom_pos.ne']
  all_goals legal

variable [compileScale.Small I]

private theorem pay_bound
    (a : (p.deck I).Safe x.1.lo) (b : (p.deck I).Safe x.1.hi) (j) :
    |x.pay j| ≤ tier z 7 := by
  have r := p.deck_rated (I := I) (by
    rw [Big,hcard_hFin,← hnatCast_le (α:=ℝ)]
    trop only [compileScale.small_mod I])
  have lo := r.mono j (p.deck I).safe_bot a bot_le
  have hi := r.mono j b (p.deck I).safe_top le_top
  rw [(score_price j).bot] at lo
  have m : (p.deck I).X.dim = z.G.res (hcard I) * p.V.dim := p.base.pow_mass
  have w : x.width ≤ (p.deck I).X.dim := by
    rw [Slip.width,Sector.dim_obj]
    exact (sub_le_self _ x.1.lo.dim_nonneg).trans x.1.hi.dim_le
  have h : 0 ≤ x.width := x.1.obj.dim_nonneg
  rw [Slip.pay]
  xrtrop only [lo,hi,r.cap j,r.mono j a b x.1.le,w,h,m,compileScale.small_mod I]

omit [compileScale.Small I] in
private theorem quiet {U} (a : (p.deck I).Safe U) : (p.deck I).security U ≤ tier z 15 := by
  xrtrop only [a]

/-- Single-menu slip with nonpositive loss. In particular pay on this menu
  is very negative (`sales_eq`, aggregate price control, width bound). -/
theorem yields (g : d.Delivery t) : ∃ y : p.Slip t Pad, Legal y ∧ loss d y ≤ 0 := by
  obtain ⟨J,i,j,s,u,lu,a,b,c,pen,width,h⟩ := g
  let x : p.Slip t J := ⟨s,u⟩
  have l : Legal x := by unfold x; legal
  change _ ≤ x.width at width
  change d.D (p.deck J) x.1.hi - d.D (p.deck J) x.1.lo ≤ 2 * x.width at h
  have e : sales d x + tier z 11 ≤ 0 := by
    rw [sales_eq]
    xrtrop only [width,h]
  obtain ⟨y,ly,pn,wr,w,k⟩ := x.pad (pad_room J) l
  refine ⟨_,ly,(trial d y ly).mpr
    ⟨⟨⟨pn.trans pen, sub_nonpos.mpr (wr.trans ((x.warn_le l).mpr
      ⟨⟨quiet a,quiet b⟩,fun i => quiet (c i)⟩))⟩,by rw [w]; exact sub_nonpos.mpr width,
      by unfold sales; rw [k]; exact e⟩,
      fun j => by rw [k]; exact sub_nonpos.mpr (pay_bound x a b j)⟩⟩
