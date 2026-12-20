module
public import OAI.NumberTheory.EllipticRank.Flux.Sessions
public import OAI.NumberTheory.EllipticRank.Flux.Target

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

/-- Stack approachability rounds in `Big`, controlling penalty, security cost
  and individual pay. -/
theorem mix (g : ∀ d : Menu p, d.Delivery t) :
    ∃ y : p.Slip t Big, Legal y ∧ y.pen ≤ y.width / 100 ∧ y.warn ≤ tier z 16 ∧
      tier z 10 * (1 / tier z 8) ≤ y.width ∧ ∀ j, y.pay j ≤ tier z 10 / tier z 9 := by
  obtain ⟨d,h⟩ := strategy p
  obtain ⟨x,l,f⟩ := sessions g d
  obtain ⟨c,k⟩ := rounds h l f
  obtain ⟨y,ly,pn,w,e,a⟩ := Slip.reel round_room (fun i => x (c i)) (by legal)
  have q : z.G.res (hcard Round) = tier z 10 := by rw [Round,hcard_hFin]; rfl
  refine ⟨y,ly,pn.trans ?_,w.trans ?_,?_,fun j => (a j).le.trans (k j)⟩
  · rw [e,div_eq_inv_mul, ← Scale.sum_mul]
    · refine Scale.sum_mono (by legal) (by legal) (fun i => ?_)
      rw [← div_eq_inv_mul]
      exact (f (c i)).pen
    · legal
  · calc
      _ ≤ Scale.sum (fun _ : Round => 2 * tier z 15) :=
        Scale.sum_mono (by legal) (by legal) (fun i => (f (c i)).warn)
      _ ≤ _ := by rw [Scale.sum_const,q]; xrtrop only
  · rw [e, ← q, ← Scale.sum_const]
    exact Scale.sum_mono (by legal) (by legal) (fun i => (f (c i)).width)

-- As Seat.Safe.sync, with larger tolerance.
theorem clear {U : (p.deck I).X.Sub} (h : (p.deck I).security U ≤ tier z 16) :
    p.Sync U := by
  let a := p.deck I
  change (tier z 21 * charge m U +
    (2 * m.lip * tier z 20) * a.leaks U) / tier z 19 ≤ _ at h
  have hl := a.leaks_nonneg U
  constructor
  · xrtrop
  intro i
  change synchScale.Tiny (a.leak i U).val
  xrtrop [a.leak_nonneg i U, a.leak_le U i]

/-- Flux answer given single-menu deliveries, via mixing. -/
theorem answer (g : ∀ d : Menu p, d.Delivery t) : p.toRequest.Answer t := by
  obtain ⟨y,l,e,w,h,k⟩ := mix g
  obtain ⟨⟨a,b⟩,r⟩ := (y.warn_le l).mp w
  have one : 1 ≤ y.width := by xrtrop only [h]
  refine ⟨_,y.2,clear a, clear b,fun j => ?_,one,by legal,fun i => clear (r i),e⟩
  change (p.deck Big).price j y.1.hi - (p.deck Big).price j y.1.lo ≤
    10 * p.target j * y.width
  specialize k j
  rw [Slip.pay] at k
  xrtrop only [h,k]
