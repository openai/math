module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.Flux.Slip
public import OAI.NumberTheory.EllipticRank.Flux.Slots
public import OAI.NumberTheory.EllipticRank.HX.Pavilion

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Slip
open HX.Obj

variable {K : NSA.Obj.{0}} [z.G.Small K]
variable {t : Template m.C}

private theorem pack_warn {f} (k : Packing (fun _ : I => p.deck J) (p.deck K) f)
    (v : I → z.G.R) (U : I → (p.V.pow J).Sub)
    (h : ∀ i, (p.deck J).security (U i) ≤ v i)
    (lv : Legal v := by legal) (l : Legal U := by legal) :
    (p.deck K).security (f.image (.pi U)) ≤ Scale.sum v := by
  have e := score_security.pack k U
  have g := Scale.sum_mul (-1) (show Legal fun i => (p.deck J).security (U i) by legal)
  simp only [neg_one_mul] at g
  rw [g] at e
  rw [neg_inj.mp e]
  exact Scale.sum_mono (by legal) lv h

private theorem pack_pay {f} (k : Packing (fun _ : I => p.deck J) (p.deck K) f)
    (x : I → p.Slip t J) (l : Legal x) (y : p.Slip t K)
    (e : y.1 = (Sector.pi (fun i => (x i).1) (by legal) (by legal)).image f)
    (w : y.width = Scale.sum (fun i => (x i).width)) (j) :
    y.pay j = Scale.sum (fun i => (x i).pay j) := by
  unfold pay
  rw [e,Sector.lo_image,Sector.hi_image,Sector.lo_pi,Sector.hi_pi,w,
    (score_price j).pack k _ _, (score_price j).pack k _ _,Scale.sum_sub,Scale.sum_sub,Scale.sum_mul]
  all_goals legal

/-- Combining slips via a packing; template stacks, score accounting exact. -/
theorem reel (room : hcard I * hcard J ≤ hcard K) (x : I → p.Slip t J) (l : Legal x) :
    ∃ y : p.Slip t K, Legal y ∧ y.pen ≤ Scale.sum (fun i => (x i).pen) ∧
      y.warn ≤ Scale.sum (fun i => (x i).warn) ∧
      y.width = Scale.sum (fun i => (x i).width) ∧
      ∀ j, y.pay j = Scale.sum (fun i => (x i).pay j) := by
  obtain ⟨f,k⟩ := p.slots room
  let s := (Sector.pi (fun i => (x i).1)).image f
  obtain ⟨g,e⟩ := Sector.pavilion (fun i => (x i).1) k.injective
  change _ ≃ₕ s.obj at g
  let y : p.Slip t K :=
    ⟨s,fun j => g.hom.image (.pi fun i => (x i).2 j)⟩
  have ly : Legal y := by unfold y; legal
  obtain ⟨r,h⟩ := t.stack (by legal) (u := fun i => (x i).2) (by legal) g
  change ∀ i, t.emit y.2 i = _ at r
  have w : y.width = Scale.sum (fun i => (x i).width) :=
    g.bijective.dim_eq.symm.trans (dim_pi _)
  refine ⟨y,ly,h,(y.warn_le ly).mpr ?_,w,pack_pay k x l y rfl w⟩
  have a i := ((x i).warn_le (by legal)).mp le_rfl
  refine ⟨⟨pack_warn k _ _ (fun i => (a i).1.1),pack_warn k _ _ (fun i => (a i).1.2)⟩,fun j => ?_⟩
  have eq : y.signal j = f.image (.pi fun i => (x i).signal j) := by
    rw [signal, r]
    exact e _ (by legal)
  rw [eq]
  exact pack_warn k _ _ (fun i => (a i).2 j)

theorem pad (room : hcard J ≤ hcard K) (x : p.Slip t J) (l : Legal x) :
    ∃ y : p.Slip t K, Legal y ∧ y.pen ≤ x.pen ∧ y.warn ≤ x.warn ∧
      y.width = x.width ∧ y.pay = x.pay := by
  have e : hcard (fixed Unit) = 1 := by standardize; simp
  have r : z.G.res (hcard (fixed Unit)) = 1 := by
    rw [e]
    rw [show ((1 : ℕˢ) : ℝˢ) = 1 by standardize; simp]
    xrtrop
  obtain ⟨y,ly,pn,w,b,h⟩ := reel (K := K) (by rw [e,one_mul]; exact room)
    (fun _ : fixed Unit => x) (by legal)
  simp only [Scale.sum_const,r,one_mul] at pn w b h
  exact ⟨y,ly,pn,w,b,funext h⟩
