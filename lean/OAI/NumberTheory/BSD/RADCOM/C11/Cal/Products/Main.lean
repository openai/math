module
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Program
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Product
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.TicketAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Ready
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Primary
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Section
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Step
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainOrder
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Product

-- Closing the market under adaptive tensor operations.

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
namespace ProdStep
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]

structure OK (P : Program C) (v : HV P.D.W P.D.σ) {J : Deck}
    (p : Ticket (group P.D J)) (t : Time) : Prop where
  valid : p.Valid
  ready : p.Ready
  e (x y) : p.e x y = bill t (fun s => (P.p s).e x y)
  h (x) : horizontal p v x ≤ bill t (fun s => P.fee s false x)
  d (y) : Whole y → p.vd y ≤ bill t (fun s => P.fee s true y)

def holds (P : Program C) (v : HV P.D.W P.D.σ) (l : Lot) (t : Time) : Prop :=
  ∃ (J : Deck) (p : Ticket (group P.D J)), p.lot = l ∧ OK P v p t

variable {P : Program C} {J : Deck} {β : Beta} {G : Guard C} (hG : G.Valid β)
  (hP : P.Valid β G) {v : HV P.D.W P.D.σ} (hv : v.Valid P.D.r β)
include hG hP hv

variable [C.ProductLength]

lemma claim {l t} (h : holds P v l t) : P.Claim β G l t := by
  obtain ⟨J,p,rfl,hp⟩ := h
  exact ⟨_,p,desk hP.desk hG J, hp.valid, hp.ready, rfl, hp.e,
    fun x => (vh_le _ hP.desk hp.valid hv x).trans (hp.h x), hp.d⟩

variable [C.Ab] [SectionBasic]

lemma start : ∃ l, holds P v l 0 ∧ l.Valid ∧ ∀ i x a, l.g i x a = 0 := by
  let J : Deck := { I := Unit, start := () }
  let D := group P.D J
  have d : D.Valid β G := desk hP.desk hG _
  let p : Ticket D := ⟨0,0,0,FChain.single _⟩
  have st (i : p.c.ι) : p.c.lo i < p.c.hi i := by
    apply lt_of_le_of_ne (p.c.le i)
    intro e
    have w : len (p.c.hi i) = 1 := d.raw.rk
    rw [← e] at w
    simpa using (show len (⊥ : D.W.Lat) = 1 from w)
  have hp : p.Valid := {
    strict := st
    h x := ⟨fun _ => (p.h_base d x).bot, fun _ => (p.h_base d x).top⟩
    d := (p.d_chain 0).mp ⟨fun _ => (p.d_base 0).bot, fun _ => (p.d_base 0).top⟩
    flat := by simp [p, Atlas.cost]
    rational := by intros; exact ⟨0,Rat.cast_zero.symm⟩
  }
  have stable (f) : p.Stable f := by
    refine fun i => ⟨?_, ?_⟩
    · change f.arr.map ⊥ ≤ ⊥
      simp
    · change f.arr.map D.W.full ≤ D.W.full
      simpa using f.arr.map_le_full D.W.full
  have bill_zero (f) : bill 0 f = 0 := by simp [bill]
  refine ⟨_, ⟨J,p,rfl,hp,⟨fun _ => stable _, fun _ => stable _⟩, ?_, ?_, ?_⟩, hp.lot d, ?_⟩
  · intro x y
    rw [bill_zero]
    exact (p.e_smul 0 x y).trans (by simp)
  · intro x
    rw [bill_zero, EReal.coe_zero]
    have r := (h_chain p hP.desk x).mp (hp.h x)
    exact le_of_eq (hv.word_zero p.c r)
  · intro y _
    rw [bill_zero, EReal.coe_zero]
    exact le_of_eq ((hp.vd_smul 0 y).trans (by simp))
  · intro i x a
    exact (p.g_smul i 0 x a).trans (by simp)

open Energy Deg in
omit hG hP hv [SectionBasic] in
lemma bound {t : Time} {f : Spot → ℝ} {l : Lot} (hl : l.Valid)
    {b : l.ι → Spot} {q : ℝ} {x : EReal} {y : l.ι → EReal}
    (hx : x ≤ bill t f) (hy : ∀ i, y i ≤ ((q^4 * f (b i) : ℝ) : EReal)) :
    x + ∑ i, (l.w i : EReal) * y i ≤ bill (l.pay t b q) f := by
  rw [Lot.bill_pay, Lot.avg, Finset.mul_sum, EReal.coe_add, ereal_coe_sum]
  refine add_le_add hx (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_left_comm (q^4), EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (hy i) (EReal.coe_nonneg.mpr (hl.nonneg i))

variable [C.Biexact] [C.PureRects] [C.Compatible KB] [SectionProduct]

lemma step (s : Step P J) {t} (h : OK P v s.p t) :
    holds P v s.next.lot (s.p.lot.pay t s.spot s.q) ∧
    s.p.lot.Adds P.menu s.spot s.q s.next.lot := by
  have hp := h.valid
  have dec := s.primary hP hp
  have lot := hp.lot (desk hP.desk hG J)
  constructor
  · refine ⟨_, _, rfl, ⟨s.strict hP hp, fun x => (dec x).1,
      (s.next.d_chain _).mp (s.secondary hP hp 0), s.flat hP hp, s.rational hP hp⟩,
      s.ready hP h.ready, ?_, ?_, ?_⟩
    · intro x y
      rw [s.e_next, h.e, Lot.bill_pay]
      have e : (fun i : s.p.lot.ι => (P.p (s.spot i)).e x y) = fun _ => s.ref.e x y :=
        funext fun i => (s.e_ref hP x y i).symm
      rw [e, lot.const]
    · intro x
      rw [s.horizontal_next hP hp hv]
      exact bound lot (h.h x) fun i => Step.letter_le hP hv (s.spot i) _ x
    · intro y hy
      rw [s.vd_next hP hp y hy]
      refine bound lot (h.d y hy) (fun i => ?_)
      have hr : (s.letter i).Valid := hP.valid _
      rw [hr.vd_smul, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (hP.d _ y) (EReal.coe_nonneg.mpr (by positivity))
  · refine ⟨Equiv.refl _, s.mass, ?_⟩
    rintro (_|_) x
    · exact (dec x).2
    · exact s.d_lot hP hp x

end ProdStep
open ProdStep

public theorem products [SectionBasic] [SectionProduct] : Products where
  run {C} _ _ _ _ _ _ _ _ _ _ {P G β} hg hp := by
    obtain ⟨v,hv⟩ := hg.hv hp.desk.raw hp.desk.guard
    refine ⟨holds P v, ⟨start hg hp hv, ?_⟩, fun _ _ => claim hg hp hv⟩
    rintro _ t ⟨J,p,rfl,h⟩ m b q _
    let s : Step P J := ⟨p,m,b,q⟩
    exact ⟨_,step hg hp hv s h⟩

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
