module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS.Fair
import OAI.NumberTheory.Langlands.Shutter.Curtain

/-!
# Vertical axes

The local slab rule (before combining with horizontal contacts).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open Shutter Toric
variable {B : Base} [Coherent B.R] (A : B.R.Bundle) {F : LField}

section
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}

def BaseGeo.room (b : BaseGeo X) (i : Strip) (u) :=
  b.age u ⊓ (b.band.bin i).lit

omit [Measured C] [LengthComplete C] in
lemma BaseGeo.room_mono (b : BaseGeo X) (i) : Monotone (b.room i) :=
  fun _ _ h => inf_le_inf (b.mono h) le_rfl

def MDS.ray (a : MDS X) (b : BaseGeo X) (i u P y) :=
  a.pkt P y ⊓ b.room i u

lemma MDS.Fit.room {a : MDS X} {b : BaseGeo X} (k : a.Fit b) (i u) :
    a.Stable (b.room i u) :=
  (k.age _).inf ((k.band _).stable.inf
    (MDS.External.stable (b := (b.band.pre _)ᶜ) (fun _ _ => (k.band _ _ _).compl)))

variable {D : Ac} [Abel D] [Measured D] [LengthComplete D] {Y : D}
  (f : RankHom (Sb X) (Sb Y)) (b : BaseGeo X)

omit [LengthComplete C] [LengthComplete D] in
lemma BaseGeo.room_map (i u) : (b.map f).room i u = f (b.room i u) := by
  simp [room,map]

lemma MDS.ray_map (a : MDS X) (i u P y) :
    (a.map f).ray (b.map f) i u P y = f (a.ray b i u P y) := by
  simp [ray,BaseGeo.room_map,map]

end

namespace MDS

abbrev Sites (F : LField) := {P : Site // P.Over F}

structure Firm (a : MDS A.gen) (b : BaseGeo A.gen) (F : LField) : Prop where
  pkt (P x) : A.Rational (a.pkt P x)
  age (u) : A.Rational (b.age u)
  bin (i) : A.Rational (b.band.bin i).lit
  quoted {i u y} : i ≤ b.freq → 0 ≤ u → y ∈ Set.Icc 0 a.w →
    Quote A (fun P : Sites F => a.ray b i u P.val y)
      (fun P => P.val.height * (i.hi*(a.w-y)))

structure Slab (a : MDS A.gen) (b : BaseGeo A.gen) (v : FinPlace F) (π : ℝ) : Prop where
  clear : Clear A a v
  zero : b.age 0 = ⊥
  nonneg : 0 ≤ π
  fee {P Q : Site} : P.Over F → Q.Over F →
    0 < Site.contact v P Q → π ≤ Site.contact v P Q
  through {P Q : Site} : P.Over F → Q.Over F →
    0 < Site.contact v P Q → ∀ {i u t}, i ≤ b.freq → 0 ≤ t → t ≤ u →
    ∀ {l d y y'}, l ≤ d →
    d-l ≤ i.lo*((y'-y)*Site.contact v P Q - ((u-t)/b.L)*π) →
    snap A v l d (a.ray b i u P y) ≤
      snap A v l d (b.room i t) ⊔ snap A v l d (a.pkt Q y')

variable {A} {a : MDS A.gen} {b : BaseGeo A.gen} {v : FinPlace F} {π : ℝ}
  {A' : B.R.Bundle} {f : RankHom A.Cut A'.Cut}

lemma Firm.map (h : Firm A a b F) (k : Carries A A' f) :
    Firm A' (a.map f) (b.map f) F where
  pkt _ _ := k.rational (h.pkt ..)
  age _ := k.rational (h.age ..)
  bin i := by
    simp only [BaseGeo.map,Line.bin_map,map_lit]
    exact k.rational (h.bin ..)
  quoted hi hu hy := by
    simp only [ray_map]
    exact k.quoted (h.quoted hi hu hy)

variable [∀ v : B.R.Place, v.canSpec.Good]

lemma Slab.map (h : Slab A a b v π) (k : Carries A A' f) :
    Slab A' (a.map f) (b.map f) v π where
  clear := h.clear.map k
  zero := by simp [BaseGeo.map,h.zero]
  nonneg := h.nonneg
  fee := h.fee
  through := by
    intro P Q p q c i u t hi ht tu l d y y' ld low
    obtain ⟨g,w⟩ := k.loc _ (pt B v).canSpec l d
    rw [ray_map,BaseGeo.room_map]
    simp only [MDS.map,snap,w,← map_sup]
    exact g.monotone (h.through p q c hi ht tu ld low)

lemma Clear.inf {P : Site} (h : Clear A a v) (o : P.Over F) {U} (s : a.Stable U) (x l d) :
    snap A v l d (a.pkt P x ⊓ U) =
      snap A v l d (a.pkt P x) ⊓ snap A v l d U := by
  obtain ⟨_,q,n,far⟩ := exists_far v o
  exact (h.pair o q n far ..).map_inf (s.flip ..)

namespace Slab
variable (k : Slab A a b v π) (fit : a.Fit b) {P Q : Site}
  (p : P.Over F) (q : Q.Over F) (c : 0 < Site.contact v P Q)
  {i : Strip} (hi : i ≤ b.freq) {u : ℝ} (hu : 0 ≤ u)
  {l d : ℝ} (ld : l ≤ d) {y y' : ℝ}
include k fit p q c hi hu ld

lemma full (low : d-l < i.lo*(y'-y)*Site.contact v P Q - i.lo*((u/b.L)*π)) :
    snap A v l d (a.ray b i u P y) ≤ snap A v l d (a.ray b i u Q y') := by
  have h := k.through p q c hi le_rfl hu (y:=y) (y':=y') ld
    (by rw [sub_zero]; linarith only [low])
  rw [BaseGeo.room,k.zero,bot_inf_eq] at h
  simp only [snap,Arith.Specialization.sp_bot,bot_sup_eq] at h
  rw [ray,ray,k.clear.inf q (fit.room ..)]
  exact le_inf h (Arith.Specialization.sp_mono _ _ _ _ inf_le_right)

lemma tri {e U} (cov : ∀ t y', 0 ≤ t → t + b.L*y' ≤ e →
    a.ray b i t Q y' ≤ U)
    (low : d-l < (e-(u+b.L*y)) * (i.lo*Site.contact v P Q / b.L)) :
    snap A v l d (a.ray b i u P y) ≤ snap A v l d U := by
  let f t := (e-t)/b.L
  let s := snap A v l d
  have m : Monotone s := Arith.Specialization.sp_mono ..
  have ip := b.positive.trans_le hi.1
  let r := i.lo*Site.contact v P Q / b.L
  have rp : 0 < r := div_pos (mul_pos ip c) b.pos
  let δ := (e-(u+b.L*y)) - (d-l)/r
  have pos : 0 < δ := sub_pos.mpr ((div_lt_iff₀ rp).mpr low)
  have test t z (nn : 0 ≤ t) (tu : t ≤ u) (lt : z-t < δ) :
      s (a.ray b i u P y) ≤ s (b.room i t) ⊔ s (a.pkt Q (f z)) := by
    apply k.through p q c hi nn tu ld
    have gt := (div_lt_iff₀ rp).mp (lt_sub_comm.mp lt)
    refine gt.le.trans ((le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
        (mul_le_mul_of_nonneg_left (k.fee p q c)
          (div_nonneg (sub_nonneg.mpr tu) b.pos.le))) ip.le))
    unfold f r
    field_simp [b.pos.ne']
    ring
  refine curtain (fun t => s (b.room i t)) (fun t => s (a.pkt Q (f t))) hu
    (fun _ h _ => m (b.room_mono _ h))
    (fun _ h _ => m (a.mono Q (div_le_div_of_nonneg_right (sub_le_sub_left h _) b.pos.le)))
    pos (fun t z n h g => test t z n (h.trans g)) ?_ (m inf_le_right) ?_
  · simpa [s,snap,BaseGeo.room,k.zero] using test 0 0 le_rfl hu (by simpa)
  · intro t n _
    unfold s
    rw [inf_comm,←k.clear.inf q (fit.room ..)]
    exact m (cov t (f t) n (by unfold f; rw [mul_div_cancel₀ _ b.pos.ne',add_sub_cancel]))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS.Slab
