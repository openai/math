module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tickets
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin

/-!
# Paying coupons on active slots

Enlarge the active slot by using each sub-slot, paying on its
guarded pieces up to the clearance duration, one sector at a time.
This is done before reindexing widths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type} [Fintype ι]

namespace Shirt.Valid
abbrev clean (d : s.Valid) (I : Box L) (w : ℝ) : B.R.Bundle :=
  {(d.rational I w).subbundle with gen := (s.active I w).obj}
end Shirt.Valid

namespace Bobbin
variable (b : Bobbin s ι)

def duration (I : Box L) (k : b.grid.Row) (i : G) :=
  max 0 (I.band.lower * (b.v k i - I.age * logPrime s.ray.r))

def cap (I : Box L) := (B.prime s.ray.r).twist (I.band.upper * (2*b.base))

def Coupon (I w) (X : (Y.bolt.S I w).Cut) (E : B.R.Twist) : Prop :=
  E = 0 ∨ ∃ k i, E = (s.ray.v i).twist (b.duration I k i) ∧
    ∀ j, X ≤ side ((b.grid.zip j).blade Y I w) (k j)

def tickets (I w) : Tickets (s.active I w).obj :=
  fun U f D => ∃ K ≤ I, ∃ (g : Mor U.gen (Y.bolt.S K w).gen), ∃ E,
    g.range ≤ s.active K w ∧
    f ≫ₐ (s.active I w).incl = g ≫ₐ Y.bolt.resG I K w ∧
    b.Coupon K w g.range E ∧ U.Budget (Y.bolt.S K w) g (D+E)

variable (d : s.Valid)
abbrev fabric (I : Box L) (w : ℝ) : B.R.Bundle :=
  {((b.tickets I w).built (d.clean I w).form).rep with gen := (s.active I w).obj}

lemma baseTicket (I w) : b.tickets I w (d.clean I w) (aid _) 0 := by
  refine ⟨I,le_rfl,(s.active I w).incl,0,(Sb.range_incl ..).le,?_,.inl rfl,?_⟩
  · rw [ETape.resG,(Y.valid 1).res_self,Bundle.map_aid,Mor.aid_seq,Mor.seq_aid]
  · rw [add_zero,Bundle.budget_zero]
    exact ⟨_,(d.rational I w).subbundle_map⟩

namespace Good
variable {b} (h : b.Good) {I K : Box L} {w : ℝ}
include h d

lemma coupon_le {X E} (l : K ≤ I) (c : b.Coupon K w X E) :
    E ≤ b.cap I := by
  have p := mul_nonneg I.band.upper_pos.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.nn)
  rcases c with rfl|⟨k,i,rfl,_⟩
  · exact Place.twist_nonneg _ p
  apply le_trans _ (d.ray.groups.under i _ p)
  apply (s.ray.v i).twist_mono
  have m : K.band.lower ≤ I.band.upper :=
    Real.exp_monotone (K.band.lt.le.trans l.1.2)
  refine max_le p (mul_le_mul_of_nonneg_left ?_ K.band.lower_pos.le |>.trans
    (mul_le_mul_of_nonneg_right m (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.nn)))
  have a : 0 ≤ K.age * logPrime s.ray.r := mul_nonneg K.pos.le (Real.log_pos (by exact_mod_cast s.ray.r.property.one_lt)).le
  change b.base + b.fee k i - _ ≤ _
  linarith [h.bound k i]


lemma covered (I w U f D) (t : b.tickets I w U f D) :
    U.Budget (d.clean I w) f (D+b.cap I) := by
  obtain ⟨K,l,g,E,_,e,c,r⟩ := t
  apply (budget_sub (d.rational I w) ..).mpr
  rw [e]
  exact (r.seq (Bundle.Integral.budget ⟨_,rfl⟩)).mono
    (by rw [add_zero]; gcongr; exact h.coupon_le d l c)

lemma builds (I w) :
    (b.tickets I w).Builds ((b.tickets I w).built (d.clean I w).form) :=
  Tickets.build _ (b.baseTicket d I w) (b.cap I) (h.covered d I w)

lemma make {U f D} (t : b.tickets I w U f D) :
    U.Budget (b.fabric d I w) f D := (h.builds d I w).has t

lemma test {Y' : B.R.Bundle} {g E}
    (k : ∀ U f D, b.tickets I w U f D → U.Budget Y' (f ≫ₐ g) (D+E)) :
    (b.fabric d I w).Budget Y' g E := (h.builds d I w).test k

lemma enter (I w) : (d.clean I w).Integral (b.fabric d I w) (aid _) :=
  Bundle.budget_zero.mp (h.make d (b.baseTicket d I w))

lemma exit (I w) : (b.fabric d I w).Budget (d.clean I w) (aid _) (b.cap I) :=
  h.test d fun _ _ _ r => by rw [Mor.seq_aid]; exact h.covered d _ _ _ _ _ r

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Good
