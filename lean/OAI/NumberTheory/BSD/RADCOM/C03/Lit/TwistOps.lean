module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Lit
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineSat
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.FormsOps

/-! # Lattice laws for twists -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Twist
open Sheet

variable {W : Coh} {g : Ground} (T : W.Twist g)
variable {d e : Bill} {A B : W.C.Ob}

lemma line_nonpos (hd : d.Over g) (h : d ≤ 0) :
    W.Below (T.line d) 1 := by
  simpa using T.monotone hd Bill.over_zero h

lemma line_nonneg (hd : d.Over g) (h : 0 ≤ d) :
    W.Below 1 (T.line d) := by
  simpa using T.monotone Bill.over_zero hd h

lemma neg_mul_line (hd : d.Over g) : T.line (-d) * T.line d = 1 := by
  rw [← T.line_add hd.neg hd, neg_add_cancel, T.line_zero]

lemma line_mul_neg (hd : d.Over g) : T.line d * T.line (-d) = 1 := by
  rw [← T.line_add hd hd.neg, add_neg_cancel, T.line_zero]

variable [W.Strict]

lemma comm (hd : d.Over g) (he : e.Over g) : W.Comm (T.line d) (T.line e) :=
  (T.monotone hd (hd.sup he) le_sup_left).comm_left
    (T.monotone he (hd.sup he) le_sup_right)

lemma comm_one (hd : d.Over g) : W.Comm (T.line d) 1 := by
  simpa using T.comm hd Bill.over_zero

lemma comm_mul (hd : d.Over g) (a : W.Bundle A) :
    W.Comm (T.line d * A) A := by
  simpa using (T.comm_one hd).mul a.comm

lemma join_one (hd : d.Over g) (he : e.Over g) (h : d ⊔ e = 0) :
    W.join (T.line d) (T.line e) = 1 := by
  have a := T.line_nonpos hd (h ▸ le_sup_left)
  have b := T.line_nonpos he (h ▸ le_sup_right)
  rw [← (a.join b).sub_im, a.im_join b, T.cover hd he h, Ob.sub_full]

lemma line_sup (hd : d.Over g) (he : e.Over g) :
    T.line (d ⊔ e) = W.join (T.line d) (T.line e) := by
  have hm := hd.sup he
  have h0 : (d - (d ⊔ e)) ⊔ (e - (d ⊔ e)) = 0 := by rw [← sup_sub, sub_self]
  have k := (T.comm (hd.sub hm) (he.sub hm)).join_mul (T.isLine hm).bundle
  rw [← T.line_add (hd.sub hm) hm, ← T.line_add (he.sub hm) hm,
    T.join_one (hd.sub hm) (he.sub hm) h0] at k
  simpa using k.symm

lemma line_inf (hd : d.Over g) (he : e.Over g) :
    T.line (d ⊓ e) = W.meet (T.line d) (T.line e) := by
  have hm := hd.inf he
  apply ((T.monotone hm hd inf_le_left).meet (T.monotone hm he inf_le_right)).eq_of_d
  have val := (T.comm hd he).valuation
  rw [← T.line_sup hd he, T.d_line (hd.sup he), T.d_line hd, T.d_line he,
    ← Bill.deg_add, ← inf_add_sup d e, Bill.deg_add, add_comm (d ⊓ e).deg] at val
  rw [T.d_line hm]
  exact (add_left_cancel val).le

lemma below_iff (hd : d.Over g) (he : e.Over g) :
    W.Below (T.line d) (T.line e) ↔ d ≤ e := by
  refine ⟨fun h => ?_, T.monotone hd he⟩
  have eq : (d ⊔ e).deg = e.deg := by
    rw [← T.d_line (hd.sup he), T.line_sup hd he, h.join_right, T.d_line he]
  rcases (le_sup_right (a := d) (b := e)).eq_or_lt with k|k
  · exact sup_eq_right.mp k.symm
  · exact ((Bill.deg_strictMono k).ne eq.symm).elim

lemma line_inj (hd : d.Over g) (he : e.Over g) : T.line d = T.line e ↔ d = e := by
  have a := (T.isLine hd).bundle.below
  refine ⟨fun h => le_antisymm ((T.below_iff hd he).mp ?_) ((T.below_iff he hd).mp ?_),
    congrArg T.line⟩ <;> rwa [← h]

lemma formGap (hd : d.Over g) (he : e.Over g) :
    W.formGap (T.line d) (T.line e) = ((d-e) ⊔ 0).deg := by
  rw [(T.comm hd he).gap_join, ← T.line_sup hd he, T.d_line (hd.sup he),
    T.d_line he, ← Bill.deg_sub, sup_sub, sub_self]

lemma formDist (hd : d.Over g) (he : e.Over g) :
    W.formDist (T.line d) (T.line e) = |d-e|.deg := by
  rw [(T.comm hd he).dist_eq, ← T.line_sup hd he, ← T.line_inf hd he,
    T.d_line (hd.sup he), T.d_line (hd.inf he), ← Bill.deg_sub]
  rw [sup_sub_inf_eq_abs_sub, abs_sub_comm]

lemma integral_move (hd : d.Over g) (he : e.Over g) (f : W.G.Arr) :
    W.Integral (T.line d * A) (T.line e * B) f ↔
      W.Integral A (T.line (e-d) * B) f := by
  constructor
  · intro h
    have k := (T.isLine hd.neg).integral h
    rwa [← mul_assoc, T.neg_mul_line hd, one_mul, ← mul_assoc,
      ← T.line_add hd.neg he, neg_add_eq_sub] at k
  · intro h
    have k := (T.isLine hd).integral h
    rwa [← mul_assoc, ← T.line_add hd (he.sub hd), add_sub_cancel] at k

lemma near (hd : d.Over g) (he : e.Over g) (h : W.Comm A B) :
    W.Comm (T.line d * A) (T.line e * B) :=
  (T.comm hd he).mul h

end OAI.NumberTheory.BSD.RADCOM.Coh.Twist

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Twist
open Sheet

variable {W : Coh} (T : W.Twist ⊤)

lemma all_line (d : Bill) : W.Line (T.line d) := T.isLine (by simp)

lemma all_add (d e : Bill) : T.line (d+e) = T.line d * T.line e :=
  T.line_add (by simp) (by simp)

lemma all_mono {d e : Bill} (le : d ≤ e) : W.Below (T.line d) (T.line e) :=
  T.monotone (by simp) (by simp) le

lemma all_deg (d : Bill) : W.d (T.line d) = d.deg := T.d_line (by simp)

variable [W.Strict]

lemma all_comm (d e : Bill) : W.Comm (T.line d) (T.line e) :=
  T.comm (by simp) (by simp)

lemma all_sup (d e : Bill) : T.line (d ⊔ e) = W.join (T.line d) (T.line e) :=
  T.line_sup (by simp) (by simp)

lemma all_inf (d e : Bill) : T.line (d ⊓ e) = W.meet (T.line d) (T.line e) :=
  T.line_inf (by simp) (by simp)

end OAI.NumberTheory.BSD.RADCOM.Coh.Twist
