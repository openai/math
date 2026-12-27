module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop

/-!
# Tails for regular rules

A local size/width at an occurrence is bounded by an affine expression
in the demands there (`amp`). Its squared tail at a sufficiently high
threshold is thus controlled by the incoming squared tail. This also
bounds the *full* second moment on corrections since the total first
moment there is limited (`toll_le`).

All rough constants summarized into a parameter K;
powers chosen with ample overestimates.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

open Moment
variable {q : ℕ} {S : Shape q} {m : Motif} {P Z : Type}
variable {f : Frame m S} {a : ISA S.Slot Z} {k : Book m}

namespace Bid

section
variable (b : Bid f P a k) (D M : ℕ)

/-- Local amplitude, controlling supply widths (their sum)
as well as correction units. -/
def amp (o : f.Occ) := D * (M + ∑ d, b.dem o d)

theorem dem_tail (r : ℝ) :
    ∑ o, ∑ d, excess r (b.dem o d)^2 = 2 * raw b.n.w r := by
  let g (i : S.Inc) := excess r (b.endWidth i)^2
  calc
    _ = ∑ x, g (b.l.which x) := (Fintype.sum_prod_type_right _).symm
    _ = ∑ i, g i := b.l.which.sum_comp g
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]; rfl

end

structure Cap (m : Motif) (p : Price) (C D : ℕ) (K : ℝ) : Prop where
  two : 2 ≤ K
  dem : Fintype.card m.D ≤ K
  sup : Fintype.card m.E ≤ K
  fraction : p.P ≤ K
  mult : p.D ≤ K
  geom : C ≤ K
  cost : D ≤ K

open Filter in
theorem cap_exists (m : Motif) (p : Price) (C D : ℕ) : ∃ K, Cap m p C D K := by
  apply Eventually.exists (f:=atTop)
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (Fintype.card m.D : ℝ),
    eventually_ge_atTop (Fintype.card m.E : ℝ), eventually_ge_atTop p.P,
    eventually_ge_atTop (p.D : ℝ), eventually_ge_atTop (C : ℝ), eventually_ge_atTop (D : ℝ)]
  exact fun _ => Cap.mk

variable {p : Price} {C D M R : ℕ} {K : ℝ}

lemma Cap.nn (cap : Cap m p C D K) : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 2).trans cap.two

variable (b : Bid f P a k) (cap : Cap m p C D K)
include cap

theorem amp_tail {r : ℝ} (rt : M ≤ r) :
    raw (b.amp D M) (K^4*r) ≤ K^4 * raw b.n.w r := by
  have kn := cap.nn
  have rn := le_trans (Nat.cast_nonneg M) rt
  have loc (o) : excess (K^4*r) (b.amp D M o) ≤ K * ∑ d, excess r (b.dem o d) := by
    have hd := Finset.sum_le_sum (s:=Finset.univ) (fun d _ => Moment.cap r (b.dem o d))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hd
    have hn : 0 ≤ K * ∑ d, excess r (b.dem o d) :=
      mul_nonneg kn (Finset.sum_nonneg fun _ _ => nn ..)
    refine max_le ?_ hn
    rw [sub_le_iff_le_add, add_comm]
    unfold amp; push_cast
    apply le_trans (mul_le_mul cap.cost (add_le_add le_rfl hd) (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) kn)
    rw [← add_assoc, mul_add]
    exact add_le_add (by trop only [kn,rn,rt,cap.two,cap.dem]) le_rfl
  calc
    _ ≤ (K^2 * Fintype.card m.D) * ∑ o, ∑ d, excess r (b.dem o d)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun o _ => (pow_le_pow_left₀ (nn ..) (loc o) 2).trans ?_)
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (cs _) (sq_nonneg _)
    _ ≤ _ := by
      rw [b.dem_tail]
      trop only [raw_nn b.n.w r,kn,cap.two,cap.dem]

variable (ok : k.Ok D R M)
include ok

omit cap in
theorem supply_le (e : m.E) (o : f.Occ) :
    b.supply (e,o) ≤ b.amp D M o :=
  (Finset.single_le_sum (f:=fun e => b.supply (e,o))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans
    ((ok (b.dem o)).width_le (b.answer o))

omit cap in
theorem charge_le (c : Bool) (o : f.Occ) :
    (b.piece o).charge c ≤ b.amp D M o := by
  unfold Book.Piece.charge Expansion.charge
  split
  · exact (ok (b.dem o)).size_le
  · exact Nat.zero_le _

omit cap ok in
private theorem excess_sq_le (t : ℝ) {x y : ℕ} (h : x ≤ y) :
    excess t x ^ 2 ≤ excess t y ^ 2 :=
  pow_le_pow_left₀ (nn ..) (by unfold excess; gcongr) _

theorem supply_tail {r : ℝ} (rt : M ≤ r) :
    raw b.supply (K^4*r) ≤ K^5 * raw b.n.w r := by
  have loc (e) : raw (fun o => b.supply (e,o)) (K^4*r) ≤ K^4 * raw b.n.w r :=
    le_trans (Finset.sum_le_sum fun o _ => excess_sq_le _ (b.supply_le ok e o))
      (b.amp_tail cap rt)
  have h := Finset.sum_le_card_nsmul Finset.univ _ _ (fun e _ => loc e)
  rw [Finset.card_univ, nsmul_eq_mul] at h
  rw [raw,Fintype.sum_prod_type]
  exact h.trans (by trop only [cap.sup,cap.nn,raw_nn b.n.w r])

omit cap ok in
private theorem excess_pay {t x : ℝ} (hx : 0 ≤ x) :
    x^2 ≤ 2*t*x + excess t x ^ 2 := by
  unfold excess
  rcases le_total 0 (x-t) with h|h
  · rw [max_eq_left h]; nlinarith [sq_nonneg t]
  · rw [max_eq_right h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx h]

variable {X B : ℕ}

theorem toll_le {r : ℝ} (rt : M ≤ r) (hk : b.Kept B X) (hb : 1 ≤ B) :
    b.toll ≤ 2 * (2*(K^4*r) * (X/B : ℝ) + K^4 * raw b.n.w r) := by
  have nn : 0 ≤ K^4*r := mul_nonneg (pow_nonneg cap.nn _) ((Nat.cast_nonneg M).trans rt)
  have first (c) : (b.charge c : ℝ) ≤ X/B := by
    have : (B:ℝ) * b.charge c ≤ X := by exact_mod_cast hk c
    change (b.charge c : ℝ) ≤ X/B
    trop only [hb,this]
  have loc (c) : ∑ o, ((b.piece o).charge c : ℝ)^2 ≤
      2*(K^4*r) * (X/B : ℝ) + K^4 * raw b.n.w r := by
    apply le_trans (Finset.sum_le_sum fun o _ =>
      excess_pay (t := K^4*r) (Nat.cast_nonneg ((b.piece o).charge c)))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (first c) (by positivity)) ?_
    exact le_trans (Finset.sum_le_sum fun o _ => excess_sq_le _ (b.charge_le ok c o))
      (b.amp_tail cap rt)
  rw [toll, Fintype.sum_bool,two_mul]
  exact add_le_add (loc _) (loc _)

variable {u : Checkpoint}
variable (hp : b.l.Pays p) (arcs : f.dst.a ≤ C * S.a)
    (hold : u.Holds X S b.n.w) (room : M * S.a * B ≤ X) (hb : 1 ≤ B)
include hp arcs hold room hb

theorem stress_tail :
    Tail f.dst b.outWidth (K^20 * u.r * X / f.dst.a) ≤ K^20 * u.t * X^2 := by
  let r : ℝ := u.r * X / S.a
  have rn := le_trans zero_le_one u.r1
  have kn := cap.nn
  have tn := u.tp.le
  have mr : (M:ℝ) ≤ r := by
    trop only [S.a_pos,room,hb,rn,u.r1]
  have rr := (Nat.cast_nonneg M).trans mr
  have route : raw b.outWidth (p.D*r+K^4*r) ≤
      p.split * (p.D * raw b.n.w r + K^5 * raw b.n.w r) := by
    have h : raw b.outWidth (p.D*r+K^4*r) ≤
        p.split * (p.D * raw b.n.w r + raw b.supply (K^4*r)) :=
      b.raw_route hp rr (mul_nonneg (pow_nonneg kn _) rr) _
        (fun _ => sq_nonneg _) (fun _ _ => le_rfl)
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (b.supply_tail cap ok mr)) p.split_nn)
  have low : (S.a:ℝ) * raw b.n.w r ≤ u.t * X^2 := hold.tail
  apply (Checkpoint.tail_mono _ _ (show (p.D*r+K^4*r) ≤ _ by
    trop only [arcs,S.a_pos,f.dst.a_pos,kn,rn,cap.two,cap.geom,cap.mult])).trans
  apply le_trans (mul_le_mul_of_nonneg_left route (Nat.cast_nonneg f.dst.a))
  trop only [arcs,kn,tn,cap.two,cap.geom,cap.mult,p.split_nn,p.split_le,
    low,raw_nn b.n.w r]

theorem stress_energy {ρ : ℝ} (hr : 0 < ρ)
    (factor : f.dst.a * p.mult m ≤ ρ * S.a)
    (hk : b.Kept B X) :
    Energy f.dst b.outWidth ≤ (ρ * u.y + K^20*(u.r/B + u.t)) * X^2 := by
  let r : ℝ := u.r * X / S.a
  have rn := le_trans zero_le_one u.r1
  have kn := cap.nn
  have tn := u.tp.le
  have mr : (M:ℝ) ≤ r := by
    trop only [S.a_pos,room,hb,rn,u.r1]
  have low : (S.a:ℝ) * raw b.n.w r ≤ u.t * X^2 := hold.tail
  apply (b.price hp ok factor).trans
  rw [add_mul, mul_assoc ρ]
  apply add_le_add (mul_le_mul_of_nonneg_left hold.energy hr.le)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (b.toll_le cap ok mr hk hb))
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p.split_nn) p.P_nn)
      (Nat.cast_nonneg _)))
  trop only [room,arcs,S.a_pos,hb,kn,tn,rn,u.r1,cap.two,cap.geom,cap.cost,
    p.split_nn,p.split_le,p.P_nn,cap.fraction,b.l.card_occ_le,low,raw_nn b.n.w r]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Bid
