module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Damper.Damping
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Jac

/-!
# Switch-gadget volume

At the cold port tag the two alternatives (identity and shear).
Apply the Arch gadget bound with the Casimir damper, then remove the
damper by the hub determinant rule and go to long-hub volume.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal

open Ladder Real _root_.Matrix Matrix
open scoped _root_.Matrix

namespace Relay
variable {X O K : Type} [Semiring K]

@[instance_reducible] def frame (X O : Type) [Fintype X] [Fintype O] [Nonempty X] [Nonempty O] :
    Frame where
  X := X
  O := O
  I := O × Bool

abbrev Tbl (X O K : Type) := Matrix (X × O) (X × O) K
abbrev Wide (X O K : Type) := Matrix (X × O) (X × O × Bool) K

def branch (M : Bool → Tbl X O K) : Wide X O K :=
  of fun x y => M y.2.2 x (y.1,y.2.1)

def lit (M : Tbl X O K) (b : Bool) : Wide X O K :=
  branch (fun a => if a=b then M else 0)

variable [Fintype X] [Fintype O] [DecidableEq X] [DecidableEq O]

def showBit (b : Bool) : Matrix (X × O × Bool) (X × O) K :=
  of fun y x => if y = (x.1,x.2,b) then 1 else 0

def switch (M : Tbl X O K) := branch (fun a => cond a M 1)

theorem switch_show (M : Tbl X O K) (b : Bool) :
    switch M * showBit b = cond b M 1 := by
  ext x y; simp [showBit,mul_apply,switch,branch]

omit [DecidableEq X] [DecidableEq O] in
theorem mul_lit (D M : Tbl X O K) (b) : D * lit M b = lit (D*M) b := by
  ext x y; simp [lit,branch,mul_apply]; split <;> simp [mul_apply]

omit [DecidableEq X] [DecidableEq O] in
theorem fro_lit (M : Tbl X O ℚ) (b) : fro (lit M b) = fro M := by
  unfold fro
  rw [← sq_eq_sq₀ (l2_nonneg _) (l2_nonneg _),l2_sq,l2_sq]
  cases b <;> simp [Fintype.sum_prod_type,lit,branch]

variable [Nonempty X] [Nonempty O]
variable {n : ℕ} (h : Hammer X O n)

@[instance_reducible] def spark : (frame X O).Spark :=
  ⟨h.s.F,h.s.full,h.s.pos,h.s.matchHot⟩

omit [DecidableEq X] [DecidableEq O] in
theorem emits_lit {Y i} (e : h.s.Emits Y i) (b) : (spark h).Emits (lit Y b) i := by
  rintro o ⟨a,c⟩
  change h.s.F.Gr i (h.s.block (if c=b then Y else 0) o a)
  split
  · exact e ..
  · exact .zero _

abbrev Jobs (n : ℕ) := Option (Fin (n+1))

def degree (j : Jobs n) : ℕ := j.elim 0 Fin.val

theorem degree_le (j : Jobs n) : degree j ≤ n := by
  cases j
  · exact Nat.zero_le _
  · exact Fin.is_le _

def stage (j : Jobs n) := lit (rung h.E (degree j)) j.isSome

theorem fire (t) :
    ∑ j, shade (stage h j) t (degree j) =
      switch (climb h.E n (exp (-(2*t)))) := by
  rw [Fintype.sum_option]
  ext x ⟨y,o,b⟩
  have e (i : ℕ) : (exp (-(2*t)*i) : ℂ) = (exp (-(2*t)) : ℂ)^i := by
    rw [mul_comm (-(2*t)),exp_nat_mul,Complex.ofReal_pow]
  cases b
  · simp [Matrix.sum_apply,shade,stage,degree,switch,lit,branch,one_apply]
  · rw [climb,← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.add_apply,Matrix.sum_apply,shade,e]
    simp [stage,degree,switch,lit,branch,rungTerm,Matrix.sum_apply]

omit [DecidableEq X] [DecidableEq O] [Nonempty X] [Nonempty O] in
theorem shade_mul (D : Tbl X O ℚ) (M : Wide X O ℚ) (t i) :
    shade (D*M) t i = D.map cplx * shade M t i := by
  simp [shade]


def xmit (t : ℝ) := switch (climb h.E n (exp (-(2*t))))

theorem arch (W : Foundry) (D : Tbl X O ℚ)
    (cheap : ∀ j ≤ n, fro (D*rung h.E j)^2 ≤ Fintype.card (X×O) * exp (2*W.t*j)) :
    W.P ((W.hub (frame X O)).tensor (Function.uncurry (D.map cplx * xmit h W.t))) ≤
      ↑(W.charge (spark h) + W.lam * (logsize (X×O)/2 + logsize (Jobs n)) : ℝ) := by
  let g : Gadget W := {
    f := frame X O
    s := spark h
    J := Jobs n
    i := degree
    le := fun j => (degree_le j).trans ((show n ≤ 2*n by omega).trans_eq h.size.symm)
    Y := stage h
    emit := fun j => emits_lit h (h.rung_emits _) _
    D := D
    ω := logsize (X×O)/2
    cheap := fun j => by
      apply le_of_sq_le_sq _ (exp_pos _).le
      rw [stage,mul_lit,fro_lit,sq (exp _), ← exp_add]
      apply (cheap _ (degree_le j)).trans_eq
      symm
      rw [show logsize (X×O) / 2 + W.t * degree j + (logsize (X×O) / 2 + W.t * degree j) =
        logsize (X×O) + 2 * W.t * degree j by ring]
      rw [exp_add,logsize,Nat.card_eq_fintype_card,exp_log (by positivity)]
  }
  have k : D.map cplx * xmit h W.t = g.value := by
    rw [xmit,← fire,Matrix.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => (shade_mul ..).symm)
  rw [k]
  exact g.price_le

open H _root_.Filter Filter Topology
variable (W : Foundry)

@[instance_reducible] def rack (X O : Type) [Finite X] [Finite O] (y : ℝ) :
    Rack (X × O × Bool) :=
  Rack.full ((Flat.Box.leg (coord 0 y) X).prod (Flat.Box.leg 0 _))

private theorem damped (D : Tbl X O ℚ)
    (cheap : ∀ j ≤ n, fro (D*rung h.E j)^2 ≤ Fintype.card (X×O) * exp (2*W.t*j))
    (full : Long.Full (D.map cplx * xmit h W.t)) (sharp : W.P.Sharp) :
    W.P.vol (rack X O W.y) (D.map cplx * xmit h W.t) ≤
      2*n * (W.tipCost - W.h * log 2) + W.h/2 * log 2 + W.lam * logsize (Jobs n) := by
  let R := rack X O W.y
  let M := D.map cplx * xmit h W.t
  have t : Tendsto (W.P.cost R M) atTop (𝓝 (W.P.vol R M)) :=
    sharp.tendsto_probe true 0 R full
  let f (r : ℝ) (p : Base) := dist p (coord r 0) - r
  have fa : Tendsto (fun r => f r W.a) atTop (𝓝 (-W.h)) := by
    simp_rw [f,dist_comm W.a]; exact Long.hub_buse true W.h W.y 0
  have fc : Tendsto (fun r => f r W.c) atTop (𝓝 (-(W.h/2))) := by
    simp_rw [f,dist_comm W.c]; exact Long.hub_buse true (W.h/2) 0 0
  have b : W.P.vol R M ≤
      -W.h * logsize X + -(W.h/2) * logsize O +
      (h.s.F.n * W.tipCost + dist W.c 0 * logsize (O×Bool) + W.lam * logsize (Jobs n)) := by
    apply le_of_tendsto_of_tendsto' t
      (((fa.mul_const (logsize X)).add (fc.mul_const (logsize O))).add_const _)
    intro r
    rw [Price.cost,sub_le_iff_le_add, ← WithBot.coe_le_coe,
      Price.coe_real _ (full.nz R (coord r 0))]
    let W' := { W with q := coord r 0 }
    have e : R.tensor M (coord r 0) = (W'.hub (frame X O)).tensor (Function.uncurry M) := by
      have k : R.pad M = M := Rack.pad_full (W.stock (frame X O)) M
      rw [Rack.tensor, k]; rfl
    rw [e]
    apply (arch h W' D cheap).trans
    rw [WithBot.coe_le_coe]
    change h.s.F.n * W.tipCost +
      (dist W.a (coord r 0) * logsize X + dist W.c (coord r 0) * logsize O +
        dist W.c 0 * logsize (O×Bool)) + W.lam * (logsize (X×O)/2 + _) ≤
      _ + _ * logsize (X×O)
    rw [logsize_prod X O]
    exact (by unfold f; ring : _ = _).le
  apply b.trans_eq
  have x : logsize X = h.s.F.n * log 2 := by
    rw [logsize,← show Nat.card _ = Nat.card X from Nat.card_congr h.s.matchHot,Nat.card_eq_fintype_card,h.s.F.card_X,
      Nat.cast_pow,Nat.cast_ofNat, log_pow]
  have c : dist W.c 0 = W.h/2 := by
    unfold Foundry.c
    conv_lhs => rhs; rw [← coord_zero]
    rw [Long.coord_distX, sub_zero, abs_of_nonneg]
    linarith [W.long,W.ypos]
  rw [logsize_prod,show logsize Bool = log 2 by simp [logsize],x,c,h.size]
  push_cast
  ring

theorem bound (sharp : W.P.Sharp) :
    W.P.vol (rack X O W.y) (xmit h W.t) ≤
      2*n * (128*W.y^2/W.h * exp (-W.p/(2*W.y))) + W.h/2 * log 2 +
      W.lam * log (n+2) + W.lam * (4 * √n * exp (-W.t)) := by
  obtain ⟨D,U,ud,c,cheap⟩ := Damper.exists_discount h.smooth W.t
  have v : U.map cplx * D.map cplx = 1 := by
    simpa using congrArg (fun x => x.map cplx) ud
  have w := mul_eq_one_comm.mp v
  let M := D.map cplx * xmit h W.t
  have full : Long.Full M := by
    apply Long.Full.iff.mpr
    refine ⟨showBit false * U.map cplx,?_⟩
    rw [show M = _ * _ from rfl, ← Matrix.mul_assoc,Matrix.mul_assoc _ (xmit _ _),
      xmit,switch_show]
    simpa
  have e := sharp.mass_row true (rack X O W.y) full _ _ v w
  have left : U.map cplx * M = _ := show _ = xmit h W.t by rw [← Matrix.mul_assoc,v]; simp
  rw [left, Matrix.rdet_square, Price.mass_true, Price.mass_true,
    Price.total,Price.total,Nat.card_eq_fintype_card] at e
  have p : 0 < (Fintype.card (X × O) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ p
  rw [e]
  apply (add_le_add (mul_le_mul_of_nonneg_left (damped h W D cheap full sharp) p.le)
    (mul_le_mul_of_nonneg_left c W.P.pos.le)).trans_eq
  rw [Foundry.tipCost, show logsize (Jobs n) = log (n+2) by
    simp [logsize,Nat.card_eq_fintype_card,Jobs]; ring_nf]
  ring

end Relay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
