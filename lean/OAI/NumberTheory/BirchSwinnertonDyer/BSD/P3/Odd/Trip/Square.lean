module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Tuning.Beacon


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4 Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound


namespace Tuning

structure Ticket (T : Primary) (w : ℝ) where
  b : Beacon
  P : Seam
  Q : Seam
  pCap : ℝ
  qCap : ℝ
  replicaP : Replica (rev b.S) P pCap
  replicaQ : Replica (- rev b.S) Q qCap
  p_mass : P.nu = 1
  q_mass : Q.nu = 1
  pre : Rate (rev (P+Q)) A
  out : Rate (rev b.S) A
  back : Rate b.S A
  close : Rate (rev P) A
  horiz : Rate b.S Pole.H
  vert : Rate (rev b.S) Pole.H
  toll : Backdrop
  toll_nn : 0 ≤ toll.pole
  pays (a : ℝ) : 0 ≤ a → Pays T (a • rev b.S) true (a • toll.pole)
  w_pos : 0 < w

lemma hasTicket (T : Primary) {w : ℝ} (hw : 0 < w) : Nonempty (Ticket T w) := by
  obtain ⟨b⟩ := beacon
  obtain ⟨P,p,rp,mp⟩ := squareReplica b.rev_cap.level
  obtain ⟨Q,q,rq,mq⟩ := squareReplica (S := -rev b.S) b.rev_cap.level.neg
  obtain ⟨f,nn,pays⟩ := b.rev_fee T
  refine ⟨b,P,Q,p,q,rp,rq,mp,mq,?_,b.rev_cap.rateA,b.cap.rateA,rp.cap.rateA,
    b.cap.rateH,b.rev_cap.rateH,f,nn,pays,hw⟩
  rw [map_add]
  exact (rp.cap.add rq.cap).rateA

namespace Ticket

variable {T : Primary} {w : ℝ} (k : Ticket T w)

/-! ## Fixed rates -/

def r := max (k.Q.mu + k.b.S.nu) (k.pre.c * (2 + G))
def ell := 1 + k.r - k.Q.mu + k.toll.mass - k.b.S.nu
def m := k.out.c * (1 + k.ell)
def n := k.back.c * (1 + k.m)
def e := k.close.c * (2 + G)

def bg := aPin (bPin (bPin 0 1) (G + 2)) k.m
def f := aPin (aPin (combine (combine (aPin 0 k.r) k.toll) k.toll) k.n) k.e
def h := 1 + k.r + k.toll.mass
def short := k.bg.mass + G + 1

def β := max 1 (k.horiz.c * (1 + k.short))

def count := 1 + k.h + w + k.h/w
def total := max 1 (max (max k.short k.bg.size) (max k.vert.c k.count))

lemma r_nn : 0 ≤ k.r :=
  le_max_of_le_right (mul_nonneg k.pre.nn (by linarith [G_nonneg]))

lemma ell_nn : 0 ≤ k.ell := by
  have : _ ≤ k.r := le_max_left ..
  unfold ell
  linarith [backdrop_nn k.toll_nn]

lemma m_nn : 0 ≤ k.m := mul_nonneg k.out.nn (add_nonneg zero_le_one k.ell_nn)
lemma n_nn : 0 ≤ k.n := mul_nonneg k.back.nn (add_nonneg zero_le_one k.m_nn)
lemma e_nn : 0 ≤ k.e := mul_nonneg k.close.nn (by linarith [G_nonneg])
lemma h_pos : 0 < k.h := by unfold h; linarith [k.r_nn, backdrop_nn k.toll_nn]

lemma f_nn : 0 ≤ k.f.pole := by
  simp only [f, a_pin, combine_pole, zero_pole, zero_add]
  exact add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (smul_nonneg k.r_nn A_nonneg) k.toll_nn) k.toll_nn)
    (smul_nonneg k.n_nn A_nonneg)) (smul_nonneg k.e_nn A_nonneg)

lemma bg_big : 2 ≤ k.bg.mass := by
  rw [bg, a_mass, b_mass, b_mass, zero_mass]
  linarith [G_nonneg, k.m_nn]

lemma short_nn : 0 ≤ k.short := by unfold short; linarith [k.bg_big, G_nonneg]

lemma bounds :
    1 ≤ k.total ∧ k.short ≤ k.total ∧ k.bg.size ≤ k.total ∧
    k.vert.c ≤ k.total ∧ k.count ≤ k.total := by
  simpa [and_assoc] using (show
    max 1 (max (max k.short k.bg.size) (max k.vert.c k.count)) ≤ k.total from le_rfl)

def config : Config :=
  ⟨k.f, exp k.b.D, k.β, k.total, k.f_nn, one_le_exp k.b.nn, le_max_left .., le_max_left ..⟩

/-! ## Route-dependent delays and pads -/

variable (q : Route k.config.β)

/-- y long duration, also sufficient y pad before the pad trade. -/
def long := k.total * q.box

/-- x long duration, also sufficient x pad on input. -/
def i₀ := max (q.z - q.p) (k.horiz.c * (q.a + k.long q))
def i₁ := max (k.long q) (k.out.c * k.i₀ q)
def i₂ := max (k.i₀ q) (k.back.c * k.i₁ q)

def extra : Square.Extra where
  bg := scale k.bg q.a
  U := scale k.toll q.a
  V := scale k.toll q.a
  t' := q.p + k.i₀ q
  u := q.a * k.short
  u' := k.long q
  h := q.a * k.h
  j := q.a * (G + 2)
  k := q.a * (k.b.S.mu - (2 * G + 4))
  ℓ := q.a * k.ell
  r := q.a * k.r
  m := q.a * k.m
  n := q.a * k.n
  e := q.a * k.e
  i₀ := k.i₀ q
  i₁ := k.i₁ q
  i₂ := k.i₂ q
  S := q.a • rev k.b.S
  P := q.a • k.P
  Q := q.a • k.Q

lemma left : q.p ≤ q.t := by
  have := mul_nonneg (zero_le_one.trans k.config.one_le_β) q.pos.le
  linarith [q.width, q.pos, q.short]

lemma room : 0 ≤ q.z - q.p := sub_nonneg.mpr ((k.left q).trans q.long)

lemma box : 1 + (q.a + (q.z - q.p)) ≤ q.box := by
  have : 2 ≤ q.b.size := q.b.pole.two_le_cost
  unfold Route.box
  linarith [neg_le_abs q.p, le_abs_self q.z, inv_nonneg.mpr q.pos.le]

lemma longer : q.a * k.short ≤ k.long q := by
  rw [mul_comm]
  exact mul_le_mul k.bounds.2.1 (by linarith [k.box q, k.room q]) q.pos.le
    (zero_le_one.trans k.bounds.1)

lemma short_scaled : 0 ≤ q.a * k.short := mul_nonneg q.pos.le k.short_nn
lemma long_nn : 0 ≤ k.long q := (k.short_scaled q).trans (k.longer q)

lemma large : q.z - q.p ≤ k.i₀ q := le_max_left ..
lemma i₀_nn : 0 ≤ k.i₀ q := (k.room q).trans (k.large q)
lemma i₁_nn : 0 ≤ k.i₁ q := (k.long_nn q).trans (le_max_left ..)
lemma i₂_nn : 0 ≤ k.i₂ q := (k.i₀_nn q).trans (le_max_left ..)

lemma raised : q.b.mass ≤ (q.b.raise k.config.f q.a).mass := by
  rw [Backdrop.mass, Backdrop.mass, Backdrop.pole_raise, Pole.width_add, Pole.width_smul]
  exact le_add_of_nonneg_right (mul_nonneg q.pos.le (backdrop_nn k.f_nn))

lemma bf :
    (q.b.raise k.config.f q.a).pole =
      q.b.pole + (q.a*k.r) • A + (scale k.toll q.a).pole +
        (scale k.toll q.a).pole + (q.a*k.n) • A + (q.a*k.e) • A := by
  simp only [config, f, Backdrop.pole_raise, a_pin, zero_pole, zero_add, combine_pole,
    smul_add, scale_pole, mul_smul, add_assoc]

lemma bg_pole :
    (scale k.bg q.a).pole = q.a • B + (q.a * (G+2)) • B + (q.a*k.m) • A := by
  rw [scale_pole, bg, a_pin, b_pin, b_pin, zero_pole, one_smul, zero_add, smul_add,
    smul_add, mul_smul, mul_smul]

lemma short_fee : k.horiz.c * (q.a + q.a*k.short) ≤ q.t-q.p := by
  have h : k.horiz.c * (1 + k.short) ≤ k.config.β := le_max_right ..
  linarith [mul_le_mul_of_nonneg_left h q.pos.le, q.width, q.pos, q.short]

lemma vert_fee : k.vert.c * (q.a + (q.z - q.p)) ≤ k.long q :=
  mul_le_mul k.bounds.2.2.2.1 (by linarith [k.box q]) (add_nonneg q.pos.le (k.room q))
    (zero_le_one.trans k.bounds.1)

lemma pre_fee : k.pre.c * (q.a + (q.a + G*q.a)) ≤ q.a*k.r := by
  have h : k.pre.c * (2 + G) ≤ k.r := le_max_right ..
  linarith only [mul_le_mul_of_nonneg_left h q.pos.le]

private lemma fee_base (a c d : ℝ) : c * (a+a*d) ≤ a*(c*(1+d)) := le_of_eq (by ring)
-- Include extra pad
private lemma fee_plus (a c d : ℝ) {x y : ℝ} (h : c*x ≤ y) :
    c * (a+(a*d+x)) ≤ a*(c*(1+d))+y := by linarith
private lemma close_fee (a c g : ℝ) : c * (a+(a+g*a)) ≤ a*(c*(2+g)) :=
  le_of_eq (by ring)

lemma proper : Square.Proper T (Square.pack k.config q (k.extra q)) := by
  have ha := q.pos.le
  have hg := mul_nonneg G_nonneg ha
  have hl := mul_nonneg ha k.ell_nn
  have hm := mul_nonneg ha k.m_nn
  constructor <;> dsimp only [Square.pack, extra]
  · exact more_lit (lit_rev k.b.lit) ha
  · rw [reverse_scale, SeamFlip.rev_rev]
    exact k.b.forward q.pos le_rfl q.pos le_rfl
  · rw [scale_pole]
    exact (k.pays q.a ha).transpose
  · exact k.b.rev_forward q.pos
  · rw [scale_pole]
    exact k.pays q.a ha
  · exact k.replicaP.scale q.a
  · simpa only [smul_neg, sub_neg_eq_add] using k.replicaQ.scale q.a
  · rw [nu_scale, nu_scale, k.p_mass, k.q_mass]
    ring
  · rw [nu_scale, rev_nu, nu_scale, k.p_mass]
    ring
  · rw [ell, mu_scale, scale_mass, mu_scale, rev_mu]
    ring
  · exact q.width
  · exact k.bf q
  · exact k.bg_pole q
  · rw [h, scale_mass]
    ring
  · exact q.pos
  · exact mul_pos (exp_pos k.b.D) q.pos
  · exact smul_nonneg ha k.b.rev_cap.nn
  · exact smul_nonneg ha k.replicaP.nn
  · exact smul_nonneg ha k.replicaQ.nn
  · exact hg
  · exact mul_nonneg ha (by linarith only [k.b.tall])
  · exact hl
  · exact mul_nonneg ha k.r_nn
  · exact hm
  · exact mul_nonneg ha k.n_nn
  · exact mul_nonneg ha k.e_nn
  · exact k.i₀_nn q
  · exact k.i₁_nn q
  · exact k.i₂_nn q
  · exact k.short_scaled q
  · exact k.left q
  · exact q.long
  · exact (sub_le_iff_le_add'.mp (k.large q))
  · exact k.longer q
  · exact le_max_left ..
  · rw [← smul_add, reverse_scale]
    exact k.pre.use ha (add_nonneg ha hg) (k.pre_fee q)
  · exact k.out.use ha hl (fee_base ..)
  · exact k.out.use ha (add_nonneg hl (k.i₀_nn q))
      (fee_plus _ _ _ (le_max_right ..))
  · rw [reverse_scale, SeamFlip.rev_rev]
    exact k.back.use ha hm (fee_base ..)
  · rw [reverse_scale, SeamFlip.rev_rev]
    exact k.back.use ha (add_nonneg hm (k.i₁_nn q))
      (fee_plus _ _ _ (le_max_right ..))
  · rw [reverse_scale]
    exact k.close.use ha (add_nonneg ha hg) (close_fee ..)
  · rw [reverse_scale, SeamFlip.rev_rev]
    exact k.horiz.use ha (k.short_scaled q) (k.short_fee q)
  · rw [reverse_scale, SeamFlip.rev_rev, add_sub_cancel_left]
    exact k.horiz.use ha (k.long_nn q) (le_max_right ..)
  · exact k.vert.use ha (k.room q) (k.vert_fee q)
  · rw [add_sub_cancel_left]
    exact le_add_of_nonneg_left ha
  · rw [scale_mass]
    exact (show _ ≤ k.i₁ q from le_max_left ..).trans
      (le_add_of_nonneg_left (mul_nonneg ha (by linarith only [k.bg_big])))
  · exact ((k.large q).trans (show _ ≤ k.i₂ q from le_max_left ..)).trans
      (le_add_of_nonneg_left (by linarith only [k.raised q, q.width, ha]))

lemma count_estimate {a : ℝ} (ha : 0 < a) :
    (⌈a * k.h / w⌉₊ : ℝ) * ⌈w / a⌉₊ ≤ k.count * (a + a⁻¹) := by
  have hw := k.w_pos
  have hh := k.h_pos
  have pos : 0 ≤ a⁻¹ := by positivity
  have big : 1 ≤ a + a⁻¹ := by
    field_simp
    nlinarith [sq_nonneg (a - 1)]
  calc
    _ ≤ (a*k.h/w + 1) * (w/a + 1) :=
      mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le
        (Nat.ceil_lt_add_one (by positivity)).le (by positivity) (by positivity)
    _ = (1 + k.h)*1 + w * a⁻¹ + k.h/w*a := by field_simp; ring
    _ ≤ _ := by
      rw [count, add_mul (1+k.h+w), add_mul (1+k.h)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left big (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha.le) hw.le))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pos) (by positivity))

lemma valid : Square.Extra.Valid T w k.config q (k.extra q) := by
  have ha := q.pos
  obtain ⟨one,wide,size,-,count⟩ := k.bounds
  constructor
  · exact k.proper q
  all_goals dsimp only [extra]
  · exact mul_pos ha k.h_pos
  · rw [scale_mass, mul_comm 2]
    exact mul_le_mul_of_nonneg_left k.bg_big ha.le
  · rw [scale_mass, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((show k.bg.mass ≤ k.short by unfold short; linarith only [G_nonneg]).trans wide) ha.le
  · rw [scale_mass, short]
    exact le_of_eq (by ring)
  · refine (scale_size _ ha.le).trans ?_
    rw [mul_comm]
    exact mul_le_mul size (by linarith only [k.box q, k.room q]) (by positivity)
      (zero_le_one.trans one)
  · rw [abs_of_nonneg (k.long_nn q)]
    exact le_rfl
  · exact (k.count_estimate ha).trans (mul_le_mul_of_nonneg_right count (by positivity))

lemma moves {I : Type} {u : I → ℝ} {r : I → Route k.config.β} (hr : Route.Speed u r) :
    Square.Moves u (fun i => Square.pack k.config (r i) (k.extra (r i))) := by
  have hb := (Backdrop.controlled_iff _ _).mpr hr.background
  have hlong : ExpLin u (fun i => k.long (r i)) :=
    (ExpLin.const _ _).mul
      ((((hr.start.abs.add hr.long.abs).add hr.background).add hr.cutoff).add hr.inv)
  have h0 : ExpLin u (fun i => k.i₀ (r i)) :=
    (hr.long.sub hr.start).max ((ExpLin.const _ _).mul (hr.cutoff.add hlong))
  have h1 : ExpLin u (fun i => k.i₁ (r i)) :=
    hlong.max ((ExpLin.const _ _).mul h0)
  have h2 : ExpLin u (fun i => k.i₂ (r i)) :=
    h0.max ((ExpLin.const _ _).mul h1)
  have scale (d) : ExpLin u (fun i => (r i).a * d) :=
    hr.cutoff.mul (.const _ _)
  constructor <;> dsimp only [Square.pack, extra]
  · exact hb
  · exact raise_control hb _ hr.cutoff
  · exact scale_control _ hr.cutoff
  · exact scale_control _ hr.cutoff
  · exact scale_control _ hr.cutoff
  · exact hr.start
  · exact hr.short
  · exact hr.start.add h0
  · exact hr.long
  · exact hr.cutoff
  · exact (ExpLin.const _ _).mul hr.cutoff
  · exact (ExpLin.const _ _).mul hr.cutoff
  · exact scale _
  · exact hlong
  · exact scale _
  · exact scale _
  · exact scale _
  · exact scale _
  · exact scale _
  · exact scale _
  · exact scale _
  · exact scale _
  · exact h0
  · exact h1
  · exact h2
  · exact (Controlled.const _ _).seam_smul hr.cutoff
  · exact (Controlled.const _ _).seam_smul hr.cutoff
  · exact (Controlled.const _ _).seam_smul hr.cutoff

end Ticket
end Tuning

theorem Square.tuned (T : Primary) {w : ℝ} (hw : 0 < w) : Square.Tuned T w := by
  obtain ⟨k⟩ := Tuning.hasTicket T hw
  exact ⟨k.config, fun h => ⟨(fun _ => k.extra _), fun _ => k.valid _, k.moves h⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
