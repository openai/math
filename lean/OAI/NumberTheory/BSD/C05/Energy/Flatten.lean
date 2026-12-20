module

public import OAI.NumberTheory.BSD.C05.Energy.Joint
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.ShaFiniteness.Flags.Layered
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Flatten simple charges to indicator charges

Charging a simple flag amounts to charging its cuts with positive weights,
plus charging the top with possibly negative weight. We may shift upward
by charging additional positive weight at top; energy and pay then both
have controlled changes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR

variable {P : Paint} {L : Type*} [RankLat L] (D : MatrixDegree P L)
  {q r h : Request P L} {F : ShaFiniteness.F L} {a b c : ℝ}

/-! ## Equivalence -/

/-- Requests equivalent for pay. -/
structure Same (q r : Request P L) : Prop where
  fst : q.1 = r.1
  paid : ∀ s, D.pay 0 q s = D.pay 0 r s

namespace Same
variable {D} {q' r' : Request P L}

lemma refl (q : Request P L) : D.Same q q := ⟨rfl, fun _ => rfl⟩

lemma symm (h : D.Same q r) : D.Same r q := ⟨h.fst.symm, fun _ => (h.paid _).symm⟩

lemma add (h : D.Same q q') (k : D.Same r r') : D.Same (q+r) (q'+r') where
  fst := by simp only [Prod.fst_add, h.fst, k.fst]
  paid _ := by simp only [pay_add_left, h.paid, k.paid]

lemma smul (h : D.Same q q') (a : ℝ) : D.Same (a • q) (a • q') where
  fst := by simp only [Prod.smul_fst, h.fst]
  paid _ := by simp only [pay_smul_left, h.paid]

lemma pay_eq (h : D.Same q q') (k : D.Same r r') (e : P.Euler) :
    D.pay e q r = D.pay e q' r' := by
  rw [pay_euler, D.pay_euler e q', h.fst, k.fst, h.paid, pay_zeroEuler_comm, k.paid,
    pay_zeroEuler_comm]

lemma tax_eq (h : D.Same q q') : D.tax q = D.tax q' := h.pay_eq h 0

lemma eval_eq (h : D.Same q q') (F : ShaFiniteness.F L) : D.eval q F = D.eval q' F := by
  simpa only [pay_atom_right, one_mul] using h.paid (atom F 1)

lemma channel_eq (h : D.Same q q') (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    D.channel q = D.channel q' := by
  refine Degree.ext _ _ (fun _ => .rfl) ?_
  intro x hx
  change D.reg x at hx
  rw [D.d_channel hq hx, D.d_channel hq' hx]
  simpa only [eval, spread_indic] using h.eval_eq (ShaFiniteness.indic x)

lemma energy_eq (h : D.Same q q') (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    D.energy q = D.energy q' := by
  rw [energy, energy, h.channel_eq hq hq']

end Same

/-! ## Shifting -/

lemma top_indic : ShaFiniteness.indic (⊤ : L) = anchor 1 := ind_top (X := ShaFiniteness.F L)

lemma pair_top (F : ShaFiniteness.F L) : pair (ShaFiniteness.indic ⊤) F = len F := by simp [top_indic]

lemma len_top_indic : len (ShaFiniteness.indic (⊤ : L)) = rate (ShaFiniteness.F L) := by simp [top_indic]

lemma toll_shift (q : Request P L) (F : ShaFiniteness.F L) (a : ℝ) :
    q.toll (shift F a) = q.toll F + a * q.toll (ShaFiniteness.indic ⊤) := by
  simp [Request.toll, pair_shift_right, top_indic, Request.tally_add, Request.tally_mul]

lemma eval_shift_simple (q : Request P L) (hF : ShaFiniteness.Simple F) (a : ℝ) :
    D.eval q (shift F a) = D.eval q F + a * D.eval q (ShaFiniteness.indic ⊤) := by
  simp only [eval, D.spread_shift_simple hF, toll_shift, spread_indic,
    Paint.dot_add_right, Paint.dot_smul_right, mul_add]
  exact add_add_add_comm ..

lemma obj_shift (q : Request P L) (hF : ShaFiniteness.Simple F) (a : ℝ) :
    D.obj (q + atom (ShaFiniteness.indic ⊤) a) (shift F a) =
      D.obj q F + (a * D.eval q (ShaFiniteness.indic ⊤) + a^2 * rate (ShaFiniteness.F L) / 2) := by
  rw [obj, obj, eval_add, D.eval_shift_simple _ hF, eval_atom, pair_top,
    len_shift, size_sq_shift]
  ring

lemma OK.energy_shift {D : MatrixDegree P L} (hq : D.OK q)
    (hs : 0 ≤ q + atom (ShaFiniteness.indic ⊤) a) :
    D.energy (q + atom (ShaFiniteness.indic ⊤) a) =
    D.energy q + (a * D.eval q (ShaFiniteness.indic ⊤) + a^2 * rate (ShaFiniteness.F L) / 2) := by
  have hs' : D.OK (q + atom (ShaFiniteness.indic ⊤) a) := by
    apply D.ok_of_view hs
    simpa only [Prod.fst_add, atom_fst, add_zero] using hq.view
  apply le_antisymm
  · apply D.energy_le hs
    intro F hF
    have h := D.obj_shift q (hF.shift (-a)).simple a
    rw [shift_neg_shift] at h
    exact h.trans_le (add_le_add (hq.obj_le (hF.shift _).regular) le_rfl)
  · rw [← le_sub_iff_add_le]
    apply D.energy_le hq.nonneg
    intro F hF
    rw [le_sub_iff_add_le, ← D.obj_shift q hF.simple]
    exact hs'.obj_le (hF.shift _).regular

lemma pay_shift (e : P.Euler) (q r : Request P L) (a b : ℝ) :
    D.pay e (q + atom (ShaFiniteness.indic ⊤) a) (r + atom (ShaFiniteness.indic ⊤) b) =
      D.pay e q r + b * D.eval q (ShaFiniteness.indic ⊤) +
        (a * D.eval r (ShaFiniteness.indic ⊤) + a * (b * rate (ShaFiniteness.F L))) := by
  rw [pay_add_left, pay_add_right, pay_atom_right, pay_atom_left, eval_add, eval_atom,
    pair_top, len_top_indic, mul_add a]

/-! ## Flatten -/

private lemma eval_levels (q : Request P L) {g : ShaFiniteness.Levels} (hg : g.Supports F) :
    D.eval q F =
      g.lo * D.eval q (ShaFiniteness.indic ⊤) +
        ∑ i, g.jump i * D.eval q (ShaFiniteness.indic (cut F (g i.succ))) := by
  have hk : ShaFiniteness.Layered q.toll := by
    unfold Request.toll Request.tally
    exact ShaFiniteness.Layered.sum fun J _ => (ShaFiniteness.Layered.pair_right J).const_mul _
  have ht : q.toll F = ShaFiniteness.spread (fun x => q.toll (ShaFiniteness.indic x)) F := (hk F).2.symm
  have hb : q.toll (ShaFiniteness.indic (⊥ : L)) = 0 := by
    rw [ShaFiniteness.indic, ind_bot, Request.toll_zero]
  simp only [eval, spread_indic]
  rw [D.dot_spread_simple hg.simple, ht, hg.spread_eq (by simp), hg.spread_eq hb]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

private lemma atom_levels {g : ShaFiniteness.Levels} (hg : g.Supports F) (a d : ℝ) :
    D.Same
      (atom (ShaFiniteness.indic ⊤) d +
        ∑ i, atom (ShaFiniteness.indic (cut F (g i.succ))) (a * g.jump i))
      (atom F a + atom (ShaFiniteness.indic ⊤) (d - a * g.lo)) := by
  refine ⟨by simp [Prod.fst_sum], fun s => ?_⟩
  rw [pay_add_left, pay_add_left, pay_sum_left]
  simp only [pay_atom_left, D.eval_levels s hg,
    mul_assoc, ← Finset.mul_sum]
  ring

private def Flat (q r h : Request P L) : Prop :=
  ∃ q' r' h' : Request P L, ∃ a b : ℝ,
    0 ≤ a ∧ 0 ≤ b ∧
    q'.Joint D.Ticket r' h' ∧
    D.Same q' (q + atom (ShaFiniteness.indic ⊤) a) ∧ D.Same r' (r + atom (ShaFiniteness.indic ⊤) b) ∧
    D.Same h' h

private lemma flat_self (j : q.Joint D.Ticket r h) : D.Flat q r h :=
  ⟨_, _, _, 0, 0, le_rfl, le_rfl, j, by simp [Same.refl], by simp [Same.refl], .refl _⟩

private lemma flat_add {q' r' h' : Request P L}
    (f : D.Flat q r h) (f' : D.Flat q' r' h') : D.Flat (q+q') (r+r') (h+h') := by
  obtain ⟨_,_,_,_,_,ha,hb,j,hq,hr,hh⟩ := f
  obtain ⟨_,_,_,_,_,ha',hb',j',hq',hr',hh'⟩ := f'
  refine ⟨_,_,_,_,_, add_nonneg ha ha', add_nonneg hb hb', j.add j', ?_, ?_, hh.add hh'⟩
  · rw [atom_add, add_add_add_comm q q']
    exact hq.add hq'
  · rw [atom_add, add_add_add_comm r r']
    exact hr.add hr'

private lemma scalar {d : ℝ} (hc : c^2 ≤ a*b) :
    (c*d)^2 ≤ a * |d| * (b * |d|) := by
  rw [mul_mul_mul_comm, ← sq, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

private lemma flat_atom (hF : D.Simple F) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b) :
    D.Flat (atom F a) (atom F b) (atom F c) := by
  obtain ⟨g,hg⟩ := hF.simple.levels
  have k := D.atom_levels hg c (c * g.lo)
  rw [sub_self, atom_zero, add_zero] at k
  refine ⟨_,_,_,_,_, sub_nonneg.mpr ?_, sub_nonneg.mpr ?_, ?_,
    D.atom_levels hg a (a * |g.lo|), D.atom_levels hg b (b * |g.lo|), k⟩
  · exact mul_le_mul_of_nonneg_left (le_abs_self _) ha
  · exact mul_le_mul_of_nonneg_left (le_abs_self _) hb
  · have hn := abs_nonneg g.lo
    refine (Request.joint_atom (D.ticket_indic D.reg_top) (mul_nonneg ha hn)
      (mul_nonneg hb hn) (scalar hc)).add (Request.joint_sum fun i _ => ?_)
    have hi := (g.jump_pos i).le
    refine Request.joint_atom (D.ticket_indic (hF.reg _)) (mul_nonneg ha hi)
      (mul_nonneg hb hi) ?_
    simpa only [abs_of_nonneg hi] using scalar (d := g.jump i) hc

/-- Flatten joint charges at simple flags to charges at cuts,
up to equivalence and shifting both diagonals. -/
lemma flatten (j : q.Joint D.Simple r h) :
    ∃ q' r' h' : Request P L, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ q'.Joint D.Ticket r' h' ∧
      D.Same q' (q + atom (ShaFiniteness.indic ⊤) a) ∧ D.Same r' (r + atom (ShaFiniteness.indic ⊤) b) ∧
      D.Same h' h :=
  j.induct D.Flat
    (fun _ _ _ hx hy => D.flat_self (Request.joint_bare hx hy _))
    (fun _ hF _ _ _ => D.flat_atom hF)
    (fun _ _ _ _ _ _ => D.flat_add)


/-! ## Earning an increment -/

/-- Lower bound on slope when adding a proportion of `r` to `q`. -/
def Earn (q r : Request P L) (x : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → D.energy q + t*x ≤ D.energy (q + t • r)

variable {D} {x y : ℝ}
open Filter Topology

lemma Earn.at_one (h : D.Earn q r x) : D.energy q + x ≤ D.energy (q+r) := by
  simpa only [one_mul, one_smul] using h 1 zero_lt_one

lemma Earn.mono (h : D.Earn q r x) (hxy : y ≤ x) : D.Earn q r y :=
  fun t ht => (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy ht.le)).trans (h t ht)

lemma Earn.le (h : D.Earn q r x) (hq : D.OK q) (hr : D.OK r) :
    x ≤ size (D.opt q) * size (D.opt r) :=
  hq.slope_le hr (mem_of_superset self_mem_nhdsWithin (fun t ht => h t ht))

lemma Maximizer.earn (h : D.Maximizer q F) (hr : D.OK r) : D.Earn q r (D.eval r F) := by
  intro t ht
  have := (h.ok.add (hr.smul ht.le)).obj_le h.regular
  rwa [obj_add, h.obj_eq, eval_smul] at this

lemma Earn.smul_left (h : D.Earn q r x) (hq : D.OK q) (hr : D.OK r) (ha : 0 < a) :
    D.Earn (a • q) r (a*x) := by
  intro t ht
  have hs := div_pos ht ha
  have hi := mul_le_mul_of_nonneg_left (h _ hs) (sq_nonneg a)
  rw [← (hq.add (hr.smul hs.le)).energy_smul ha.le, smul_add,
    smul_smul, mul_div_cancel₀ t ha.ne', mul_add, ← hq.energy_smul ha.le] at hi
  rw [mul_left_comm t a]
  rwa [pow_two, mul_assoc, ← mul_assoc a (t/a), mul_div_cancel₀ t ha.ne'] at hi

lemma Earn.smul_right (h : D.Earn q r x) (ha : 0 < a) : D.Earn q (a • r) (a*x) := by
  intro t ht
  rw [smul_smul, ← mul_assoc]
  exact h _ (mul_pos ht ha)

lemma earn_quadratic (hq : D.OK q) (hr : D.OK r) (c : ℝ)
    (h : ∀ t : ℝ, 0 < t → D.energy q + t*x - t^2*c ≤ D.energy (q + t • r)) :
    D.Earn q r x := by
  intro s hs
  apply hq.energy_add_ge (hq.add (hr.smul hs.le)) (s^2*c)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_smul, ← mul_assoc, ← mul_assoc, ← mul_pow]
  exact h _ (mul_pos ht hs)

lemma Earn.telescope {s : Request P L} (h : D.Earn q r x)
    (hq : D.OK q) (hs : D.OK (r+s)) (c : ℝ)
    (k : ∀ t : ℝ, 0 < t → D.Earn (q + t • r) s (y + t*c)) :
    D.Earn q (r+s) (x+y) := by
  apply earn_quadratic hq hs (-c)
  intro t ht
  rw [smul_add, ← add_assoc]
  cash only [h t ht, k t ht t ht]

private lemma one_add_smul (t : ℝ) (q : Request P L) :
    (1+t) • q = q + t • q := by rw [add_smul, one_smul]

lemma OK.earn_self (h : D.OK q) : D.Earn q q (size (D.opt q)^2) := by
  intro t ht
  rw [← one_add_smul, h.energy_smul (add_nonneg zero_le_one ht.le), h.size_sq]
  cash only [mul_nonneg (sq_nonneg t) h.energy_nonneg]

lemma Earn.radial (h : D.Earn q r x) (hq : D.OK q) (hr : D.OK r) :
    D.Earn q (q+r) (size (D.opt q)^2 + x) := by
  apply hq.earn_self.telescope hq (hq.add hr) x
  intro t ht
  rw [← one_add_smul, ← one_add_mul]
  exact h.smul_left hq hr (add_pos zero_lt_one ht)

lemma Earn.half (h : D.Earn q r x) (hq : D.OK q) (hr : D.OK r) :
    x ≤ D.energy (q+r) / 2 := by
  have hb := (h.radial hq hr).le hq (hq.add hr)
  cash only [hb, (hq.add hr).size_sq, sq_nonneg (size (D.opt (q+r)) - 2 * size (D.opt q))]

lemma OK.add_atom (hq : D.OK q) (F : ShaFiniteness.F L) (ha : 0 ≤ a) :
    D.OK (q + atom F a) := by
  apply D.ok_of_view (add_nonneg hq.nonneg (atom_nonneg _ ha))
  simpa only [Prod.fst_add, atom_fst, add_zero] using hq.view

lemma OK.energy_add_atom (hq : D.OK q) (F : ShaFiniteness.F L) :
    D.energy (q + atom F 1) ≤ 2 * D.energy q + size F^2 := by
  apply D.energy_le (hq.add_atom F zero_le_one).nonneg
  intro G hg
  rw [obj, eval_add, eval_atom, one_mul, ← hq.size_sq]
  cash only [hq.eval_le hg.regular, pair_le F G,
    sq_nonneg (2 * size (D.opt q) - size G), sq_nonneg (2 * size F - size G)]

/-- Reverse who is earning from whom, provided the forward inequality
allows adding an arbitrary simple atom on the initial side, with the
corresponding change in earnings. -/
lemma earn_reverse (hq : D.OK q) (hr : D.OK r)
    (h : ∀ F, D.Simple F → ∀ a, (0:ℝ) < a →
      D.Earn (q + atom F a) r (x + a * D.eval r F)) :
    D.Earn r q x := by
  intro t ht
  rw [← le_sub_iff_add_le]
  apply D.energy_le hr.nonneg
  intro F hF
  have hs := inv_pos.mpr ht
  have h' := (h F hF _ hs).smul_left (hq.add_atom F hs.le) hr ht
  rw [smul_add, smul_atom, mul_inv_cancel₀ ht.ne', mul_add, mul_inv_cancel_left₀ ht.ne'] at h'
  have htt := hq.smul ht.le
  have k := h'.half (htt.add_atom F zero_le_one) hr
  rw [add_comm _ r, ← add_assoc] at k
  unfold obj
  cash only [k, (hr.add htt).energy_add_atom F]

lemma Earn.same {q' r' : Request P L} (h : D.Earn q r x)
    (hq : D.Same q q') (hr : D.Same r r')
    (nq : 0 ≤ q) (nr : 0 ≤ r) (nq' : 0 ≤ q') (nr' : 0 ≤ r') :
    D.Earn q' r' x := by
  intro t ht
  rw [← hq.energy_eq nq nq', ← (hq.add (hr.smul t)).energy_eq
    (add_nonneg nq (Request.smul_nonneg ht.le nr)) (add_nonneg nq' (Request.smul_nonneg ht.le nr'))]
  exact h t ht

lemma earn_of_shift {e : P.Euler}
    (hq : D.OK q) (hr : D.OK r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : D.Earn (q + atom (ShaFiniteness.indic ⊤) a) (r + atom (ShaFiniteness.indic ⊤) b)
      (D.pay e (q + atom (ShaFiniteness.indic ⊤) a) (r + atom (ShaFiniteness.indic ⊤) b) - x)) :
    D.Earn q r (D.pay e q r - x) := by
  apply earn_quadratic hq hr
    (b * D.eval r (ShaFiniteness.indic ⊤) + b^2 * rate (ShaFiniteness.F L) / 2)
  intro t ht
  have hs := h t ht
  have hok := hq.add (hr.smul ht.le)
  rw [pay_shift,
    hq.energy_shift (add_nonneg hq.nonneg (atom_nonneg _ ha)),
    smul_add, smul_atom, add_add_add_comm q, ← atom_add,
    hok.energy_shift (add_nonneg hok.nonneg
      (atom_nonneg _ (add_nonneg ha (mul_nonneg ht.le hb)))),
    eval_add, eval_smul] at hs
  cash only [hs]

/-! ## Universal earnings at fixed tests -/

variable (D) in
/-- The slope bound holds for fixed tests, over the whole cone of joint charges. -/
def Pays (p : ShaFiniteness.F L → Prop) (e : P.Euler) (k : ℝ) (X Y Z : P.Swatch) : Prop :=
  ∀ ⦃q r h : Request P L⦄, q.Joint p r h → q.1 = X → r.1 = Y → h.1 = Z →
    D.Earn q r (D.pay e q r - k * D.tax h)

namespace Pays

variable {p p' : ShaFiniteness.F L → Prop} {e : P.Euler} {k : ℝ} {X Y Z : P.Swatch}

lemma mono (h : D.Pays p e k X Y Z) (hle : ∀ F, p' F → p F) :
    D.Pays p' e k X Y Z :=
  fun _ _ _ j => h (j.mono hle)

/-- Forget the mixed term by using zero mixed charges. -/
lemma earn (h : D.Pays p e k X Y Z)
    (hq : q.On p) (hr : r.On p) (ex : q.1 = X) (ey : r.1 = Y) :
    D.Earn q r (D.pay e q r) := by
  simpa only [tax_bare, mul_zero, sub_zero] using h (hq.joint_bare hr Z) ex ey rfl

lemma of_earn (h : ∀ q r : Request P L, q.On p → r.On p → q.1 = X → r.1 = Y →
    D.Earn q r (D.pay e q r)) : D.Pays p e 0 X Y 0 := by
  intro q r _ j ex ey _
  rw [zero_mul, sub_zero]
  exact h q r j.left j.right ex ey

lemma dec (h : D.Pays p e k X Y Z) : D.Pays p e 0 X Y 0 :=
  of_earn fun _ _ => h.earn

lemma reverse (h : D.Pays p e k X Y Z) (hf : D.Finite) (he : ∀ X Y, e X Y = e Y X)
    (hp : ∀ F, D.Simple F → p F) : D.Pays p e k Y X Z := by
  intro r q s j ey ex ez
  apply earn_reverse (hf.ok j.right.nonneg) (hf.ok j.left.nonneg)
  intro F hF a ha
  have k := h (j.symm.add_left (Request.on_atom (hp _ hF) ha.le))
    (by rw [Prod.fst_add, atom_fst, add_zero, ex]) ey ez
  rw [pay_add_left, pay_atom_left, D.pay_comm he, add_sub_right_comm] at k
  exact k

lemma promote (h : D.Pays D.Ticket e k X Y Z) (hf : D.Finite) :
    D.Pays D.Simple e k X Y Z := by
  intro q r s j ex ey ez
  obtain ⟨_,_,_,_,_,ha,hb,j',hq,hr,hs⟩ := D.flatten j
  have k := h j'
    (by rw [hq.fst, Prod.fst_add, atom_fst, add_zero, ex])
    (by rw [hr.fst, Prod.fst_add, atom_fst, add_zero, ey])
    (hs.fst.trans ez)
  rw [hq.pay_eq hr, hs.tax_eq] at k
  exact earn_of_shift (hf.ok j.left.nonneg) (hf.ok j.right.nonneg) ha hb
    (k.same hq hr j'.left.nonneg j'.right.nonneg
      (add_nonneg j.left.nonneg (atom_nonneg _ ha))
      (add_nonneg j.right.nonneg (atom_nonneg _ hb)))

lemma add_right (h : D.Pays p e k X Y Z) (hf : D.Finite) (hy : 0 ≤ Y)
    {W : P.Swatch} (hw : 0 ≤ W) (hw' : ∀ U, 0 ≤ U → D.Pays p e 0 U W 0) :
    D.Pays p e k X (Y+W) Z := by
  intro q r s j ex ey ez
  let r' : Request P L := (Y, r.2)
  have j' : q.Joint p r' s := j.change_right hy
  have er : r' + bare W = r := Prod.ext ey.symm (add_zero _)
  rw [← er, pay_add_right, add_sub_right_comm]
  apply (h j' ex rfl ez).telescope (hf.ok j.left.nonneg)
    (by rw [er]; exact hf.ok j.right.nonneg) (D.pay e r' (bare W))
  intro t ht
  have jo := j.left.add (j'.right.smul ht.le)
  rw [← pay_smul_left, ← pay_add_left]
  exact (hw' _ jo.nonneg.1).earn jo (Request.on_bare hw) rfl rfl

lemma reverse_ticket (h : D.Pays D.Ticket e k X Y Z) (hf : D.Finite)
    (he : ∀ X Y, e X Y = e Y X) : D.Pays D.Ticket e k Y X Z :=
  ((h.promote hf).reverse hf he (fun _ => id)).mono (fun _ => Ticket.simple)

end Pays
end OAI.NumberTheory.BSD.Paints.MatrixDegree
