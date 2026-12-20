module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Order
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Evaluate
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Assembly

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

namespace Index

variable {c : Scale} {f : Format c} {k : Index f}

/-- Public exponent adjusted for averaging out scratch bits not read into either the run
tape or the leaf's payload tape. -/
def weight (fee : ℕ) (a : f.Front) : Signed c.shellExp :=
  let z := (fee : ℤ) + total a - volume c + a.1.exponent.val
  if h : z.natAbs ≤ c.shellExp then ⟨z, h⟩ else default

lemma Point.weight_eq (x : k.Point) {fee} (h : fee ≤ c.E) :
    (weight fee x.front).val =
      (fee : ℤ) + x.payload.fee - volume c + x.front.1.exponent.val := by
  have win := x.window
  unfold Index.window at win
  have hw := x.W
  unfold weight
  rw [x.fee, x.total_eq]
  exact congrArg Signed.val (dite_eq_left (by oom [hw, win]))

variable {g : c.Prepared}
variable (v : Draft (Seed.origin g) k.stage) (key : Panel f → c.TaskKey)

/-- Append scoring jobs to validation jobs. -/
def order (i : v.Seed) : Order c (v.Index ⊕ f.B) :=
  let plan := v.plan ((), i)
  (weight v.tape.fee plan.1, plan.2.1, concat plan.2.2 (k.job key plan.1))

variable {n : ℕ} (hn : n < c.p) (hv : v.Sound 0 n (quality c n))
include hn hv

lemma cheap : v.tape.fee ≤ c.E := (v.tape.fee_le hv.before).trans (by oom)

attribute [local oom_hint] total claim

lemma order_gates : Gates (order v key) (Order.budget c) := by
  unfold order
  wire [hv.gates, weight, total, claim]
  oom [cheap v hn hv]

variable (d : c.Dictionary) (need : v.need d) (works : k.Works key d)
variable (i : v.Seed) (e : c.Exterior)
include need

omit hn in
lemma eval (u) :
    assess d e (order v key i) u =
      2 ^ (weight v.tape.fee (v.info () i)).val *
        (yes (v.valid () () i (v.tape.get u)) *
          verdict d e u (k.job key (v.info () i))) := by
  simp only [assess, order, Draft.plan]
  have h : audit d e u ((v.jobs () i).1, (v.jobs () i).2) =
      yes (v.valid () () i (v.tape.get u)) :=
    hv.test () u i d e trivial need
  rw [← h, audit_eq, audit_eq, verdict_concat, mul_assoc]

/-- Assessment nonzero implies valid path; use quota bounds. -/
lemma uses (u p) (nz : assess d e (order v key i) u ≠ 0) :
    (∑ j, ((order v key i).2.2 j).uses p) ≤ c.quota := by
  have valid : v.valid () () i (v.tape.get u) := by
    by_contra h
    rw [eval v key hv d need] at nz
    simp [yes, h] at nz
  let x : k.Point := ⟨_, _, hv.ok _ _ _ _ trivial valid⟩
  rw [Fintype.sum_sum_type]
  exact (add_le_add (hv.load _ _ _ _ p trivial valid) (x.uses p key)).trans (by
    unfold Scale.quota Scale.extFill
    have : n * rent c + c.T ^ 2 / c.r ^ ⌜1500⌝ + c.T ^ 2 / c.r ^ ⌜1100⌝ ≤
        c.T ^ 2 / c.r ^ ⌜1000⌝ := by oom
    have : c.T ^ 2 / c.r ^ ⌜1000⌝ ≤ c.T ^ 2 := by oom
    omega)

include works

/-- Partition scratch by run tape; valid leaves use `Tape.account` with payload. -/
lemma sum_eval : (∑ u, assess d e (order v key i) u) = ∑ j, v.pay () () e i j := by
  rw [← sum_fiberwise _ v.tape.get]
  refine sum_congr rfl fun j _ => ?_
  unfold Draft.pay
  split
  · rename_i valid
    let x : k.Point := ⟨_, _, hv.ok _ _ _ _ trivial valid⟩
    change _ = k.stage.value x.front x.files e
    rw [x.value, mul_sum]
    apply v.tape.account x.payload hv.before (x.after (by simpa using hn.le))
    intro u h
    have see : x.files = k.stage.view u := by rw [hv.view, h]
    rw [eval v key hv d need, h, yes, ite_eq_left valid, one_mul]
    change 2 ^ (weight v.tape.fee x.front).val * verdict d e u (k.job key x.front) = _
    rw [x.result works _ _ see, x.weight_eq (cheap v hn hv), zpow_add₀ (by decide), mul_assoc]
  · rename_i invalid
    exact sum_eq_zero fun u h => by
      rw [eval v key hv d need, (mem_filter.mp h).2, yes, ite_eq_right invalid, zero_mul, mul_zero]

omit hn hv need works

lemma tasks (r : Run (Seed.origin g) k.stage n) (hn : n < c.p) :
    ∃ t : c.Tasks, ∀ x, Near (10 * c.r * c.E) (g.eval (Seed.unlane c) x) (t.eval x) := by
  obtain ⟨_, v, hv⟩ := r
  obtain ⟨key, res⟩ := k.reserve (n := 0 + n) (by simpa)
  obtain ⟨d, need, works⟩ := (hv.dict.and res).exists_dict
  obtain ⟨t, h⟩ := Order.tasks d (order v key) (by oom [hv.width_le]) (by oom [hv.count])
    (order_gates v key hn hv) (uses v key hn hv d need)
  refine ⟨t, fun x => ?_⟩
  rw [h]; simp_rw [sum_eval v key hn hv d need works]
  exact (hv.near () () x trivial).mono (by oom)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

theorem feedback {c : Scale} (h : Compressed c) (d : c.Deploy) : c.Feedback := by
  obtain ⟨worker, tag, deploy⟩ := d
  refine ⟨worker, tag, Seed.unlane c, fun g => ?_⟩
  obtain ⟨f, s, w, n, hn, r⟩ := h g
  obtain ⟨p, start⟩ := place (c := c) (B := f.B) n (by omega) (by oom)
  let k : Index f := ⟨s, w, p⟩
  have r' := r.trans (k.advance (by omega) start) (by decide) (by omega)
  obtain ⟨t, spec⟩ := Index.tasks r' (by omega)
  obtain ⟨plan, eq⟩ := deploy t
  exact ⟨plan, fun x => by rw [← eq]; exact spec x⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press
