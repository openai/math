module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trace
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Trip algebra and regularity

## Trip algebra

Prefixes `pref` are always in physical orientation and lead to physical
cuts. The more general `toStop` lets one choose a direction (first argument
after the trip) and a target node. `toStop_concat` cuts such an oriented
prefix at the place where two trips were joined.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

variable {d : ℕ} {T S : Trip d} {r : Bool} {i n : ℕ} {a : Atom d}
  {x y z : Loc d}

/-! ### Direction -/

section
variable (T : Trip d) (r : Bool)

theorem map_false : T.map false = T.go := rfl
theorem map_true : T.map true = T.go⁻¹ := rfl
theorem start_false : T.start false = T.src := rfl
theorem start_true : T.start true = T.dst := rfl
theorem finish_false : T.finish false = T.dst := rfl
theorem finish_true : T.finish true = T.src := rfl

theorem map_not : T.map (!r) = (T.map r)⁻¹ := by
  cases r
  · rfl
  · exact (inv_inv _).symm

theorem start_not : T.start (!r) = T.finish r := by cases r <;> rfl
theorem finish_not : T.finish (!r) = T.start r := by cases r <;> rfl

variable (A B : Anchor d) (w : List (Atom d))

@[simp] theorem start_oriented : (oriented r A B w).start r = A := by cases r <;> rfl
@[simp] theorem finish_oriented : (oriented r A B w).finish r = B := by cases r <;> rfl
@[simp] theorem word_oriented : (oriented r A B w).word = w := by cases r <;> rfl

end

@[simp] theorem cut_zero (T : Trip d) : T.cut 0 = T.src.cut := rfl

theorem cut_succ (h : T.word[i]? = some a) : T.cut (i+1) = a.dst := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [cut, List.take_succ_eq_append_getElem hi, List.getLast?_append]
  rfl

@[simp] theorem pref_zero (T : Trip d) : T.pref 0 = T.src.push :=
  one_mul _

theorem pref_succ (h : T.word[i]? = some a) :
    T.pref (i+1) = a.map * T.pref i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [pref, List.take_succ_eq_append_getElem hi, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons, mul_assoc]
  rfl

theorem pref_length (T : Trip d) : T.pref T.word.length = T.dst.push * T.go :=
  (mul_inv_cancel_left ..).symm

theorem pref_of_ge (h : T.word.length ≤ n) : T.pref n = T.pref T.word.length := by
  rw [pref, pref, List.take_of_length_le h, List.take_length]

/-! ### Stops -/

section
variable (T : Trip d) (r : Bool) (i j k : Stop)

@[simp] theorem between_refl : T.between i i = 1 :=
  mul_inv_cancel _

theorem between_symm : T.between j i = (T.between i j)⁻¹ := by
  rw [between, between, mul_inv_rev, inv_inv]

theorem between_mul : T.between j k * T.between i j = T.between i k := by
  rw [between, between, mul_assoc, inv_mul_cancel_left]
  rfl

@[simp] theorem between_source : T.between .source i = T.node i := by
  change _ * 1⁻¹ = _
  rw [inv_one, mul_one]

theorem between_eq : T.between i j = T.toStop r j * (T.toStop r i)⁻¹ := by
  rw [toStop, toStop, ← between_symm, between_mul]

@[simp] theorem toStop_self : T.toStop r (origin r) = 1 := between_refl ..

theorem toStop_false : T.toStop false i = T.node i := between_source ..

theorem toStop_true : T.toStop true i = T.node i * T.go⁻¹ := rfl

@[simp] theorem prim_origin : T.prim (origin r) = (T.start r).prim := by cases r <;> rfl

theorem prim_end : T.prim (origin (!r)) = (T.finish r).prim := by rw [prim_origin, start_not]

@[simp] theorem toStop_end : T.toStop r (origin (!r)) = T.map r := by
  cases r
  · exact toStop_false ..
  · exact one_mul _

theorem toStop_not : T.toStop (!r) i = T.toStop r i * (T.map r)⁻¹ := by
  rw [toStop, T.between_eq r, toStop_end]

/-- The first node on a physical cut in the given direction. -/
@[expose] def first : Stop := .mark (if r then T.word.length else 0)

theorem toStop_first : T.toStop r (T.first r) = (T.start r).push := by
  cases r
  · rw [toStop_false]
    exact pref_zero _
  · change T.pref T.word.length * T.go⁻¹ = T.dst.push
    rw [pref_length, mul_inv_cancel_right]

end

/-! ### Concatenation -/

@[simp] theorem src_append (T S : Trip d) : (T.append S).src = T.src := rfl
@[simp] theorem dst_append (T S : Trip d) : (T.append S).dst = S.dst := rfl
@[simp] theorem word_append (T S : Trip d) : (T.append S).word = T.word ++ S.word := rfl

@[simp] theorem start_concat (T S : Trip d) (r : Bool) :
    (T.concat r S).start r = T.start r := by cases r <;> rfl
@[simp] theorem finish_concat (T S : Trip d) (r : Bool) :
    (T.concat r S).finish r = S.finish r := by cases r <;> rfl

theorem concat_not (T S : Trip d) (r : Bool) : T.concat (!r) S = S.concat r T := by
  cases r <;> rfl

@[simp] theorem mem_concat :
    a ∈ (T.concat r S).word ↔ a ∈ T.word ∨ a ∈ S.word := by
  cases r
  · exact List.mem_append
  · exact List.mem_append.trans or_comm

@[simp] theorem length_concat (T S : Trip d) (r : Bool) :
    (T.concat r S).word.length = T.word.length + S.word.length := by
  cases r
  · exact List.length_append
  · exact List.length_append.trans (Nat.add_comm ..)

theorem pref_append_left (h : i ≤ T.word.length) : (T.append S).pref i = T.pref i := by
  rw [pref, word_append, List.take_append_of_le_length h]
  rfl

theorem cut_append_left (h : i ≤ T.word.length) : (T.append S).cut i = T.cut i := by
  rw [cut, word_append, List.take_append_of_le_length h]
  rfl

private theorem take_right (T S : Trip d) (n) :
    (T.append S).word.take (T.word.length + n) = T.word ++ S.word.take n := by
  rw [word_append, List.take_append, List.take_of_length_le (Nat.le_add_right ..),
    Nat.add_sub_cancel_left]

theorem pref_append_right (h : T.dst = S.src) (n) :
    (T.append S).pref (T.word.length + n) = S.pref n * T.go := by
  rw [pref, take_right, List.reverse_append, List.map_append, List.prod_append,
    pref, go, h, mul_assoc, mul_assoc, mul_inv_cancel_left, pref, List.take_length]
  rfl

theorem cut_append_right (h : T.cut T.word.length = S.src.cut) (n) :
    (T.append S).cut (T.word.length + n) = S.cut n := by
  rw [cut, take_right, List.getLast?_append, cut]
  cases (S.word.take n).getLast? with
  | none =>
    rw [cut, List.take_length] at h
    exact h
  | some _ => rfl

theorem go_append (h : T.dst = S.src) : (T.append S).go = S.go * T.go := by
  rw [go, word_append, List.length_append, pref_append_right h, ← mul_assoc]
  rfl

theorem map_concat (h : T.finish r = S.start r) :
    (T.concat r S).map r = S.map r * T.map r := by
  cases r
  · exact go_append h
  · change (S.append T).go⁻¹ = _
    rw [go_append (show S.dst = T.src from h.symm), mul_inv_rev]
    rfl

private theorem node_append (h : T.dst = S.src) (s : Stop) :
    (∃ i, (T.append S).node s = T.node i ∧ (T.append S).prim s = T.prim i) ∨
      ∃ i, (T.append S).node s = S.node i * T.go ∧ (T.append S).prim s = S.prim i := by
  cases s with
  | source => exact .inl ⟨.source, rfl, rfl⟩
  | target => exact .inr ⟨.target, go_append h, rfl⟩
  | mark n =>
    rcases le_total n T.word.length with hn | hn
    · exact .inl ⟨.mark n, pref_append_left hn, rfl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact .inr ⟨.mark k, pref_append_right h k, rfl⟩

/-- Oriented prefix of concatenation: inside one or other factor. -/
theorem toStop_concat (h : T.finish r = S.start r) (s : Stop) :
    (∃ i, (T.concat r S).toStop r s = T.toStop r i ∧
      (T.concat r S).prim s = T.prim i) ∨
    (∃ i, (T.concat r S).toStop r s = S.toStop r i * T.map r ∧
      (T.concat r S).prim s = S.prim i) := by
  cases r
  · simp only [toStop_false]
    exact node_append h s
  · have h : S.dst = T.src := h.symm
    simp only [concat, ↓reduceIte, toStop_true, map_true, go_append h, mul_inv_rev]
    rcases node_append h s with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
    · exact .inr ⟨i, by rw [hi, mul_assoc], hp⟩
    · exact .inl ⟨i, by rw [hi, mul_assoc, mul_inv_cancel_left], hp⟩

/-! ### Hits -/

theorem Hit.eval (h : T.Hit r x y) : (T.map r).eval x = y := by
  cases r
  · exact Forward.eval h
  · rw [map_true, ← Forward.eval h, Arr.eval_inv_eval]

theorem Hit.reverse (h : T.Hit r x y) : T.Hit (!r) y x := by cases r <;> exact h

theorem Hit.start (h : T.Hit r x y) : (T.start r).Reg x := by
  cases r
  · exact Forward.src h
  · exact Forward.dst h

theorem Hit.finish (h : T.Hit r x y) : (T.finish r).Reg y := by
  rw [← start_not]
  exact h.reverse.start

theorem Hit.valid (h : T.Hit r x y) : ∀ a ∈ T.word, a.Valid := by
  cases r <;> exact Forward.valid h

theorem Hit.forward (h : T.Hit r x y) :
    T.Forward (if r then y else x) (if r then x else y) := by cases r <;> exact h

theorem Forward.append (ht : T.Forward x y) (hs : S.Forward y z) (h : T.dst = S.src) :
    (T.append S).Forward x z := by
  have hk : T.cut T.word.length = S.src.cut := by rw [ht.close, h]
  refine ⟨?_, ht.src, hs.dst, ?_, ?_, ?_, ?_⟩
  · rw [go_append h, Arr.eval_mul, ht.eval, hs.eval]
  · exact List.forall_mem_append.mpr ⟨ht.valid, hs.valid⟩
  · intro n b hn
    rw [word_append] at hn
    rcases lt_or_ge n T.word.length with h' | h'
    · rw [List.getElem?_append_left h'] at hn
      rw [cut_append_left h'.le]
      exact ht.chain hn
    · rw [List.getElem?_append_right h'] at hn
      rw [← Nat.add_sub_cancel' h', cut_append_right hk]
      exact hs.chain hn
  · intro n b hn
    rw [word_append] at hn
    rcases lt_or_ge n T.word.length with h' | h'
    · rw [List.getElem?_append_left h'] at hn
      rw [pref_append_left h'.le]
      exact ht.core hn
    · rw [List.getElem?_append_right h'] at hn
      rw [← Nat.add_sub_cancel' h', pref_append_right h, Arr.eval_mul, ht.eval]
      exact hs.core hn
  · rw [word_append, List.length_append, cut_append_right hk]
    exact hs.close

theorem Hit.concat (ht : T.Hit r x y) (hs : S.Hit r y z) (h : T.finish r = S.start r) :
    (T.concat r S).Hit r x z := by
  cases r
  · exact Forward.append ht hs h
  · exact Forward.append hs ht h.symm

/-! ### The physical part (no anchors) -/

/-- Trip arrow without either anchor. -/
@[expose] def body (T : Trip d) : Arr d := (T.word.reverse.map Atom.map).prod

theorem go_eq (T : Trip d) :
    T.go = T.dst.push⁻¹ * (T.body * T.src.push) := by
  rw [go, pref, List.take_length]
  rfl

theorem body_eq (T : Trip d) :
    T.body = T.between (.mark 0) (.mark T.word.length) := by
  change T.body = T.pref _ * (T.pref 0)⁻¹
  rw [pref_zero, pref, List.take_length, mul_inv_cancel_right]
  rfl

theorem Forward.body_eval (h : T.Forward x y) :
    T.body.eval (T.src.push.eval x) = T.dst.push.eval y := by
  rw [← h.eval, go_eq, Arr.eval_mul, Arr.eval_mul, Arr.eval_eval_inv]

theorem between_succ (h : T.word[i]? = some a) :
    T.between (.mark i) (.mark (i+1)) = a.map := by
  change T.pref _ * (T.pref _)⁻¹ = _
  rw [pref_succ h, mul_inv_cancel_right]

/-! ### Trivial trips / change of anchor -/

section
variable (A : Anchor d)

@[simp] theorem nil_src : (nil A).src = A := rfl
@[simp] theorem nil_dst : (nil A).dst = A := rfl
@[simp] theorem nil_word : (nil A).word = [] := rfl

@[simp] theorem nil_start (r : Bool) : (nil A).start r = A := by cases r <;> rfl
@[simp] theorem nil_finish (r : Bool) : (nil A).finish r = A := by cases r <;> rfl

@[simp] theorem nil_pref (i) : (nil A).pref i = A.push := by
  rw [pref, nil_word, List.take_nil]
  exact one_mul _

@[simp] theorem nil_go : (nil A).go = 1 := by
  rw [go, nil_pref, nil_dst, inv_mul_cancel]

@[simp] theorem nil_map (r : Bool) : (nil A).map r = 1 := by
  cases r
  · rw [map_false, nil_go]
  · rw [map_true, nil_go, inv_one]

end

theorem Forward.change (hw : T.word = [])
    (hs : T.src.Reg x) (hd : T.dst.Reg y) (hc : T.src.cut = T.dst.cut)
    (hp : T.src.push.eval x = T.dst.push.eval y) :
    T.Forward x y := by
  have hb : T.body = 1 := by rw [body, hw]; rfl
  refine ⟨?_, hs, hd, ?_, ?_, ?_, ?_⟩
  · rw [go_eq, hb, one_mul, Arr.eval_mul, hp, Arr.eval_inv_eval]
  · rw [hw]; exact fun a h => (List.not_mem_nil h).elim
  · rw [hw]; intro n a h; rw [List.getElem?_nil] at h; contradiction
  · rw [hw]; intro n a h; rw [List.getElem?_nil] at h; contradiction
  · rw [hw, List.length_nil, cut_zero, hc]

theorem Hit.change (hw : T.word = [])
    (hs : (T.start r).Reg x) (hd : (T.finish r).Reg y)
    (hc : (T.start r).cut = (T.finish r).cut)
    (hp : (T.start r).push.eval x = (T.finish r).push.eval y) :
    T.Hit r x y := by
  cases r
  · exact Forward.change hw hs hd hc hp
  · exact Forward.change hw hd hs hc.symm hp.symm

theorem hit_nil {A : Anchor d} (r : Bool) (h : A.Reg x) : (nil A).Hit r x x := by
  apply Hit.change rfl
  · rwa [nil_start]
  · rwa [nil_finish]
  · rw [nil_start, nil_finish]
  · rw [nil_start, nil_finish]

theorem Forward.transfer {x' y' : Loc d} (h : T.Forward x y)
    (hw : S.word = T.word)
    (hs : S.src.Reg x') (hd : S.dst.Reg y')
    (cs : S.src.cut = T.src.cut) (cd : S.dst.cut = T.dst.cut)
    (ps : S.src.push.eval x' = T.src.push.eval x)
    (pd : S.dst.push.eval y' = T.dst.push.eval y) : S.Forward x' y' := by
  have hp : (Trip.mk S.src T.src []).Forward x' x := Forward.change rfl hs h.src cs ps
  have hq : (Trip.mk T.dst S.dst []).Forward y y' := Forward.change rfl h.dst hd cd.symm pd.symm
  have H := (hp.append h rfl).append hq rfl
  change (Trip.mk S.src S.dst (T.word ++ [])).Forward x' y' at H
  rw [List.append_nil, ← hw] at H
  exact H

theorem Hit.transfer {x' y' : Loc d} (h : T.Hit r x y)
    (hw : S.word = T.word)
    (hs : (S.start r).Reg x') (hd : (S.finish r).Reg y')
    (cs : (S.start r).cut = (T.start r).cut)
    (cd : (S.finish r).cut = (T.finish r).cut)
    (ps : (S.start r).push.eval x' = (T.start r).push.eval x)
    (pd : (S.finish r).push.eval y' = (T.finish r).push.eval y) : S.Hit r x' y' := by
  cases r
  · exact Forward.transfer h hw hs hd cs cd ps pd
  · exact Forward.transfer h hw hd hs cd cs pd ps

/-! ### A single atom -/

theorem body_single (hw : T.word = [a]) : T.body = a.map := by
  rw [body, hw]
  exact mul_one _

theorem Forward.single (hw : T.word = [a]) (ha : a.Valid)
    (hs : T.src.Reg x) (hd : T.dst.Reg y)
    (cs : T.src.cut = a.src) (cd : T.dst.cut = a.dst)
    (hx : T.src.push.eval x ∈ a.core)
    (hp : a.map.eval (T.src.push.eval x) = T.dst.push.eval y) :
    T.Forward x y := by
  have H {n : ℕ} {b} (h : T.word[n]? = some b) : n = 0 ∧ b = a := by
    rw [hw] at h
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    exact ⟨rfl, rfl⟩
  refine ⟨?_, hs, hd, ?_, ?_, ?_, ?_⟩
  · rw [go_eq, body_single hw, Arr.eval_mul, Arr.eval_mul, hp, Arr.eval_inv_eval]
  · intro b h
    rw [hw, List.mem_singleton] at h
    subst b; exact ha
  · intro n b h
    obtain ⟨rfl, rfl⟩ := H h
    rwa [cut_zero]
  · intro n b h
    obtain ⟨rfl, rfl⟩ := H h
    rwa [pref_zero]
  · rw [cut, hw, cd]
    rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

/-!
## Regularity and exactness of scalar lifts

Regularity is the analytic germ with primitive, `Arr.Reg` from `Lift`.
Here we prove symplecticity in the gauges, inversion, composition and addition
of longitude and clock; apply to all parts of trips at their relevant points.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Symp Filter
open scoped Topology ContDiff

variable {d : ℕ} {s t u : Prim d} {x : Loc d}

namespace Prim

theorem Good.eventually {p} (h : s.Good p) : ∀ᶠ q in 𝓝 p, s.Good q :=
  (h.2.continuousAt.eventually (lt_mem_nhds h.1)).and h.2.eventually_analyticAt

theorem good_cut (w : Rn d) (p) : (cut w).Good p :=
  ⟨zero_lt_one, analyticAt_const⟩

theorem analyticAt_beta {x : Loc d} (h : s.Good x.1) :
    AnalyticAt ℝ s.beta x :=
  (h.2.comp analyticAt_fst).smul (((bil s.wt).analyticAt _).comp analyticAt_snd)

private theorem d1_bil (w : Rn d) (z : PC d) : d1 (bil w) z = -std d := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [d1_apply, (bil w).fderiv, bil_apply, bil_apply, ← Finset.sum_sub_distrib]
  change _ = -std d u v
  rw [std_apply, neg_sub, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem d1_beta (s : Prim d) (x : Loc d) :
    d1 (fun z => s.beta (x.1, z)) x.2 = -(s.scale x.1 • std d) := by
  change d1 (s.scale x.1 • ⇑(bil s.wt)) x.2 = _
  rw [d1_const_smul, d1_bil]
  exact smul_neg (s.scale x.1) (std d)

/-- The form whose potential gives a lift. -/
@[expose] def gap (s t : Prim d) (p : Param) (f : PC d → PC d) :=
  pull1 (fun z => t.beta (p, z)) f - fun z => s.beta (p, z)

variable (s t) (p : Param) {f : PC d → PC d} {z : PC d}

theorem analyticAt_slice (z) :
    AnalyticAt ℝ (fun z => s.beta (p, z)) z :=
  (show AnalyticAt ℝ (fun _ => s.scale p) z from analyticAt_const).smul ((bil s.wt).analyticAt z)

theorem d1_gap (hf : AnalyticAt ℝ f z) :
    d1 (gap s t p f) z = 0 ↔
      Preserves (s.scale p • std d) (t.scale p • std d) (fderiv ℝ f z) := by
  have ht := t.analyticAt_slice p (f z)
  have hp := contDiffAt_pull1 (m := 1) ht.contDiffAt hf.contDiffAt le_rfl
  rw [gap, d1_sub (hp.differentiableAt one_ne_zero)
      (s.analyticAt_slice p z).differentiableAt]
  refine (sub_eq_zero (G := Bil (PC d))).trans ?_
  rw [d1_pull1 ht.differentiableAt hf.contDiffAt, pull2,
    d1_beta t (p, f z), d1_beta s (p, z), preserves_iff, pull_neg]
  exact neg_inj (G := Bil (PC d))

end Prim

namespace Arr

theorem yaw_one (s : Prim d) (x) : (1 : Arr d).yaw s x = 0 := by
  change s.beta x (fderiv ℝ Prod.snd x _) - fderiv ℝ (fun _ => (0 : ℝ)) x _ = 0
  rw [fderiv_snd, fderiv_fun_const]
  exact sub_eq_zero.mpr (map_zero _)

theorem clock_one (s : Prim d) (x) : (1 : Arr d).clock s x = 0 := by
  rw [clock, K_one, yaw_one, mul_zero, add_zero]

theorem reg_one (hs : s.Good x.1) : (1 : Arr d).Reg s s x := by
  refine ⟨hs, hs, analyticAt_snd, analyticAt_const, Eventually.of_forall fun y v => ?_⟩
  change fderiv ℝ (fun _ => (0 : ℝ)) y _ = s.beta y (fderiv ℝ Prod.snd y _) - _
  rw [fderiv_fun_const, fderiv_snd]
  exact (sub_self _).symm

namespace Reg

variable {A B : Arr d}

theorem eventually (h : A.Reg s t x) : ∀ᶠ z in 𝓝 x, A.Reg s t z := by
  filter_upwards [continuousAt_fst.eventually h.source.eventually,
      continuousAt_fst.eventually h.target.eventually,
      h.analytic_f.eventually_analyticAt, h.analytic_K.eventually_analyticAt,
      h.exact_nhds.eventually_nhds] with z a b c d e
  exact ⟨a, b, c, d, e⟩

theorem exact (h : A.Reg s t x) : A.Exact s t x := h.exact_nhds.self_of_nhds

theorem analytic_eval (h : A.Reg s t x) : AnalyticAt ℝ A.eval x :=
  analyticAt_fst.prod h.analytic_f

theorem analytic_red (h : A.Reg s t x) : AnalyticAt ℝ (A.red x.1) x.2 :=
  h.analytic_f.comp (f := Prod.mk x.1) (analyticAt_const.prod analyticAt_id)

theorem analytic_yaw (h : A.Reg s t x) : AnalyticAt ℝ (A.yaw t) x := by
  have hb : AnalyticAt ℝ t.beta (A.eval x) := Prim.analyticAt_beta h.target
  apply ContDiffAt.analyticAt
  exact ((hb.comp h.analytic_eval).contDiffAt.clm_apply
    (h.analytic_f.fderiv.contDiffAt.clm_apply contDiffAt_const)).sub
    (h.analytic_K.fderiv.contDiffAt.clm_apply contDiffAt_const)

theorem analytic_clock (h : A.Reg s t x) : AnalyticAt ℝ (A.clock t) x :=
  h.analytic_K.add ((analyticAt_fst.comp analyticAt_fst).mul h.analytic_yaw)

theorem slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Loc d → F} (hf : AnalyticAt ℝ f x) (v) :
    fderiv ℝ (fun z => f (x.1, z)) x.2 v = fderiv ℝ f x (0, v) :=
  DFunLike.congr_fun (hf.differentiableAt.hasFDerivAt.comp (f := Prod.mk x.1) x.2
    (hasFDerivAt_prodMk_right x.1 x.2)).fderiv v

theorem fderiv_red (h : A.Reg s t x) (v) :
    fderiv ℝ (A.red x.1) x.2 v = fderiv ℝ A.f x (0, v) :=
  slice h.analytic_f _

theorem fderiv_eval (h : A.Reg s t x) (v) :
    fderiv ℝ A.eval x v = (v.1, fderiv ℝ A.f x v) :=
  DFunLike.congr_fun ((hasFDerivAt_fst (p := x)).prodMk
    h.analytic_f.differentiableAt.hasFDerivAt).fderiv v

/-- Lift convention including spin variation `dj`. -/
theorem differential (h : A.Reg s t x) (dj : ℝ) (v : PC d) :
    fderiv ℝ A.K x ((dj, 0), v) =
      t.beta (A.eval x) (fderiv ℝ A.f x ((dj, 0), v)) -
      s.beta x v - A.yaw t x * dj := by
  rw [show ((dj, 0), v) = dj • (ej, 0) + ((0 : Param), v) by simp [ej]]
  simp only [map_add, map_smul, h.exact v, yaw, smul_eq_mul]
  ring

/-- Preserves the scaled reduced form. -/
theorem symp (h : A.Reg s t x) :
    Preserves (s.scale x.1 • std d) (t.scale x.1 • std d)
      (fderiv ℝ (A.red x.1) x.2) := by
  have hg : fderiv ℝ (fun z => A.K (x.1, z)) =ᶠ[𝓝 x.2] s.gap t x.1 (A.red x.1) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (show ∀ᶠ z in 𝓝 (x.1, x.2), A.Reg s t z from h.eventually)] with z hz
    refine ContinuousLinearMap.ext fun v => (slice hz.analytic_K v).trans ?_
    rw [hz.exact v, ← hz.fderiv_red]
    rfl
  have hk := h.analytic_K.comp (f := Prod.mk x.1) (analyticAt_const.prod analyticAt_id)
  exact (s.d1_gap t x.1 h.analytic_red).mp
    ((d1_congr hg.symm).trans (d1_fderiv hk.contDiffAt))

theorem invertible_red (h : A.Reg s t x) :
    (fderiv ℝ (A.red x.1) x.2).IsInvertible := by
  have he : IsSymp (std d) := (isSymp_canon _).pull (pcIso d).bijective
  exact h.symp.isInvertible (he.smul h.source.1.ne')

theorem invertible_eval (h : A.Reg s t x) :
    (fderiv ℝ A.eval x).IsInvertible := by
  refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_) rfl
  rintro ⟨p, v⟩ e
  rw [h.fderiv_eval] at e
  obtain rfl : p = 0 := congrArg Prod.fst e
  have h' : fderiv ℝ A.f x (0, v) = 0 := congrArg Prod.snd e
  rw [← h.fderiv_red] at h'
  exact Prod.ext rfl (h.invertible_red.injective (h'.trans (map_zero _).symm))

private theorem defect (hb : B.Reg t u (A.eval x))
    (hf : AnalyticAt ℝ A.f x) (hk : AnalyticAt ℝ A.K x)
    (q : ℝ) (v : PC d) :
    let w : Loc d := ((q, 0), v)
    u.beta ((B * A).eval x) (fderiv ℝ (B * A).f x w) - fderiv ℝ (B * A).K x w =
      t.beta (A.eval x) (fderiv ℝ A.f x w) - fderiv ℝ A.K x w + B.yaw u (A.eval x) * q := by
  intro w
  have he := (hasFDerivAt_fst (p := x)).prodMk hf.differentiableAt.hasFDerivAt
  have h1 := hb.analytic_f.differentiableAt.hasFDerivAt.comp x he
  have h2 := hk.differentiableAt.hasFDerivAt.add
    (hb.analytic_K.differentiableAt.hasFDerivAt.comp x he)
  rw [eval_mul]
  have h1' : fderiv ℝ (B * A).f x w =
      fderiv ℝ B.f (A.eval x) ((q, 0), fderiv ℝ A.f x w) :=
    DFunLike.congr_fun h1.fderiv w
  have h2' : fderiv ℝ (B * A).K x w =
      fderiv ℝ A.K x w + fderiv ℝ B.K (A.eval x) ((q, 0), fderiv ℝ A.f x w) :=
    DFunLike.congr_fun h2.fderiv w
  rw [h1', h2', hb.differential]
  abel

private theorem exact_mul (hb : B.Reg t u (A.eval x))
    (hf : AnalyticAt ℝ A.f x) (hk : AnalyticAt ℝ A.K x) :
    (B * A).Exact s u x ↔ A.Exact s t x := by
  refine forall_congr' fun v => ?_
  have h := hb.defect hf hk 0 v
  dsimp only at h
  rw [mul_zero, add_zero] at h
  have eq_sub_comm {a b c : ℝ} : a = b - c ↔ c = b - a := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_comm]
  exact eq_sub_comm.trans ((iff_of_eq (congrArg (fun c => s.beta x v = c) h)).trans eq_sub_comm)

theorem mul (hb : B.Reg t u (A.eval x)) (ha : A.Reg s t x) : (B * A).Reg s u x := by
  refine ⟨ha.source, hb.target, hb.analytic_f.comp (f := A.eval) ha.analytic_eval,
    ha.analytic_K.add (hb.analytic_K.comp ha.analytic_eval), ?_⟩
  filter_upwards [ha.eventually, ha.analytic_eval.continuousAt.eventually hb.eventually] with z a b
  exact (b.exact_mul a.analytic_f a.analytic_K).mpr a.exact

theorem yaw_mul (hb : B.Reg t u (A.eval x)) (ha : A.Reg s t x) :
    (B * A).yaw u x = A.yaw t x + B.yaw u (A.eval x) := by
  have h := hb.defect ha.analytic_f ha.analytic_K 1 0
  dsimp only at h
  rw [mul_one] at h
  exact h

theorem clock_mul (hb : B.Reg t u (A.eval x)) (ha : A.Reg s t x) :
    (B * A).clock u x = A.clock t x + B.clock u (A.eval x) := by
  rw [clock, clock, clock, K_mul, hb.yaw_mul ha, fst_eval, mul_add]
  exact add_add_add_comm ..

theorem inv (h : A.Reg s t x) : A⁻¹.Reg t s (A.eval x) := by
  have he : AnalyticAt ℝ A⁻¹.eval (A.eval x) := by
    have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
    obtain ⟨L, hL⟩ := h.invertible_eval
    have hs := h.analytic_eval.contDiffAt.hasStrictFDerivAt hn
    rw [← hL] at hs
    exact ((h.analytic_eval.contDiffAt.to_localInverse hs.hasFDerivAt hn).congr_of_eventuallyEq
      (hs.localInverse_unique (Eventually.of_forall A.eval_inv_eval))).analyticAt
  have hi : A.Reg s t (A⁻¹.eval (A.eval x)) := by rwa [eval_inv_eval]
  have hf := analyticAt_snd.comp he
  have hk := (hi.analytic_K.comp he).neg
  refine ⟨h.target, h.source, hf, hk, ?_⟩
  filter_upwards [he.continuousAt.eventually hi.eventually,
    hf.eventually_analyticAt, hk.eventually_analyticAt] with z a f k
  rw [← a.exact_mul f k, mul_inv_cancel]
  exact (reg_one (x := z) a.target).exact

theorem yaw_inv (h : A.Reg s t x) : A⁻¹.yaw s (A.eval x) = - A.yaw t x := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h.inv.yaw_mul h, inv_mul_cancel, yaw_one]

theorem clock_inv (h : A.Reg s t x) : A⁻¹.clock s (A.eval x) = - A.clock t x := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h.inv.clock_mul h, inv_mul_cancel, clock_one]

end Reg
end Arr

theorem Anchor.reg_base (c) (x) : (base d c).Reg x :=
  Arr.reg_one (Prim.good_cut _ _)

namespace Trip

variable {T : Trip d} {y : Loc d} {r : Bool}

theorem Forward.reg_pref (h : T.Forward x y) (n) :
    (T.pref n).Reg T.src.prim (epochPrim d) x := by
  induction n with
  | zero => rw [pref_zero]; exact h.src
  | succ n ih =>
    rcases lt_or_ge n T.word.length with hn | hn
    · have e := List.getElem?_eq_getElem hn
      rw [pref_succ e]
      exact ((h.valid _ (List.getElem_mem hn)).2 _ (h.core e)).mul ih
    · rw [pref_of_ge (Nat.le_succ_of_le hn), ← pref_of_ge hn]
      exact ih

theorem Forward.reg_go (h : T.Forward x y) :
    T.go.Reg T.src.prim T.dst.prim x := by
  apply Arr.Reg.mul _ (h.reg_pref _)
  rw [pref_length, Arr.eval_mul, h.eval]
  exact Arr.Reg.inv h.dst

theorem Forward.reg_node (h : T.Forward x y) (i) :
    (T.node i).Reg T.src.prim (T.prim i) x := by
  cases i
  · exact Arr.reg_one (Arr.Reg.source h.src)
  · exact h.reg_pref _
  · exact h.reg_go

theorem Forward.reg_between (h : T.Forward x y) (i j) :
    (T.between i j).Reg (T.prim i) (T.prim j) ((T.node i).eval x) := by
  apply Arr.Reg.mul _ (h.reg_node i).inv
  rw [Arr.eval_inv_eval]
  exact h.reg_node j

theorem Forward.reg_body (h : T.Forward x y) :
    T.body.Reg (epochPrim d) (epochPrim d) (T.src.push.eval x) := by
  rw [body_eq, ← pref_zero]
  exact h.reg_between _ _

theorem Hit.reg_toStop (h : T.Hit r x y) (i) :
    (T.toStop r i).Reg (T.start r).prim (T.prim i) x := by
  cases r
  · rw [toStop_false]
    exact Forward.reg_node h i
  · rw [← Forward.eval h]
    exact Forward.reg_between h .target i

theorem Hit.reg_map (h : T.Hit r x y) :
    (T.map r).Reg (T.start r).prim (T.finish r).prim x := by
  rw [← prim_end, ← toStop_end]
  exact h.reg_toStop _

end Trip
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
