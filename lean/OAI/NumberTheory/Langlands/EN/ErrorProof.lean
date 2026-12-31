module

public import OAI.NumberTheory.Langlands.EN.Errors
import OAI.NumberTheory.Langlands.EN.Comparator

/-!
# Transport up to small errors

P7 EN6. If a map is additive up to functions factoring through zero-rate labels,
it acts on predicates. The key is to compose emissions with such a map. In addition,
bijective such maps (*approximate gates*) carry emitters to emitters. We do not require
the bijection itself to be a shear: use saturation, via sorting, to show some gates
fix emitters exactly, e.g., any gate differing by small values from the identity.

We use these facts to establish the `Errors` interface, thereby justifying pullbacks,
their emission criterion, etc., as in `Wflag:lem:EN6-pullback`.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab ALab

variable {K : LabelKit} {G : Geo K} {A B C : ALab K} {J : Lab K} {N : Nulls K}
variable [Control G]

open Comparator in
/-- Compare sorting `(x,y)` to sorting `(anchor,y)`. The first pair
stays fixed, while the second pair swaps. Thus a Pythagorean inequality. -/
theorem Emits.pythagoras {x y : State G A.lab} {a : ℝ} (h : Emits A x y)
    (hy : Capped A y) (ha : Low A (.id _) y a) :
    dist x y ^ 2 + dist y (anchor G _ a) ^ 2 ≤ dist x (anchor G _ a) ^ 2 := by
  obtain ⟨h₁,h₂⟩ := of_emits h
  obtain ⟨h₃,h₄⟩ := swap hy (caps_anchor G A a).capped
  obtain ⟨h₅,h₆⟩ := of_emits ha.emit
  have k : dist (lo A x y) (lo A (anchor G _ a) y) ^ 2 +
      dist (hi A x y) (hi A (anchor G _ a) y) ^ 2 ≤
      dist (x ⊗ₑ y) (anchor G _ a ⊗ₑ y) ^ 2 :=
    (Flag.diff A).dist_sq_grades ..
  rw [h₁,h₂,h₃,h₄,h₅,h₆,push_anchor,dist_tens_sq,dist_self] at k
  simpa [add_comm] using k

theorem Emit.push_eq {x : State G A.lab} {e : Gate A.lab A.lab}
    (h : Emit A e.toMap x x) (hx : Capped A x) :
    push e x = x := by
  obtain ⟨a, _, ha⟩ := hx
  have k : Emits A (push e x) x := (emit_push_iff ..).mpr h
  have d := k.pythagoras ha.capped ha.low
  rw [← dist_push e x (anchor G _ a), push_anchor] at d
  by_contra hn
  linarith [sq_pos_of_pos (dist_pos.mpr hn)]

variable (hr : RatesOK G N)
include hr

theorem Low.comp_small {f : Map J A.lab} {x : State G J} {t : ℝ} (h : Low A f x t)
    (g : Map A.lab B.lab) (hg : Small N A.lab B.lab g) (u : ℝ) :
    Low B (g.comp f) x u := by
  obtain ⟨D, hd, r, s, hs⟩ := hg
  rw [show g = s.comp r from Map.ext hs]
  have h' : Low D (r.comp f) x u := by
    simpa only [Low, anchor_of_rate_zero (hr D hd)] using h.comp D r
  exact h'.comp B s

/-- An additive error can be absorbed when it is a small function
of a controller with any lower cap. -/
theorem Emit.of_sub_small {f : Map J A.lab} {x : State G J} {t : ℝ} (h : Low A f x t)
    {y : State G B.lab} {u : ℝ} (k : High (.reg B) y u)
    {d : A → B} (hd : Small N A.lab B.lab d)
    {p : Map J B.lab} (hp : Emit B p x y)
    {q : Map J B.lab} (e : ∀ a, (p a : B) - q a = d (f a)) :
    Emit B q x y := by
  let r : Map A.lab B.lab := ⟨d,hd.isMap⟩
  have herr := (h.comp_small hr r hd u).emit_of k le_rfl
  rw [show q = valueAdd B p (valueNeg B (r.comp f)) from Map.ext fun a =>
    show (q a : B) = p a + -d (f a) by rw [← e a, ← sub_eq_add_neg, sub_sub_cancel]]
  exact hp.add herr.neg

theorem emit_congr_small {x : State G A.lab} {y : State G B.lab}
    (hx : Capped A x) (hy : Capped B y) (f g : Map A.lab B.lab)
    (h : Small N A.lab B.lab (fun a => (f a : B) - g a)) :
    Emit B f x y ↔ Emit B g x y := by
  obtain ⟨_, _, x'⟩ := hx
  obtain ⟨_, _, y'⟩ := hy
  exact ⟨fun k => k.of_sub_small hr x'.low y'.high h (fun _ => rfl),
    fun k => k.of_sub_small hr x'.low y'.high (h.neg B) (fun _ => (neg_sub ..).symm)⟩

theorem Emit.comp_approx {f : Map J A.lab} {g : Approx N A B}
    {x : State G J} {y : State G A.lab} {z : State G B.lab} {t u : ℝ}
    (h : Emit A f x y) (k : Emit B g.toMap y z)
    (hy : Low A (.id _) y t) (hz : High (.reg B) z u) :
    Emit B (g.toMap.comp f) x z := by
  have hx : Low A f x t := h.trans_id hy
  have hb := (hy.snd x).pair (hx.fst y)
  have h₁ := (emit_snd_iff _ _ _ _ x).mpr k
  have h₂ := (emit_push_iff B (g.toMap.comp (.snd ..)) (shear A f) (x ⊗ₑ y) z).mp
    (by rw [h.eq]; exact h₁)
  refine (emit_fst_iff _ _ _ _ y).mp ?_
  exact (h₂.add h₁.neg).of_sub_small hr hb hz g.err (fun a =>
    congrArg (· - g (f a.1)) (sub_eq_add_neg _ _).symm)

namespace Em

/-- To emit to a pushed emitter, conjugate the test gate. By saturation,
to verify that the conjugated gate fixes the input, it is enough to verify
emission along it. This latter check is up to small errors. -/
theorem emit_to_push (e : ApproxGate N A B) (x : Em G A) (z : Em G C)
    (f : Map C.lab B.lab) (h : Emit A (e.gate.symm.toMap.comp f) z.state x.state) :
    Emit B f z.state (push e.gate x.state) := by
  let p := (Gate.refl C.lab).prod e.gate
  let q := (p.trans (shear B f)).trans p.symm
  have k : Emit (C.prod A) q.toMap (z.pair x).state (z.pair x).state := by
    refine emit_pair_iff.mpr ⟨z.pair_fst x, ?_⟩
    have g := (z.pair_snd x).add ((emit_fst_iff _ _ _ _ _).mpr h)
    refine (emit_congr_small hr (z.pair x).capped x.capped _ _ ?_).mpr g
    refine (e.symm.fwd.err_add (e.gate.isMap.comp (.snd ..)) (f.isMap.comp (.fst ..))).congr ?_
    intro a
    rw [show e.symm.fwd (e.gate a.2) = a.2 from e.gate.symm_apply_apply _]
    rfl
  have t := congrArg (push p) (k.push_eq (z.pair x).capped)
  unfold q p at t
  rw [push_trans, push_push_symm, push_trans, state_pair, push_prod, push_refl] at t
  exact t

theorem emit_push_approx (e : ApproxGate N A B) (x : Em G A) :
    Emit B e.fwd.toMap x.state (push e.gate x.state) := by
  refine emit_to_push hr e x x _ ?_
  rw [show e.gate.symm.toMap.comp e.fwd.toMap = Map.id _ from
    Map.ext fun _ => e.gate.symm_apply_apply _]
  exact x.emits

theorem caps_push_approx (e : ApproxGate N A B) (x : Em G A)
    {a b : ℝ} (h : Caps A x.state a b) :
    Caps B (push e.gate x.state) a b :=
  ⟨h.le, (emit_push_iff ..).mpr (h.low.all ..),
    emit_to_push hr e x (c G B b) (.id _)
      ((low_anchor G A _ (le_refl b)).emit_of h.high le_rfl)⟩

end Em

theorem errors_proof : Errors G N where
  comp g _ _ _ hy hz h k := by
    obtain ⟨_, _, y'⟩ := hy
    obtain ⟨_, _, z'⟩ := hz
    exact h.comp_approx hr k y'.low z'.high
  congr f g _ _ hx hy := emit_congr_small hr hx hy f g
  push e x := by
    obtain ⟨_, _, h⟩ := x.capped
    exact ⟨(Em.caps_push_approx hr e x h).capped, (emit_push_iff ..).mpr (Em.emit_push_approx hr e x)⟩
  fwd := Em.emit_push_approx hr
  rev e x := by
    rw [emit_push_iff, show e.symm.fwd.toMap.comp e.gate.toMap = Map.id _ from
      Map.ext fun _ => e.gate.symm_apply_apply _]
    exact x.emits

theorem Em.push_eq_of_small (x : Em G A) (e : Gate A.lab A.lab)
    (h : Small N A.lab A.lab (fun a => (e a : A) - a)) :
    push e x.state = x.state :=
  ((emit_congr_small hr x.capped x.capped e.toMap (.id _) h).mpr x.emits).push_eq x.capped

/-- A shear of small range is harmless even on general capped inputs. -/
theorem Capped.shear_small {x : State G (A.prod B).lab} (hx : Capped (A.prod B) x)
    (f : Map A.lab B.lab) (h : Small N A.lab B.lab f) :
    push (shear B f) x = x := by
  obtain ⟨_, u, hc⟩ := hx
  let s := (Shift.reg (A.prod B)).restrict (Hom.inr A B)
  have k : High s x u := hc.high.restrict _
  let g := f.comp (.fst _ B.lab)
  have l : Low B g x u := (hc.low.all A (.fst ..)).comp_small hr f h _
  have hg : ∀ a b, g (s a b) = g a := fun _ _ => congrArg f (add_zero _)
  rw [show shear B f = s.byMap g hg from Gate.ext fun _ =>
    Prod.ext (add_zero _).symm rfl]
  exact l.shift k hg

omit hr

theorem emErrorProof [EmMetricTheorem] : EmErrorTheorem where
  errors h := errors_proof h
  saturation y _ hy _ h := h.pythagoras y.capped hy

end OAI.NumberTheory.Langlands.EN
