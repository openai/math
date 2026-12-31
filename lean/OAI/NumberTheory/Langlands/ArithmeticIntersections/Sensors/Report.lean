module

import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Broadcast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Receive
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.EN.Clear

/-!
# Sampling the queries and subtracting a copy
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

variable {F : GField} {W : WorldF F} {V : Display}
  {A B C D : Letter} {I J : Band} {ε : ℝ}
variable {Q : Query W} {s u : Sample F V}

def Query.report (Q : Query W) (s : Sample F V) (I : Band) :=
  message V s.hash (Q.q s.y I) 1

def Query.output (Q : Query W) (s : Sample F V) (I : Band) :=
  watch V (Q.report s I)

variable [Standard W]

lemma gen_stable [ReadingComparisonResults] (W : WorldF F) [Standard W] :
    StableHeat W.gen :=
  sun_stable (.id W.gen) Standard.hasRate

lemma message_size (V : Display) (h : A → V) (x : State W.gen A) :
    dist (message V h x 1) 0 ^ 2 = dist x 0 ^ 2 - 2 * lon x + log (Nat.card A) := by
  rw [message, plate, ← push_warm, dist_push_zero, warm_tens, warm_anchor, add_neg_cancel,
    anchor_zero, dist_tens_zero_sq, dist_warm_zero_sq, Standard.rate W, dist_self]
  ring

open WorldLaw

lemma message_height (V : Display) (h : A → V) (x : State W.gen A) :
    W.height (message V h x 1) = W.height x := by
  rw [message,height_warm,plate,height_push,height_tens,height_anchor,zero_add]

omit [Standard W] in
lemma output_size (Q : Query W) (s : Sample F V) (I : Band) :
    dist (Q.output s I) 0 ≤ dist (Q.report s I) 0 := by
  simpa only [watch_zero] using! watch_dist V (Q.report s I) 0

lemma output_height (Q : Query W) (s : Sample F V) (I : Band) :
    W.height (Q.output s I) ≤ W.height (Q.q s.y I) :=
  (height_watch ..).trans_eq (message_height ..)

lemma root_bound {a ε : ℝ} (h : a^2 ≤ 4*ε) : a ≤ 2 * √ε := by
  have ep : 0 ≤ ε := by nlinarith
  exact le_of_sq_le_sq (by rw [mul_pow, sq_sqrt ep]; linarith) (by positivity)

namespace Query.Laws

variable (k : Q.Laws)
include k

lemma report_size (hy : Lit s.y I) :
    dist (Q.report s I) 0 ^ 2 = log (Nat.card s.A) - I.len := by
  rw [report, message_size, k.size hy, k.lon hy]; ring

omit [Standard W] in
lemma align {y : A → 𝓞 F} {z : C → 𝓞 F}
    (hy : Lit y I) (hz : Lit z I) (e : Gate (A.prod B) (C.prod D))
    (h : ent (fun p => y p.1 - z (e p).1) ≤ ε) :
    dist (push e (Q.q y I ⊗ₑ 0)) (Q.q z I ⊗ₑ 0) ≤ 2 * √ε := by
  rw [← k.duplicate B hy, ← k.duplicate D hz, ← dist_push e.symm, push_symm_push,
    k.relabel e.symm (hz.fst D)]
  apply root_bound
  apply (k.diff (hy.fst B) ((hz.fst D).gate _)).trans
  exact mul_le_mul_of_nonneg_left h (by norm_num)

omit [Standard W] in
lemma output_unit (hy : Lit s.y I) (a : (𝓞 F)ˣ) :
    Q.output (s.unit a) I = Q.output s I := by
  change watch V (message _ _ (Q.q (fun i => _ * s.y i) I) _) = _
  rw [k.unit a hy]; rfl

omit [Standard W] in
lemma output_nested (hy : Lit s.y I) (hz : Lit s.y J) (e : I ≤ J)
    (len : J.len - I.len ≤ ε) :
    dist (Q.output s I) (Q.output s J) ≤ √ε := by
  apply (watch_dist ..).trans
  unfold report message plate
  rw [dist_warm, dist_push, dist_tens_tens_left]
  exact le_sqrt_of_sq_le ((k.nested hy hz e).le.trans len)

variable [ReadingComparisonResults]

lemma output_match (l : Lit s.y I) (l' : Lit u.y I) (m : s.Match u ε) :
    dist (Q.output s I) (Q.output u I) ≤ 6 * √ε := by
  obtain ⟨B,D,e,i,j,h,a,b⟩ := m
  let g : Gate (s.A.prod B) (u.A.prod D) := ⟨e,trivial⟩
  have est := stable_message V (gen_stable W) g i j b a
    (k.low l) (k.low l') (by norm_num : (0:ℝ) ≤ 1)
  have est := (watch_dist ..).trans est
  rw [route,watch_push,extend,extend,watch_append,watch_append] at est
  exact est.trans (by linarith [k.align l l' g h])

lemma output_shift (l : Lit s.y I) (l' : Lit u.y J) (m : s.Match u ε)
    (e : I.lo = J.lo) (len : |I.len - J.len| ≤ ε) :
    dist (Q.output s I) (Q.output u J) ≤ 7 * √ε := by
  rcases le_total I.hi J.hi with a|a
  · have le : I ≤ J := ⟨e.ge,a⟩
    have h := l'.shorten l.len (Band.len_mono le)
    refine (dist_triangle _ (Q.output u I) _).trans ?_
    rw [abs_sub_comm] at len
    linarith [k.output_match l h m, k.output_nested h l' le (abs_le.mp len).2]
  · have le : J ≤ I := ⟨e.le,a⟩
    have h := l.shorten l'.len (Band.len_mono le)
    refine (dist_triangle _ (Q.output s J) _).trans ?_
    rw [dist_comm (Q.output s I)]
    linarith [k.output_match h l' m, k.output_nested h l le (abs_le.mp len).2]

omit [ReadingComparisonResults] in
private lemma subtract {y : A → 𝓞 F} (l : Lit y I)
    (e : Gate (A.prod A) (A.prod A)) (he : ∀ p, (e p).1 = p.1)
    (h : ent (fun p => y (e p).2 - (y p.2 - y p.1)) ≤ ε) :
    dist (push e (Q.q y I ⊗ₑ Q.q y I)) (Q.q y I ⊗ₑ Q.q y I) ≤ 2 * √ε := by
  let x := Q.q y I
  let z := x ⊗ₑ x
  let a : State W.gen (A.prod A) := x ⊗ₑ 0
  let b : State W.gen (A.prod A) := 0 ⊗ₑ x
  have sum : coneAdd a b = z := by simp [a,b,z,coneAdd_tens]
  have odd : push e.symm a = a := by
    unfold a x
    rw [← k.duplicate A l, k.relabel _ (l.fst A)]
    have eq : (fun p : A.prod A => y p.1) ∘ e = fun p => y p.1 :=
      funext fun p => congrArg y (he p)
    exact congrArg (Q.q · I) eq
  let g := Gate.swap A A
  have lit : Lit (fun p => y (e p).2) I := (l.fst A).gate (e.trans g)
  have even : push e.symm b = Q.q (fun p => y (e p).2) I := by
    have eb : b = push g (Q.q (fun p : A.prod A => y p.1) I) := by
      rw [k.duplicate _ l, push_swap]
    rw [eb, ← push_trans]
    exact k.relabel _ (l.fst A)
  have sx : dist x 0 ^ 2 = I.len := k.size l
  have sz : dist z 0 ^ 2 = I.len + I.len := by rw [dist_tens_zero_sq,sx]
  have c : pairing a (push e z) = I.len := by
    rw [← pairing_push e.symm, push_symm_push, odd, pairing_tens]
    simp [pairing, sx, dist_comm 0 x]
  have d : I.len - 2*ε ≤ pairing b (push e z) := by
    rw [← pairing_push e.symm,push_symm_push,even,pairing_comm]
    have source : Q.Source I z (fun p => y p.2 - y p.1) := by
      convert Source.pair (.query (Q := Q) l le_rfl (-1)) (.query l le_rfl 1) using 1
      funext p; simp [Sensors.pad,sub_eq_add_neg,add_comm]
    exact (sub_le_sub_left (by gcongr; exact h) _).trans (k.predict lit source)
  have r : I.len + (I.len - 2*ε) ≤ pairing z (push e z) := by
    simpa only [sum] using (add_le_add c.ge d).trans (pairing_coneAdd_ge ..)
  rw [pairing,dist_push_zero,sz,dist_comm z] at r
  change dist (push e z) z ≤ _
  exact root_bound (by linarith)

private def differenceGate (V : Display) : Gate (V.prod V).lab (V.prod V).lab :=
  ⟨⟨fun p => (p.1,(p.2 : V)-p.1), fun p => (p.1,(p.2 : V)+p.1),
    fun _ => Prod.ext rfl (sub_add_cancel ..),
    fun _ => Prod.ext rfl (add_sub_cancel_right ..)⟩, trivial⟩

lemma report_self (l : Lit s.y I) (h : s.CanSubtract ε) :
    difference V (Q.report s I) (Q.report s I) ≤
      entropy (.fst ..) (Q.report s I) + 4*√ε * √(log (Nat.card V)) := by
  obtain ⟨e₀,he,a,b⟩ := h
  let e : Gate (s.A.prod s.A) (s.A.prod s.A) := ⟨e₀,trivial⟩
  let f : s.A.prod s.A → V.prod V := fun p => (s.hash p.1,s.hash p.2)
  let z (p : s.A.prod s.A) := s.hash (e p).2 - (s.hash p.2 - s.hash p.1)
  let v := differenceGate V
  let vv (i : V.prod V) : V.prod V := v i
  let row (a : V) : V.prod V := (0,a)
  have aff (i : V.prod V) (p) :
      vv (i - f p) = (vv i - f (e p)) + row (z p) := by
    refine Prod.ext ?_ ?_
    · change (i.1 : V) - _ = (i.1 : V) - s.hash (e₀ p).1 + 0
      rw [he, add_zero]
    · change (i.2 : V) - s.hash p.2 - (i.1 - s.hash p.1) =
        (i.2 - i.1) - s.hash (e p).2 + z p
      unfold z
      abel
  let sh := Gate.shuffle V.lab s.A V.lab s.A
  let r := Q.report s I
  let pair := push sh (r ⊗ₑ r)
  have cost : dist (push (v.prod e) pair) pair ≤ 4 * √ε := by
    unfold pair r report message
    rw [← warm_tens, push_warm,push_warm,dist_warm,plate_shuffle]
    have low := (k.low l).tens (k.low l)
    apply (plate_compare (V.prod V) (gen_stable W) e v (h := f) (k := f)
      low low zero_le_one z b ?_).trans
    · linarith [k.subtract l e he a]
    · intro a b h i j
      rw [← (show Function.Injective vv from v.toEquiv.injective).eq_iff, aff, aff, h, add_left_inj]
  let p := (Piece.snd V.lab V.lab).comp (Piece.fst (V.lab.prod V.lab) (s.A.prod s.A))
  have ep : entropy p pair = entropy (.fst ..) r := by
    rw [entropy_push_of sh ((Piece.fst ..).comp (.snd ..)) _ (fun _ _ => Iff.rfl),
        entropy_comp_snd]
  have ed : entropy p (push (v.prod e) pair) = difference V r r := by
    unfold pair difference
    rw [← push_trans, entropy_push_of _ (diffDisplay V s.A s.A) _]
    intro a b; rw [diffDisplay_apply,diffDisplay_apply]; rfl
  rw [← ep, ← ed, ← sub_le_iff_le_add']
  refine (abs_le.mp (abs_entropy_sub ..)).2.trans ?_
  rw [Standard.rate]
  exact mul_le_mul_of_nonneg_right cost (sqrt_nonneg _)

end Query.Laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
