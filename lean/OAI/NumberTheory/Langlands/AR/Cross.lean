module

public import OAI.NumberTheory.Langlands.AR.Room.Prism
public import OAI.NumberTheory.Langlands.AR.Determinant
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Comparing specialization after projection to smaller width

If two flags specialized to the same point, their pushforwards have
specializations with a large common part (the image). On segments
where ranks start and end the same, their local discrepancy thus comes from
projection loss. Bound that using a generic support marker on which
the projection is injective; to apply the determinant estimate we allow
the marker to be replaced with a low-height proxy.
-/

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} {R : AR n} {S : R.Stationary}
  {v : I} {X Y : R.C}
  {P : R.Room S v X} {x : P} {f : Score (Sb (R.gen X))}
  {Q : R.Room S v Y} {y : Q} {g : Score (Sb (R.gen Y))}
  (π : Mor X Y) {a b : ℝ}

/-- Generating by positive layers. -/
public lemma cut_sends_le (hf : P.prism.Sends f x)
    (hb : ∀ t, b < t → f.ge t = ⊥)
    {V : Sb (R.win v X a b)}
    (hu : ∀ t, a < t → t ≤ b →
      ((R.win v X).ch a t a b).push (R.sp v (f.ge t) a t) ≤ V) :
    P.cut a b x ≤ V := by
  rw [← P.lift_le, P.lift_cut]
  refine (sup_le_sup inf_le_left le_rfl).trans ((hf a).2 ?_)
  rintro _ ⟨t,rfl⟩
  dsimp only
  rw [Room.prism_strip]
  rcases le_or_gt t a with hta | hta
  · rw [P.lift_of_ge hta]; exact P.shift_le_lift _
  rcases lt_or_ge b t with h | h
  · rw [hb t h, sp_bot, P.lift_bot]; exact P.shift_le_lift _
  have hh := P.lift_mono (hu t hta h)
  rw [P.lift_push le_rfl h] at hh
  exact le_sup_left.trans hh

public lemma le_cut_sends (hf : P.prism.Sends f x) {t : ℝ}
    (hat : a ≤ t) (htb : t ≤ b) :
    ((R.win v X).ch a t a b).push (R.sp v (f.ge t) a t) ≤ P.cut a b x := by
  rw [← P.lift_le, P.lift_cut, P.lift_push le_rfl htb]
  refine sup_le ?_ le_sup_right
  rw [inf_comm, inf_sup_assoc_of_le _ (shift_mono_right _ (hat.trans htb))]
  refine le_inf ((P.lift_le_shift hat _).trans (shift_mono_right _ htb)) ?_
  rw [← Room.prism_strip]
  exact (hf a).1 (Set.mem_range_self _)

public lemma push_cut_sends (hf : P.prism.Sends f x) (hg : Q.prism.Sends g y)
    (hb : ∀ t, b < t → f.ge t = ⊥)
    (hp : ∀ t, a < t → (R.gen.map π).push (f.ge t) ≤ g.ge t) :
    ((R.winAt v a b).map π).push (P.cut a b x) ≤ Q.cut a b y := by
  rw [winAt_map, Mor.push_le_iff]
  refine cut_sends_le hf hb ?_
  intro t hat htb
  rw [← Mor.push_le_iff, ← Mor.seq_push, Mor.seg_nat _ le_rfl htb, Mor.seq_push]
  exact (Mor.push_mono _ (R.sp_natural v π (hp t hat) ..)).trans
    (le_cut_sends hg hat.le htb)

public lemma cut_sends_le_sp (hf : P.prism.Sends f x)
    (hb : ∀ t, b < t → f.ge t = ⊥)
    {U} (h : ∀ t, a < t → f.ge t ≤ U) :
    P.cut a b x ≤ R.sp v U a b := by
  refine cut_sends_le hf hb (fun t hat htb => ?_)
  rw [Mor.push_le_iff, (R.sp_strict v U).pull hat.le htb]
  exact R.sp_mono v (h _ hat) ..

public lemma loss_le_dist (R : AR n) {X Y : R.C} (v) (π : Mor X Y) (U U' V) (a b) :
    R.loss v π U V a b ≤ R.loss v π U' V a b + max (b-a) 0 * dist U U' := by
  rw [loss, loss, Mor.gap_gc, Mor.gap_gc, Mor.gap_gc, Mor.gap_gc]
  have h₁ := mul_le_mul_of_nonneg_left
    (gap_triangle U U' ((R.gen.map π).pull V)) (le_max_right (b-a) 0)
  have h₂ := gap_triangle (R.sp v U' a b) (R.sp v U a b)
    (((R.winAt v a b).map π).pull (R.sp v V a b))
  rw [show dist U U' = gap U U' + gap U' U from rfl]
  linarith [R.gap_sp v U' U a b]

variable {U : Sb (R.gen X)}

private lemma cut_loss {A : Sb (R.win v X a b)} (hs : A ≤ R.sp v U a b)
    (hk : U ⊓ (R.gen.map π).ker = ⊥) :
    rk A - rk (((R.winAt v a b).map π).push A) ≤ R.loss v π U ⊥ a b := by
  let φ := (R.winAt v a b).map π
  have he := φ.gap_gc A ⊥
  rw [gap,gap,Mor.pull_bot,inf_bot_eq,rk_bot,sub_zero] at he
  rw [R.loss_eq_inf, Mor.pull_bot, hk, sp_bot, sp_bot, rk_bot, sub_zero, Mor.pull_bot]
  rw [show (R.winAt v a b).map π = φ from rfl, he, sub_sub_cancel]
  exact rk_mono (inf_le_inf hs le_rfl)

open BT

variable {z : Q}

public lemma cross_gap
    (hx : x ∈ Set.Icc 0 (shift 0 b)) (hy : y ∈ Set.Icc 0 (shift 0 b))
    (hz : z ∈ Set.Icc 0 (shift 0 b))
    (hs : P.cut 0 b x ≤ R.sp v U 0 b)
    (hk : U ⊓ (R.gen.map π).ker = ⊥)
    (hp : ((R.winAt v 0 b).map π).push (P.cut 0 b x) ≤
      Q.cut 0 b y ⊓ Q.cut 0 b z)
    (hr : rk y ≤ rk x) : gap y z ≤ R.loss v π U ⊥ 0 b := by
  have he := P.lift_cut_of_mem (a := 0) (by simpa using hx.1) hx.2
  have hlen : rk (P.cut 0 b x) = rk x := by
    simpa [P.rk_lift] using congrArg rk he
  have hq := rk_mono (Q.lift_mono hp)
  rw [Q.lift_inf, Q.lift_cut_of_mem (by simpa using hy.1) hy.2,
      Q.lift_cut_of_mem (by simpa using hz.1) hz.2, Q.rk_lift, mul_zero, zero_add] at hq
  exact (sub_le_sub (hr.trans_eq hlen.symm) hq).trans (cut_loss π hs hk)

public lemma cross_dist (hb : 0 ≤ b)
    (hx : x ∈ Set.Icc 0 (shift 0 b)) (hy : y ∈ Set.Icc 0 (shift 0 b))
    (hz : z ∈ Set.Icc 0 (shift 0 b))
    (hs : P.cut 0 b x ≤ R.sp v U 0 b)
    (hk : U ⊓ (R.gen.map π).ker = ⊥)
    (hp : ((R.winAt v 0 b).map π).push (P.cut 0 b x) ≤
      Q.cut 0 b y ⊓ Q.cut 0 b z)
    (hry : rk y ≤ rk x) (hrz : rk z ≤ rk x) (V : Sb (R.gen X)) :
    d₂ y z ^ 2 ≤ 4 * b * (R.loss v π V ⊥ 0 b + b * dist U V) := by
  have h := d₂_sq_le_tail₂ y z hb
  rw [tail₂_sq, sqGap_of_le (hy.2.trans (shift_mono_left _ hz.1)),
      sqGap_of_le (hz.2.trans (shift_mono_left _ hy.1)), add_zero, zero_add, rdist] at h
  have h' := R.loss_le_dist v π U V ⊥ 0 b
  rw [sub_zero, max_eq_left hb] at h'
  have h'' := add_le_add ((cross_gap π hx hy hz hs hk hp hry).trans h')
    ((cross_gap π hx hz hy hs hk (by rw [inf_comm]; exact hp) hrz).trans h')
  exact (h.trans (mul_le_mul_of_nonneg_left h'' (by positivity))).trans_eq (by ring)

public lemma Flat.sum_loss (h : R.Flat) {C : ℝ} (hU : (-C : EReal) ≤ R.d X U)
    (s : Finset I) (a b : I → ℝ) :
    ∑ v ∈ s, n v * R.loss v π U ⊥ (a v) (b v) ≤ C := by
  have e := (R.angle_map π U ⊥ s a b).trans (add_nonpos (h.d_nonpos ..) (h.d_nonpos ..))
  rw [d_bot, add_zero] at e
  have e' := (add_le_add hU le_rfl).trans e
  rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_nonpos, add_comm, ← sub_eq_add_neg, sub_nonpos] at e'
  exact e'

end OAI.NumberTheory.Langlands.AR
