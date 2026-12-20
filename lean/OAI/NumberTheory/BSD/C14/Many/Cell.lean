module

public import OAI.NumberTheory.BSD.C14.Many.Pair

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many
open HeckeWeil.AR HeckeWeil.JM ShaFiniteness

structure Bench (X : Type*) [Flags X] where
  (slot active spare words rest play : CompleteSublattice (Obj X))
  slot_words : Apart slot words
  rest_active : Apart rest active
  spare_play : Apart spare play
  active_words : active ≤ words
  spare_words : spare ≤ words
  slot_rest : slot ≤ rest
  slot_play : slot ≤ play
  active_play : active ≤ play
  V : Obj X
  (Λ base J : X)
  (a g h : ℝ)
  a_nonneg : 0 ≤ a
  h_nonneg : 0 ≤ h
  play_V : V ∈ play
  cap : Λ ≤ anchor h
  cap_J : anchor (-h) ≤ J
  rest_base : Lives rest base
  to_base : Λ ≤ shift base a
  of_base : base ≤ shift Λ a

variable {X : Type*} [Flags X]

/-- TestRow data (varies with age and label).
H active summand, G inactive. I = I_r (a shifted test), B horizontal span.
`sample` is a rank independence identity used to integrate Λ on I. -/
structure TestRow (b : Bench X) where
  (B I : Obj X)
  test_span : I ≤ B
  active_B : B ∈ b.active
  active_I : I ∈ b.active
  (H G : X)
  active_H : Lives b.active H
  cap_H : InCap (-b.a) b.a H
  spare_G : Lives b.spare G
  cap_G : InCap (-b.g) b.g G
  mean_G : len G = 0
  sample {d c} : d ∈ b.slot → c ∈ b.slot →
    ∀ t, len (c ⊓ (d ⊔ cut b.Λ t) ⊓ I) = len (c ⊓ (d ⊔ cut b.Λ t)) * len I

variable {b : Bench X}

/-- Local data. The chain step is c/d, vertical score s. Q surjects
onto this step (and contains the errors at higher scores). High is
sufficiently higher scores, within d. -/
structure Cell (r : TestRow b) (s : ℝ) (d c : Obj X) where
  (Q high : Obj X)
  span : c = d ⊔ Q
  prior : high ≤ d
  slot_d : d ∈ b.slot
  slot_Q : Q ∈ b.slot
  slot_high : high ∈ b.slot
  tri_B : Q ⊓ r.B ≤ b.V ⊔ (d ⊓ Q)
  tri_I : Q ⊓ r.I ≤ b.V ⊔ high
  slack : b.a + b.g ≤ s + b.h
  rect (u v : ℝ) : Q ⊓ cut r.H u ⊓ cut r.G v ≤ cut b.J (s + u + v)
  rect_high (v : ℝ) : high ⊓ cut r.G v ≤ cut b.J (s + b.a + v)

namespace Cell

variable {r : TestRow b} {s : ℝ} {d c : Obj X}
variable (x : Cell r s d c)

include x

lemma slot_c : c ∈ b.slot := by
  rw [x.span]
  exact b.slot.sup_mem x.slot_d x.slot_Q

lemma le : d ≤ c := by rw [x.span]; exact le_sup_left

lemma covers : x.Q ⊓ r.B ≤ d ⊔ b.V :=
  x.tri_B.trans (sup_le le_sup_right (inf_le_left.trans le_sup_left))

lemma rank :
    (len c - len d) * len r.B ≤ len (c ⊓ b.V) - len (d ⊓ b.V) :=
  b.slot_words.lower x.slot_d x.slot_Q x.span (b.active_words r.active_B) x.covers

variable [CutTheory X] [ScoreTheory X]

lemma upper :
    rise (d ⊓ b.V) (c ⊓ b.V) b.Λ ≤
      len r.B * rise d c b.Λ +
      2 * b.a * (len r.B - len r.I) * (len c - len d) +
      b.h * (len (c ⊓ b.V) - len (d ⊓ b.V) - (len c - len d) * len r.B) := by
  have law {y} (hy : y ∈ b.active) :
      len (slab d c y) = len d + (len c - len d) * len y := by
    rw [len_slab x.le, b.slot_words x.slot_d (b.active_words hy),
      b.slot_words x.slot_c (b.active_words hy)]
    ring
  -- Exact sampling on I.
  have e := rise_slab x.le r.I b.Λ (b.slot_words x.slot_d (b.active_words r.active_I))
    (b.slot_words x.slot_c (b.active_words r.active_I)) (r.sample x.slot_d x.slot_c)
  -- Between I and B, use interleaving with base, external to active.
  have l : slab d c r.I ≤ slab d c r.B :=
    sup_le_sup le_rfl (inf_le_inf_left _ r.test_span)
  have step := rise_mono l b.to_base
  rw [rise_shift, law r.active_I, law r.active_B] at step
  have ri := b.rest_active.rise_slab (b.slot_rest x.slot_d)
    (b.slot_rest x.slot_c) x.le r.active_I b.rest_base
  have rb := b.rest_active.rise_slab (b.slot_rest x.slot_d)
    (b.slot_rest x.slot_c) x.le r.active_B b.rest_base
  have k := mul_le_mul_of_nonneg_left (rise_mono x.le b.of_base)
    (sub_nonneg.mpr (len_mono r.test_span))
  rw [rise_shift] at k
  have mid : rise d (slab d c r.B) b.Λ ≤ len r.B * rise d c b.Λ +
      2 * b.a * (len r.B - len r.I) * (len c - len d) := by
    unfold rise at *
    linear_combination step + e + rb - ri + k
  -- The remainder is the excess over B.
  have last := rise_le (b.slot_words.slab_le x.slot_d x.slot_Q x.span
    (b.active_words r.active_B) x.covers) b.cap
  rw [law r.active_B, len_slab x.le] at last
  refine (rise_grade x.le b.V b.Λ).trans ?_
  unfold rise at *
  linear_combination mid + last

omit [CutTheory X] [ScoreTheory X] in
private lemma liftRect {z src err : Obj X} {v t : ℝ}
    (play_err : err ∈ b.play) (prev : err ≤ d)
    (tri : x.Q ⊓ src ≤ b.V ⊔ err) (hz : z ≤ x.Q ⊓ src) (inactive : z ≤ cut r.G v)
    (target : z ≤ cut b.J t) (fee : err ⊓ cut r.G v ≤ cut b.J t) :
    z ≤ d ⊔ (b.V ⊓ cut b.J t) := by
  have k := le_inf (hz.trans tri) inactive
  rw [b.spare_play.symm.distr b.play_V play_err (r.spare_G v)] at k
  have l : z ≤ ((err ⊓ cut r.G v) ⊔ b.V) ⊓ cut b.J t :=
    le_inf (k.trans <| sup_le (inf_le_left.trans le_sup_right) le_sup_left) target
  rw [sup_inf_assoc_of_le b.V fee] at l
  exact l.trans (sup_le_sup (inf_le_left.trans prev) le_rfl)

omit [CutTheory X] [ScoreTheory X] x in
private lemma pos_H (r : TestRow b) : InCap 0 (2 * b.a) (shift r.H b.a) :=
  (r.cap_H.shift b.a).mono (by linarith) (by linarith)

omit [CutTheory X] [ScoreTheory X] in
private lemma pos_G :
    InCap 0 (b.g + (s+b.h-b.a)) (shift r.G (s+b.h-b.a)) :=
  (r.cap_G.shift _).mono (by linarith [x.slack]) le_rfl

omit [ScoreTheory X] in
private lemma rect_lift (u v : ℝ) (huv : 0 < u + v) :
    x.Q ⊓ (cut (mask (shift r.H b.a) r.I (2*b.a)) u ⊓
      cut (mask (shift r.G (s+b.h-b.a)) r.B (b.g + (s+b.h-b.a))) v) ≤
    d ⊔ (b.V ⊓ cut (shift b.J b.h) (u+v)) := by
  let z := x.Q ⊓ (cut (mask (shift r.H b.a) r.I (2*b.a)) u ⊓
      cut (mask (shift r.G (s+b.h-b.a)) r.B (b.g + (s+b.h-b.a))) v)
  rw [cut_shift]
  change z ≤ _
  have hu : z ≤ cut r.H (u-b.a) := by
    rw [← cut_shift]
    exact le_trans (inf_le_right.trans inf_le_left) (cut_mono inf_le_left _)
  have hv : z ≤ cut r.G (v-(s+b.h-b.a)) := by
    rw [← cut_shift]
    exact le_trans (inf_le_right.trans inf_le_right) (cut_mono inf_le_left _)
  have hit : z ≤ cut b.J (u+v-b.h) :=
    (le_inf (le_inf inf_le_left hu) hv).trans ((x.rect _ _).trans (antitone_cut _ (by linarith)))
  rcases le_or_gt u 0 with hn | hp
  · have hb : z ≤ r.B := by
      refine le_trans (inf_le_right.trans inf_le_right) ?_
      rw [cut_mask x.pos_G, ite_eq_right (by linarith)]
      exact inf_le_left
    have pe := b.slot_play (b.slot.inf_mem x.slot_d x.slot_Q)
    refine x.liftRect pe inf_le_left x.tri_B (le_inf inf_le_left hb) hv hit ?_
    have k := x.rect (u-b.a) (v-(s+b.h-b.a))
    rw [r.cap_H.cut_top (by linarith), inf_top_eq] at k
    exact (inf_le_inf_right _ inf_le_right).trans (k.trans (antitone_cut _ (by linarith)))
  rcases lt_or_ge b.a (u-b.a) with big | small
  · rw [r.cap_H.cut_bot big] at hu
    exact hu.trans bot_le
  have hi : z ≤ r.I := by
    refine le_trans (inf_le_right.trans inf_le_left) ?_
    rw [cut_mask (pos_H r), ite_eq_right hp.not_ge]
    exact inf_le_left
  refine x.liftRect (b.slot_play x.slot_high) x.prior x.tri_I
    (le_inf inf_le_left hi) hv hit ?_
  exact (x.rect_high _).trans (antitone_cut _ (by linarith))

lemma lower :
    (len c - len d) * (value r.I r.H + b.a * len r.I + (s+b.h-b.a)*len r.B) ≤
      rise (d ⊓ b.V) (c ⊓ b.V) b.J + b.h * (len (c ⊓ b.V) - len (d ⊓ b.V)) := by
  let p := mask (shift r.H b.a) r.I (2*b.a)
  let q := mask (shift r.G (s+b.h-b.a)) r.B (b.g + (s+b.h-b.a))
  have hp : Lives b.words p :=
    lives_mask ((r.active_H.mono b.active_words).shift _) (b.active_words r.active_I) _
  have hq : Lives b.words q :=
    lives_mask ((r.spare_G.mono b.spare_words).shift _) (b.active_words r.active_B) _
  have charge : len (cadd p q) = value r.I r.H + b.a * len r.I + (s+b.h-b.a)*len r.B := by
    rw [len_cadd, len_mask (pos_H r), len_mask x.pos_G, value_shift, value_shift,
      b.spare_play.value (b.active_play r.active_B) r.spare_G, r.mean_G, mul_zero, zero_add]
  have np : anchor 0 ≤ p := mask_nonneg (pos_H r) _
  have nq : anchor 0 ≤ q := mask_nonneg x.pos_G _
  have nJ : anchor 0 ≤ shift b.J b.h := by
    rw [anchor_le_iff, cut_shift, zero_sub]
    exact anchor_le_iff.mp b.cap_J
  rw [← charge, ← rise_shift]
  refine rise_lower nJ _ (by simpa using cadd_mono np nq) _ (fun t ht => ?_)
  rw [inf_assoc, inf_assoc]
  refine b.slot_words.lower x.slot_d x.slot_Q x.span (hp.cadd hq t) ?_
  refine b.slot_words.control x.slot_Q hp hq
    (fun t => d ⊔ (b.V ⊓ cut (shift b.J b.h) t)) ?_ x.rect_lift t ht
  intro t
  exact continuousWithinAt_const.sup (continuousWithinAt_const.inf ((isFil_cut _).left t))

end Cell

/-- Telescope this potential through cells where the horizontal span fraction `k`
is constant. -/
def potential (b : Bench X) (k : ℝ) (x : Obj X) : ℝ :=
  (value (x ⊓ b.V) b.Λ - value (x ⊓ b.V) b.J) - k * value x b.Λ -
    (2 * b.h) * (len (x ⊓ b.V) - k * len x)

lemma Cell.potential_bound [CutTheory X] [ScoreTheory X]
    {r : TestRow b} {s : ℝ} {d c : Obj X} (x : Cell r s d c) :
    potential b (len r.B) c - potential b (len r.B) d ≤
      (len c - len d) *
        (3 * b.a * (len r.B - len r.I) - value r.I r.H - len r.B * s) := by
  have f := x.upper
  have g := x.lower
  unfold rise at f g
  unfold potential
  linear_combination f + g

end OAI.NumberTheory.BSD.C14.Many
