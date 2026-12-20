module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Chord

/-!
# Mesh approximation of the chord

A quantitative WBT mesh interpolation proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

namespace Mesh

variable {X : Type*} [WBT X]

/-- Grade at strike u. -/
abbrev step (a b : X) (u : ℝ) : X :=
  a ⊓ shift b (-u)

/-- Interpolant term at strike u. -/
abbrev term (a b : X) (t u : ℝ) : X :=
  shift (step a b u) (t*u)

lemma term_le (a b : X) (t : I) (u : ℝ) :
    term a b t u ≤ chord a b t := by
  have h0 : shift (step a b u) 0 ≤ a := by rw [shift_zero]; exact inf_le_left
  have h1 : shift (step a b u) u ≤ b :=
    (shift_mono u inf_le_right).trans (by simp [shift_shift])
  have h := chord_mono h0 h1 t
  rwa [chord_shift, chord_same, mul_zero, zero_add] at h

lemma secant (a b : X) (u r : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    len (step a b (u-t*r)) + t * len (step a b (u+r)) ≤
      (1+t) * len (step a b u) := by
  let s : I := ⟨t/(1+t), div_nonneg ht (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩
  have h : chord (step a b (u-t*r)) (step a b (u+r)) s ≤ step a b u := by
    apply le_inf
    · exact (chord_mono inf_le_left inf_le_left s).trans (chord_same ..).le
    · refine (chord_mono inf_le_right inf_le_right s).trans ?_
      rw [chord_shift, chord_same]
      apply monotone_shift
      dsimp [s]
      exact le_of_eq (by field_simp; ring)
  have g := len_mono h
  rw [len_chord] at g
  dsimp [s] at g
  field_simp at g
  linarith

lemma gain (hX : Axis.rate X = 1) (a b : X) (u r : ℝ) (t : ℝ) (ht : 0 ≤ t)
    (x : X) (hx : x ≤ shift a (t*(u-r))) :
    len x + t * (r + len (step a b (u+r)) - len (step a b u)) ≤
      len (x ⊔ term a b t u) := by
  have h : x ⊓ term a b t u ≤ shift (step a b (u-t*r)) (t*(u-r)) := by
    rw [step, shift_inf, shift_shift]
    refine le_inf (inf_le_left.trans hx) (inf_le_right.trans ?_)
    rw [term, step, shift_inf, shift_shift]
    exact inf_le_right.trans (monotone_shift _ (le_of_eq (by ring)))
  have v := len_val x (term a b t u)
  rw [show len (term a b t u) = _ from len_shift .., hX] at v
  have l := len_mono h
  rw [len_shift, hX] at l
  linarith only [v, l, secant a b u r t ht]

def strike (r : ℝ) (n : ℕ) : ℝ := -20 + n * r

lemma strike_zero (r : ℝ) : strike r 0 = -20 := by simp [strike]
lemma strike_succ (r : ℝ) (n : ℕ) : strike r (n+1) = strike r n + r := by
  simp [strike];ring
lemma strike_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (strike r) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hr)

/-- Mesh interpolant. -/
def join (a b : X) (r t : ℝ) : ℕ → X
  | 0 => term a b t (strike r 0)
  | n+1 => join a b r t n ⊔ term a b t (strike r (n+1))

lemma join_le {a b : X} {r t : ℝ} {n : ℕ} {z : X} :
    join a b r t n ≤ z ↔ ∀ m ≤ n, term a b t (strike r m) ≤ z := by
  induction n with
  | zero => simp [join]
  | succ n ih =>
    rw [join, sup_le_iff, ih]
    refine ⟨fun h m hm => ?_, fun h => ⟨fun m hm => h m (by omega), h _ le_rfl⟩⟩
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact h.2
    · exact h.1 m (by omega)

variable {a b : X} {r : ℝ} (hX : Axis.rate X = 1)
    (hab : a ≤ shift b 20) (hba : shift b (-20) ≤ a) (hr : 0 ≤ r)

include hab in
lemma first (t : ℝ) :
    term a b t (strike r 0) = shift a (t * (-20)) := by
  rw [strike_zero, term, step, neg_neg, inf_eq_left.mpr hab]

include hX hab hr

lemma len_join (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (1-t)*len a + t * (strike r n + len (step a b (strike r n+r))) ≤
      len (join a b r t n) := by
  induction n with
  | zero =>
    rw [join, first hab, len_shift, hX, strike_zero]
    have h : step a b (-20+r) ≤ a := inf_le_left
    linarith only [mul_le_mul_of_nonneg_left (len_mono h) ht]
  | succ n ih =>
    rw [join, strike_succ]
    refine le_trans ?_ (gain hX a b (strike r n+r) r t ht _ ?_)
    · linarith only [ih]
    · rw [add_sub_cancel_right, join_le]
      intro m hm
      exact (shift_mono _ inf_le_left).trans
        (monotone_shift _ (mul_le_mul_of_nonneg_left (strike_mono hr hm) ht))

include hba

lemma close (t : I) (n : ℕ) (hn : strike r n = 20) :
    dist (join a b r t n) (chord a b t) ≤ t * Real.sqrt (40*r) := by
  have ht := t.prop.1
  have l : len (chord a b t) - len (join a b r t n) ≤ t*r := by
    have h : shift b (-(20+r)) ≤ a := (monotone_shift b (by linarith)).trans hba
    have k := len_join hX hab hr t ht n
    rw [hn, step, inf_eq_right.mpr h, len_shift, hX] at k
    rw [len_chord]
    linarith only [k]
  apply le_of_sq_le_sq _ (mul_nonneg ht (Real.sqrt_nonneg _))
  have jm : join a b r t n ≤ chord a b t :=
    join_le.mpr (fun _ _ => term_le ..)
  have bound : chord a b t ≤ shift (join a b r t n) (t*40) := by
    have low := join_le.mp (show join a b r t n ≤ _ from le_rfl) 0 (by omega)
    refine le_trans ?_ (shift_mono (t*40) low)
    dsimp
    rw [first hab, shift_shift]
    have h0 : a ≤ shift a 0 := by simp
    have h1 : b ≤ shift a 20 := le_trans (by norm_num [shift_shift]) (shift_mono 20 hba)
    exact (chord_mono h0 h1 t).trans (by
      rw [chord_shift, chord_same]; exact monotone_shift _ (by linarith))
  exact (dist_sq_le_of_le jm bound).trans
    ((mul_le_mul_of_nonneg_left l (by positivity)).trans
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact le_of_eq (by ring)))

end Mesh

/-- Fine mesh for tolerance. -/
structure Gauge (p : ℕ) where
  n : ℕ
  r : ℝ
  nonneg : 0 ≤ r
  small : Real.sqrt (40*r) ≤ eps p / 200
  full : Mesh.strike r n = 20

lemma gauge_exists (p) : Nonempty (Gauge p) := by
  have he : 0 < eps p := by unfold eps; positivity
  obtain ⟨n, h⟩ := exists_nat_gt (1600 / (eps p / 200)^2)
  have hn : 0 < (n : ℝ) := lt_trans (by positivity) h
  refine ⟨n, 40/n, by positivity, ?_, ?_⟩
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, (div_le_iff₀ hn)]
    linarith only [(div_lt_iff₀ (by positivity)).mp h]
  · unfold Mesh.strike
    field_simp; ring

namespace Gauge

variable {p : ℕ} (G : Gauge p)

abbrev Nodes := Fin (G.n + 1)
abbrev u (a : G.Nodes) := Mesh.strike G.r a

lemma limits (a : G.Nodes) : -20 ≤ G.u a ∧ G.u a ≤ 20 :=
  ⟨(Mesh.strike_zero _).symm.le.trans (Mesh.strike_mono G.nonneg (Nat.zero_le _)),
    (Mesh.strike_mono G.nonneg (Nat.le_of_lt_succ a.isLt)).trans G.full.le⟩

end Gauge

namespace Segment

variable {H : Hall} {q : Request} (s : Segment H q) (G : Gauge q.p)
local notation "dQ" => fins q.D

abbrev interpolant (t : ℝ) := Mesh.join s.a s.b G.r t G.n

lemma interpolant_le {t : ℝ} {z} :
    s.interpolant G t ≤ z ↔ ∀ a, Mesh.term s.a s.b t (G.u a) ≤ z := by
  rw [interpolant, Mesh.join_le]
  exact ⟨fun h a => h a (Nat.le_of_lt_succ a.isLt), fun h n hn => h ⟨n, Nat.lt_succ_of_le hn⟩⟩

lemma interpolant_meets (t : I) (ht : 0 < (t : ℝ)) :
    Meets q (fun k _ g => H.dp (fins k) dQ _ g (s.interpolant G t) / Real.sqrt 2 / t) := by
  have d : dist (s.interpolant G t) (chord s.a s.b t) ≤ t * (eps q.p/200) :=
    (Mesh.close (H.rate_one _) s.close.1 s.close.2 G.nonneg t G.n G.full).trans
      (mul_le_mul_of_nonneg_left G.small ht.le)
  constructor
  · intro j
    have h := H.dp_sub_le (fins (q.tests j).k) (q.tests j).g
      (d := dQ) (s.interpolant G t) (chord s.a s.b t)
    apply (div_le_iff₀ ht).mpr
    refine le_trans (div_le_self dist_nonneg (by norm_num)) ?_
    have e : 0 ≤ eps q.p * t := by unfold eps; positivity
    linarith only [d, h, s.upper t j, e]
  · rw [le_div_iff₀ ht, le_div_iff₀ (by positivity)]
    have h := H.dp_sub_le dQ (transpose q.D) (d := dQ)
      (chord s.a s.b t) (s.interpolant G t)
    rw [dist_comm] at h
    have e : eps q.p ≤ 1 := by
      unfold eps
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
    have r : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [ht, d, h, s.lower t, mul_le_mul_of_nonneg_right e ht.le,
      mul_le_mul_of_nonneg_right r ht.le]

end Segment
end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
