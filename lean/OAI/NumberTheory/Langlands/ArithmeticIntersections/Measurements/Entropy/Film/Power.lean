module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Resolution
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.TestBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Window
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Powered signal's level

Contributions on positive spots always draw inputs at positive spots (centrality).
Under a common lower bound on input levels, cross terms for a sum group into multiples of
the powering prime, gaining at least one level.

Exactness: read off input levels by looking at *one dilated spot*. Split the input into the
corresponding spot shard and the regions below and above it. By grading the two outer pieces
contribute nothing on their own. On the spot shard, all frequencies are equal, so the kernel
is ordinary powering; it suffices now to use reducedness on layers (`Test.root`).
This avoids summing over cyclic orbits of tuples of internal shards.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

namespace Power
open Kaleid Kaleid.Air

section
variable {E : Tube}

def Near (d : Spot E) (p : ℕ) (ε : ℝ) (T : Tape E) (n : ℕ) (x : Air E) : Prop :=
  Rises E x ∧ ∀ (f : ℝ) s, |f-1/p| ≤ ε → d.ShardAt f s → pick E s x ∈ T.grade n

variable {d : Spot E} {p : ℕ} {ε : ℝ} {T : Tape E} {n : ℕ} {x : Air E}

lemma near (r : Rises E x) (h : T.At n x) (hε : ε < 1/p) : Near d p ε T n x :=
  ⟨r,fun f _ hf hs => h (hs.spot (by linarith [(abs_le.mp hf).1]))⟩

structure Acts (d : Spot E) (p : ℕ) (ε : ℝ) (H : Air E → Air E) : Prop where
  diag {x : Air E} : d.Pure (1/p) x → x ∈ sector → d.op (H x) = d.op (x^p)
  order {T : Tape E} {n : ℕ} {x : Air E} : Near d p ε T n x → d.op (H x) ∈ T.grade (p*n)

  cross {T : Tape E} {n : ℕ} {x y : Air E} : Near d p ε T n x → Near d p ε T n y →
    (p : Air E) ∈ T.grade 1 →
    d.op (H (x+y)) - (d.op (H x) + d.op (H y)) ∈ T.grade (p*n+1)
  flow {v a x} : v = E.v ∨ v = -E.v → Flow v a x → Flow v (p • a) (H x)

private lemma bin {F : Tri E} (h : Central₂ d F ε) {y}
    (hx : Near d 2 ε T n x) (hy : Near d 2 ε T n y) :
    d.op (F x y 1) ∈ T.grade (2*n) := by
  rw [two_mul]
  apply d.check_tri F hx.1 hy.1 Under.one
  intro f g k s t u hs ht hu eq ne
  obtain ⟨hf,hg,-⟩ := h.loc (hs.pure _) (ht.pure _) (hu.pure _) eq ne
  exact Tape.gate (F.grade T
    (hx.2 f _ (by simpa using hf) hs) (hy.2 g _ (by simpa using hg) ht) (T.init _)) _ _

lemma acts_bin {F : Tri E} (h : Central₂ d F ε) :
    Acts d 2 ε (fun x => F x x 1) where
  diag hx mem := h.diag (by simpa using hx) mem
  flow ax hx := by simpa [two_smul] using F.flow ax hx hx Flow.one
  order hx := bin h hx hx
  cross := by
    intro T n x y hx hy hp
    have e : d.op (F (x+y) (x+y) 1) - (d.op (F x x 1) + d.op (F y y 1))
        = d.op (F x y 1) * (2 : ℕ) := by
      simp only [Tri.add1, Tri.add2, h.flip y x, map_add, Nat.cast_ofNat]; ring
    rw [e]
    exact Tape.mul (bin h hx hy) hp


private lemma tern {F : Tri E} (h : Central₃ d F ε) {y z}
    (hx : Near d 3 ε T n x) (hy : Near d 3 ε T n y) (hz : Near d 3 ε T n z) :
    d.op (F x y z) ∈ T.grade (3*n) := by
  rw [show 3*n=n+n+n by ring]
  apply d.check_tri F hx.1 hy.1 hz.1
  intro f g k s t u hs ht hu eq h'
  obtain ⟨hf,hg,hk⟩ := h.loc (hs.pure _) (ht.pure _) (hu.pure _) eq h'
  exact Tape.gate (F.grade T (hx.2 f _ (by simpa using hf) hs)
    (hy.2 g _ (by simpa using hg) ht) (hz.2 k _ (by simpa using hk) hu)) _ _

lemma acts_tern {F : Tri E} (h : Central₃ d F ε) :
    Acts d 3 ε (fun x => F x x x) where
  diag hx mem := h.diag (by simpa using hx) mem
  flow ax hx := by rw [show (3:ℕ)=2+1 by rfl,add_smul,one_smul,two_smul]; exact F.flow ax hx hx hx
  order hx := tern h hx hx hx
  cross := by
    intro T n x y hx hy hp
    have e : d.op (F (x+y) (x+y) (x+y)) - (d.op (F x x x) + d.op (F y y y))
        = (d.op (F x x y) + d.op (F y y x)) * (3 : ℕ) := by
      simp only [Tri.add1, Tri.add2, Tri.add3, map_add, Nat.cast_ofNat,
        h.cycle x y x, h.cycle y x x, h.cycle y x y, h.cycle x y y]
      ring
    rw [e]
    exact Tape.mul (add_mem (tern h hx hx hy) (tern h hy hy hx)) hp

end

variable {O : Type} [CommRing O] {P : Params O} {Ω : Type}

def last (P : Params O) (x : Ω → O) := if P.p = 2 then 1 else x

structure Action (t : Test P Ω) (ε : ℝ) (x y : Ω → O) : Prop where
  sector : t.Good x
  spot (d : Spot t.tube) : ∃ H, Acts d P.p ε H ∧ d.op (t.ev y) = d.op (H (t.ev x))

variable {t : Test P Ω} {x y : Ω → O} {ε : ℝ}

lemma action {K : Lens} (hc : IsCenter P K ε) (hx : t.Good x)
    (hy : Displays t K x x (last P x) y) : Action t ε x y where
  sector := hx
  spot d := by
    obtain ⟨N,hN⟩ := (hy d).exists
    rcases P.two_three with hp|hp
    · have hF := (hc t.tube d N).1 hp
      rw [hp]
      rw [last, ite_eq_left hp, map_one] at hN
      exact ⟨_, acts_bin hF,hN⟩
    · rw [hp]
      rw [last, ite_eq_right (by omega)] at hN
      exact ⟨_, acts_tern ((hc t.tube d N).2 hp),hN⟩

lemma Action.tagged {a b a' b' : ℝ} {n : ℕ}
    (h : Action t ε x y) (hx : t.Tagged a b n x) (hε : ε < 1/P.p)
    (sub : ∀ f v : ℝ, |f-1/P.p| ≤ ε → a' < v → v < b' → a < f*v ∧ f*v < b) :
    t.Tagged a' b' (P.p*n) y := by
  intro d l r
  obtain ⟨H,act,eq⟩ := h.spot d
  rw [eq]
  refine act.order ⟨t.rises _,?_⟩
  intro f s hf hs
  obtain ⟨hl,hr⟩ := sub _ _ hf l r
  exact hx (hs.spot (by linarith [(abs_le.mp hf).1])) hl hr

lemma Action.level (h : Action t ε x y) (hε : ε < 1/P.p)
    {n} (hx : t.level.At n (t.ev x)) : t.level.At (P.p*n) (t.ev y) := by
  intro d
  obtain ⟨H,act,eq⟩ := h.spot d
  rw [eq]
  exact act.order (near (t.rises _) hx hε)

lemma Action.reflect (h : Action t ε x y) (hε : ε < 1/P.p)
    {n} (hx : t.level.At n (t.ev x))
    (hy : t.level.At (P.p*n+1) (t.ev y)) : t.level.At (n+1) (t.ev x) := by
  intro s
  obtain ⟨w,e⟩ := s.enclose (t.ev x)
  rw [← e]
  refine Tape.gate (t.root n (hx w.spot) ?_) _ _

  have hp : 0 < P.p := by rcases P.two_three with h|h <;> omega
  let d := (w.dilate hp).spot
  obtain ⟨H,act,eq⟩ := h.spot d

  let z := t.ev x
  have pure : d.Pure (1/P.p) (w.mid z) := by
    refine ⟨by positivity, ?_⟩
    have : 1/(P.p:ℝ)*d.val = w.val := by
      rw [show d.val = (P.p:ℝ)*w.val from rfl, one_div, inv_mul_cancel_left₀]
      exact_mod_cast hp.ne'
    rw [this]
    exact w.spot.land _
  have hd := act.diag pure ⟨Palm.cut h.sector.1 _,Palm.cut h.sector.2 _⟩
  have hpow : d.op _ = _ := w.kept_pow hp z
  rw [hpow] at hd
  change (w.mid z)^P.p ∈ _
  rw [← hd]

  have left : d.op (H (w.left z)) = 0 :=
    (w.dilate hp).kill_left (act.flow (.inl rfl) (w.left_flow _))
  have right : d.op (H (w.right z)) = 0 := by
    have a := act.flow (.inr rfl) (w.right_flow z)
    rw [smul_neg] at a
    exact (w.dilate hp).kill_right a

  have r : Rises _ z := t.rises _
  have mid : t.level.At n (w.mid z) := hx.cut _ _
  have low : t.level.At n (w.left z) := hx.cut _ _
  have high : t.level.At n (w.right z) := hx.cut _ _
  have mp := Tape.lower t.prime_level (show 1 ≤ _ from P.e_pos)
  have C := act.cross (near (r.cut _ _) mid hε) (near (r.cut _ _) high hε) mp
  have D := act.cross (near ((r.cut _ _).add (r.cut _ _)) (mid.add high) hε)
    (near (r.cut _ _) low hε) mp
  rw [right, add_zero] at C
  rw [w.sum, left, add_zero] at D
  have e : d.op (H z) ∈ t.level.grade (P.p*n+1) := eq ▸ hy d
  have := sub_mem (sub_mem e D) C
  simpa using this

/-- Combine powered signals using uniformizer powers as coefficients. -/
def digit (P : Params O) (i : ℕ) (x : Ω → O) := (fun _ : Ω => P.uu^i) * x

def join (P : Params O) (x : Fin P.p → Ω → O) := ∑ i, digit P i.val (x i)

lemma join_tag {z : Fin P.p → Ω → O} {a b : ℝ} {n : ℕ}
    (hz : ∀ i, t.Tagged a b n (z i)) :
    t.Tagged a b n (join P z) :=
  .sum fun i _ => (hz i).const_mul _

private lemma slide {n} (i : ℕ) :
    t.level.At (n+i) (t.ev (digit P i x)) ↔ t.level.At n (t.ev x) := by
  induction i with
  | zero =>
    have e : digit P 0 x = x := by ext; simp [digit]
    rw [e, add_zero]
  | succ i ih =>
    rw [← ih]
    have e : digit P (i+1) x = (fun _ : Ω => P.uu) * digit P i x := by
      ext; simp [digit, pow_succ', mul_assoc]
    rw [e, map_mul]
    unfold Tape.At
    refine forall_congr' fun d => ?_
    rw [t.op_scalar]
    exact t.uniformizer _ _

lemma unpack {x y : Fin P.p → Ω → O} (h : ∀ i, Action t ε (x i) (y i)) (hε : ε < 1/P.p)
    {n} (high : t.level.At (P.p*n) (t.ev (join P y))) (i : Fin P.p) :
    t.level.At n (t.ev (x i)) := by
  induction n generalizing i with
  | zero => exact fun _ => t.level.init _
  | succ n ih =>

    have prev := ih (high.lower (by rw [Nat.mul_succ]; omega))
    induction i using WellFoundedLT.induction with
    | ind i hi =>
      apply (h i).reflect hε (prev i)
      rw [← slide i.val]
      have lo := high.lower (show P.p*n+1 + i.val ≤ P.p*(n+1) by rw [Nat.mul_succ]; omega)
      intro d
      specialize lo d
      rw [join, map_sum, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at lo
      refine (AddSubgroup.add_mem_cancel_left _ ?_).mp lo
      apply sum_mem
      intro j hj
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hj|hj
      · exact Tape.lower ((slide _).mpr ((h j).level hε (hi j hj)) d) (by rw [Nat.mul_succ]; omega)
      · exact Tape.lower ((slide _).mpr ((h j).level hε (prev j)) d) (by omega)

end Power

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
