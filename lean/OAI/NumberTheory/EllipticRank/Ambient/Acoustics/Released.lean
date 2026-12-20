module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Timbre

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate DeskTheory Real NumberField

/-- Insets cover listing slack and mask tolerance. -/
structure Scenery.Curtained (z : Scenery) : Prop where
  height : z.kit.surcharge ≤ z.N
  fold : z.tix + (z.N : ℝ)^10 ≤ z.n * z.fold
  trim : z.tix + z.dial.s^5 ≤ z.trim

lemma Scenery.fold_pos (z : Scenery) : 0 < z.fold := by
  have : 0 < (z.N : ℝ) := lt_of_lt_of_le (by norm_num) z.dial.N_large
  unfold fold; positivity

namespace Flyer
variable {z : Scenery} (f : Flyer z) {r : Shard}

abbrev letter (b : (z.Duo r).Label) (v : z.Seat r) : z.Letter :=
  (fun j => z.album b (.inl j) v, z.album b (.inr 0) v)

lemma letter_eq (b : (z.Duo r).Label) (v : z.Seat r) :
    letter b v = z.read (z.stage.lineLift r v.1 v.2 b) := by
  simp only [letter,Scenery.album_eq]; rfl

/-- Album certified for release; this includes tags for all seats
with a common denominator. -/
structure Released (p : z.Demo r) : Prop where
  tone : z.theater.Tone r _ p
  span a u : z.Range (z.n * (f.span a - z.fold)) (z.album (p.signal u) a)
  tag : ∃ d, Usher.Coherent f.A d ∧
    ∀ h v σ i, p.desk.2.Tagged (Frost.entry z.n (z.core f.s h) σ)
      (fun u => Usher.form f.A d σ (letter (p.signal u) v) i)

variable {f}

lemma release (covers : z.Curtained) {k : z.Item}
    (h : f.Print k.sku z.tix) {p : z.Demo r} (t : z.theater.Tuned r k p) :
    f.Released p := by
  refine ⟨t.1,?_,?_⟩
  · intro a u v i
    rw [z.album_coord]
    refine ((t.2 v.1 v.2).1 u (z.walk a i)).trans (exp_le_exp.mpr ?_)
    change k.sku.width _ + (z.N : ℝ)^10 ≤ _
    apply (add_le_add_left (h.width _) _).trans
    rw [widths_walk,Scenery.raw]
    linarith only [covers.fold]
  · obtain ⟨d,b,c,l,r',m⟩ := h.tag
    refine ⟨d,c,?_⟩
    intro s v σ i
    simp_rw [letter_eq]
    intro w F j hj
    apply (t.2 v.1 v.2).2 w _ (m σ i) F j
    constructor
    · change b.a * exp (z.dial.s ^ 5) < j.a
      apply lt_of_le_of_lt _ (show f.s.a * exp z.trim < j.a from hj.1)
      rw [← log_le_log_iff (mul_pos b.pos (exp_pos _)) (mul_pos f.s.pos (exp_pos _)),
        log_mul b.pos.ne' (exp_pos _).ne',log_mul f.s.pos.ne' (exp_pos _).ne',log_exp,log_exp]
      linarith only [l,covers.trim]
    · apply lt_of_lt_of_le (show j.b < f.s.b / exp z.trim from hj.2)
      change _ ≤ b.b
      rw [← log_le_log_iff (div_pos f.s.pos' (exp_pos _)) b.pos',
        log_div f.s.pos'.ne' (exp_pos _).ne',log_exp]
      have n : 0 ≤ z.dial.s^5 := pow_nonneg z.dial.s_pos.le _
      linarith only [r',covers.trim,n]

variable (f)

/-- Color residual of an album. -/
def flicker (b : (z.Duo r).Label) : z.Chord r :=
  z.sing (z.album b (.inr 0)) -
  ∑ j, z.play (f.A j) (z.sing (z.album b (.inl j)))

lemma flicker_value {d} (h : Usher.Coherent f.A d) (b : (z.Duo r).Label) (v σ i) :
    (Usher.form f.A d σ (letter b v) i : z.K) = d * f.flicker b v σ i := by
  rw [Usher.form_value _ h]
  simp only [flicker,Pi.sub_apply,Finset.sum_apply]
  rfl

variable {f} {p : z.Demo r}

lemma Released.zero (h : f.Released p) {a} (s : f.span a = 0) (u) :
    z.album (p.signal u) a = 0 := by
  apply (h.span a u).zero
  rw [s]
  exact mul_neg_of_pos_of_neg z.stage.n_pos (sub_neg.mpr z.fold_pos)

lemma Released.flicker [PrismAPI] (h : f.Released p) :
    (z.shade f.s).check p.desk.2 (fun u => f.flicker (p.signal u)) := by
  intro v k σ i
  obtain ⟨d,c,t⟩ := h.tag
  exact ⟨d,_,⟨c.1,fun _ => f.flicker_value c _ _ _ _⟩,t k.down v σ i⟩

end Flyer

end OAI.NumberTheory.EllipticRank.Casting
