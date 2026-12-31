module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Looking

/-!
# Repriced inverse criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

open Real (exp)

variable {f : Flint K} {a c : ℝ}

lemma Flint.flipMark (f : Flint K) (x y) : f.flip.mark y x = f.mark x y :=
  seam_turn _ _ _

lemma Flint.in_back (f : Flint K) (x y) : {f.flip.mark y x} ⊆ ({f.mark x y} : Set (Paint K)) :=
  by rw [f.flipMark]

def Flint.spin (f : Flint K) (c) := exp f.h * c * 2

section
omit [GalCompact K] [MeasurableSpace K] [BorelSpace K]
lemma Hop.pos (h : Hop f a c) : 0 < c := f.pos.trans h.high

lemma Hop.spin (h : Hop f a c) : a ≤ f.spin c := by
  have p := mul_pos (Real.exp_pos f.h) h.pos
  unfold Flint.spin
  have q := h.lt.trans_le (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr f.sash.lo_hi) h.pos.le)
  linarith

lemma Hop.back (h : Hop f a c) : Hop f.flip c (f.spin c) := by
  have p := mul_pos (Real.exp_pos f.h) h.pos
  unfold Flint.spin
  refine ⟨h.pos.le,?_,?_⟩
  · exact (mul_lt_mul_of_pos_left h.high (Real.exp_pos _)).trans (by linarith)
  · show c < exp (-f.h) * _
    rw [Real.exp_neg,lt_inv_mul_iff₀ (Real.exp_pos _)]
    linarith

end
variable (D : Day K E) (S : Finset (Place ℚ))

abbrev Day.rot (f : Flint K) (x y) (a c v) :
    ((D.bulb y a).F 1).Op ((D.bulb x c).F 1) {f.mark x y} (toll K S x v) :=
  (D.staff.move x y f.e c 0 a 0 (toll K S x v)).op 1

structure Gimbal (k r : ℝ) : Prop where
  big : 1 ≤ k
  bound : k ≤ r
  float (f : Flint K) {x y} (n : x ≠ y) (z) {a} (p : 0 ≤ a) (t) (v) (nv : 0 ≤ v) :
    ((D.bulb z a).F 1).Floating {f.mark x y} (toll K S t v)
  reset (y) {a c} (p : 0 ≤ a) (l : a ≤ c) {v} (pay : k*c ≤ v) :
    ∃ g : ((D.bulb y c).F 1).Op ((D.bulb y a).F 1) ∅ (toll K S y v),
      Round ((D.staff.raise y a 0 c 0).op 1) g
  via (f : Flint K) {a c b} (h : Hop f a c) (h' : Hop f.flip c b)
      (ab : a ≤ b) {x y} (n : x ≠ y) {v w} (l : k*f.b ≤ v) (m : k*f.flip.b ≤ w) :
    (((D.rot S f.flip y x c b w).cut (f.in_back x y)).comp (D.rot S f x y a c v)).Matches
      (((D.staff.raise y a 0 b 0).op 1).cut (Set.empty_subset _))
  grant (f : Flint K) {a c} (h : Hop f a c) {x y} (n : x ≠ y) :
    ((D.bulb y a).F 1).Grants {f.mark x y} (toll K S x (r*c) - toll K S y (k*f.spin c * 2))
  sandwich (y J) :
    ((D.dim y J).op 1).putL ((D.lamp y J).op 1) = Fabric.Op.id _ _ ∧
    ((D.lamp y J).op 1).putL ((D.dim y J).op 1) = Fabric.Op.id _ _

variable {D S} {k r : ℝ}

lemma Firm.cast {R P : Type} [Ring R] [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    {A B : Fabric R P} {J J' : Set P} {d} {g : A.Op B J d} (u : Firm g) (eq : J = J') :
    Firm (g.cut eq.subset) := by
  subst J'
  simpa

namespace Gimbal

variable (i : Gimbal D S k r) {x y : ℕ} {v : ℝ}
include i

lemma pos : 0 < k := zero_lt_one.trans_le i.big

lemma fee (l : k*f.b ≤ v) : 0 ≤ v := (mul_pos i.pos f.pos).le.trans l

lemma back (h : Hop f a c) : k*f.flip.b ≤ k*f.spin c :=
  mul_le_mul_of_nonneg_left h.back.high.le i.pos.le

lemma plan (h : Hop f a c) (n : x ≠ y) (l : k*f.b ≤ v) :
    Firm (D.rot S f x y a c v) ∧
    (Firm (D.rot S f.flip y x c (f.spin c) (k*f.spin c)) →
      ∃ g : ((D.bulb x c).F 1).Op ((D.bulb y a).F 1) {f.mark x y} (toll K S x (r*c)),
        Round (D.rot S f x y a c v) g) := by
  let w := k*f.spin c
  let s := Set.empty_subset ({f.mark x y} : Set (Paint K))
  obtain ⟨t,there,here⟩ := i.reset y h.source h.spin (v:=w) le_rfl
  have nw : 0 ≤ w := i.fee (i.back h)
  have wg : 0 ≤ toll K S y w := toll_nn y nw
  have p := i.float f n y h.source y w nw
  have p' := i.float f n x h.pos.le y w nw
  have b := (i.float f n y h.source x v (i.fee l)).add (p.add p)
  have ret := (there.cut s).after (i.via f h h.back h.spin n l (i.back h)) (by simpa)
  refine ⟨ret.firm (add_nonneg (toll_nn x (i.fee l)) (add_nonneg wg wg)) b, fun firm => ?_⟩
  have tfirm : Firm (t.cut s) := (here.cut s).firm (by simpa only [add_zero]) (by
    simp only [add_zero]
    exact i.float f n y h.back.pos.le y w nw)
  have r2 := ret.symm (tfirm.comp (firm.cast (by rw [f.flipMark])))
  refine (Round.mk ret r2).reprice b
    ((p'.add p').add (i.float f n x h.pos.le x v (i.fee l))) ?_
  rw [toll_add]
  simpa only [mul_two] using i.grant f h n

lemma mirror : Mirror D S k r where
  big := i.big
  reserve := i.pos.trans_le i.bound
  move _ _ _ h _ _ n _ l := (i.plan h n l).2 (i.plan h.back n.symm (i.back h)).1
  raise y _ p := by
    obtain ⟨g,q⟩ := i.reset y le_rfl p.le (mul_le_mul_of_nonneg_right i.bound p.le)
    exact ⟨_,q.forward⟩
  sandwich := i.sandwich

end Gimbal

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
