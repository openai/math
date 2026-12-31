module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Strand
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mix

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize

/-! Slot splitting and amplification. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {κ : Type} [Fintype κ]

section
variable {C : Ac} [Abel C] {X X' : κ → C} {Y Y' : C}

lemma mix_top {f : ∀ i, Mor (X i) Y}
    (h : ∀ Z, (∀ i, (f i).range ≤ Z) → ⊤ ≤ Z) :
    mix f (fun _ => ⊤) = ⊤ :=
  top_unique (h _ fun i => by rw [←Mor.push_top]; exact le_mix f (fun _ => ⊤) i)

lemma Plumb.subsystem [Ranked (Sb Y)] [Ranked (Sb Y')]
    [∀ i, Ranked (Sb (X i))] [∀ i, Ranked (Sb (X' i))]
    {f : ∀ i, Mor (X i) Y} (h : Plumb f)
    {g : ∀ i, Mor (X' i) Y'}
    (l : Mor Y' Y) (r : ∀ i, Mor (X' i) (X i))
    (sq : ∀ i, g i ≫ₐ l = r i ≫ₐ f i)
    (left : ∀ Z, rk (l.push Z) = rk Z)
    (right : ∀ i Z, rk ((r i).push Z) = rk Z) : Plumb g where
  size U := by
    have e : l.push (mix g U) = mix f (fun i => (r i).push (U i)) := by
      simp only [←mix_seq,mix,← Mor.seq_push,sq]
    rw [←left,e,h.size]
    exact Finset.sum_congr rfl fun i _ => right ..

end

namespace Cable
variable {B : Base} [Venue B] {L : ℝ}

structure Staff (t : Cable B L) (I : Box L) (K : κ → Box L) : Prop where
  sub i : K i ≤ I
  mass : t.mass I = ∑ i, t.mass (K i)
  plumb {w} : 0 ≤ w → Plumb (fun i => t.resG I (K i) w)
  split (s : Span B) {w} : s.r ∈ t.split → s.a ≤ s.b → 0 ≤ w →
    Plumb (fun i => s.red.map (t.res I (K i) w))

namespace Staff
variable {t : Cable B L} {I : Box L} {K : κ → Box L} {w : ℝ}

omit [Venue B] in
lemma price (z : 0 ≤ w) (mass : t.mass I = ∑ i, t.mass (K i)) :
    (t.S I w).rank = ∑ i, (t.S (K i) w).rank := by
  simp only [t.law.rank _ z,mass,Finset.mul_sum]

omit [Venue B] in
lemma full (h : Staff t I K) (z : 0 ≤ w) :
    mix (fun i => t.resG I (K i) w) (fun _ => ⊤) = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [(h.plumb z).size]; simp only [Sb.rk_top]; exact (price z h.mass).le)

lemma all (h : Staff t I K) (s : Span B) (p : s.r ∈ t.split) (ab : s.a ≤ s.b) (z : 0 ≤ w) :
    mix (fun i => s.red.map (t.res I (K i) w)) (fun _ => ⊤) = ⊤ := by
  have eq (A) : rk (⊤ : s.cuts A) = s.time*A.rank := by rw [←s.top A,s.size,Sb.rk_top]; rfl

  apply eq_of_le_of_rk_ge le_top
  rw [(h.split s p ab z).size,eq (t.S I w),price z h.mass,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => (eq _).ge

lemma amp (h : Staff t I K) {E} (e : Toric.Alive E) : Staff (t.amp e) I K where
  sub := h.sub
  mass := h.mass
  plumb {w} z := by
    apply plumb_gmix _ _ (price (t:=t.amp e) (I:=I) (K:=K) z h.mass)
    change mix (fun i => (t.amp e).resG I (K i) w) _ = _
    have q := congrArg (ambL (t.S I w) E) (h.full z)
    rw [map_top,mix,map_finset_sup] at q
    refine Eq.trans ?_ q
    refine Finset.sup_congr rfl fun i _ => ?_
    dsimp only [Function.comp_apply]
    rw [amp_resG,Mor.push_top,Mor.range_tensor,Mor.range_aid,ambL_eq,Mor.push_top]
  split s {w} p ab z := by
    apply plumb_smix _ _ _ (price (t:=t.amp e) (I:=I) (K:=K) z h.mass)
    have q := congrArg (s.place.lftHom s.a s.b (t.S I w) E) (h.all s p ab z)
    rw [map_top,mix,map_finset_sup] at q
    refine Eq.trans ?_ q
    refine Finset.sup_congr rfl fun i _ => ?_
    have a := s.place.map_lft s.a s.b (t.S (K i) w) E (t.S I w) E (t.res _ _ _) (.refl _) ⊤
    rw [Place.lft_top] at a
    exact a

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Staff
