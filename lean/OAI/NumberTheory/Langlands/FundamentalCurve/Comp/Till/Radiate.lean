module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Accent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-! Payoff on a long interval. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Audit
open scoped Ac

variable {B : Base} [Venue B] {A D : B.R.Bundle}

namespace Till
variable (t : Till A)

lemma toll_bound (s : Span B) (x) (U : s.cuts A) :
    rk (U ⊓ s.sp A x) - rk (U ⊓ s.sp A (t.next x)) ≤ t.loss s x +
      gap ((s.red.map t.f).push (U ⊓ s.sp A x)) (s.sp t.D t.y) := by
  rw [B.R.gap_gc,gap,inf_assoc]
  let z := s.sp A x ⊓ t.toll s
  let v := s.sp A (t.next x)
  change _ - rk (U ⊓ v) ≤ (rk z-rk v) + (_-rk (U ⊓ z))
  have l : v ≤ z := t.next_le s x
  linarith only [rk_sup_add_rk_inf U z,rk_sup_add_rk_inf U v,rk_mono (sup_le_sup (le_refl U) l)]

lemma radiate (s : Span B) (x) (U : s.cuts A) {c} (p : s.Fits c) (H)
    (l : t.y ≤ H)
    (mark : (s.red.map t.f).push U ≤ s.sp t.D H)
    (off : (s.ender c t.D).push ((s.red.map t.f).push U) ≤ (s.after c).sp t.D t.y) :

    let r := s.thru c
    t.Charged x s.r
      (rk (U ⊓ s.sp A x) - rk (U ⊓ s.sp A (t.next x)) +
       gap (r.sp t.D (t.out x)) (r.sp t.D H) -
       (c-s.a)*(rk (t.out x)-rk t.y)) := by
  intro r
  let X := (s.red.map t.f).push (U ⊓ s.sp A x)
  let Y := s.sp t.D t.y
  let Z := X ⊔ Y
  let g := s.ender c t.D
  have end_eq : g.push Z = g.push Y := by
    have a : g.push X ≤ g.push Y := by
      rw [s.ending p]
      exact (g.push_mono (Mor.push_mono _ inf_le_left)).trans off
    rw [Mor.push_sup,sup_eq_right.mpr a]
  have weight (x : s.cuts t.D) : rk (g.push x) = rk x - rk (x ⊓ g.ker) :=
    B.R.deg_push ..
  have eq := congrArg rk end_eq
  rw [weight,weight,←s.strip p t.D t.y,s.strip_size p] at eq
  have in_out : Z ≤ s.sp t.D (t.out x) :=
    sup_le ((Mor.push_mono _ inf_le_right).trans (s.move le_sup_left)) (s.mono _ le_sup_right)
  have in_mark : Z ≤ s.sp t.D H :=
    sup_le ((Mor.push_mono _ inf_le_left).trans mark) (s.mono _ l)
  have rank : rk (Z ⊓ g.ker) ≤ rk (r.sp t.D (t.out x) ⊓ r.sp t.D H) := by
    let i := s.inc c t.D
    have m : i.Monic := s.place.slide_prefix_monic p.1 p.2 _

    have a (v : r.cuts t.D) : rk (i.push v) = rk v := B.R.deg_push_of_monic m _
    rw [←a,m.push_inf]
    change _ ≤ rk (s.chunk t.D c _ ⊓ s.chunk t.D c _)
    rw [s.strip p,s.strip p]
    exact rk_mono (le_inf (inf_le_inf in_out le_rfl) (inf_le_inf in_mark le_rfl))
  have mass : rk (r.sp t.D (t.out x)) = (c-s.a) * rk (t.out x) := by
    rw [r.size,Span.time,width,max_eq_left (sub_nonneg.mpr p.1)]
  refine ⟨s,rfl,?_⟩
  have b := t.toll_bound s x U
  rw [gap_eq] at b
  change _ ≤ _ + (rk Z-rk Y) at b
  rw [gap,mass]
  linarith only [rank,b,eq]

omit [Venue B] in
lemma rk_out (x) : rk (t.out x)-rk t.y = rk x-rk (t.next x) := by
  rw [←gap_eq,t.g.gap_gc,gap]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Till
