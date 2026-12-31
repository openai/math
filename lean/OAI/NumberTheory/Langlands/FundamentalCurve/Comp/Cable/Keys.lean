module

public import OAI.NumberTheory.Langlands.Etch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Attune
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-! A cell decomposition on each slot gives smooth levels. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric
variable [Venue B] {E D X : B.R.Bundle}

structure Keys (t : Cable B L) (ι : Type) extends Reed.Dye t.toReed ι where
  rules : toDye.Rules

variable {t} {ι : Type}
namespace Keys
variable (k : Keys t ι)

lemma sum [Fintype ι] : ∑ i, k.weight i = 1 := by
  have z : 0 < (t.S t.home 0).rank := by
    rw [t.law.rank _ le_rfl]
    exact mul_pos t.law.c_pos (t.mass_pos _)
  have b := (k.shade t.home 0).rk_iSup (fun _ => le_rfl)
  simp only [k.rules.share] at b
  apply mul_left_cancel₀ z.ne'
  rw [mul_one,Finset.mul_sum]
  rw [←b,(k.shade t.home 0).full,Sb.rk_top]; rfl

def finger (e : Alive E) (x : ι → E.Cut) : (t.amp e).Voice :=
  fun I w => etch (t.S I w) E (k.shade I w) x

structure Joined (E : B.R.Bundle) (x : ι → E.Cut) : Prop where
  free (i) : E.Clear (x i)
  ties {i j} : k.encounter i j → x i = x j

variable (e : Alive E) {x : ι → E.Cut}

lemma size [Fintype ι] (x : ι → E.Cut) (I) {w} (p : 0 ≤ w) :
    rk (k.finger e x I w) = t.mass I * (t.c * ∑ i, k.weight i * rk (x i)) := by
  refine (Etch.size _ _ _ _).trans ?_
  simp only [k.rules.share,t.law.rank I p]
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma amp_low (h : k.Joined E x) (i) :
    Thrifty (t.amp e).Wide (t.amp e).S
      (fun I w => (k.cell I w i).tensor (x i)) := by
  have r := rational_free (h.free i)
  have a : Audit.charge E (x i) = 0 := by
    rw [Audit.charge,h.free i,EReal.toReal_zero,neg_zero]
  intro w u l
  obtain ⟨c,b⟩ := k.rules.low i w u l
  refine ⟨c * rk (x i),fun I p q z => ?_⟩
  specialize b I p q z
  apply (bill_iff (b.rat.tensor r)).mpr
  rw [Quote.charge_tensor b.rat r,a,zero_mul,add_zero,←mul_assoc]
  exact mul_le_mul_of_nonneg_right b.bound (rk_nonneg _)

lemma bloom (h : k.Joined E x)
    {s : Span B} {I K} (p : s.r ∈ t.split) (big : 5 ≤ s.r.val) (c : Cross s.r 1 I K s.a s.b) (w) :
    ((t.amp e).cross s.r I K w s.a s.b).push
      (s.sp ((t.amp e).S K w) (k.finger e x K w)) ≤
      s.sp ((t.amp e).S I w) (k.finger e x I w) := by
  let v := s.place
  change (v.roll s.a s.b (t.S K w) (t.S I w) E _).push
      (v.canSpec.sp _ _ ((t.S K w).tensor E) (etch ..)) ≤
    v.canSpec.sp _ _ ((t.S I w).tensor E) (etch ..)
  rw [Etch.sp _ _ _ _ _ _ (k.rules.stays K w _ _ p big),Etch.sp _ _ _ _ _ _ (k.rules.stays I w _ _ p big),
      Mor.push_le_iff]
  apply iSup_le; intro i
  obtain ⟨j,u,y⟩ := k.rules.floats w i p big c
  rw [←Mor.push_le_iff]
  refine le_iSup_of_le j ?_
  rw [Specialization.sp_tensor,Specialization.sp_tensor,h.ties u]
  refine le_inf ((Mor.push_mono _ inf_le_left).trans ?_)
    ((Mor.push_mono _ inf_le_right).trans (v.push_roll_rgt ..))
  rw [Place.push_roll_lft]
  exact v.lft_mono _ _ _ _ y

variable [Fintype ι]

lemma rigid (x : ι → E.Cut) (I)
    {r u w} (m : r ∈ t.split) (p : 0 ≤ u) (l : u ≤ w) :
    (((t.amp e).slot I).gen r u w).push (k.finger e x I w) = k.finger e x I u := by
  apply eq_of_le_of_rk_ge
  · have eqn : ((t.amp e).slot I).gen r u w = (t.slot I).gen r u w ⊗ₐ aid _ :=
      t.toReed.amp_s ..
    rw [eqn]
    exact Etch.move _ _ _ _ _ _ _ _ _ _ (fun i => k.rules.motion I i m p l)
      (fun _ => (Mor.aid_push _).le)
  · rw [kept ((t.amp e).law.damped I m p l).iso.monic,
        size _ _ _ _ p, size _ _ _ _ (p.trans l)]

lemma smooth (h : k.Joined E x) :
    Smooth (k.finger e x) (t.c * ∑ i, k.weight i * rk (x i)) where
  lft_eq I _ _ := k.rigid e x I t.hq
  rgt_eq I _ _ := k.rigid e x I t.hp
  size := k.size e x
  low := Thrifty.iSup (fun I _ h => (t.amp e).debit_slot h.2) (k.amp_low e h)
  sub b p := by
    rw [amp_resG]
    exact Etch.move _ _ _ _ _ _ _ _ _ _ (fun i => k.rules.sub i b p)
      (fun _ => (Mor.aid_push _).le)
  via p big c _ := k.bloom e h p big c _

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Keys
