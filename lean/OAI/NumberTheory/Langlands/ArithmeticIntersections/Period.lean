module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Exactness on a period

When a profile fits in a single period, there are no interactions
on reduction: actual = specialization, with no loss of codimension.
We apply the kernel gap bound against an enlarged full period.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.IsKernel

open Profile

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
variable {K : Profile G → α} {m : ℝ} (h : IsKernel K m)
include h

lemma rank_of_le {f g} (le : f ≤ g)
    (full : rk (⊤ : α) - rk (K g) = m * g.mass) :
    rk (⊤ : α) - rk (K f) = m * f.mass := by
  refine le_antisymm (h.rank_le f) ?_
  have i := h.gap_le f g
  rw [gap,inf_eq_right.mpr (h.anti le),mass_sub_of_le le] at i
  linarith only [i,full]

lemma inf_of_rank {f g}
    (full : rk (⊤ : α) - rk (K (f ⊔ g)) = m * (f ⊔ g).mass) :
    K (f ⊓ g) = K f ⊔ K g := by
  symm
  refine eq_of_le_of_rk_ge (sup_le (h.anti inf_le_left) (h.anti inf_le_right)) ?_
  have f1 := h.rank_of_le le_sup_left full
  have g1 := h.rank_of_le le_sup_right full
  have i : rk (⊤ : α) - rk (K (f ⊓ g)) = _ := h.rank_of_le inf_le_left f1
  rw [h.sup] at full
  linarith only [full,f1,g1,i,congrArg (m * ·) (mass_sup_add_mass_inf f g),
    rk_sup_add_rk_inf (K f) (K g)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.IsKernel

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {f g : Profile G} {B C : Box L} {w : ℝ}

variable [LengthComplete R.G]
variable {p : Nat.Primes} {x y c : ℝ}

include hl ht in
lemma Interp.kernel_inf (hw : 0 ≤ w) (i : l.Interp w (f ⊔ g)) :
    l.kernel w (f ⊓ g) = l.kernel w f ⊔ l.kernel w g :=
  (hl.kernel_laws ht hw).inf_of_rank i

namespace ValidAt

variable {h : P.Eval p → G} (v : l.ValidAt p h)
include v

lemma actual_period (len : y - x = logPrime p) (hc : 0 < c)
    (width : w = c * logPrime p) {a b} (hab : a ≤ b) :
    l.actual p w a b (slab x y c) = ⊥ := by
  have hw : 0 ≤ w := width ▸ mul_nonneg hc.le (logPrime_pos p).le
  obtain ⟨s,ps⟩ := FBand.exists_partition
    (sub_nonneg.mp (len ▸ (logPrime_pos p).le)) v.tape.pos
  rw [← ps.sup_slab hc,(v.actual_laws hw ..).finset_sup]
  simp_rw [v.actual_profile hw]
  exact v.tape.period hc v.mem ps len width hab

/-- Full actual codimension already implies that actual agrees with
the specialized kernel. -/
lemma sp_actual_of_rank (hw : 0 ≤ w) {a b}
    (full : rk (⊤ : Sb (P.reduce p a b (t.T w).obj)) - rk (l.actual p w a b f) =
      width a b * t.mult * f.mass) :
    l.spKernel p w a b f = l.actual p w a b f := by
  refine eq_of_le_of_rk_ge (v.sp_le_actual hw ..) ?_
  apply (sub_le_sub_iff_left (rk (⊤ : Sb (P.reduce p a b (t.T w).obj)))).mp
  rw [full,v.tape.places.codim_sp v.mem,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((v.label.kernel_laws v.tape hw).rank_le f)
    (le_max_right ..)

end ValidAt

private lemma rank_slab {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {K : Profile G → α} {m : ℝ}
    (len : y - x ≤ logPrime p) (hc : 0 ≤ c)
    (wide : c * logPrime p ≤ w) (fit : f ≤ slab x y c)
    (h : 0 ≤ w → IsKernel K m)
    (full : m ≠ 0 → ∀ {y c}, y - x = logPrime p → 0 < c → w = c * logPrime p →
      rk (⊤ : α) - rk (K (slab x y c)) = m * w) :
    rk (⊤ : α) - rk (K f) = m * f.mass := by
  have lp := logPrime_pos p
  have hw := (mul_nonneg hc lp.le).trans wide
  have le := fit.trans (slab_mono le_rfl (sub_le_iff_le_add.mp len)
    ((le_div_iff₀ lp).mpr wide) hc)
  have e : logPrime p + x - x = logPrime p := add_sub_cancel_right ..
  refine (h hw).rank_of_le le ?_
  refine le_antisymm ((h hw).rank_le _) ?_
  rw [mass_slab,e,max_eq_left lp.le,max_eq_left (div_nonneg hw lp.le),mul_div_cancel₀ _ lp.ne']
  rcases eq_or_ne (m * w) 0 with z|n
  · rw [z]
    exact sub_nonneg.mpr (rk_mono le_top)
  · obtain ⟨nm,nw⟩ := mul_ne_zero_iff.mp n
    exact (full nm e (div_pos (lt_of_le_of_ne hw (Ne.symm nw)) lp)
      (div_mul_cancel₀ _ lp.ne').symm).ge

include hl ht in
lemma Valid.interp_slab (hp : p ∈ t.uses)
    (len : y - x ≤ logPrime p) (hc : 0 ≤ c)
    (wide : c * logPrime p ≤ w) (fit : f ≤ slab x y c) : l.Interp w f := by
  refine rank_slab len hc wide fit (fun hw => hl.kernel_laws ht hw) ?_
  intro _ y c ey hc width
  rw [hl.kernel_period ht hp ey hc width, ht.rk_T (width ▸ mul_nonneg hc.le (logPrime_pos _).le),
    Sb.rk_bot,sub_zero]

namespace ValidAt

variable {h : P.Eval p → G} (v : l.ValidAt p h)
variable (len : y - x ≤ logPrime p) (hc : 0 ≤ c) (wide : c * logPrime p ≤ w)
include v len hc wide

lemma actual_rank_slab (fit : f ≤ slab x y c) (a b) :
    rk (⊤ : Sb (P.reduce p a b (t.T w).obj)) - rk (l.actual p w a b f) =
      width a b * t.mult * f.mass := by
  refine rank_slab len hc wide fit (fun hw => v.actual_laws hw a b) ?_
  intro nonzero y c ey hc hw
  have hab : a ≤ b := le_of_not_gt fun h =>
    nonzero (by rw [width,max_eq_right (sub_nonpos.mpr h.le),zero_mul])
  rw [v.actual_period ey hc hw hab,rk_sb_bot,sub_zero,
    v.tape.places.rk_top v.mem,v.tape.rk_T (hw ▸ mul_nonneg hc.le (logPrime_pos _).le),mul_assoc]

lemma sp_slab (fit : f ≤ slab x y c) (a b) :
    l.spKernel p w a b f = l.actual p w a b f :=
  v.sp_actual_of_rank ((mul_nonneg hc (logPrime_pos _).le).trans wide)
    (v.actual_rank_slab len hc wide fit a b)

lemma sp_sup_slab (fit : f ⊔ g ≤ slab x y c) (a b) :
    l.spKernel p w a b (f ⊔ g) = l.spKernel p w a b f ⊓ l.spKernel p w a b g := by
  rw [v.sp_slab len hc wide fit,
    v.sp_slab len hc wide (le_sup_left.trans fit),v.sp_slab len hc wide (le_sup_right.trans fit)]
  exact (v.actual_laws ((mul_nonneg hc (logPrime_pos _).le).trans wide) ..).sup _ _

end ValidAt

include hl ht in
lemma Interp.sup_rad {p} (hp : p ∈ t.uses) {u} (hu : 0 ≤ u) (le : u ≤ w)
    (i : l.Interp u f) :
    (t.radTG p u w).range ⊔ l.kernel w f = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  have gap := (t.radTG p u w).gap_gc ⊤ (l.kernel w f)
  rw [Mor.push_top,gap_eq,hl.kernel_rad_pull ht hp hu le,Langlands.gap,top_inf_eq] at gap
  rw [Interp] at i
  linarith only [gap,i,(hl.kernel_laws ht (hu.trans le)).rank_le f]

namespace ValidAt

variable {h : P.Eval p → G} (v : l.ValidAt p h)
include v

lemma rad_le_actual_slab (hc : 0 ≤ c) (fit : f ≤ slab x y c)
    {u} (hu : 0 ≤ u) (le : u ≤ w) {a b} (hab : a ≤ b)
    (dep : b-a ≤ (w-u - c * logPrime p) * Real.exp x) :
    (t.radTR p p u w a b).range ≤ l.actual p w a b f := by
  have hw := hu.trans le
  have h := v.actual_laws hw a b
  rcases hc.eq_or_lt with hc0|hc'
  · have zero : f = 0 := by
      apply le_antisymm _ bot_le
      intro z
      exact not_lt.mp fun pos => pos.not_ge (((le_slab hc).mp fit z pos).2.trans hc0.ge)
    rw [zero,h.zero]
    exact le_top
  obtain ⟨s,ps⟩ := FBand.exists_partition (le_max_left x y) v.tape.pos
  apply le_trans _ (h.anti (fit.trans <| slab_mono le_rfl (le_max_right x y) le_rfl hc))
  rw [← ps.sup_slab hc',h.finset_sup]
  refine Finset.le_inf (fun I hi => ?_)
  let B : Box L := ⟨I,c,hc'⟩
  have d : b-a ≤ B.lowerDepth p (w-u) :=
    dep.trans <| (mul_le_mul_of_nonneg_right (le_max_left _ 0) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ps.lo hi)) (le_max_right ..))
  have van : t.radSR p p B u w a b = 0 := v.tape.lower B v.mem le hab d
  rw [v.actual_profile hw a b B, Mor.range_le_ker_iff,v.tape.radT_evR p v.mem B hu le,
    van,Mor.seq_zero]

end ValidAt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

lemma PrimePlaces.ValidOn.sp_push {R : Arith} {P : PrimePlaces R} {s}
    (v : P.ValidOn s) {p} (hp : p ∈ s)
    {A B : R.Bundle} (f : Mor A.obj B.obj) {a b}
    (mo : ((P.reduce p a b).map f).Monic) (X : A.Cut) :
    ((P.reduce p a b).map f).push (P.sp p a b A X) =
      P.sp p a b B ((A.map B f).push X) := by
  refine eq_of_le_of_rk_ge (v.push_sp_le hp _ _ f le_rfl) ?_
  have e := torsion_gap_gc ((P.reduce p a b).map f) (P.sp p a b A X) ⊥
  rw [Mor.pull_bot,mo.ker,gap,gap,inf_bot_eq,inf_bot_eq,rk_sb_bot,rk_sb_bot,sub_zero,sub_zero]
    at e
  rw [e,v.rk_sp hp,v.rk_sp hp]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right ..)
  have e := (A.map B f).gap_gc X ⊥
  have i : gap ((A.map B f).push X) ⊥ ≤ gap X ⊥ := e.le.trans (gap_anti_right bot_le X)
  simpa only [gap,inf_bot_eq,Sb.rk_bot,sub_zero] using i

lemma Tape.Valid.sp_radT {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    (ht : t.Valid) {p q} (hp : p ∈ t.uses) (hq : q ∈ t.uses)
    {u w} (hu : 0 ≤ u) (le : u ≤ w) (a b) :
    P.sp p a b (t.T w) (t.radTG q u w).range = (t.radTR p q u w a b).range := by
  have e := ht.places.sp_push hp (A := t.T u) (B := t.T w) (t.radT q u w)
    (ht.radTR_monic p hq hu le a b) ⊤
  rw [ht.places.sp_top hp,Mor.push_top,Mor.push_top] at e
  exact e.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
