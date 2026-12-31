module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.AFBasic

/-! Two-ended tape: deleting and padding. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

structure Cable (B : Base) (L : ℝ) extends Reed B L where
  p : Nat.Primes
  q : Nat.Primes
  hp : p ∈ split
  hq : q ∈ split
  apart : p ≠ q
  law : toReed.Laws

namespace Cable
variable {B : Base} {L : ℝ} (t : Cable B L)

abbrev edge (u w) := t.wire.rad t.q u w
abbrev ender (u w) := t.wire.rad t.p u w
abbrev head (u w) := t.wire.gen t.q u w
abbrev tail (u w) := t.wire.gen t.p u w

variable {u v z w : ℝ}

lemma ht (hu : 0 ≤ u) (huv : u ≤ v) (huz : u ≤ z) (e : v + z = u + w) :
    t.head v w ≫ₐ t.tail u v = t.tail z w ≫ₐ t.head u z :=
  t.law.spine.comm t.hp t.hq hu huv huz (by linarith)

abbrev joiner (u v w) := bip.lift (t.edge u w) (t.ender v w)

lemma rkT (hu : 0 ≤ u) : (t.T u).rank = t.c*u := t.law.spine.rank hu
lemma neutral (hu : 0 ≤ u) : (t.T u).Neutral := t.law.spine.neutral hu

lemma zip (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u + v = w) : (t.joiner u v w).IsIso := by
  have hw : 0 ≤ w := by linarith
  unfold joiner
  apply B.R.isIso_of_deg
  · apply ((t.T w).monic_map_iff ((t.T u).bip (t.T v)) _).mp
    rw [Bundle.map_lift,Mor.monic_iff_ker,bip.ker_lift]
    exact (t.law.spine.pair t.hq t.hp t.apart.symm hu hv e).eq_bot
  · rw [Arith.rk_bip, ←Bundle.rank_eq_rk, ←Bundle.rank_eq_rk, ←Bundle.rank_eq_rk,
        t.rkT hu,t.rkT hv,t.rkT hw,←e,mul_add]
  · rw [Arith.deg_bip]
    change (t.T u).deg + (t.T v).deg ≤ (t.T w).deg
    rw [(t.neutral hu).deg,(t.neutral hv).deg,(t.neutral hw).deg,add_zero]

def unjoin (u v w) : Mor (bip (t.T u).obj (t.T v).obj) (t.T w).obj :=
  open Classical in
  if h : (t.joiner u v w).IsIso then h.iso.inv else 0

def front (u w) : Mor (t.T u).obj (t.T w).obj := bip.inl ≫ₐ t.unjoin u (w-u) w
def back (u w) : Mor (t.T u).obj (t.T w).obj := bip.inr ≫ₐ t.unjoin (w-u) u w
abbrev early (u w) := (t.T u).map _ (t.front u w)
abbrev late (u w) := (t.T u).map _ (t.back u w)


private lemma uf (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=w) :
    t.unjoin u v w ≫ₐ t.edge u w = bip.fst ∧ t.unjoin u v w ≫ₐ t.ender v w = bip.snd := by
  have h := t.zip hu hv e
  have a : t.unjoin u v w ≫ₐ bip.lift (t.edge u w) (t.ender v w) = aid _ := by
    rw [unjoin,dite_eq_left h]
    exact h.iso.inv_hom
  constructor
  · simpa using congrArg (· ≫ₐ bip.fst) a
  · simpa using congrArg (· ≫ₐ bip.snd) a

lemma eh (hu : 0 ≤ u) (h : u ≤ w) : t.early u w ≫ₐ t.head u w = aid _ := by
  have := (t.uf hu (sub_nonneg.mpr h) (add_sub_cancel ..)).1
  change _ ≫ₐ (t.T w).map _ (t.edge u w) = _
  rw [←Bundle.map_seq,front,Mor.seq_assoc,this,bip.inl_fst,Bundle.map_aid]
lemma lt' (hu : 0 ≤ u) (h : u ≤ w) : t.late u w ≫ₐ t.tail u w = aid _ := by
  have := (t.uf (sub_nonneg.mpr h) hu (sub_add_cancel ..)).2
  rw [←Bundle.map_seq,back,Mor.seq_assoc,this,bip.inr_snd,Bundle.map_aid]

lemma hh (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) :
    t.head v w ≫ₐ t.head u v = t.head u w := t.law.spine.trans t.hq hu h k
lemma tt (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) :
    t.tail v w ≫ₐ t.tail u v = t.tail u w := t.law.spine.trans t.hp hu h k

lemma hi (hu : 0 ≤ u) : t.head u u = aid _ := t.law.spine.refl t.hq hu
lemma ti (hu : 0 ≤ u) : t.tail u u = aid _ := t.law.spine.refl t.hp hu

lemma et (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ w) :
    t.early u w ≫ₐ t.tail v w = 0 := by
  have k : 0 ≤ w-u := by linarith
  have a := (t.uf hu k (add_sub_cancel ..)).2
  rw [← t.tt hv (show v ≤ w-u by linarith) (by linarith),←Mor.seq_assoc,←Bundle.map_seq,
    front,Mor.seq_assoc,a,bip.inl_snd,Bundle.map_zero,Mor.zero_seq]
lemma lh (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ w) :
    t.late u w ≫ₐ t.head v w = 0 := by
  have k : 0 ≤ w-u := by linarith
  have a := (t.uf k hu (sub_add_cancel ..)).1
  rw [← t.hh hv (show v ≤ w-u by linarith) (by linarith),←Mor.seq_assoc,←Bundle.map_seq,
    back,Mor.seq_assoc,a,bip.inr_fst,Bundle.map_zero,Mor.zero_seq]

lemma em (hu : 0 ≤ u) (h : u ≤ w) : (t.early u w).Monic :=
  Mor.Monic.of_seq (Eq.mpr (congrArg _ (t.eh hu h)) (IsoA.refl _).hom_monic)
lemma lm (hu : 0 ≤ u) (h : u ≤ w) : (t.late u w).Monic :=
  Mor.Monic.of_seq (Eq.mpr (congrArg _ (t.lt' hu h)) (IsoA.refl _).hom_monic)

lemma hep (hu : 0 ≤ u) (h : u ≤ w) : (t.head u w).Epic :=
  Mor.Epic.of_seq (Eq.mpr (congrArg _ (t.eh hu h)) (IsoA.refl _).hom_epic)
lemma tep (hu : 0 ≤ u) (h : u ≤ w) : (t.tail u w).Epic :=
  Mor.Epic.of_seq (Eq.mpr (congrArg _ (t.lt' hu h)) (IsoA.refl _).hom_epic)


section
variable {C : Ac} [Abel C] [Measured C] {X Y : C}

lemma weight (f : Mor X Y) (U) : rk (f.push U) + rk (U ⊓ f.ker) = rk U :=
  (len C).sb_push_add f U
lemma kept {f : Mor X Y} (h : f.Monic) (U) : rk (f.push U) = rk U :=
  (len C).sb_push_monic h U
lemma posneg (f : Mor X Y) : rk f.range + rk f.ker = rk (⊤ : Sb X) := by
  simpa using weight f ⊤
end

lemma full (hu : 0 ≤ u) : rk (⊤ : (t.T u).Cut) = t.c*u :=
  (Sb.rk_top _).trans (t.rkT hu)

lemma ranE (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=w) :
    (t.early u w).range = (t.tail v w).ker := by
  apply eq_of_le_of_rk_ge (Mor.range_le_ker_iff.mpr (t.et hu hv e.le))
  rw [←Mor.push_top,kept (t.em hu (by linarith)),t.full hu]
  have a := posneg (t.tail v w)
  rw [(t.tep hv (by linarith)).range,t.full hv,t.full (by linarith),←e] at a
  subst w
  linarith

lemma ranL (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=w) :
    (t.late u w).range = (t.head v w).ker := by
  apply eq_of_le_of_rk_ge (Mor.range_le_ker_iff.mpr (t.lh hu hv e.le))
  rw [←Mor.push_top,kept (t.lm hu (by linarith)),t.full hu]
  have a := posneg (t.head v w)
  rw [(t.hep hv (by linarith)).range,t.full hv,t.full (by linarith),←e] at a
  subst w
  linarith


lemma extend {X : B.R.G} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=w)
    {f g : Mor X (t.T w).gen} (h : f ≫ₐ t.head u w = g ≫ₐ t.head u w)
    (k : f ≫ₐ t.tail v w = g ≫ₐ t.tail v w) : f = g := by
  have m : (bip.lift (t.head u w) (t.tail v w)).Monic := by
    rw [Mor.monic_iff_ker,bip.ker_lift]
    exact (t.law.spine.pair t.hq t.hp t.apart.symm hu hv e).eq_bot
  apply m.cancel.mp
  rw [bip.seq_lift,bip.seq_lift,h,k]

lemma lh' (hz : 0 ≤ z) (hzu : z ≤ u) (hzv : z ≤ v) (e : u+v=z+w) :
    t.late u w ≫ₐ t.head v w = t.head z u ≫ₐ t.late z v := by
  apply t.extend (sub_nonneg.mpr hzv) hz (sub_add_cancel _ _)
  · rw [Mor.seq_assoc, t.hh (by linarith) (by linarith) (by linarith), Mor.seq_assoc,
      t.lh (by linarith) (by linarith) (by linarith), t.lh hz _ _, Mor.seq_zero] <;> linarith
  · rw [Mor.seq_assoc,t.ht hz hzv hzu (by linarith),←Mor.seq_assoc,t.lt' (by linarith) (by linarith),Mor.seq_assoc,
      t.lt' hz hzv]
    simp

lemma et' (hz : 0 ≤ z) (hzu : z ≤ u) (hzv : z ≤ v) (e : u+v=z+w) :
    t.early u w ≫ₐ t.tail v w = t.tail z u ≫ₐ t.early z v := by
  apply t.extend hz (sub_nonneg.mpr hzv) (add_sub_cancel _ _)
  · rw [Mor.seq_assoc,←t.ht hz hzu hzv e,←Mor.seq_assoc,t.eh (by linarith) (by linarith),
      Mor.seq_assoc,t.eh hz hzv]
    simp
  · rw [Mor.seq_assoc, t.tt (by linarith) (by linarith) (by linarith), Mor.seq_assoc,
      t.et (by linarith) (by linarith) (by linarith), t.et hz _ _, Mor.seq_zero] <;> linarith

lemma trimL (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) :
    t.late u w ≫ₐ t.tail v w = t.late u v := by
  have z := sub_nonneg.mpr h
  apply t.extend z hu (sub_add_cancel _ _)
  · rw [Mor.seq_assoc,←t.ht z (show v-u ≤ w-u by linarith) (by linarith) (by ring),
      ←Mor.seq_assoc,t.lh hu _ _,Mor.zero_seq,t.lh hu z _] <;> linarith
  · rw [Mor.seq_assoc,t.tt hu h k,t.lt' hu (h.trans k),t.lt' hu h]
lemma trimE (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) :
    t.early u w ≫ₐ t.head v w = t.early u v := by
  have z := sub_nonneg.mpr h
  apply t.extend hu z (add_sub_cancel _ _)
  · rw [Mor.seq_assoc,t.hh hu h k,t.eh hu (h.trans k),t.eh hu h]
  · rw [Mor.seq_assoc,t.ht z (by linarith) (show v-u ≤ w-u by linarith) (by ring),
      ←Mor.seq_assoc,t.et hu _ _,Mor.zero_seq,t.et hu z _] <;> linarith

lemma ll (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) :
    t.late u v ≫ₐ t.late v w = t.late u w := by
  apply t.extend (sub_nonneg.mpr k) (hu.trans h) (sub_add_cancel _ _)
  · rw [Mor.seq_assoc,t.lh _ _ _,Mor.seq_zero,t.lh hu _ _] <;> linarith
  · rw [Mor.seq_assoc,t.lt' (hu.trans h) k,Mor.seq_aid,t.trimL hu h k]

lemma ee (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) :
    t.early u v ≫ₐ t.early v w = t.early u w := by
  apply t.extend (hu.trans h) (sub_nonneg.mpr k) (add_sub_cancel _ _)
  · rw [Mor.seq_assoc,t.eh (hu.trans h) k,Mor.seq_aid,t.trimE hu h k]
  · rw [Mor.seq_assoc,t.et _ _ _,Mor.seq_zero,t.et hu _ _] <;> linarith

lemma splice (hz : 0 ≤ z) (hzu : z ≤ u) (hzv : z ≤ v) (e : u+v=z+w)
    (x : (t.T v).Cut) :
    (t.head u w).push ((t.tail v w).pull x) =
      (t.tail z u).pull ((t.head z v).push x) := by
  set y := (t.head u w).push ((t.tail v w).pull x)
  have ha : (t.tail z u).push y = (t.head z v).push x := by
    rw [show y=_ from rfl, ←Mor.seq_push,t.ht hz hzu hzv e,Mor.seq_push,Mor.push_pull,
        (t.tep (hz.trans hzv) (by linarith)).range]
    simp
  have hb : (t.tail z u).ker ≤ y := by
    rw [←t.ranE (sub_nonneg.mpr hzu) hz (sub_add_cancel u z),
        ←t.trimE (sub_nonneg.mpr hzu) (by linarith) (show u ≤ w by linarith),
        Mor.range_seq,t.ranE (sub_nonneg.mpr hzu) (hz.trans hzv) (by linarith)]
    exact Mor.push_mono _ (by rw [←Mor.pull_bot]; exact Mor.pull_mono _ bot_le)
  rw [←ha,Mor.pull_push]
  simp [hb]

abbrev clip (u e w) := t.edge e w ≫ₐ t.ender u e
abbrev block (u e w) := (t.T w).map _ (t.clip u e w)

variable {e : ℝ}

lemma cut (u e w) : t.block u e w = t.head e w ≫ₐ t.tail u e := Bundle.map_seq ..

lemma hb (he : 0 ≤ e) (h : e ≤ v) (k : v ≤ w) (u) :
    t.head v w ≫ₐ t.block u e v = t.block u e w := by
  rw [cut,cut,←Mor.seq_assoc,t.hh he h k]

lemma tb (hu : 0 ≤ u) (g : u ≤ e) (h : e ≤ v) (k : v ≤ w) {f} (r : f=e+w-v) :
    t.tail v w ≫ₐ t.block u e v = t.block u f w := by
  rw [cut,cut,←Mor.seq_assoc,←t.ht (hu.trans g) (show e ≤ f by linarith) h (by linarith),
      Mor.seq_assoc,t.tt hu g (by linarith)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
