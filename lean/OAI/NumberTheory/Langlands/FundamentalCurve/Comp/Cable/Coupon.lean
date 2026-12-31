module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Note

/-! Low image approximation, the gain on a tiny testing slot. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open Filter
open Audit
variable [Venue B] {t} {U : t.Voice} {u v w ρ : ℝ}

lemma Bridges.collect {I K d} (b : t.Bridges I K d) {A : B.R.Bundle} (q : Till A) (x)
    (h : ∀ (s : Span B) J, s.r ∈ t.split → 5 ≤ s.r.val → J ≤ I → Cross s.r 1 J K s.a s.b →
      s.sp A x ≤ q.toll s) :
    q.Total x {t.p,t.q} (d*(rk x-rk (q.next x))) := by
  have p := sub_nonneg.mpr (rk_mono (show q.next x ≤ x from inf_le_left))
  obtain ⟨P,b,l,k⟩ := b
  refine ⟨P,fun r => b r * (rk x-rk (q.next x)), ?_,?_⟩
  · rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right l p
  intro r j
  obtain ⟨rp,big,u,v,J,i,c⟩ := k r j
  let s : Span B := ⟨r,0,b r⟩
  have e : s.time = b r := by simp [Span.time,s,width,c.le]
  refine ⟨by simp [u,v], ?_⟩
  dsimp only
  rw [←e]
  exact q.charge_span s (h s J rp big i c)

namespace Smooth
variable (f : Smooth U ρ)
include f

lemma capture {I J K} (s : Span B) (p : s.r ∈ t.split) (big : 5 ≤ s.r.val) (j : J ≤ I)
    (c : Cross s.r 1 J K s.a s.b) (l : 0 ≤ w) :
    feed U s K w ≤ s.sp (t.T w) (note U I w) := by
  unfold feed
  erw [←t.law.cross_emit p c l,Mor.seq_push]
  exact le_trans (Mor.push_mono _ (f.via (s:=s) p big c l)) (s.move (f.subnote j l))


lemma probes (K : Box L) :
    ∃ C, ∀ᶠ w in Filter.atTop, ∀ I e d, Bill (t.T w) (note U I w) e →
      t.Bridges I K d →
      (d - w*K.band.upper)*gap (note U K w) (note U I w) ≤ C+e := by
  obtain ⟨u,k,l⟩ : ∃ u, t.Wide K u ∧ K.age*logPrime t.p ≤ u := by
    exact ⟨max (max _ _) _,⟨le_max_of_le_left (le_max_left ..),
      le_max_of_le_left (le_max_right ..)⟩,le_max_right ..⟩
  have pu := K.pos.le.trans k.1
  refine ⟨charge (t.S K u) (U K u),?_⟩
  filter_upwards [Filter.eventually_ge_atTop u] with w hw I e d bill b
  let x := U K w
  let q : Till (t.S K w) := ⟨t.T w,t.emit K w,note U I w⟩
  have r : (t.S K w).Rational x := f.low.rat ⟨k.1.trans hw,k.2.trans hw⟩
  have j : Bill q.D q.y e := bill
  have pay := Till.settle r j.rat
    (b.collect q x (fun s _ p n i c => Mor.push_le_iff.mp (f.capture s p n i c (pu.trans hw))))
  have g : charge (t.S K w) x - charge (t.S K w) (q.next x)
      ≤ charge (t.S K u) (U K u) + w*K.band.upper*(rk x-rk (q.next x)) := by
    have dr := t.law.damped K t.hp pu hw
    apply (Damped.growth (f:=t.lose K u w) dr (t.debit_slot k.2) r (q.paid r j.rat)
      inf_le_left).trans
    rw [show ((t.S K w).map _ (t.lose K u w)).push x = U K u from f.rgt_eq K pu hw]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) K.band.upper_pos.le)
      (sub_nonneg.mpr (rk_mono inf_le_left)))
  have dn : Debit q.D := (t.neutral (pu.trans hw)).nonpos
  change _ * gap (q.g.push x) q.y ≤ _
  rw [q.g.gap_gc,gap]
  change _ * (_-rk (q.next x)) ≤ _
  unfold Till.cash at pay
  linarith only [pay,g,dn.nn (q.out x),j.bound]

omit [Venue B] in
lemma faint {m w} (p : 0 < m) (h : 0 ≤ w) {ε} (e : 0 < ε) :
    ∃ I : Box L, I.band.len=L ∧ I.band.hi ≤ -w ∧ t.mass I = m ∧
      Bill (t.T w) (note U I w) ε := by
  have l := t.law.pos
  have g := t.law.g_pos
  let a := m*t.g/L
  obtain ⟨u,k,b,c⟩ : ∃ u, w ≤ u ∧ a ≤ u ∧ m ≤ u :=
    ⟨max w (max a m),le_max_left ..,le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_right ..)⟩
  obtain ⟨C,j⟩ := f.low u a L
  have z : Tendsto (fun x => Real.exp x * C) atBot (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.mul_const C)
  obtain ⟨y,i,d⟩ := ((eventually_le_atBot (-w)).and
    (z.eventually (gt_mem_nhds e))).exists
  let I : Box L := ⟨⟨y-L,y,by linarith,by linarith⟩,a,by unfold a; positivity⟩
  have il : I.band.len=L := show y-(y-L)=L by ring
  have im : t.mass I=m := by
    rw [Reed.mass,Box.mass,il]; change a*L/_ = _
    unfold a; field_simp
  refine ⟨I,il,i,im,?_⟩
  have mi := im.trans_le c
  have n := j I rfl il ⟨b,mi⟩
  have pu := h.trans k
  have note_u : Bill (t.T u) (note U I u) ε :=
    (bill_push ((t.S I u).integral_map _ (t.emit I u)) (t.debit_slot mi) n).weaken d.le
  rw [←f.note_head I h k]
  exact bill_push ((t.T u).integral_map _ (t.edge w u)) (t.neutral pu).nonpos note_u

lemma snippet (I) (n : ℕ) (hu : 0 ≤ u) (h : n*u ≤ w) :
    n * rk ((t.early u w).pull (note U I w)) ≤ t.mass I*ρ := by
  let x := (t.early u w).pull (note U I w)
  have step (j : ℕ) (hj : j*u ≤ w) : j*rk x ≤ rk (note U I (j*u)) := by
    induction j with
    | zero => simp; exact rk_nonneg _
    | succ j ih =>
      let v : ℝ := j*u
      let z : ℝ := j.succ*u
      have hv : 0 ≤ v := by unfold v; positivity
      have e : u+v = z := by unfold v z; push_cast; ring
      have uz : u ≤ z := by linarith
      have a : (t.early u z).push x ≤ note U I z ⊓ (t.tail v z).ker := by
        apply le_inf
        · rw [←t.trimE hu uz hj,Mor.seq_push,←f.note_head I (hu.trans uz) hj]
          exact Mor.push_mono _ (Mor.push_le_iff.mpr le_rfl)
        · rw [←t.ranE hu hv e,←Mor.push_top]; exact Mor.push_mono _ le_top
      have vz : v ≤ z := by linarith
      change _ ≤ rk (note U I z)
      rw [←weight (t.tail v z),f.note_tail I hv vz,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (ih (vz.trans hj))
        ((kept (t.em hu uz) x).symm.trans_le (rk_mono a))
  apply (step n h).trans
  rw [←f.size I (show 0 ≤ n*u by positivity)]
  exact (len _).sb_push_le _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Smooth
