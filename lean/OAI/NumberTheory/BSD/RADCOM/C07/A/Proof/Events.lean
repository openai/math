module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Stage
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Empty
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Exact
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracSlice

/-!
# Event theorem by induction

Use exactness in a single pair. The score integral gives event
fraction by the slice identity. For generation, the constrained
generators still have a lower relation and equality is forced.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Stage
open Set MeasureTheory OAI.NumberTheory.HeckeWeil.AR

variable {Λ L : Type*} [RankLat L] {S : Stage Λ L}
  {e : Event} {s : Finset ℕ}

theorem unslice {w : Grant Λ} {i : ℕ} {d : ℝ → ℝ}
    (low : ∀ v ∈ w.b.cc, w.cost {i} v ≤ d v) :
    (e.slice i d).Allows w → e.Allows w := by
  unfold Event.Allows Event.slice
  rw [PosExpr.interpret_map]
  apply PosExpr.interpret_mono
  rintro (t|b) -
  · change (t.slice i d).Allows w → t.Allows w
    by_cases hi : i ∈ t.s
    · rw [Test.slice_of_mem hi]
      intro h x hx
      have p : w.cost (t.s.erase i) x.1 ≤ (t.price.sub d).surplus x := h x hx
      rw [Price.surplus_sub, le_sub_iff_add_le'] at p
      rw [← Finset.insert_erase hi, Grant.cost_insert (Finset.notMem_erase _ _),
        ← Grant.cost_singleton]
      exact (add_le_add (low x.1 hx.1) le_rfl).trans p
    · rw [Test.slice_of_notMem hi]; exact id
  · exact id

variable [Infinite Λ]

namespace Zoom
variable (q : S.Zoom) (hd : q.d = 0)
include hd

omit [Infinite Λ] in
theorem val_eq (x) : q.value x = wt x := by
  rw [value, q.D_zero hd, wt_top, inf_top_eq, sub_zero]

theorem cone_atom {t : Test} (ht : t.Valid S.B S.p.s) :
    q.Exact (S.cone t.s t.price)
      (fun r => S.n.cone S.B S.p (t.slice q.i (q.toll r))) := by
  by_cases hi : q.i ∈ t.s
  · have hs := (Finset.erase_subset q.i _).trans ht.sub
    have h := q.exact_cone hs (Finset.notMem_erase _ _) ht.price
      (fun hn => (hn hd).elim)
    simp_rw [Test.slice_of_mem hi]
    rw [Finset.insert_erase hi] at h
    exact h
  simp_rw [Test.slice_of_notMem hi]
  exact q.constant (S.spec_cone ht.sub q.sub (by simpa))

theorem exact_event (he : e.Valid S.B S.p.s) :
    q.Exact (S.event e) (fun r => S.event (e.slice q.i (q.toll r))) := by
  induction e with
  | var a =>
    cases a with
    | box => exact q.constant (S.law.invariant_box q.sub (Event.valid_box.mp he))
    | cone => exact q.cone_atom hd (Event.valid_cone.mp he)
  | top => exact q.constant (S.law.invariant_box q.sub le_rfl)
  | bot => exact q.constant (S.law.invariant_hi q.sub)
  | inf _ _ ih jh =>
    obtain ⟨he,hf⟩ := Event.valid_inf.mp he
    exact (ih he).sup (jh hf)
  | sup _ _ ih jh =>
    obtain ⟨he,hf⟩ := Event.valid_sup.mp he
    exact (ih he).inf (jh hf)

variable (hs : s ⊆ S.p.s) (hi : q.i ∈ s) (ih : S.Events (s.erase q.i))
    (he : e.Valid S.B s)
include hs hi ih he

theorem mask_step {w μ k} (hw : S.Spec s w) (hm : S.MaskMass w μ k) :
    wt (S.event e ⊔ w) = k * ∫ x in S.B.cell.half, e.frac S.H x ∂μ := by
  have we := q.constant (hw.mono (Finset.singleton_subset_iff.mpr hi))
  have : IsFiniteMeasure (μ.restrict S.B.cell.half) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact S.mass_finite hm⟩
  rw [← q.val_eq hd, ((q.exact_event hd (he.mono hs)).sup we).eq,
    score, q.factor_zero hd, one_mul, intervalIntegral.integral_of_le zero_le_one,
    ← he.integral_frac_slice (fun _ _ => S.sh.meas_cap _ _) _ q.i, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  have slice := ih.mask (he.slice q.i (q.toll_cont t))
    (hw.mono (Finset.erase_subset ..)) hm
  unfold toll at *
  rw [q.K_zero hd] at slice ⊢
  exact slice

variable {U : ℕ → Set Λ} (hU : ∀ i ∈ s, (U i).Infinite) (hu : q.U ⊆ U q.i)
include hU hu

omit hd in
theorem gens_probe {t r} (hp : q.Probe t r) :
    S.gens s e U ≤ S.rect {q.i} r ⊔ S.event (e.slice q.i (q.toll t)) := by
  have sub := Finset.erase_subset q.i s
  have dj : Disjoint {q.i} (s.erase q.i) := by simp
  have hv := he.slice q.i (q.toll_cont t)
  rw [ih.gen hv (fun i hi => hU i (sub hi))]
  apply hp.split.le_span S
  rintro v ⟨⟨fv,av⟩,uv⟩
  refine ⟨S.law.invariant_rect q.sub (sub.trans hs) dj.symm fv,
    S.le_rect_rect hp.valid fv dj ?_⟩
  rw [Finset.singleton_union, Finset.insert_erase hi]
  intro w fw wr wv br bv
  refine S.gens_le ⟨fw,unslice ?_ (hv.allows_mono bv
      (fun _ hj => (wv.y hj).le) (fun _ hj => (wv.z hj).le) av)⟩ ?_
  · intro _ h
    rw [wr.cost]
    exact hp.cost _ (Band.cc_mono br.1 h)
  · intro j hj
    by_cases h : j = q.i
    · subst j
      rw [wr.g (Finset.mem_singleton_self _)]
      exact hu hp.label
    · have jm := Finset.mem_erase.mpr ⟨h,hj⟩
      rw [wv.g jm]
      exact uv j jm

theorem gen_step : S.event e = S.gens s e U := by
  have ee := q.exact_event hd (he.mono hs)
  have low : q.Lower (S.gens s e U) (fun t => S.event (e.slice q.i (q.toll t))) :=
    ⟨ee.spec, ee.mono, fun _ _ => q.gens_probe hs hi ih he hU hu⟩
  apply eq_of_wt (S.event_le_gens hs he)
  rw [← q.val_eq hd, ee.eq, ← q.val_eq hd]
  exact low.bound

end Zoom


public theorem events (S : Stage Λ L) (hs : s ⊆ S.p.s) : S.Events s := by
  induction s using Finset.induction_on with
  | empty => exact S.events_empty
  | insert i s hi ih =>
    have im := Finset.mem_insert_self i s
    have ip := hs im
    have step : S.Events ((insert i s).erase i) := by
      rw [Finset.erase_insert hi]
      exact ih ((Finset.subset_insert i s).trans hs)
    let q (V : Set Λ) (h : V.Infinite) : S.Zoom :=
      ⟨i,ip,Classical.ofNonempty,0,le_rfl, by linarith [S.a_pos ip], V,h⟩
    refine ⟨hs, ?_, ?_⟩
    · intro e he w hw μ k hm
      exact (q _ infinite_univ).mask_step rfl hs im step he hw hm
    · intro e he U hU
      exact (q _ (hU i im)).gen_step rfl hs im step he hU subset_rfl

end OAI.NumberTheory.BSD.RADCOM.Cones.Stage
