module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Corollaries
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import Mathlib.Order.Filter.CountableInter

/-!
# Extracting a filling ideal

First use balanced descent. Then intersect comparisons in a return
filter; uniqueness only needs near-sharp lower bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica

open scoped Ac Topology
open Filter

variable {R : Arith} {f : Replica R}

theorem extract [FormScales R] (d : R.DescendsForms)
    (hf : f.Good) (hn : f.target.Neutral) (h : f.Below f) :
    ∃ I : R.Ideal, I.act _ = f.sub := by
  obtain ⟨N,a,b⟩ := f.target.exists_shadow f.sub ((f.target.fiber_eq_top _).mpr hf.2)
  have c := (Form.tensor_mono a (le_refl f.target.form)).trans_eq (Bundle.tensor_form ..)
  have e := (Form.tensor_mono (le_refl f.target.form) a).trans_eq (Bundle.tensor_form ..)
  have bal : f.target.form.tensor N = N.tensor f.target.form := by
    erw [le_antisymm_iff, ← Bundle.shadow_le_shadow (f.target.tensor f.target) e c,
      ← Bundle.shadow_le_shadow (f.target.tensor f.target) c e,
      Bundle.shadow_tensor _ _ le_rfl a, Bundle.shadow_tensor _ _ a le_rfl,
      b, Bundle.shadow_self]
    exact ⟨(cylinder' ..).mp h, (cylinder ..).mp h⟩
  obtain ⟨L,_,l⟩ := d.line _ hn hf.1 _ (Form.edist_lt_of_le a) bal
  have q : L ≤ R.unit.form := by
    apply (Form.le_tRight_iff hf.1 _ _ f.target.form).mp
    have w : (L.tensor f.target.form).reframe (tLUnit _) ≤
        (R.unit.form.tensor f.target.form).reframe (tLUnit _) := by
      rw [Form.reframe_tLUnit]
      exact l.le.trans a
    have t := Form.reframe_mono w (tLUnit _).symm
    simp only [← Form.reframe_trans] at t
    erw [show (tLUnit _).trans (tLUnit _).symm = IsoA.refl _ from
      IsoA.ext (tLUnit f.target.gen).hom_inv,
      Form.reframe_refl, Form.reframe_refl] at t
    exact t
  let I : R.Ideal := ⟨L,q⟩
  exact ⟨I, (I.act_shadow _).trans ((congrArg f.target.shadow l).trans b)⟩
theorem filling [FormScales R] (d : R.DescendsForms)
    {α : Type} (l : Filter α) [l.NeBot] [CountableInterFilter l]
    (p : α → Replica R) (f : ℕ → Replica R) (m : ℝ)
    (ok : ∀ᶠ a in l, (p a).Good ∧ (p a).mass = m ∧ (p a).target.Neutral)
    (lo : ∀ g : Replica R, (∀ᶠ n in atTop, g.Below (f n)) → ∀ᶠ a in l, g.Below (p a))
    (hi : ∀ g : Replica R, (∀ᶠ n in atTop, (f n).Below g) → ∀ᶠ a in l, (p a).Below g)
    (sharp : ∀ ε, 0 < ε → ∃ g : Replica R,
      g.Good ∧ g.mass ≤ m + ε ∧ ∀ᶠ n in atTop, g.Below (f n)) :
    ∃ I : R.Ideal, I.mass = m ∧
      (∀ g : Replica R, (∀ᶠ n in atTop, g.Below (f n)) → g.Below I.replica) ∧
      (∀ g : Replica R, (∀ᶠ n in atTop, (f n).Below g) → I.replica.Below g) := by
  obtain ⟨e,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose k good low sharp using fun i => sharp (e i) (pos i)
  have often : ∀ᶠ a in l, ∀ i, (k i).Below (p a) :=
    eventually_countable_forall.mpr (fun i => lo _ (sharp i))
  obtain ⟨a,⟨ga,ma,na⟩,ha⟩ := (ok.and often).exists
  have cmp b c (g : (p b).Good) (w : (p b).mass = m)
      (q : ∀ i, (k i).Below (p b))
      (u : (p c).Good) (v : ∀ i, (k i).Below (p c)) :
      (p b).Below (p c) := by
    apply g.squeeze u.1
    intro ε h
    obtain ⟨i,ih⟩ := (lim.eventually (gt_mem_nhds h)).exists
    rw [w]
    exact ⟨_,good i,(low i).trans (by gcongr),q i,v i⟩
  obtain ⟨I,t⟩ := extract d ga na (cmp a a ga ma ha ga ha)
  have same : ∀ᶠ b in l, 0 < (p b).target.rank ∧ I.act _ = (p b).sub := by
    filter_upwards [ok,often] with b hb h
    obtain ⟨u,v⟩ := replace_ideal I ga.1 t (p b)
    exact ⟨hb.1.1, le_antisymm
      ((ideal_below ..).mp (u.mp (cmp _ _ ga ma ha hb.1 h)))
      ((below_ideal ..).mp (v.mp (cmp _ _ hb.1 hb.2.1 h ga ha)))⟩
  refine ⟨I, (I.replica_mass ga.1 t).symm.trans ma, ?_, ?_⟩
  · intro g h
    obtain ⟨b,⟨u,v⟩,w⟩ := (same.and (lo g h)).exists
    exact (replace_ideal I u v g).2.mp w
  · intro g h
    obtain ⟨b,⟨u,v⟩,w⟩ := (same.and (hi g h)).exists
    exact (replace_ideal I u v g).1.mp w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica
