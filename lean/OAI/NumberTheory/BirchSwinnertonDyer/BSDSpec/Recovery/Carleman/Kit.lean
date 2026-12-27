module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart.Compute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Fuse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.CorrectFP

/-!
# Polynomial-time calculations at a stage

Using also FP approximation of the map, running at valid
parameters throughout, we prove here that both

* the program entries (all samples), and
* the holomorphic expression (including clipped region)

are uniformly approximable in the FP grammar, to arbitrary precision.
We only require evaluation of the latter at Gaussian rational queries.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open FP Filter

lemma stage {H N : ℕ} (s : Scale H N) : Stage H N (rawV H N) :=
  ⟨s,Chart.outline s⟩

section
variable {H N : ℕ} {v : ℂ → ℂ} {z : ℂ}

private def hop (H n : ℕ) := ulp n / (4*(H:ℝ)^5)

private lemma Stage.deriv_approx (s : Stage H N v) (hz : z ∈ fieldOfView H)
    (n : ℕ) :
    ‖(v (z + hop H n) - v z) / hop H n - deriv v z‖ ≤ ulp n := by
  have hp : 0 < hop H n := div_pos (ulp_pos _) (by have := s.posH; positivity)
  have d : dist (z + hop H n) z = hop H n := by simp [abs_of_pos hp]
  have d' : dist (z + hop H n) z ≤ 1 := d.trans_le (div_le_one_of_le₀
    ((ulp_le_one n).trans (by linarith [one_le_pow₀ s.oneH (n := 5)])) (by positivity))
  have a : ∀ w, dist w z ≤ 1 → AnalyticAt ℂ v w :=
    fun w hw => s.analytic (s.wide hz hw)
  have g := dd_lip one_pos (fun w hw => dslope_analytic (a w hw) z)
    (fun w hw => dd_upper one_pos a (fun t _ => s.bound t) hw) d'
  rw [dslope_of_ne _ (dist_pos.mp (hp.trans_eq d.symm)), slope_def_field, add_sub_cancel_left,
    dslope_same, d] at g
  exact g.trans_eq (by have := s.posH; unfold hop; field_simp; ring)

end

variable {α : Type} [Code α] {H N k i j n : α → ℕ} {o : α → Obs}
  {z w : α → ℂ} {t : α → ℕ → ℤ}

@[fun_prop] lemma scale_F (hH : F H) (hN : F N) :
    F (fun x => Scale (H x) (N x)) := by
  refine F.congr (f := fun x => start ≤ H x ∧ 2 ≤ N x ∧ N x ≤ (H x)^2) ?_ ?_
  · with_reducible_and_instances fun_prop
  · exact fun _ => propext ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩, fun s => ⟨s.floor,s.lo,s.hi⟩⟩

attribute [local fun_prop] Chart.rawV_AC

private lemma seen_AC
    (ht : F (fun p : α × ℕ => t p.1 p.2)) (hH : F H) (hN : F N) (ho : F o)
    {f : α → ℂ → ℂ}
    (hf : ∀ {β : Type} [Code β] {u : β → α} {q : β → ℂ},
      F u → AC q → AC (fun p => f (u p) (q p))) :
    AC (fun x => evalSum (seenList (t x) (H x) (N x) (o x)) (f x)) := by
  simp only [seenList, evalSum_append, evalSum_view, listen]
  apply AF.add
  · apply AF.sum_map ho
    apply AF.mul
    · with_reducible_and_instances fun_prop
    apply hf <;> with_reducible_and_instances fun_prop
  apply evalSum_ringPoles_AC ht hH hN
  apply hf <;> with_reducible_and_instances fun_prop

@[fun_prop] lemma J_F (hH : F H) : F (fun x => J (H x)) := by
  simp only [J, ← Nat.log2_eq_log_two]; with_reducible_and_instances fun_prop

@[fun_prop] lemma far_AC (hH : F H) (hN : F N) (hk : F k) :
    AC (fun x => far (H x) (N x) (k x)) := by
  simp only [far, ← Nat.log2_eq_log_two]; with_reducible_and_instances fun_prop

private lemma far_boost_AC (hH : F H) (hN : F N) (hk : F k) :
    AC (fun x => boost (N x) (far (H x) (N x) (k x))) := by
  apply AF.expC (b := fun x => (N x + (H x)^2)*N x)
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop
  intro x
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  push_cast
  gcongr
  · apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    apply le_trans (div_le_self (sq_nonneg _) _) (le_add_of_nonneg_left (by positivity))
    linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (H x))]
  · exact Real.log_le_self (by positivity)

@[fun_prop] lemma width_AR (hH : F H) (hN : F N) : AR (fun x => width (H x) (N x)) := by
  unfold width; with_reducible_and_instances fun_prop

@[fun_prop] lemma weightN_AR (hN : F N) : AR (fun x => weightN (N x)) := by
  apply AF.mul
  · with_reducible_and_instances fun_prop
  apply AF.invPos _ (F.const 1)
  · intro x
    simpa [ulp] using baseLog_ge (N x)
  unfold baseLog; with_reducible_and_instances fun_prop

@[fun_prop] lemma massRead_AR (hH : F H) (ho : F o) :
    AR (fun x => massRead (H x) (o x)) := by
  unfold massRead listen; with_reducible_and_instances fun_prop

@[fun_prop] lemma branch_AC (hH : F H) (hz : AC z) (hw : AC w) :
    AC (fun x => branch (H x) (z x) (w x)) := by
  unfold branch; with_reducible_and_instances fun_prop

@[fun_prop] lemma localTerm_AC (hk : F k) (hz : AC z) :
    AC (fun x => localTerm (k x) (z x)) := by
  apply shortLog_AC
  apply AF.neg
  apply AF.expC _ (F.const 0)
  · intro x
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re, Complex.add_re, Complex.one_re, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (by linarith [le_max_left (-1/2:ℝ) (z x).re]) (Real.log_natCast_nonneg _)
  with_reducible_and_instances fun_prop

@[fun_prop] lemma recoup_AC (ht : F (fun p : α × ℕ => t p.1 p.2)) (hN : F N) (hz : AC z) :
    AC (fun x => recoup (t x) (N x) (z x)) := by
  unfold recoup; with_reducible_and_instances fun_prop

variable (hH : F H) (hN : F N) (valid : ∀ x, Scale (H x) (N x))
include hH hN valid

lemma deriv_AC (hz : AC z) (hz' : ∀ x, z x ∈ fieldOfView (H x)) :
    AC (fun x => deriv (rawV (H x) (N x)) (z x)) := by
  refine AF.limit (g := fun p =>
    (rawV (H p.1) (N p.1) (z p.1 + hop (H p.1) p.2) - rawV (H p.1) (N p.1) (z p.1)) /
      hop (H p.1) p.2)
    ?_ (fun x n => (stage (valid x)).deriv_approx (hz' x) n)
  unfold hop; with_reducible_and_instances fun_prop

private lemma aimAt_AC (hz : AC z) :
    AC (fun x => aimAt (H x) (N x) (rawV (H x) (N x)) (z x)) := by
  simp only [aimAt, glass, div_eq_mul_inv]
  apply AF.mul
  · with_reducible_and_instances fun_prop
  refine AF.invC ?_ (F.const 0) (fun x => ?_)
  · with_reducible_and_instances fun_prop
  have s := stage (valid x)
  simpa using s.glass_den (s.nonneg (z x))

private lemma blade_AC (hn : F n) (hz : AC z) (hi : F i) (hw : AC w) :
    AC (fun x => blade (H x) (N x) (n x)
      (aimAt (H x) (N x) (rawV (H x) (N x)) (z x)) (i x) (rawV (H x) (N x) (w x))) := by
  have a := aimAt_AC hH hN valid hz
  have b : AC (fun x => glass (H x) (N x) (rawV (H x) (N x) (w x))) :=
    aimAt_AC hH hN valid hw
  unfold blade
  with_reducible_and_instances fun_prop

private lemma summand_AC (hn : F n) (hi : F i) (hj : F j) (hz : AC z) (hw : AC w)
    (farPoint : ∀ x, Far (H x) (N x) (z x)) :
    AC (fun x =>
      let v := rawV (H x) (N x)
      let p := blade (H x) (N x) (n x) (aimAt (H x) (N x) v (z x))
      summand (H x) v (p (j x) * p (i x)) (z x) (project (w x))) := by
  simp only [summand, Pi.mul_apply, div_eq_mul_inv]
  apply AF.mul
  · apply AF.mul
    · apply AF.mul
      · exact AF.mul (by with_reducible_and_instances fun_prop)
          ((blade_AC hH hN valid hn hz hj (project_AC hw)).mul
            (blade_AC hH hN valid hn hz hi (project_AC hw)))
      exact deriv_AC hH hN valid hz
        (fun x => (farPoint x).in_view (stage (valid x)).toScale)
    refine AF.expC ?_ (b := fun x => (H x)^5) ?_ (fun x => ?_)
    · with_reducible_and_instances fun_prop
    · with_reducible_and_instances fun_prop
    have s := stage (valid x)
    rw [Complex.sub_re, Nat.cast_pow]
    exact (sub_le_self _ (s.nonneg _)).trans
      ((Complex.re_le_norm _).trans (s.bound _))
  refine AF.invC ?_ (F.const 0) (fun x => ?_)
  · with_reducible_and_instances fun_prop
  simpa using (stage (valid x)).apart (farPoint x) (w x)

theorem tables_AC (ht : F (fun p : α × ℕ => t p.1 p.2)) (ho : F o)
    (hk : F k) (hn : F n) (hi : F i) (hj : F j)
    (hl : ∀ x, N x ≤ limit (H x)) (hs : ∀ x, n x < J (H x)) :
    AC (fun x =>
      tables (t x) (H x) (N x) (k x) (rawV (H x) (N x)) (o x) (n x) (i x) (j x)) := by
  simp only [tables, program, sampleForm, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.mul_apply, reading_eq]
  have a := far_AC hH hN hn
  have b : F (fun x => 2 * k x) := by with_reducible_and_instances fun_prop
  refine AF.sub (AF.mul (AF.mul
      (blade_AC hH hN valid b a hj a)
      (blade_AC hH hN valid b a hi a)) ?_)
    (AF.mul ?_ (AF.mul ?_ (far_boost_AC hH hN hn)))
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop
  refine seen_AC ht hH hN ho ?_
  intro β _ u q hu hq
  exact summand_AC (hH.comp hu) (hN.comp hu) (fun p => valid (u p))
    (b.comp hu) (hi.comp hu) (hj.comp hu) (a.comp hu) hq
    (fun p => far_far (hl (u p)) (hs (u p)))

private lemma en_AC (hz : AC z) (hw : AC w) :
    AC (fun x => entire (rawV (H x) (N x) (z x) - rawV (H x) (N x) (w x))) := by
  refine entire_AC ?_ (b := fun x => 2 * (H x)^5) ?_ ?_
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop
  intro x
  push_cast
  rw [two_mul]
  have s := stage (valid x)
  exact (norm_sub_le ..).trans (add_le_add (s.bound _) (s.bound _))

private lemma baseTerm_AC (hz : AC z) :
    AC (fun x => baseTerm (H x) (rawV (H x) (N x)) (z x)) := by
  apply AF.add
  · with_reducible_and_instances fun_prop
  apply en_AC hH hN valid hz
  with_reducible_and_instances fun_prop

private lemma side_AC (hw : AC w) (hz : AC z) :
    AC (fun x => side (H x) (rawV (H x) (N x)) (w x) (z x)) := by
  apply AF.mul
  · with_reducible_and_instances fun_prop
  have pw := project_AC hw
  refine AF.sub (AF.add ?_ (en_AC hH hN valid pw hz)) (baseTerm_AC hH hN valid pw)
  with_reducible_and_instances fun_prop

private lemma dslope_AC (hz : FC z) :
    AC (fun x => dslope (rawV (H x) (N x)) 0 (z x)) := by
  have h (f : ℂ → ℂ) (a) : dslope f 0 a =
      if a = 0 then deriv f 0 else (f a - f 0) / a := by
    split
    · simp [‹a = 0›]
    rw [dslope_of_ne _ ‹_›, slope_def_field, sub_zero]
  simp only [h]
  apply AF.ite
  · with_reducible_and_instances fun_prop
  · exact deriv_AC hH hN valid (by with_reducible_and_instances fun_prop)
      (fun x => (stage (valid x)).hall_view (unit_hall (by simp)))
  with_reducible_and_instances fun_prop

private lemma core_AC (hz : FC z) :
    AC (fun x => core (H x) (rawV (H x) (N x)) (z x)) := by
  have a : FC (fun _ : α => 0) := by with_reducible_and_instances fun_prop
  exact AF.sub (AF.add
    (branch_AC hH (dslope_AC hH hN valid a) (dslope_AC hH hN valid hz))
    (en_AC hH hN valid a.af hz.af)) (baseTerm_AC hH hN valid a.af)

variable {r : α → ℝ}

private lemma page_AC (ht : F (fun p : α × ℕ => t p.1 p.2)) (ho : F o) (hr : AR r)
    (hz : FC z) :
    AC (fun x => pageTerm (t x) (H x) (N x) (rawV (H x) (N x))
      (seenList (t x) (H x) (N x) (o x)) (r x) (z x)) := by
  refine AF.sub
    (AF.add (AF.mul ?_ (core_AC hH hN valid hz)) (seen_AC ht hH hN ho ?_))
    (recoup_AC ht hN hz.af)
  · with_reducible_and_instances fun_prop
  intro β _ u q hu hq
  exact side_AC (hH.comp hu) (hN.comp hu) (fun p => valid (u p)) hq (hz.af.comp hu)

theorem expression_AC (ht : F (fun p : α × ℕ => t p.1 p.2)) (ho : F o) (hr : AR r)
    (hz : FC z) :
    AC (fun x => expression (t x) (H x) (N x) (rawV (H x) (N x))
      (seenList (t x) (H x) (N x) (o x)) (r x) (z x)) := by
  have a : FC (fun _ : α => 0) := by with_reducible_and_instances fun_prop
  refine AF.sub (page_AC hH hN valid ht ho hr hz) (AF.mul ?_ ?_)
  · exact (page_AC hH hN valid ht ho hr a).im.ofReal
  with_reducible_and_instances fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
