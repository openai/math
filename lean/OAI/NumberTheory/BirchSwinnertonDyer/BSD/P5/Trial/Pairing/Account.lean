module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Extract

/-!
# Accounting for exact pulse corrections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
open _root_.CategoryTheory CategoryTheory Real Filter SharedCat
open P2 P3 P3.Odd P4 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {R : Realization} [R.World] {P : Primary}

namespace Pairing

variable {k : Pairing R P} {I : Type}

/-- Price of the raw pulses only needs control of duration and
prefix-to-cushion ratio (not scale). -/
theorem raw_price (d : I → k.Demand) {z u : I → ℝ}
    (lo : ∀ i, (d i).short ≤ z i)
    (dur : ExpLin u (fun i => z i - (d i).s.p))
    (ratio : Lin u (fun i => ((d i).short - (d i).s.p)/(d i).s.a)) :
    Ordinary u (fun i => (d i).F (z i)) ∧ Cheap u (fun i => (d i).F (z i)) := by
  have ds : ExpLin u (fun i => (d i).short - (d i).s.p) :=
    dur.of_le' fun i => by rw [abs_of_nonneg (sub_nonneg.mpr (d i).gap)]; gcongr; apply lo
  have r : Lin u (fun i => ((d i).short - (d i).s.p)/(d i).w) :=
    (ratio.mul_const (k.β * (16*k.d) * k.M.d)).congr fun i => by
      simp [Demand.w,Demand.δ,Demand.a,div_eq_mul_inv]; ring
  let x i := (d i).s.x
  have X := R.good_archL x (Budget.room _ P.obj.ι)
    (Budget.quick_sm.mpr (ds.max (.const _ 0)))
  have Y := R.good_archL x (Budget.room _ P.obj.ι)
    (Budget.quick_sm.mpr (dur.max (.const _ 0)))
  refine R.W.plotA_quick (.test Y.row X.row fun {J} l a b => ?_)
  have h := k.M.quick ((Budget.quick u).comp l)
    (fun j => (d (l j)).ask.req) (fun j => (d (l j)).ask.valid)
    (fun j => (a j).1) (fun j => (b j).1) (fun j => z (l j))
    ((Budget.quick_sm.mpr ds).comp l) ((Budget.quick_sm.mpr dur).comp l)
    ((Budget.quick_sm.mpr r.exp).comp l)
  exact Plot.Good.entry h (fun j => (a j).2) (fun j => (b j).2)

def Tour (G : ∀ d : k.Demand, d.Roll) : Prop :=
  Ordinary Demand.v (fun d => (G d).G d.z) ∧ Dust Demand.v (fun d => (G d).diff d.z)

lemma ctl (d : I → k.Demand) :
    (R.kit P).Control (scale d) (fun i => (d i).s) :=
  .of_fits k.law fun i => (d i).fit

lemma span_size (d : I → k.Demand) : Poly (scale d) (fun i => k.span (d i).v) :=
  ((lin_pace _).poly.add (.const ..)).mul (.const ..)

lemma ratio (d : I → k.Demand) :
    Lin (scale d) (fun i => ((d i).short - (d i).s.p)/(d i).s.a) := by
  refine (lin_pace _).of_le' fun i => ?_
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (d i).gap) (d i).s.pos.le),
    div_le_iff₀ (d i).s.pos]
  exact (sub_le_sub (d i).through_end le_rfl).trans (d i).win.upper

theorem tour (k : Pairing R P) : ∃ G : ∀ d : k.Demand, d.Roll, Tour G := by
  have c := ctl (k := k) (fun d => d)
  have r := controls (fun d => d) c
  obtain ⟨g,hg,og⟩ := k.ready.family r.1 (span_size (fun d => d)) fun d => d.small_win
  obtain ⟨h,hh,oh⟩ := k.ready.family r.2 (span_size (fun d => d)) fun d => d.big_win
  have pe : Ordinary Demand.v (fun d : k.Demand => d.pulse) :=
    (raw_price (fun d => d) (fun d => d.through_end.trans d.through_z)
      (r.1.right.sub c.left) (ratio (fun d => d))).1
  choose G eq using fun d => Demand.correct d (hg d)
  refine ⟨G, ?_, ?_⟩
  · simp only [eq]; exact pe.comp og
  · simp only [Demand.Roll.diff, eq]
    have hx := (quick_archL R P (fun d : k.Demand => d.s.x) c.left
      ((c.mass k.law).sub c.cutoff)).mono (Budget.quick_le_basic _)
    have dust := two_prime (R := R) (u := Demand.v) (f := fun d : k.Demand => d.pulse)
      hx r.1.good pe twoP threeP og (s := h) oh (fun d => d.hit (hg d) (hh d))
    simp only [Preadditive.comp_sub, Category.comp_id] at dust; exact dust

variable {G : ∀ d : k.Demand, d.Roll}

/-- For all controlled durations, at size dominating the size tag on
the demand, the corrected pulses still cost polynomial. -/
lemma Tour.ordinary (h : Tour G) (d : I → k.Demand) {u z : I → ℝ}
    (vu : Lin u (scale d))
    (lo : ∀ i, (d i).short ≤ z i)
    (dur : ExpLin u z) : Ordinary u (fun i => (G (d i)).G (z i)) := by
  let t (i) := max (d i).z (z i)
  let s (i) := { (d i).small with z := t i }
  have c := (controls d (ctl d)).1
  have p := c.left.mono vu
  have snap := c.right.mono vu
  have ext : ExpLin u t := snap.max dur
  have cs : (R.kit P).Control u s :=
    ⟨c.cutoff.mono vu,c.inv.mono vu,c.bg.mono vu,p,ext⟩
  obtain ⟨r,hr,or'⟩ := k.ready.family cs ((span_size d).mono vu.poly)
    (fun i => { (d i).small_win with long := (d i).small_win.long.trans (le_max_left ..) })
  have pre := (cropL_price R P (fun i => (d i).s.x) p snap p ext).1
  have post := (cropL_price R P (fun i => (d i).s.x) p ext p dur).1
  refine (((h.1.reindex d).mono vu.poly |>.comp (pre.comp or')).comp post).congr fun i => ?_
  have e := (G (d i)).stream.via (separates _ _) (hr i).1 (d i).pz
    (d i).small_win.long (le_max_left ..)
  rw [one_smul] at e
  exact (congrArg (· ≫ (d i).crop (t i) (z i)) e.symm).trans
    ((G (d i)).stream.short ((d i).gap.trans (lo i)) (le_max_right ..))

/-- All possible original costs requested of raw pulses. -/
structure Pass (k : Pairing R P) where
  d : k.Demand
  z : ℝ
  t : ℝ
  one : 1 ≤ t
  lo : d.short ≤ z
  dur : z - d.s.p ≤ exp t
  fee : d.short - d.s.p ≤ t * d.s.a

lemma pass_time : ExpLin Pass.t (fun i : Pass k => i.z - i.d.s.p) :=
  (Lin.refl _).exp.of_le' fun i => by
    rw [abs_of_nonneg (sub_nonneg.mpr (i.d.gap.trans i.lo))]
    exact i.dur

lemma pass_raw :
    Ordinary Pass.t (fun i : Pass k => i.d.F i.z) ∧ Cheap Pass.t (fun i : Pass k => i.d.F i.z) :=
  raw_price _ Pass.lo pass_time ((Lin.refl _).of_le' fun i => by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr i.d.gap) i.d.s.pos.le)]
    exact (div_le_iff₀ i.d.s.pos).mpr i.fee)

lemma pass_cost (k : Pairing R P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Pass k, price (i.d.F i.z) (C * i.t) (exp (-(i.t + 1))) := by
  obtain ⟨f,⟨c,hc,h⟩,p⟩ := (pass_raw (k := k)).2 1
  refine ⟨2*c, by positivity, fun i => price_mono (p i) ?_ ?_⟩
  · refine (le_abs_self _).trans ((h i).trans ?_)
    rw [abs_of_pos (zero_lt_one.trans_le i.one)]
    nlinarith [i.one]
  · rw [pace, abs_of_pos (zero_lt_one.trans_le i.one)]
    exact exp_le_exp.mpr (by linarith)

abbrev Pass.full (i : Pass k) := max i.t i.d.v

lemma pass_first : Lin Pass.full (Pass.t (k := k)) :=
  (Lin.refl _).of_le' fun i =>
    (abs_of_pos (zero_lt_one.trans_le i.one)).le.trans (le_max_left ..)

lemma Tour.pass_pay (h : Tour G) :
    Ordinary Pass.full (fun i : Pass k => (G i.d).G i.z) := by
  have le : Lin Pass.full (fun i : Pass k => i.d.v) :=
    (Lin.refl _).of_le' fun i =>
      (abs_of_pos (zero_lt_one.trans_le i.d.size)).le.trans (le_max_right ..)
  exact h.ordinary Pass.d le Pass.lo
    (((pass_time.mono pass_first).add ((ctl Pass.d).left.mono le)).congr fun _ => sub_add_cancel ..)

/-- When size tag dominates requested cost, shrink correction price. -/
lemma Tour.pass_low (h : Tour G) :
    ∃ V : ℝ, ∀ i : Pass k, i.t ≤ i.d.v → V ≤ pace i.d.v →
      price ((G i.d).diff i.z) 0 (exp (-(i.t+1))) := by
  let J := {i : Pass k // i.t ≤ i.d.v}
  let d (j : J) := j.val.d
  have ord := (ordinary_sub (pass_raw.1.mono pass_first.poly) h.pass_pay).reindex
    (fun j : J => j.val)
  have e : (fun j : J => j.val.full) = scale d := funext fun j => max_eq_right j.prop
  rw [e] at ord
  have dust : Dust (scale d) (fun j => (G (d j)).diff j.val.z) := by
    have eq : (fun j => (G (d j)).diff j.val.z) =
        (fun j => (G (d j)).diff (d j).z ≫ (d j).crop _ j.val.z) := by
      funext j
      symm
      change (G j.val.d).diff j.val.d.z ≫ _ = _
      refine (G j.val.d).short (j.val.d.gap.trans j.val.lo) ?_
      linarith only [j.val.dur, j.val.d.far, exp_le_exp.mpr j.prop]
    rw [eq]
    exact (h.2.reindex d).post _
  obtain ⟨V,hV⟩ := eventually_large.mp (dust.clears ord 1)
  refine ⟨V, fun i le big => price_mono (hV ⟨i,le⟩ big) le_rfl ?_⟩
  change exp (-1 * pace i.d.v) ≤ _
  unfold pace
  exact exp_le_exp.mpr (by linarith [le_abs_self i.d.v])

lemma Tour.tickets (h : Tour G) :
    ∃ C V : ℝ, 1 ≤ C ∧ ∃ S : Growth, ∀ i : Pass k, V ≤ pace i.d.v →
      price (i.d.F i.z) (C * i.t) (exp (-i.t)) ∧
      price ((G i.d).G i.z) (S i.t) (exp (-i.t)) ∧
      (i.t ≤ i.d.v → price ((G i.d).G i.z) (C * i.t) (exp (-i.t))) := by
  obtain ⟨c,hc,f⟩ := pass_cost k
  obtain ⟨V,hV⟩ := h.pass_low
  obtain ⟨Q,hQ⟩ := h.pass_pay
  let A := Growth.const (c+1) * Growth.id
  let B := Q.comp (Growth.id + Growth.id)
  refine ⟨c+1,V,by linarith,A+B,fun i big => ?_⟩
  have p := zero_lt_one.trans_le i.one
  have a : (c+1)*i.t = A i.t := by
    simp [A, max_eq_right p.le, abs_of_nonneg (show 0 ≤ c+1 by positivity)]
  have two : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have low (le : i.t ≤ i.d.v) : price ((G i.d).G i.z) ((c+1)*i.t) (exp (-i.t)) := by
    have r := price_neg (hV i le big)
    change price (- (i.d.F i.z - (G i.d).G i.z)) _ _ at r
    rw [neg_sub] at r
    rw [← sub_add_cancel ((G i.d).G i.z) (i.d.F i.z)]
    refine price_mono (price_add r (f i) ?_) le_rfl ?_
    · calc
        _ ≤ exp (c*i.t) + exp (c*i.t) := by gcongr; positivity
        _ ≤ exp 1 * exp (c*i.t) := by rw [← two_mul]; gcongr
        _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith [i.one])
    · rw [← two_mul]
      refine (mul_le_mul_of_nonneg_right two (exp_pos _).le).trans ?_
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
  refine ⟨price_mono (f i) (by linarith) (exp_le_exp.mpr (by linarith)), ?_, low⟩
  rcases le_total i.t i.d.v with le|le
  · exact price_mono (low le) (a.le.trans (le_add_of_nonneg_right (B.nonneg _))) le_rfl
  · refine price_mono (hQ i _ i.one) ?_ le_rfl
    rw [Pass.full, max_eq_left le, abs_of_pos p]
    have eq : Q (i.t+i.t) = B i.t := by simp [B, max_eq_right p.le]
    exact eq.le.trans (le_add_of_nonneg_left (A.nonneg _))

end Pairing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
