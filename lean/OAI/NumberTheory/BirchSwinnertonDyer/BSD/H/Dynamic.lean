module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Scales.Correction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Basic

/-!
# Dynamic configurations: auxiliary API

Coefficient operations, slot support, evaluation on scales.
For static config operations see the module `OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Basic`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A : Type}

open Scales Set

/-! ## Coefficients -/

namespace Coeff
variable {V : Type*} {J : Set ℕ}
section
variable [Zero V] {u : Coeff V}

lemma Supp.mono (h : u.Supp J) {J'} (hs : J ⊆ J') : u.Supp J' :=
  fun _ hi => h _ (fun hi' => hi (hs hi'))

lemma exists_supp (u : Coeff V) : ∃ b, u.Supp (Iio b) := by
  refine ⟨u.support.sup id + 1, fun i hi => Finsupp.notMem_support_iff.mp (fun g => hi ?_)⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) g)

@[simp] lemma supp_zero (J) : Supp (0 : Coeff V) J :=
  fun _ _ => rfl

lemma supp_single {i} (h : i ∈ J) (x : V) : Supp (Finsupp.single i x) J := by
  intro j hj
  have : i ≠ j := by rintro rfl; contradiction
  simp [this]

lemma Supp.delay (h : u.Supp J) (d : ℕ) {J'} (e : ∀ i ∈ J, d+i ∈ J') :
    (u.delay d).Supp J' := by
  intro i hi
  rw [Coeff.delay, Finsupp.embDomain_apply]
  split
  · rename_i g
    exact h _ fun hg => hi ((show d + g.choose = i from g.choose_spec) ▸ e _ hg)
  · rfl
end

section
variable [AddCommMonoid V]
lemma Supp.add {u v : Coeff V} (h : u.Supp J) (h' : v.Supp J) : Supp (u+v) J :=
  fun i hi => by simp [h i hi,h' i hi]

variable [Module ℝ≥0 V]

lemma Supp.dep {u : Coeff V} (h : u.Supp J) : DependsOn u.eval J :=
  fun _ _ he => Finset.sum_congr rfl fun i hi => by
    have hi' : i ∈ J := by
      by_contra e
      exact Finsupp.mem_support_iff.mp hi (h _ e)
    simp only [he _ hi']

@[simp] lemma eval_zero (s) : eval (0 : Coeff V) s = 0 := by simp [eval]

@[simp] lemma eval_single (i) (x : V) (s) : eval (Finsupp.single i x) s = s i • x := by
  simp [eval]

@[simp] lemma eval_unit (u : Coeff V) (i) : u.eval (Pi.single i 1) = u i := by
  simp [eval,Finsupp.sum,Pi.single_apply]

lemma ext_eval {u v : Coeff V} (h : ∀ s, u.eval s = v.eval s) : u = v :=
  Finsupp.ext fun i => by rw [← eval_unit,← eval_unit,h]

@[simp] lemma eval_add (u v : Coeff V) (s) :
    eval (u+v) s = u.eval s + v.eval s :=
  Finsupp.sum_add_index' (by simp) (by simp [smul_add])

lemma eval_plus (u : Coeff V) (s t) : u.eval (s+t) = u.eval s + u.eval t := by
  simp [eval, add_smul, Finsupp.sum, Finset.sum_add_distrib]

lemma eval_times (u : Coeff V) (a : ℝ≥0) (s) : u.eval (a • s) = a • u.eval s := by
  simp [eval, mul_smul, Finsupp.sum, Finset.smul_sum]

@[simp] lemma eval_delay (u : Coeff V) (d s) : (u.delay d).eval s = u.eval (drop d s) :=
  Finsupp.sum_embDomain

@[simp] lemma delay_zero (u : Coeff V) : u.delay 0 = u :=
  ext_eval fun s => by rw [eval_delay, show drop 0 s = s by funext; simp [drop]]

@[simp] lemma delay_delay (u : Coeff V) (d e) :
    (u.delay e).delay d = u.delay (d+e) := by
  refine ext_eval fun s => ?_
  simp only [eval_delay]
  exact congrArg u.eval (by funext; simp [drop,add_assoc])

@[simp] lemma delay_eq_zero (u : Coeff V) (d) : u.delay d = 0 ↔ u = 0 := by
  constructor
  · intro h
    exact ext_eval fun s => by simpa using congrArg (fun v => eval v (pad d s)) h
  · rintro rfl; exact Finsupp.embDomain_zero _

end

lemma Supp.neg [AddGroup V] {u : Coeff V} (h : u.Supp J) : Supp (-u) J :=
  fun _ hi => by simp [h _ hi]

@[simp] lemma eval_neg [AddCommGroup V] [Module ℝ≥0 V] (u : Coeff V) (s) :
    eval (-u) s = -u.eval s :=
  eq_neg_of_add_eq_zero_left (by rw [← eval_add, neg_add_cancel, eval_zero])

lemma Supp.plane {u : Coeff Base} (h : u.Supp J) : u.plane.Supp J :=
  fun i hi => by simp [Coeff.plane, h i hi]

@[simp] lemma eval_plane (u : Coeff Base) (s) : u.plane.eval s = Base.plane (u.eval s) := by
  rw [eval, plane, Finsupp.sum_mapRange_index (by simp)]
  simp [eval, Finsupp.sum, NNReal.smul_def]

/-- Nonzero size runs off to infinity along lex. -/
lemma tendsto_eval (u : Coeff ℝ≥0) (hu : u ≠ 0) : Tendsto u.eval stream atTop := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! g; exact hu (Finsupp.ext g)
  refine tendsto_atTop_mono ?_ ((lex_atTop i).atTop_mul_const (pos_of_ne_zero hi))
  intro s
  exact Finset.single_le_sum (f := fun i => s i • u i) (fun _ _ => zero_le)
    (Finsupp.mem_support_iff.mpr hi)

end Coeff

/-! ## Dynamic poses -/

namespace DynPose
variable {J : Set ℕ} {p : DynPose}

lemma Supp.mono (h : p.Supp J) {J'} (hs : J ⊆ J') : p.Supp J' :=
  ⟨h.1.mono hs, h.2.mono hs⟩

lemma exists_supp (p : DynPose) : ∃ b, p.Supp (Iio b) := by
  obtain ⟨b,hb⟩ := p.center.exists_supp
  obtain ⟨c,hc⟩ := p.size.exists_supp
  exact ⟨max b c, hb.mono (Iio_subset_Iio (le_max_left ..)), hc.mono (Iio_subset_Iio (le_max_right ..))⟩

lemma Supp.dep (h : p.Supp J) : DependsOn p.eval J := by
  intro s t e
  simp only [eval,h.1.dep e,h.2.dep e]

lemma Supp.delay (h : p.Supp J) (d) {J'} (e : ∀ i ∈ J, d+i ∈ J') :
    (p.delay d).Supp J' :=
  ⟨h.1.delay d e,h.2.delay d e⟩

lemma Supp.shift (h : p.Supp J) {u : Coeff Base} (g : u.Supp J) : (p.shift u).Supp J :=
  ⟨h.1.add g.plane,h.2⟩

variable (p)

@[simp] lemma eval_delay (d s) : (p.delay d).eval s = p.eval (drop d s) := by
  simp [delay,eval]

@[simp] lemma eval_shift (u s) : (p.shift u).eval s = (p.eval s).shift (u.eval s) := by
  simp [shift,eval,Pose.shift,Base.plane,Pages.place_add_ofBase]

@[simp] lemma delay_zero : p.delay 0 = p := by simp [delay]

@[simp] lemma delay_delay (d e) : (p.delay e).delay d = p.delay (d+e) := by simp [delay]

@[simp] lemma shift_zero : p.shift 0 = p := by simp [shift,Coeff.plane]

lemma shift_add (u v) : p.shift (u+v) = (p.shift u).shift v := by
  refine DynPose.ext rfl (Coeff.ext_eval fun s => ?_) rfl
  simp [shift,add_assoc]

lemma delay_shift (d u) : (p.shift u).delay d = (p.delay d).shift (u.delay d) := by
  refine DynPose.ext rfl (Coeff.ext_eval fun s => ?_) rfl
  simp [shift,delay]

lemma eval_times (a : ℝ≥0) (s) : p.eval (a • s) = (p.eval s).dilate a := by
  simp [eval, Coeff.eval_times, Pose.dilate, p.page.dilate_place a.coe_nonneg]
  rfl

end DynPose

@[simp] lemma Pose.eval_ray (p : Pose) (n s) :
    (p.ray n).eval s = p.dilate (s n) := by
  unfold Pose.ray DynPose.eval
  let h := Pages.two p.center p.center
  change Pose.mk (h.choose.place _) _ = _
  simp only [Coeff.eval_single]
  refine Pose.ext ?_ rfl
  change _ = Space.dilate _ p.center
  conv_rhs => arg 2; rw [← h.choose_spec.1.choose_spec]
  exact (h.choose.dilate_place (s n).coe_nonneg _).symm

/-! ## Dynamic observations -/

namespace DynObs
variable (o : DynObs F Λ)

def pull (p : Λ' → Λ) (o : DynObs F Λ) : DynObs F Λ' := (o.1.pull p,o.2)

def delay (d : ℕ) (o : DynObs F Λ) : DynObs F Λ := (o.1,o.2.delay d)

def shift (u : Coeff Base) (o : DynObs F Λ) : DynObs F Λ := (o.1,o.2.shift u)

def change (k : Scheme F o.1.A) : DynObs F Λ := (⟨_,o.1.sym,k⟩,o.2)

lemma short : Short o.eval := by
  obtain ⟨b,h⟩ := o.2.exists_supp
  exact ⟨b, fun _ _ g => Prod.ext rfl (h.dep g)⟩

@[simp] lemma eval_pull (p : Λ' → Λ) (s) :
    (o.pull p).eval s = (o.eval s).pull p := rfl

@[simp] lemma eval_delay (d s) : (o.delay d).eval s = o.eval (drop d s) := Prod.ext rfl (by
  exact o.2.eval_delay ..)

@[simp] lemma eval_shift (u s) : (o.shift u).eval s = (o.eval s).shift (u.eval s) := Prod.ext rfl (by
  exact o.2.eval_shift ..)

lemma eval_times (a : ℝ≥0) (s) : o.eval (a • s) = (o.eval s).dilate a := by
  simp [eval, Obs.dilate, DynPose.eval_times]

lemma eval_change (k s) : (o.change k).eval s = (o.eval s).change k := rfl

@[simp] lemma eval_record (u : Coeff Base) (f : Λ → A) (s) :
    (record u f).eval s = (Obs.record (u.eval s).place f : Obs F Λ) := by
  simp [record, Obs.record, eval, DynPose.eval, Base.plane, Base.place]

@[simp] lemma pull_record (u : Coeff Base) (f : Λ → A) (p : Λ' → Λ) :
    (record u f).pull p = (record u (f ∘ p) : DynObs F Λ') := rfl

@[simp] lemma shift_record (u v : Coeff Base) (f : Λ → A) :
    (record u f).shift v = (record (u+v) f : DynObs F Λ) := by
  exact congrArg (fun c => ((Look.record f, ⟨default,c,0⟩) : DynObs F Λ))
    (show u.plane + v.plane = (u+v).plane from Finsupp.ext fun _ => (map_add Base.plane _ _).symm)

@[simp] lemma delay_record (u : Coeff Base) (f : Λ → A) (d) :
    (record u f).delay d = (record (u.delay d) f : DynObs F Λ) := by
  refine Prod.ext rfl (DynPose.ext rfl (Coeff.ext_eval fun s => ?_) (Finsupp.embDomain_zero _))
  simp [delay,record,DynPose.delay]

end DynObs

def Obs.ray (n : ℕ) (o : Obs F Λ) : DynObs F Λ := (o.1,o.2.ray n)

@[simp] lemma Obs.eval_ray (o : Obs F Λ) (n s) :
    (o.ray n).eval s = o.dilate (s n) := by simp [ray,DynObs.eval,dilate]

/-! ## States -/

namespace PState
variable (S T : PState F Λ)

lemma pull_def (p : Λ' → Λ) : S.pull p = S.map (DynObs.pull p) := rfl

@[simp] lemma pull_empty (p : Λ' → Λ) : pull (0 : PState F Λ) p = 0 := rfl

@[simp] lemma pull_cons (o) (p : Λ' → Λ) :
    pull (o ::ₘ S) p = o.pull p ::ₘ S.pull p :=
  Multiset.map_cons ..

@[simp] lemma pull_singleton (o : DynObs F Λ) (p : Λ' → Λ) :
    pull {o} p = {o.pull p} := rfl

@[simp] lemma pull_add_state (p : Λ' → Λ) : pull (S+T) p = S.pull p + T.pull p :=
  Multiset.map_add ..

lemma pull_sum {ι : Type*} (a : Finset ι) (S : ι → PState F Λ) (p : Λ' → Λ) :
    pull (∑ i ∈ a, S i) p = ∑ i ∈ a, (S i).pull p := by
  classical
  induction a using Finset.induction_on <;> simp [*]

lemma delay_def (d : ℕ) : S.delay d = S.map (DynObs.delay d) := rfl

@[simp] lemma delay_empty (d : ℕ) : delay (0 : PState F Λ) d = 0 := rfl

@[simp] lemma delay_cons (o) (d : ℕ) :
    delay (o ::ₘ S) d = o.delay d ::ₘ S.delay d :=
  Multiset.map_cons ..

@[simp] lemma delay_singleton (o : DynObs F Λ) (d : ℕ) :
    delay {o} d = {o.delay d} := rfl

@[simp] lemma delay_add_state (d : ℕ) : delay (S+T) d = S.delay d + T.delay d :=
  Multiset.map_add ..

lemma delay_sum {ι : Type*} (a : Finset ι) (S : ι → PState F Λ) (d : ℕ) :
    delay (∑ i ∈ a, S i) d = ∑ i ∈ a, (S i).delay d := by
  classical
  induction a using Finset.induction_on <;> simp [*]

lemma shift_def (u : Coeff Base) : S.shift u = S.map (DynObs.shift u) := rfl

@[simp] lemma shift_empty (u : Coeff Base) : shift (0 : PState F Λ) u = 0 := rfl

@[simp] lemma shift_cons (o) (u : Coeff Base) :
    shift (o ::ₘ S) u = o.shift u ::ₘ S.shift u :=
  Multiset.map_cons ..

@[simp] lemma shift_singleton (o : DynObs F Λ) (u : Coeff Base) :
    shift {o} u = {o.shift u} := rfl

@[simp] lemma shift_add_state (u : Coeff Base) : shift (S+T) u = S.shift u + T.shift u :=
  Multiset.map_add ..

lemma shift_sum {ι : Type*} (a : Finset ι) (S : ι → PState F Λ) (u : Coeff Base) :
    shift (∑ i ∈ a, S i) u = ∑ i ∈ a, (S i).shift u := by
  classical
  induction a using Finset.induction_on <;> simp [*]

lemma eval_def (s : Scales) : S.eval s = S.map (fun o => o.eval s) := rfl

@[simp] lemma eval_empty (s : Scales) : eval (0 : PState F Λ) s = 0 := rfl

@[simp] lemma eval_cons (o) (s : Scales) :
    eval (o ::ₘ S) s = o.eval s ::ₘ S.eval s :=
  Multiset.map_cons ..

@[simp] lemma eval_singleton (o : DynObs F Λ) (s : Scales) :
    eval {o} s = {o.eval s} := rfl

lemma eval_sum {ι : Type*} (a : Finset ι) (S : ι → PState F Λ) (s : Scales) :
    eval (∑ i ∈ a, S i) s = ∑ i ∈ a, (S i).eval s := by
  classical
  induction a using Finset.induction_on <;> simp [*]

lemma exists_supp : ∃ b, S.Supp (Iio b) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0,by simp [Supp]⟩
  | @cons o S ih =>
    obtain ⟨b,hb⟩ := o.2.exists_supp
    obtain ⟨c,hc⟩ := ih
    refine ⟨max b c, ?_⟩
    rw [← Multiset.singleton_add,supp_add,supp_singleton]
    exact ⟨hb.mono (Iio_subset_Iio (le_max_left ..)), hc.mono (Iio_subset_Iio (le_max_right ..))⟩

lemma Supp.dep {S : PState F Λ} {J} (h : S.Supp J) : DependsOn S.eval J :=
  fun _ _ g => Multiset.map_congr rfl fun o ho => Prod.ext rfl ((h o ho).dep g)

lemma short : Short S.eval := by
  obtain ⟨_,h⟩ := S.exists_supp; exact ⟨_,h.dep⟩

lemma Supp.pull {S : PState F Λ} {J} (h : S.Supp J) (p : Λ' → Λ) :
    (S.pull p).Supp J :=
  (S.supp_pull p J).mpr h

lemma Supp.delay {S : PState F Λ} {J} (h : S.Supp J) (d) {J'} (g : ∀ i ∈ J, d+i ∈ J') :
    (S.delay d).Supp J' := by
  intro o hy
  obtain ⟨o,ho,rfl⟩ := Multiset.mem_map.mp hy
  exact (h o ho).delay d g

@[simp] lemma pull_id : S.pull id = S := by
  rw [pull_def,show DynObs.pull id = (id : DynObs F Λ → _) by rfl, Multiset.map_id]

lemma pull_pull (p : Λ' → Λ) (q : A → Λ') :
    (S.pull p).pull q = S.pull (p ∘ q) := by simp only [pull,Multiset.map_map]; rfl

@[simp] lemma delay_zero : S.delay 0 = S := by
  simp [delay,Prod.map_def]

@[simp] lemma shift_zero : S.shift 0 = S := by
  simp [shift,Prod.map_def]

@[simp] lemma delay_delay (d e) : (S.delay e).delay d = S.delay (d+e) := by
  simp [delay,Prod.map_def]

lemma shift_add (u v) : S.shift (u+v) = (S.shift u).shift v := by
  simp [shift,Prod.map_def,DynPose.shift_add]

lemma delay_shift (d u) : (S.shift u).delay d = (S.delay d).shift (u.delay d) := by
  simp [delay,shift,Prod.map_def,DynPose.delay_shift]

lemma pull_delay (d) (p : Λ' → Λ) : (S.delay d).pull p = (S.pull p).delay d := by
  simp only [pull,delay,Multiset.map_map]; rfl

lemma pull_shift (u) (p : Λ' → Λ) : (S.shift u).pull p = (S.pull p).shift u := by
  simp only [pull,shift,Multiset.map_map]; rfl

@[simp] lemma eval_delay (d s) : (S.delay d).eval s = S.eval (drop d s) := by
  induction S using Multiset.induction_on <;> simp [*]

lemma eval_shift (u s) : (S.shift u).eval s = (S.eval s).shift (u.eval s) := by
  induction S using Multiset.induction_on <;> simp [*]

lemma eval_times (a : ℝ≥0) (s) : S.eval (a • s) = (S.eval s).dilate a := by
  simp [eval_def,DynObs.eval_times, Config.dilate]

lemma ray_def (n) (W : Config F Λ) : ray n W = W.map (Obs.ray n) := rfl

lemma eval_ray (n) (W : Config F Λ) (s) : (ray n W).eval s = W.dilate (s n) := by
  simp [ray_def, eval_def,Config.dilate]

lemma supp_record {u : Coeff Base} {J} (h : u.Supp J) (f : Λ → A) :
    Supp {(DynObs.record u f : DynObs F Λ)} J :=
  (supp_singleton ..).mpr ⟨h.plane,Coeff.supp_zero _⟩

lemma holds_record {S : PState F Λ} {u : Coeff Base} {f : Λ → A}
    (h : DynObs.record u f ∈ S) (s) : (S.eval s).Holds (u.eval s).place f :=
  Config.holds_record (by
    rw [eval_def]
    exact Multiset.mem_map.mpr ⟨_,h,DynObs.eval_record ..⟩)

end PState

namespace Stock.CoreImpl

lemma eval_adjoin (X : Stock F A) (W : Config F A) (s : Scales) :
    (X.adjoin W).state.eval s = X.state.eval s + Config.pull X.sym (W.dilate (s X.bound)) := by
  simp only [adjoin, PState.eval_add,PState.eval_pull,PState.eval_ray]

lemma eval_promote (X : Stock F A) (e : Axis) (s : Scales) :
    (X.promote e).state.eval s =
      (X.state.eval s).shift (-(s X.bound • e.val)) + ({Obs.record 0 X.sym} : Config F X.Label) := by
  simp [promote,PState.eval_shift,Base.place]

end Stock.CoreImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
