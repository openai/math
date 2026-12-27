module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.ProfileData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Rank.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Rank.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.WildAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Selection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory

namespace BSD.P7.Rank

open SharedCat P2 H

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
    {F : Level}

variable {I J Y Z : Type} [Fintype Y] [Fintype Z] {δ C : ℝ} {g : Bip I J Y Z δ}
    (d : ProfileData C g) (y : I × Y) (z : J × Z)

/-- Contact kernel for a pair of vertices. No condition off the edges. -/
@[expose] def horizontal : Subobject (T.obj 1) :=
  if 0 < g.f y z then K T 1 (d.P y) ⊔ K T 1 (d.Q z) else ⊤

open Filter Topology

/-- Edge kernel invariant under choice of auxiliary prime. -/
@[expose] def Stable (W : Cut (T.obj d.H ⊗ T.obj 1)) : Prop :=
  0 < g.f y z → ∀ p : Nat.Primes,
    (∀ v : Place d.F, v.below ℚ = .finite p → seamContact d.F v (d.P y) (d.Q z) = 0) →
    Tendsto (fun u ↦ pullCut (T.radix p d.H u ▷ T.obj 1)
      (T.diag u 1 (d.P y) ⊔ T.diag u 1 (d.Q z))) atTop (𝓝 W)

private abbrev V (r : ℝ) := K T 1 (r • d.P y)

omit [H.Good A] [T.Detection] in
private lemma vzero : V T d y 0 = ⊤ := by simp [V, K]

omit [T.Detection] [Shifts A] [T.Good] [H.Good A] in
private lemma base_le : V T d y 1 ≤ horizontal T d y z := by
  rw [horizontal, V, one_smul]; split; exact le_sup_left; exact le_top

open Tape Rx

private lemma square (pos : 0 < g.f y z) :
    Square d.F 1 0 (ofSeam (d.P y)) (ofSeam (d.Q z)) := by
  refine ⟨.zero, .ofSeam (d.regular_P y), .ofSeam (d.regular_Q z), ?_, ?_⟩
  · rw [← ofSeam_inf, d.apart_edge y z pos]; rfl
  · rw [zero_add, ← ofSeam_add, mu_ofSeam, Profile.mu_add]; exact d.mu_edge y z pos

private lemma linear (v : Place F) (p q : Profile) (r : ℝ) :
    seamContact F v (r • p) q = r * seamContact F v p q := by
  simp only [seamContact, Profile.down_smul, mul_assoc, MeasureTheory.integral_const_mul]
  ring

private lemma recover (pos : 0 < g.f y z) {W : Finset (Place d.F)} {τ e}
    (p : Prices d.H (g.f y z) (d.P y) (d.Q z) W τ e) :
    T.jointKernel W id 1 0 (ofSeam (d.P y)) (fun _ ↦ ofSeam (d.Q z)) =
      horizontal T d y z := by
  rw [(square d y z pos).joint_all T W (fun v h ↦ by rw [localContact_seam, p.off v h])]
  rw [sumKernel, horizontal, _root_.ite_eq_left pos, zero_add, zero_add, lat_ofSeam, lat_ofSeam]
  rfl

private abbrev Tags := Σ _ : J × Z, Place d.F

private abbrev label (x : Tags d) := ofSeam (d.Q x.1)

private abbrev b (s : Finset (J × Z)) := d.H * s.sum (g.f y)

/-- Strict identification: the same joint restrictions on a layer. -/
private lemma layer (S : Finset (Tags d))
    (sel : Selection S Sigma.snd 1 0 (ofSeam (d.P y)) (label d))
    {r t : ℝ} (hr : 0 ≤ r) (rt : r ≤ t) (ht : t ≤ 1) :
    Selection S Sigma.snd 1 (ofSeam (r • d.P y)) (ofSeam ((t-r) • d.P y)) (label d) ∧
    V T d y t ⊔ (V T d y r ⊓ T.jointKernel S Sigma.snd 1 0 (ofSeam (d.P y)) (label d)) =
      T.jointKernel S Sigma.snd 1 (ofSeam (r • d.P y))
        (ofSeam ((t-r) • d.P y)) (label d) := by
  let P (x : ℝ) := ofSeam (x • d.P y)
  have reg {x} (h : 0 ≤ x) : (P x).Reg d.F := .ofSeam ((d.regular_P y).smul h)
  have add x x' : P x + P x' = P (x+x') := by simp [P, add_smul, ofSeam_add]
  have e : ofSeam (d.P y) = P r + (P (t-r) + P (1-t)) := by
    rw [← add_assoc, add, add_sub_cancel, add, add_sub_cancel]; simp [P]
  have layer := reg (sub_nonneg.mpr rt)
  have tail := reg (sub_nonneg.mpr ht)
  rw [e] at sel ⊢
  have stage := sel.second (reg hr) (layer.add tail)
  have below := sel.below T (reg hr) (layer.add tail)
  rw [zero_add] at stage below
  refine ⟨stage.first layer tail, ?_⟩
  have above := stage.above T layer tail
  have lat x : V T d y x = T.lat 1 (P x) := (lat_ofSeam ..).symm
  rw [add r, add_sub_cancel] at above
  rw [lat, lat, below, above]

omit [H.Good A] in
private lemma supports {W : Finset (Place d.F)} {τ e : ℝ} (pos : 0 < g.f y z)
    (pr : Prices d.H (g.f y z) (d.P y) (d.Q z) W τ e)
    {v : Place d.F} (hv : v ∈ W) (s : ℝ) (p : Nat.Primes)
    (away : ∀ v : Place d.F, v.below ℚ = .finite p → seamContact d.F v (d.P y) (d.Q z) = 0) (r : ℝ) :
    (A.shiftP p r).Coprm (A.shiftAt d.F v s) := by
  refine (A.shiftBase_coprm ?_ r s).of_le_right (A.shiftAt_le_shiftBase ..)
  intro h
  have w : τ ≠ 0 := fun eq ↦ (mul_pos d.H_pos pos).ne
    ((by rw [eq, zero_mul] : 0 = τ * ∑ w ∈ W, d.F.mass w).trans pr.weight)
  have a := pr.active v hv
  rw [away _ h.symm, d.mu_P] at a
  exact mul_ne_zero (g.μ_pos y).ne' (mul_ne_zero (d.F.mass_pos v).ne' w) a.symm

private abbrev part (s : Finset (J × Z)) (r t : ℝ) :=
  V T d y t ⊔ (V T d y r ⊓ s.inf (horizontal T d y))

/-- All contact lengths and shifts on all layers of the actual joint kernel. -/
private lemma payment (s : Finset (J × Z)) (pos : ∀ z ∈ s, 0 < g.f y z) :
    ∃ D, 0 ≤ D ∧ b d y s + D ≤ s.card * d.H ∧
    ∀ r t, 0 ≤ r → r < t → t ≤ 1 →
      dgap (V T d y r) (part T d y s r t) = b d y s * ((t-r)*g.μ y) ∧
      ∃ a : Depth A, Sparse a ∧ a.cost = b d y s + (t-r)*D ∧
        a.onSub (V T d y r) ≤ part T d y s r t ∧
        ∀ p : Nat.Primes,
          (∀ z ∈ s, ∀ v : Place d.F, v.below ℚ = .finite p →
             seamContact d.F v (d.P y) (d.Q z) = 0) →
          ∀ x, a.Coprm (A.shiftP p x) := by
  obtain ⟨W, disj, prices⟩ := d.guarded y
  choose! τ e pr using fun z hz ↦ prices z (pos z hz)

  -- Distinct places; selection across all edges recovers the whole horizontal joint.
  let S := s.sigma W
  let m z := ∑ v ∈ W z, d.F.mass v
  have weight : b d y s = ∑ z ∈ s, τ z * m z := by
    rw [b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z hz ↦ (pr z hz).weight.symm
  have sel : Selection S Sigma.snd 1 0 (ofSeam (d.P y)) (label d) := by
    refine ⟨?_, .zero, .ofSeam (d.regular_P y), fun i hi ↦
      square d y _ (pos _ (Finset.mem_sigma.mp hi).1)⟩
    rintro ⟨z,v⟩ hz ⟨z',v'⟩ hz' (e : v = v')
    subst v'
    have : z = z' := by
      by_contra ne
      exact Finset.disjoint_left.mp (disj ne) (Finset.mem_sigma.mp hz).2 (Finset.mem_sigma.mp hz').2
    subst z'
    rfl
  have full : T.jointKernel S Sigma.snd 1 0 (ofSeam (d.P y)) (label d) =
      s.inf (horizontal T d y) := by
    rw [jointKernel, lat_zero, Splitting.joint, top_inf_eq, Finset.inf_sigma]
    refine Finset.inf_congr rfl fun z hz ↦ ?_
    rw [← recover T d y z (pos z hz) (pr z hz), jointKernel, lat_zero, Splitting.joint, top_inf_eq]
    rfl

  -- Cost, then price each layer in that selection.
  rw [weight]
  refine ⟨∑ z ∈ s, e z * m z, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun z hz ↦ mul_nonneg (pr z hz).extra
      (Finset.sum_nonneg fun v _ ↦ (d.F.mass_pos v).le)
  · rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    rw [← add_mul]
    exact (pr z hz).small
  intro r t hr rt ht
  obtain ⟨step, cut⟩ := layer T d y S sel hr rt.le ht
  let a (i : Tags d) := A.shiftAt d.F i.2 (τ i.1 + (t-r)*e i.1)
  have h : t-r ∈ Set.Ioc (0:ℝ) 1 := ⟨sub_pos.mpr rt, by linarith⟩
  rw [part, ← full, cut, show V T d y r = _ from (lat_ofSeam ..).symm, step.gap T]
  refine ⟨?_, S.sum a, .sum (fun i _ ↦ .shiftAt ..), ?_, step.pay T a ?_, ?_⟩
  · rw [Finset.sum_mul, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    dsimp only [m, label]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [localContact_seam, linear, (pr z hz).active v hv, d.mu_P]; ring
  · rw [Depth.cost_sum, Finset.sum_sigma, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have nn := add_nonneg (pr z hz).nonneg (mul_nonneg h.1.le (pr z hz).extra)
    simp only [Shift.cost_apply _ nn, Arith.weight_shiftAt, ← Finset.sum_mul, m]
    ring
  · intro i hi
    obtain ⟨hz, hv⟩ := Finset.mem_sigma.mp hi
    exact (step.square i hi).budget T ((pr _ hz).pays _ hv _ h)
  · intro p away x
    refine (Depth.coprm_sum_right fun i hi ↦ ?_).symm
    obtain ⟨hz, hv⟩ := Finset.mem_sigma.mp hi
    exact supports d y _ (pos _ hz) (pr _ hz) hv _ _ (away _ hz) _

private lemma edges :
    ∃ E : Cut (T.obj d.H ⊗ T.obj 1),
      T.diag d.H 1 (d.P y) ⊔ T.diag d.H 1 (d.Q z) ≤ E ∧
      d.H - size E = d.H * g.μ y * g.f y z ∧
      Stable T d y z E ∧ Ferry T E (horizontal T d y z) := by
  rcases (g.f_nonneg y z).eq_or_lt with eq | pos
  · rw [horizontal, _root_.ite_eq_right (not_lt.mpr eq.ge)]
    refine ⟨⊤, le_top, ?_, fun h ↦ (h.ne eq).elim, .top⟩
    rw [size_cut_top, mass_tensor, T.mass_obj, T.mass_obj, posPart_eq_self.mpr d.H_pos.le, ← eq]
    simp
  obtain ⟨D, -, bd, pay⟩ := payment T d y {z} (by simpa)
  have h := base_le T d y z
  specialize pay 0 1 le_rfl zero_lt_one le_rfl
  rw [part, Finset.inf_singleton, vzero, top_inf_eq, sup_eq_right.mpr h,
    dgap_of_le le_top, subdeg_top, deg_eq_zero, horizontal, _root_.ite_eq_left pos] at pay
  obtain ⟨price, a, sp, c, ann, off⟩ := pay
  rw [Depth.onSub_top] at ann
  have rp := d.regular_P y
  have rq := d.regular_Q z
  obtain ⟨E, hE, hf, lim⟩ := mk_edge
    (T.core_kernel 1 rp.nonneg rp.atLevel) (T.core_kernel 1 rq.nonneg rq.atLevel)
    (ratK T rp _) (ratK T rq _) d.H sp ann
  rw [horizontal, _root_.ite_eq_left pos]
  refine ⟨E, hE, ?_, ?_, hf⟩
  · rw [hf.single a ann (by rw [c]; simpa using bd), T.mass_obj, posPart_eq_self.mpr zero_le_one]
    simp only [K, b, Finset.sum_singleton] at price
    linarith only [price]
  · intro _ p away
    have g := lim.comp (run_radix p (off p (by simpa)))
    simpa only [diag, radix, back, Function.comp_def] using g

private lemma erasure (cheap : Cheap T C) (s : Finset (J × Z)) :
    H0 ((s.inf (horizontal T d y) : Subobject _) : A.C) d.H -
      size (T.diag d.H 1 (d.P y)) ≤
    d.H * g.μ y * (max (1 - ∑ z ∈ s, g.f y z) 0 + δ) := by
  let t := s.filter (fun z ↦ 0 < g.f y z)
  have sum : t.sum (g.f y) = s.sum (g.f y) :=
    Finset.sum_filter_of_ne fun z _ nz ↦ lt_of_le_of_ne (g.f_nonneg y z) (Ne.symm nz)
  have joint : s.inf (horizontal T d y) = t.inf (horizontal T d y) := by
    refine le_antisymm (Finset.le_inf fun z hz ↦ Finset.inf_le (Finset.mem_filter.mp hz).1)
      (Finset.le_inf fun z hz ↦ ?_)
    by_cases h : 0 < g.f y z
    · exact Finset.inf_le (Finset.mem_filter.mpr ⟨hz,h⟩)
    · rw [horizontal]
      rw [_root_.ite_eq_right h]
      exact le_top

  obtain ⟨D, nn, -, pay⟩ := payment T d y t (fun _ h ↦ (Finset.mem_filter.mp h).2)
  obtain ⟨a, ha, flat, cost⟩ := d.cost_P y
  have rp := d.regular_P y
  have m := (d.mu_P_lt y).le
  obtain ⟨φ, bd, step⟩ := potential T cheap ha rp m flat
  have sz : H0 (V T d y 1 : A.C) d.H = size (T.diag d.H 1 (d.P y)) := by simp [V, diagK T rp]
  rw [joint, ← sum, ← sz]
  refine (slicing _ (V T d y) φ d.H (g.μ y) (b d y t) D nn (vzero T d y)
    (Finset.le_inf fun z _ ↦ base_le T d y z)
    (fun _ _ hr h ↦ Kmono T (rp.smul hr) (rp.smul (hr.trans h))
      (smul_le_smul_of_nonneg_right h rp.nonneg) _) ?_).trans ?_
  · intro r r' hr h k
    obtain ⟨gap, shift, -, c, paid, -⟩ := pay r r' hr h k
    exact ⟨saturated_sat _, (mass_layer T rp m hr h.le k).trans (by rw [d.mu_P]),
      step r r' hr h k, gap, shift, c, paid⟩
  · rw [d.mu_P] at bd
    have eq : (d.H - b d y t)⁺ = d.H * max (1 - t.sum (g.f y)) 0 := by
      rw [mul_max_of_nonneg _ _ d.H_pos.le, mul_zero, mul_sub, mul_one]
      rfl
    rw [eq]
    linarith only [bd.trans cost]

/-- Edge quotients at once, including exact joint rank. The erasure
bound here is still in original (not normalized) units. -/
theorem incidence (cheap : Cheap T C) :
    ∃ E : I × Y → J × Z → Cut (T.obj d.H ⊗ T.obj 1),
      (∀ y z, T.diag d.H 1 (d.P y) ⊔ T.diag d.H 1 (d.Q z) ≤ E y z) ∧
      (∀ y z, d.H - size (E y z) = d.H * g.μ y * g.f y z) ∧
      (∀ y z, Stable T d y z (E y z)) ∧
      (∀ {ι : Type} (s : Finset ι) (y : ι → I × Y) (z : ι → J × Z),
        size (s.inf fun i ↦ E (y i) (z i)) =
          H0 ((s.inf fun i ↦ horizontal T d (y i) (z i) : Subobject _) : A.C) d.H) ∧
      ∀ y (s : Finset (J × Z)), size (s.inf (E y)) - size (T.diag d.H 1 (d.P y)) ≤
        d.H * g.μ y * (max (1 - ∑ z ∈ s, g.f y z) 0 + δ) := by
  classical
  choose E hE len stable f using edges T d
  have many {ι : Type} (s : Finset ι) (y : ι → I × Y) (z : ι → J × Z) :
      Ferry T (s.inf fun i ↦ E (y i) (z i)) (s.inf fun i ↦ horizontal T d (y i) (z i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using Ferry.top
    | insert i s _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert]
      exact (f _ _).inf ih
  refine ⟨E, hE, len, stable, fun s y z ↦ (many s y z).rank, fun y s ↦ ?_⟩
  rw [(many s (fun _ ↦ y) (fun z ↦ z)).rank]
  exact erasure T d y cheap s

end BSD.P7.Rank

end OAI.NumberTheory.BirchSwinnertonDyer
