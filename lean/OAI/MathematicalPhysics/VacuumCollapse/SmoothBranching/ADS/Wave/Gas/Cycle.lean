module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Wick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GScale

/-!
# Discrete cycle and metric geometry

Reflecting proof; equilibrium lattice solver.
Utilities for reindexing, telescoping, and kernel decay estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Work throughout with a common stack of contracts for these internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped ZoomCalc.GScale KArith
open ZoomCalc Vapor Loom

variable [Request] [Design] [Block] [Loom] [GenericTheory] [SiteTheory]

lemma huge : 1e500 ≤ N := by zprice +sign [N_pos, N_price]

lemma one_le : 1 ≤ N := by gscale [huge]

lemma stride {i j : Site} (h : i < j) : (i : K) + 1 ≤ j :=
  i.int.add_one_le j.int h

lemma last_ne : Site.last ≠ 0 :=
  ne_of_apply_ne Site.val N_pos.ne'

/-! ## Rotation of a suffix -/

variable {i j z : Site} {u v : K}

structure SpinOK (z : Site) (u : K) : Prop where
  int : IntK u
  lo : 0 ≤ u
  hi : u ≤ N+1-z

def rot (z : Site) (u : K) (i : Site) : Site :=
  if i < z then i else
  if (i : K) + u ≤ N then Site.pick (i+u) else Site.pick (i+u-(N+1-z))

namespace SpinOK
lemma inverse (hu : SpinOK z u) : SpinOK z (N+1-z-u) :=
  ⟨((N_int.add .one).sub z.int).sub hu.int, sub_nonneg.mpr hu.hi,
    sub_le_self _ hu.lo⟩

lemma lifts (hu : SpinOK z u) : Lifts (rot z u) := by
  have l := (Site.lifts_val.add (.const u))
  exact (LiftsOn.id.site_lt (.const z)).if_then_else .id
    ((l.int_le_const (fun i _ => i.int.add hu.int) N).if_then_else
      (Site.liftsOn_pick.comp l (fun i _ => i.int.add hu.int))
      (Site.liftsOn_pick.comp (l.sub (.const _)) fun i _ =>
        (i.int.add hu.int).sub ((N_int.add .one).sub z.int)))

lemma address (hu : SpinOK z u) (h : z ≤ i) :
    z ≤ rot z u i ∧
    (rot z u i : K) = if (i : K)+u ≤ N then i+u else i+u-(N+1-z) := by
  have ii := i.int.add hu.int
  rw [rot, ite_eq_right (not_lt.mpr h), ← Site.coe_le_coe]
  split
  next d =>
    rw [Site.pick_coe_ok ii (add_nonneg i.nonneg hu.lo) d]
    exact ⟨(Site.coe_le_coe.mpr h).trans (le_add_of_nonneg_right hu.lo), rfl⟩
  next d =>
    have lo : (z : K) ≤ i+u-(N+1-z) := by karith [N_int.add_one_le ii (lt_of_not_ge d)]
    rw [Site.pick_coe_ok (ii.sub ((N_int.add .one).sub z.int)) (z.nonneg.trans lo)
      (by karith [hu.hi, i.le_N])]
    exact ⟨lo, rfl⟩

lemma cancel (hu : SpinOK z u) (i : Site) :
    rot z (N+1-z-u) (rot z u i) = i := by
  rcases lt_or_ge i z with h|h
  · simp [rot, h]
  obtain ⟨hh, d⟩ := hu.address h
  apply Site.ext
  rw [hu.inverse.address hh |>.2, d]
  split_ifs <;> rename_i c <;> karith [c, Site.coe_le_coe.mpr h, i.le_N]

def perm (hu : SpinOK z u) : Equiv.Perm Site :=
  ⟨rot z u, rot z (N+1-z-u), hu.cancel, fun i => by
    simpa using hu.inverse.cancel i⟩
end SpinOK

lemma all_sites (i : Site) : 0 ≤ i := i.nonneg

def step := rot 0 1

lemma unit_ok : SpinOK 0 1 :=
  ⟨.one, zero_le_one, by simpa using N_pos.le⟩

lemma step_lifts : Lifts step := unit_ok.lifts
lemma step_surj : Function.Surjective step := unit_ok.perm.surjective

@[simp] lemma step_last : step Site.last = 0 := by
  apply Site.ext
  simpa [step, Site.last, not_le.mpr (lt_add_one N)] using (unit_ok.address (all_sites Site.last)).2

lemma step_val (hi : i ≠ Site.last) : (step i : K) = i+1 :=
  (unit_ok.address (all_sites i)).2.trans <|
    ite_eq_left (stride <| lt_of_le_of_ne (Site.le_last i) hi)

/-! ## Oriented lengths -/

def lap (i j : Site) : K := if j < i then 1 else 0
def walk (i j : Site) : K := j-i + lap i j * (N+1)

@[simp] lemma lap_same (i : Site) : lap i i = 0 := ite_eq_right (lt_irrefl i)
@[simp] lemma walk_same (i : Site) : walk i i = 0 := by simp [walk]

lemma lap_add (h : i ≠ j) : lap i j + lap j i = 1 := by
  rcases h.lt_or_gt with h|h <;> simp [lap, h, not_lt.mpr h.le]

lemma walk_add (h : i ≠ j) : walk i j + walk j i = N+1 := by
  unfold walk; karith [lap_add h * (N+1)]

lemma steps_min (i j : Site) : i.steps j = min (walk i j) (walk j i) := by
  wlog hij : j ≤ i
  · rw [Site.steps_comm, this j i (lt_of_not_ge hij).le, min_comm]
  obtain rfl|h := hij.eq_or_lt
  · simp
  rw [Site.steps, abs_of_nonneg (sub_nonneg.mpr (Site.coe_le_coe.mpr hij)), min_comm]
  simp [walk, lap, h, not_lt.mpr hij]
  congr 1; karith

lemma steps_walk (i j : Site) : i.steps j ≤ walk i j := by
  rw [steps_min]; exact min_le_left _ _
lemma walk_nn (i j : Site) : 0 ≤ walk i j := (i.steps_nonneg j).trans (steps_walk i j)
lemma walk_one (h : i ≠ j) : 1 ≤ walk i j := (Site.one_le_steps h).trans (steps_walk i j)
lemma walk_top (i j : Site) : walk i j ≤ N := by
  by_cases h : i = j
  · rw [h, walk_same]; exact N_pos.le
  karith [walk_one (Ne.symm h), walk_add h]

@[simp] lemma walk_step (i : Site) : walk i (step i) = 1 := by
  by_cases hi : i = Site.last
  · subst i
    have h : (0 : Site) < Site.last := N_pos
    rw [step_last, walk, lap, ite_eq_left h, Site.coe_zero, Site.last, Site.coe_mk]
    karith
  rw [walk, lap, ite_eq_right, step_val hi]; karith
  rw [← Site.coe_lt_coe, step_val hi]
  karith

lemma step_ne (i : Site) : step i ≠ i := by
  intro e; simpa [e] using walk_step i

@[simp] lemma steps_step (i : Site) : i.steps (step i) = 1 :=
  le_antisymm ((steps_walk ..).trans_eq (walk_step i)) (Site.one_le_steps (step_ne i).symm)

/-- Membership in the walk i to j (edge at l is used). -/
def edge (i j l : Site) : K := lap j l - lap i l + lap i j

lemma edge_id (i j l : Site) :
    walk i l + edge i j l * (N+1) = walk i j + walk j l := by
  unfold edge walk; karith

lemma edge_bit (i j l : Site) : edge i j l = 0 ∨ edge i j l = 1 := by
  have p := N_pos
  have v (a b : Site) : IntK (lap a b) := by
    unfold lap; split; exact .one; exact .zero
  have e : IntK (edge i j l) := ((v _ _).sub (v _ _)).add (v _ _)
  have t : 0 < N+1 := by karith [p]
  have w := edge_id i j l
  rcases lt_trichotomy (edge i j l) 0 with h|h|h
  · exfalso
    karith [e.add_one_le .zero h * t, w, walk_top i l, walk_nn i j, walk_nn j l]
  · exact .inl h
  · right
    have lo := IntK.zero.add_one_le e h
    rw [zero_add] at lo
    refine le_antisymm ?_ lo
    apply le_of_not_gt
    intro hi
    karith [IntK.one.add_one_le e hi * t, w, walk_nn i l, walk_top i j, walk_top j l]

lemma edge_nn (i j l : Site) : 0 ≤ edge i j l := by
  rcases edge_bit i j l with h | h <;> simp [h]

lemma edge_before {l : Site} (h : edge i j l ≠ 0) : walk i l + 1 ≤ walk i j := by
  karith [(edge_bit ..).resolve_left h * (N+1), walk_top j l, edge_id i j l]

lemma edge_step_out (h : j ≠ i) : edge i (step i) j = 0 := by
  by_contra hn; karith [edge_before hn, walk_one h.symm, walk_step i]

lemma lap_step (h : j ≠ i) : lap i (step i) + lap (step i) j = lap i j := by
  have := edge_step_out h
  unfold edge at this; karith [this]

@[simp] lemma edge_step_in (i : Site) : edge i (step i) i = 1 := by
  rw [edge, lap_same, sub_zero, lap_add (step_ne i)]

/-! ## Summing on sites -/

section
variable {f g : Site → K}

lemma m_congr (h : ∀ i, f i = g i) : mass f = mass g :=
  congrArg _ (funext h)

lemma m_neg (f : Site → K) : mass (fun i => -f i) = -mass f :=
  integralZ_neg ..

lemma m_add (f g : Site → K) : mass (fun i => f i + g i) = mass f + mass g :=
  integralZ_add ..

lemma m_sub (f g : Site → K) : mass (fun i => f i - g i) = mass f - mass g :=
  integralZ_sub ..

lemma m_mul (c : K) (f : Site → K) : mass (fun i => c * f i) = c * mass f :=
  integralZ_const_mul ..

lemma m_mulR (c : K) (f : Site → K) : mass (fun i => f i * c) = mass f * c :=
  integralZ_mul_const ..

lemma m_div (c : K) (f : Site → K) : mass (fun i => f i / c) = mass f / c := by
  simp only [div_eq_mul_inv, m_mulR]

lemma m_const (c : K) : mass (fun _ => c) = (N+1) * c := siteZ_const c

lemma m_spike (i : Site) (c : K) : mass (fun j => if j = i then c else 0) = c :=
  siteZ_spike ..

lemma m_mono (hf : Lifts f) (hg : Lifts g) (h : ∀ i, f i ≤ g i) : mass f ≤ mass g :=
  integralZ_mono (hf.integrableZ _) (hg.integrableZ _) fun i _ => h i

lemma m_nn (hf : Lifts f) (h : ∀ i, 0 ≤ f i) : 0 ≤ mass f :=
  integralZ_nonneg (hf.integrableZ _) fun i _ => h i

lemma m_abs (hf : Lifts f) (hg : Lifts g) (h : ∀ i, |f i| ≤ g i) : |mass f| ≤ mass g :=
  abs_le'.mpr ⟨m_mono hf hg (fun i => (abs_le'.mp (h i)).1),
    (m_neg _).symm.trans_le <| m_mono hf.neg hg (fun i => (abs_le'.mp (h i)).2)⟩

lemma mass_edge (i j : Site) : mass (edge i j) = walk i j := by
  have e (k : Site) : mass (lap k) = k := siteZ_past_one k
  unfold edge
  rw [m_add, m_sub, e, e, m_const, mul_comm]
  rfl

def leg (i j : Site) (f : Site → K) := mass (fun l => edge i j l * f l)

lemma leg_const (i j : Site) (c : K) :
    leg i j (fun _ => c) = walk i j * c := by rw [leg, m_mulR, mass_edge]

lemma leg_step (i : Site) (f : Site → K) : leg i (step i) f = f i := by
  refine (siteZ_single i (f := fun l => edge i (step i) l * f l)
    (fun j h => by rw [edge_step_out h, zero_mul])).trans ?_
  rw [edge_step_in, one_mul]

lemma lap_lifts (i : Site) : Lifts (lap i) :=
  (LiftsOn.id.site_lt (.const i)).if_then_else (.const _) (.const _)

lemma edge_lifts (i j : Site) : Lifts (edge i j) :=
  ((lap_lifts j).sub (lap_lifts i)).add (.const _)

lemma leg_mono (hf : Lifts f) (hg : Lifts g) (h : ∀ l, edge i j l ≠ 0 → f l ≤ g l) :
    leg i j f ≤ leg i j g := by
  apply m_mono ((edge_lifts ..).mul hf) ((edge_lifts ..).mul hg)
  intro l
  by_cases hl : edge i j l = 0
  · simp [hl]
  exact mul_le_mul_of_nonneg_left (h l hl) (edge_nn ..)

lemma leg_sub (i j : Site) (f g : Site → K) :
    leg i j (fun l => f l - g l) = leg i j f - leg i j g := by
  simp only [leg, mul_sub, m_sub]

lemma leg_div (i j : Site) (f : Site → K) (c : K) :
    leg i j (fun l => f l / c) = leg i j f / c := by
  simp only [leg, ← mul_div_assoc, m_div]

lemma leg_diff {c : K} (hf : Lifts f) (hg : Lifts g)
    (h : ∀ l, edge i j l ≠ 0 → f l - g l ≤ c) :
    leg i j f - leg i j g ≤ walk i j * c := by
  rw [← leg_const, ← leg_sub]
  exact leg_mono (hf.sub hg) (.const _) h

lemma leg_abs_diff {c : K} (hf : Lifts f) (hg : Lifts g)
    (h : ∀ l, edge i j l ≠ 0 → |f l - g l| ≤ c) :
    |leg i j f - leg i j g| ≤ walk i j * c :=
  abs_sub_le_iff.mpr ⟨leg_diff hf hg (fun l e => (abs_sub_le_iff.mp (h l e)).1),
    leg_diff hg hf (fun l e => (abs_sub_le_iff.mp (h l e)).2)⟩

def past (i : Site) (f : Site → K) := mass (fun j => lap i j * f j)

lemma leg_past (i j : Site) (f : Site → K) :
    leg i j f = past j f - past i f + lap i j * mass f := by
  simp only [leg, edge, add_mul, sub_mul, m_add, m_sub, m_mul]
  rfl

@[simp] lemma past_zero (f : Site → K) : past 0 f = 0 := by
  refine (m_congr (g := fun _ => 0) (f := fun j => lap 0 j * f j) fun j => ?_).trans ?_
  · rw [lap, ite_eq_right (not_lt.mpr (all_sites j)), zero_mul]
  · rw [m_const, mul_zero]

/-! ## Decay -/

def n (i j : Site) := 1 + i.steps j

lemma n_range (i j : Site) : n i j ∈ Set.Icc 1 (2*N) := by
  unfold n; constructor
  · karith [i.steps_nonneg j]
  · karith [steps_walk i j, walk_top i j, one_le]

lemma to_center (i : Site) : SpinOK 0 i :=
  ⟨i.int, i.nonneg, by rw [Site.coe_zero]; karith [i.le_N]⟩

lemma at_center (i j : Site) :
    i.steps (rot 0 i j) = min (j : K) j.flip := by
  rw [Site.steps, (to_center i).address (all_sites j) |>.2, Site.coe_zero]
  suffices h : min (j : K) j.flip = min (j : K) (N+1-j) by
    rw [h]
    split
    · rw [abs_of_nonpos (by karith [j.nonneg]), show -(i-(j+i : K)) = j from by karith]
    · rw [abs_of_nonneg (by karith [j.le_N]), min_comm]
      congr 1 <;> karith
  by_cases h : j = 0
  · simp [h, add_nonneg N_pos.le zero_le_one]
  rw [Site.flip_val h]

private def primitive (x : K) := -(10 / x.sqrt)

private lemma primitive_delta {x : K} (hx : 1 ≤ x) :
    1 / x.sqrt^3 ≤ primitive (x+1) - primitive x := by
  have d : ((x+1).sqrt - x.sqrt) * ((x+1).sqrt + x.sqrt) = 1 := by
    karith [K.sq_sqrt (a := x) (by karith [hx]), K.sq_sqrt (a := x+1) (by karith [hx])]
  rw [primitive, primitive, neg_sub_neg,
    div_sub_div _ _ (ne_of_gt (by gscale [hx])) (ne_of_gt (by gscale [hx])), mul_comm x.sqrt 10,
    ← mul_sub]
  gscale [d, hx]

lemma decay {C H : K} {i : Site} (hh : 0 ≤ H) (hc : 0 ≤ C) (hf : Lifts f)
    (h : ∀ j, f j ≤ C / (n i j + H).sqrt^3) :
    mass f ≤ 20 * C / (1+H).sqrt := by
  let y (j : Site) := 1 + (j : K) + H
  let a (j : Site) := primitive (y j)
  let b (j : Site) := primitive (y j + 1)
  let d (j : Site) := b j - a j
  have yl (j : Site) : 1 ≤ y j := by unfold y; karith [hh, j.nonneg]
  have dn (j : Site) : 0 ≤ d j :=
    (le_trans (by gscale [yl j]) (primitive_delta (yl j)))
  have ly : Lifts y := ((LiftsOn.const _).add Site.lifts_val).add (.const _)
  have la : Lifts a := ((LiftsOn.const _).div ly.sqrt (fun j _ => ne_of_gt (by gscale [yl j]))).neg
  have lb : Lifts b :=
    ((LiftsOn.const _).div (ly.add (.const 1)).sqrt (fun j _ => ne_of_gt (by gscale [yl j]))).neg
  have ld : Lifts d := lb.sub la
  have md : mass d ≤ 10 / (1+H).sqrt := by
    have e : mass d = b Site.last - a 0 :=
      siteZ_tel la fun j k p => congrArg primitive (by unfold y; karith [p])
    have n : b Site.last ≤ 0 := by unfold b primitive; gscale [yl Site.last]
    rw [e]; unfold a y primitive
    rw [Site.coe_zero, add_zero]
    karith [n]
  calc
    mass f = mass (fun j => f (rot 0 i j)) :=
      (integral_siteZ_reindex _ (to_center i).perm hf (to_center i).lifts).symm
    _ ≤ mass (fun j => C * (d j + d j.flip)) := by
      apply m_mono ((to_center i).lifts.post hf) ((LiftsOn.const _).mul
        (ld.add (Site.lifts_flip.post ld)))
      intro j
      refine (h _).trans ?_
      rw [n, at_center, ← mul_one_div]
      apply mul_le_mul_of_nonneg_left _ hc
      rcases min_choice (j : K) j.flip with p|p
      · rw [p]; exact (primitive_delta (yl j)).trans (le_add_of_nonneg_right (dn _))
      · rw [p]; exact (primitive_delta (yl j.flip)).trans (le_add_of_nonneg_left (dn _))
    _ ≤ _ := by
      rw [m_mul, m_add, show mass (fun j => d j.flip) = mass d from siteZ_flip ld]
      karith [hc * md]

lemma decay_abs {C H : K} {i : Site} (hh : 0 ≤ H) (hc : 0 ≤ C) (hf : Lifts f)
    (h : ∀ j, |f j| ≤ C / (n i j + H).sqrt^3) :
    |mass f| ≤ 20 * C / (1+H).sqrt :=
  abs_le'.mpr ⟨decay hh hc hf fun j => (abs_le'.mp (h j)).1,
    (m_neg _).symm.trans_le <| decay hh hc hf.neg fun j => (abs_le'.mp (h j)).2⟩

lemma at_zero {C : K} {i : Site} (hc : 0 ≤ C) (hf : Lifts f)
    (h : ∀ j, f j ≤ C / (n i j).sqrt^3) : mass f ≤ 20 * C := by
  simpa using decay (i := i) le_rfl hc hf (fun j => by simpa using h j)

/-! ## Locality weight -/

abbrev η : K := 1e-100

def w (i j : Site) := 1 + η * (i.steps j).sqrt

lemma w_lower (i j : Site) : 1 ≤ w i j := by unfold w; gscale

lemma w_n (i j : Site) : w i j ≤ 2 * (n i j).sqrt := by
  unfold w n; gscale [i.steps_nonneg j]

lemma w_top (i j : Site) : w i j ≤ 2 * η * N.sqrt := by
  have h := (steps_walk i j).trans (walk_top i j)
  unfold w; gscale [i.steps_nonneg j, h, huge]

@[simp] lemma w_self (i : Site) : w i i = 1 := by simp [w]

lemma w_lifts (i : Site) : Lifts (w i) :=
  (LiftsOn.const 1).add ((LiftsOn.const η).mul (Site.lifts_steps_left i).sqrt)

lemma w_triangle (i j k : Site) : w i k ≤ w i j * w j k := by
  have ha := i.steps_nonneg j
  have hb := j.steps_nonneg k
  have hc := i.steps_nonneg k
  have sa := K.sqrt_nonneg (i.steps j)
  have sb := K.sqrt_nonneg (j.steps k)
  have h : (i.steps k).sqrt ≤ (i.steps j).sqrt + (j.steps k).sqrt := by
    apply le_of_sq_le_sq _ (add_nonneg sa sb)
    karith [K.sq_sqrt ha, K.sq_sqrt hb, K.sq_sqrt hc, sa * sb, i.steps_triangle j k]
  have e : 0 ≤ η := by gscale
  unfold w; karith [e * h, e * sa * e * sb]

end

/-! ## Positive normalized gaps and associated dial -/

lemma circle : K.pi ∈ Set.Icc 2 4 :=
  ⟨by simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.two_le_pi,
    by simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four⟩

/-- Used at positive arguments. -/
def sinc (x : K) := x.sin / x

lemma sinc_mul {x : K} (hx : 0 < x) : sinc x * x = x.sin :=
  div_mul_cancel₀ _ hx.ne'

lemma sinc_lip {x y : K} (hx : x ∈ Set.Ioc 0 K.pi) (hy : y ∈ Set.Ioc 0 K.pi) :
    |sinc y - sinc x| ≤ 100 * |y-x| := by
  wlog h : x ≤ y
  · rw [abs_sub_comm, abs_sub_comm y]
    exact this hy hx (lt_of_not_ge h).le
  let d := y-x
  have hd : d ∈ Set.Icc 0 y := ⟨sub_nonneg.mpr h, sub_le_self _ hx.1.le⟩
  have p : (1 - sinc x) * x = x - x.sin := by karith [sinc_mul hx.1]
  have q : |1 - sinc x| ≤ x := by gscale [hx, p, circle, K.abs_sub_sin_le x]
  have e : (sinc y - sinc x)*y = -x.sin*(1-d.cos) - (1-x.cos)*d.sin +
      ((1 - sinc x)*d - (d-d.sin)) := by
    have r := K.sin_add x (y-x)
    rw [add_sub_cancel] at r
    unfold d; karith [r, sinc_mul hx.1, sinc_mul hy.1]
  change _ ≤ 100 * |d|
  gscale [e, hx, hy, h, hd, q, circle, K.abs_sin_le_abs x, K.abs_sin_le_abs d,
    K.abs_one_sub_cos_le d, K.abs_one_sub_cos_le x, K.abs_sub_sin_le d]

abbrev Vec := Site → K

def base (i : Site) : K := if i = 0 ∨ i = Site.last then 1/2 else 1

lemma base_lifts : Lifts base :=
  ((LiftsOn.id.site_eq (.const _)).or (LiftsOn.id.site_eq (.const _))).if_then_else
    (.const _) (.const _)

lemma base_range (i : Site) : base i ∈ Set.Icc (1/2) 1 := by
  rw [base]; split <;> constructor <;> karith

structure Box (x : Vec) : Prop where
  lifts : Lifts x
  close (i : Site) : |x i - 1| ≤ η

def H (x : Vec) (i : Site) := base i * x i
def k (x : Vec) := spacing (H x)
def Q (x : Vec) (i : Site) := k x * past i (H x)
def angle (x : Vec) (i j : Site) := k x * leg i j (H x)
def sine (x : Vec) (i j : Site) := (angle x i j).sin
def cot (x : Vec) (i j : Site) :=
  let t := Q x i - Q x j
  k x * (t.cos / t.sin)

variable {x : Vec}

namespace Box

lemma lift_H (g : Box x) : Lifts (H x) := base_lifts.mul g.lifts

lemma x_range (g : Box x) (i : Site) : x i ∈ Set.Icc 0.9 1.1 := by
  have := abs_le.mp (g.close i)
  have h : η ≤ 0.1 := by gscale
  constructor <;> karith [this, h]

variable (g : Box x)
include g

lemma H_range (i : Site) : H x i ∈ Set.Icc 0.4 1.2 := by
  unfold H; constructor <;> gscale [g.x_range i, base_range i]

lemma total : mass (H x) ∈ Set.Icc (0.4 * N) (2*N) := by
  have a := m_mono (.const _) g.lift_H (fun i => (g.H_range i).1)
  have b := m_mono g.lift_H (.const _) (fun i => (g.H_range i).2)
  rw [m_const] at a b
  have d : 10 ≤ N := by gscale [huge]
  constructor <;> karith [a, b, d]

lemma total_pos : 0 < mass (H x) := by gscale [g.total, N_pos]

lemma period : k x * mass (H x) = K.pi :=
  div_mul_cancel₀ _ g.total_pos.ne'

lemma k_range : k x ∈ Set.Icc (1/N) (10/N) := by
  constructor <;> gscale [g.period, g.total, N_pos, circle]

lemma k_pos : 0 < k x := by gscale [g.k_range, N_pos]

lemma leg_range (i j : Site) :
    leg i j (H x) ∈ Set.Icc (walk i j * 0.4) (walk i j * 1.2) := by
  rw [← leg_const, ← leg_const]
  exact ⟨leg_mono (.const _) g.lift_H (fun l _ => (g.H_range l).1),
    leg_mono g.lift_H (.const _) (fun l _ => (g.H_range l).2)⟩

lemma angle_eq (i j : Site) :
    angle x i j = Q x j - Q x i + lap i j * K.pi := by
  rw [angle, leg_past, Q, Q, ← g.period]; karith

lemma angle_add (h : i ≠ j) : angle x i j + angle x j i = K.pi := by
  karith [g.angle_eq i j, g.angle_eq j i, lap_add h * K.pi]

lemma angle_pos (h : i ≠ j) : 0 < angle x i j := by
  unfold angle; gscale [walk_one h, g.k_pos, g.leg_range i j]

lemma angle_lt (h : i ≠ j) : angle x i j < K.pi := by
  karith [g.angle_add h, g.angle_pos h.symm]

lemma angle_range (i j : Site) : angle x i j ∈ Set.Ico 0 K.pi := by
  by_cases h : i = j
  · simpa [h, g.angle_eq] using K.pi_pos
  exact ⟨(g.angle_pos h).le, g.angle_lt h⟩

lemma sine_nn (i j : Site) : 0 ≤ sine x i j :=
  K.sin_nonneg_of_nonneg_of_le_pi (g.angle_range i j).1 (g.angle_range i j).2.le

lemma sine_symm (i j : Site) : sine x j i = sine x i j := by
  by_cases h : i = j
  · rw [h]
  rw [sine, show angle x j i = K.pi - angle x i j from by karith [g.angle_add h], K.sin_pi_sub]
  rfl

lemma abs_sine (i j : Site) : |(Q x i - Q x j).sin| = sine x i j := by
  rw [← g.sine_symm, ← abs_of_nonneg (g.sine_nn j i), sine, g.angle_eq, lap]
  split <;> simp [K.sin_add_pi]

lemma sine_range (i j : Site) :
    sine x i j ∈ Set.Icc (k x * i.steps j / 5) (1.5 * k x * i.steps j) := by
  constructor
  · wlog h : angle x i j ≤ K.pi/2
    · have ne : i ≠ j := by
        rintro rfl; simp [g.angle_eq] at h; karith [h, K.pi_pos]
      rw [Site.steps_comm, ← g.sine_symm]
      exact this g j i (by karith [h, g.angle_add ne])
    have a : angle x i j ≤ 2 * sine x i j := by
      rw [← abs_of_nonneg (g.sine_nn i j), sine]
      apply (le_abs_self _).trans
      exact K.abs_le_two_abs_sin <| (abs_of_nonneg (g.angle_range i j).1).trans_le h
    unfold angle at a
    gscale [a, g.leg_range i j, steps_walk i j, i.steps_nonneg j, g.k_pos]
  · wlog h : i.steps j = walk i j
    · rw [Site.steps_comm, ← g.sine_symm]
      apply this g; rw [Site.steps_comm]
      rw [steps_min] at h ⊢
      exact (min_choice ..).resolve_left h
    rw [h]
    unfold sine angle
    gscale [K.abs_sin_le_abs (k x * leg i j (H x)), g.k_pos, g.leg_range i j, walk_nn i j]

lemma sine_pos (h : i ≠ j) : 0 < sine x i j := by
  gscale [g.sine_range i j, g.k_pos, Site.one_le_steps h]

lemma regular (h : i ≠ j) : (Q x i - Q x j).sin ≠ 0 :=
  abs_pos.mp <| (g.abs_sine i j).symm ▸ g.sine_pos h

lemma lift_Q : Lifts (Q x) := by
  apply (LiftsOn.const _).mul
  apply liftsOn_siteZ
  exact ((LiftsOn.id.snd.site_lt LiftsOn.id.fst).if_then_else (.const _) (.const _)).mul
    (LiftsOn.id.snd.post g.lift_H)

lemma dial : Dial (Q x) where
  lifts := g.lift_Q
  zero := by simp [Q]
  range i := by
    have e := g.angle_range 0 i
    rw [g.angle_eq, lap, ite_eq_right (not_lt.mpr (all_sites i))] at e
    simpa [Q] using e
  inc i j h := by
    have := g.angle_pos h.ne
    rw [g.angle_eq, lap, ite_eq_right (not_lt.mpr h.le)] at this
    karith [this]
  sin i j := by
    rw [g.abs_sine]
    constructor <;> gscale [g.sine_range i j, g.k_range, N_pos, i.steps_nonneg j]

lemma cot_angle (i j : Site) :
    cot x i j = -k x * (angle x i j).cos / sine x i j := by
  rw [cot, sine, g.angle_eq, lap, ← neg_sub (Q x j) (Q x i)]
  split <;> simp [K.sin_add_pi, K.cos_add_pi, -neg_sub, div_eq_mul_inv] <;> karith

lemma cot_angle_mul (h : i ≠ j) :
    cot x i j * sine x i j = -k x * (angle x i j).cos := by
  rw [g.cot_angle, div_mul_cancel₀ _ (g.sine_pos h).ne']

end Box

@[simp] lemma cot_self (x : Vec) (i : Site) : cot x i i = 0 := by simp [cot]

lemma cot_skew (x : Vec) (i j : Site) : cot x j i = -cot x i j := by
  unfold cot
  rw [← neg_sub (Q x i)]
  simp [div_neg, -neg_sub]

namespace Box
variable (g : Box x)
include g

lemma cot_bound (i j : Site) : |cot x i j| ≤ 10 / n i j := by
  by_cases h : i = j
  · simp [h, n]
  rw [g.cot_angle, n]
  gscale [K.abs_cos_le_one (angle x i j), g.sine_range i j, g.k_pos, Site.one_le_steps h]

lemma cot_small (i j : Site) : |cot x i j| ≤ 10 := by
  gscale [g.cot_bound i j, n_range i j]

lemma square_mul (h : i ≠ j) :
    ((cot x i j)^2 + k x ^ 2)*sine x i j ^ 2 = k x ^ 2 := by
  rw [add_mul, ← mul_pow, g.cot_angle_mul h, sine]
  karith [K.sin_sq_add_cos_sq (angle x i j) * (k x)^2]

private lemma raw_triple (s t r : K) (e : r = s+t)
    (hs : s.sin ≠ 0) (ht : t.sin ≠ 0) (hr : r.sin ≠ 0) :
    let c := fun u : K => k x * (u.cos / u.sin)
    c s * c r - c s * c t + c r * c t + k x ^ 2 = 0 := by
  dsimp
  field_simp
  rw [e, K.sin_add, K.cos_add]
  karith

lemma triple {l : Site} (h : i ≠ j) (d : i ≠ l) (b : j ≠ l) :
    cot x i j * cot x i l - cot x i j * cot x j l +
    cot x i l * cot x j l + k x ^ 2 = 0 :=
  g.raw_triple _ _ _ (by karith) (g.regular h) (g.regular b) (g.regular d)

lemma adjacent (h : i ≠ j) (d : step i ≠ j) :
    (cot x (step i) j - cot x i j)*sine x i j*sine x (step i) j =
      -k x * sine x i (step i) := by
  have e : angle x i (step i) = angle x i j - angle x (step i) j := by
    rw [g.angle_eq, g.angle_eq, g.angle_eq]; karith [lap_step h.symm * K.pi]
  have s : sine x i (step i) = sine x i j * (angle x (step i) j).cos -
      (angle x i j).cos * sine x (step i) j := by
    unfold sine; rw [e, K.sin_sub]
  rw [s]
  karith [g.cot_angle_mul h * sine x (step i) j, g.cot_angle_mul d * sine x i j]

lemma cot_lt (h : i ≠ j) (d : step i ≠ j) :
    cot x (step i) j < cot x i j := by
  apply sub_neg.mp
  gscale [g.adjacent h d, g.sine_pos h, g.sine_pos d, g.sine_pos (step_ne i).symm, g.k_pos]

end Box

/-! ## Metric variation

Compare two profiles, with the error weighted from a root edge i
by `w i`. For contraction we need a **one-sided** estimate:

* If positive gap variation at i nearly saturates,
  all short lengths *relative to this gap* can only decrease
  (to leading order).
* Thus for any nearby j, the ratios U (wavenumber times gap over
  separation sine) can only increase, again to leading order.

Here, U is about 1/n where n is 1 + step distance. Relative errors
are allowed to grow like √n.
-/

structure Drift (x y : Vec) (i : Site) (δ : K) : Prop where
  first : Box x
  second : Box y
  nn : 0 ≤ δ
  bound (j : Site) : |x j - y j| ≤ δ * w i j

def loss (x y : Vec) (i : Site) (δ : K) := δ - (x i - y i)
def slack (x y : Vec) (i : Site) (δ : K) := loss x y i δ + η*δ

def U (x : Vec) (i a b : Site) := k x * H x i / sine x a b

variable {y : Vec} {a b : Site} {δ : K}

lemma Box.U_symm (g : Box x) (i a b : Site) : U x i b a = U x i a b := by
  rw [U, g.sine_symm]; rfl

lemma Box.U_range (g : Box x) (i : Site) (h : a ≠ b) :
    U x i a b ∈ Set.Icc (1/(4*a.steps b)) (10 / a.steps b) := by
  unfold U
  constructor <;> gscale [g.k_pos, g.sine_range a b, g.H_range i, Site.one_le_steps h]

lemma Box.sinc_range (g : Box x) (h : a ≠ b) :
    sinc (angle x a b) ∈ Set.Ioc 0 1 := by
  rw [sinc, ← sine]
  have hi : |sine x a b| ≤ |angle x a b| := K.abs_sin_le_abs _
  constructor <;> gscale [hi, g.sine_pos h, g.angle_pos h]

lemma Box.U_inverse (g : Box x) (i : Site) (h : a ≠ b) :
    (leg a b (H x) / H x i * sinc (angle x a b)) * U x i a b = 1 := by
  have s := g.sine_pos h
  have e : H x i ≠ 0 := ne_of_gt (by gscale [g.H_range i])
  unfold U
  field_simp
  have t := sinc_mul (g.angle_pos h)
  rw [← sine] at t
  unfold angle at *
  karith [t]

namespace Drift

variable (d : Drift x y i δ)
include d

lemma symm : Drift y x i δ :=
  ⟨d.second, d.first, d.nn, fun j => (abs_sub_comm ..).trans_le (d.bound j)⟩

lemma core : |x i - y i| ≤ δ := by simpa using d.bound i

lemma loss_nn : 0 ≤ loss x y i δ := sub_nonneg.mpr (abs_le.mp d.core).2

lemma loss_slack : loss x y i δ ≤ slack x y i δ :=
  le_add_of_nonneg_right (by gscale [d.nn])

lemma budget :
    0 ≤ δ ∧ 0 ≤ slack x y i δ ∧ η*δ ≤ slack x y i δ ∧ slack x y i δ ≤ 4*δ := by
  refine ⟨d.nn, d.loss_nn.trans d.loss_slack, le_add_of_nonneg_left d.loss_nn, ?_⟩
  unfold slack loss
  gscale [d.nn, d.core]

lemma gap (j : Site) : |H x j - H y j| ≤ δ * w i j := by
  rw [H, H, ← mul_sub]
  gscale [d.bound j, base_range j, d.nn, w_lower i j]

lemma at_root : |H x i - H y i| ≤ δ := by simpa using d.gap i

lemma gap_top (j : Site) : |H x j - H y j| ≤ 2 * η * δ * N.sqrt := by
  gscale [d.gap j, d.nn, w_lower i j, w_top i j, N_pos]

lemma frequency : |k x - k y| ≤ 1e3 * η * δ / N.sqrt := by
  have h := m_abs (d.first.lift_H.sub d.second.lift_H) (.const _) d.gap_top
  rw [m_sub, m_const] at h
  have e : (k x - k y)*mass (H y) = -k x * (mass (H x) - mass (H y)) := by
    karith [d.first.period, d.second.period]
  gscale [h, e, d.first.k_range, d.second.total, one_le, d.nn]

private lemma angle_short (h : a.steps b = walk a b) :
    |angle x a b - angle y a b| ≤ 1e4 * η * δ * (a.steps b).sqrt := by
  have p := leg_abs_diff (i := a) (j := b) d.first.lift_H d.second.lift_H (fun j _ => d.gap_top j)
  rw [angle, angle, h, show k x * _ - k y * _ =
    (k x-k y)*leg a b (H x) + k y * (leg a b (H x) - leg a b (H y)) from by karith]
  gscale [p, d.first.leg_range a b, d.second.k_range, d.frequency, walk_nn a b, walk_top a b, N_pos, d.nn]

lemma separation (h : a ≠ b) :
    |angle x a b - angle y a b| ≤ 1e4 * η * δ * (a.steps b).sqrt := by
  rcases (show a.steps b = walk a b ∨ a.steps b = walk b a from
    (steps_min ..).symm ▸ min_choice ..) with p|p
  · exact d.angle_short p
  · rw [show angle x a b - angle y a b = -(angle x b a - angle y b a) from by
      karith [d.first.angle_add h, d.second.angle_add h], abs_neg, Site.steps_comm]
    exact d.angle_short ((Site.steps_comm ..).trans p)

lemma sinc_change (h : a ≠ b) :
    |sinc (angle x a b) - sinc (angle y a b)| ≤ 1e6 * η * δ * (a.steps b).sqrt := by
  refine (sinc_lip ⟨d.second.angle_pos h, (d.second.angle_lt h).le⟩
    ⟨d.first.angle_pos h, (d.first.angle_lt h).le⟩).trans ?_
  karith [d.separation h]

private lemma ratio_gap {l : Site} {m : K} (hm : 1 ≤ m) (hl : i.steps l ≤ 4*m) :
    H x l / H x i - H y l / H y i ≤ 1e3 * slack x y i δ * m.sqrt := by
  have a : x l - y l - δ ≤ δ * η * (i.steps l).sqrt := by
    have := (abs_le.mp (d.bound l)).2
    unfold w at this; karith [this]
  have e : H x l * H y i - H y l * H x i = base l * base i *
      ((x l-y l-δ)*y i + loss x y i δ * y l + δ*((y i-1)-(y l-1))) := by
    unfold H loss; karith
  have p := d.first.H_range i
  have q := d.second.H_range i
  rw [div_sub_div _ _ (ne_of_gt (by gscale [p])) (ne_of_gt (by gscale [q])),
    mul_comm (H x i) (H y l), e]
  gscale [base_range l, base_range i, a, d.second.close i, d.second.close l, d.loss_slack,
    d.budget, d.second.x_range i, d.second.x_range l, i.steps_nonneg l, hl, hm, p, q]

private lemma ratio_leg (h : a ≠ b) (hs : a.steps b = walk a b) (hi : i.steps a ≤ 2*a.steps b) :
    leg a b (H x) / H x i - leg a b (H y) / H y i ≤
      a.steps b * (1e3 * slack x y i δ * (a.steps b).sqrt) := by
  nth_rw 1 [hs]
  rw [← leg_div, ← leg_div]
  apply leg_diff
  · simp only [div_eq_mul_inv]; exact d.first.lift_H.mul (.const _)
  · simp only [div_eq_mul_inv]; exact d.second.lift_H.mul (.const _)
  intro l e
  apply d.ratio_gap (Site.one_le_steps h)
  karith [i.steps_triangle a l, steps_walk a l, edge_before e, hi, hs, Site.one_le_steps h]

private lemma U_short (h : a ≠ b) (hs : a.steps b = walk a b) (hi : i.steps a ≤ 2*a.steps b) :
    U y i a b - U x i a b ≤ 1e10 * slack x y i δ / (a.steps b).sqrt := by
  rw [show U y i a b - U x i a b = U x i a b * U y i a b *
      ((leg a b (H x) / H x i - leg a b (H y) / H y i) * sinc (angle x a b) +
        leg a b (H y) / H y i * (sinc (angle x a b)-sinc (angle y a b))) from by
    karith [d.first.U_inverse i h * U y i a b, d.second.U_inverse i h * U x i a b]]
  gscale [d.ratio_leg h hs hi, d.first.U_range i h, d.second.U_range i h, d.budget,
    d.first.sinc_range h, d.second.leg_range a b, d.second.H_range i, d.sinc_change h,
    hs, Site.one_le_steps h]

lemma U_change (h : a ≠ b) (hi : i.steps a ≤ 1) :
    U y i a b - U x i a b ≤ 1e10 * slack x y i δ / (a.steps b).sqrt := by
  rcases (show a.steps b = walk a b ∨ a.steps b = walk b a from
    (steps_min ..).symm ▸ min_choice ..) with p|p
  · exact d.U_short h p (by karith [hi, Site.one_le_steps h])
  · rw [← d.first.U_symm, ← d.second.U_symm, Site.steps_comm]
    apply d.U_short h.symm ((Site.steps_comm ..).trans p)
    rw [Site.steps_comm b]
    karith [hi, i.steps_triangle a b, Site.one_le_steps h]

end Drift

lemma Box.cot_times (g : Box x) (i j : Site) :
    cot x i j * H x i = -(angle x i j).cos * U x i i j := by
  rw [g.cot_angle, U]
  karith

lemma Drift.cot_change (d : Drift x y i δ) (j : Site) :
    |cot x i j - cot y i j| ≤ 1e14 * δ / (n i j).sqrt := by
  by_cases h : i = j
  · subst j; rw [cot_self, cot_self]; gscale [d.nn, n_range i i]
  have m := Site.one_le_steps h
  have hi : i.steps i ≤ 1 := by simp
  have a : |U x i i j - U y i i j| ≤ 1e11 * δ / (i.steps j).sqrt := by
    apply abs_sub_le_iff.mpr
    constructor
    · gscale [d.symm.U_change h hi, d.symm.budget, m]
    · gscale [d.U_change h hi, d.budget, m]
  have c := (K.abs_cos_sub_cos_le ..).trans (d.separation h)
  have e : (cot x i j - cot y i j)*H x i =
      -(angle x i j).cos * (U x i i j - U y i i j) -
      ((angle x i j).cos - (angle y i j).cos)*U y i i j -
      cot y i j * (H x i - H y i) := by
    karith [d.first.cot_times i j, d.second.cot_times i j]
  gscale [a, c, e, m, d.nn, d.first.H_range i, K.abs_cos_le_one (angle x i j), d.second.U_range i h,
    d.second.cot_bound i j, d.at_root, show n i j = 1+i.steps j from rfl]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas
