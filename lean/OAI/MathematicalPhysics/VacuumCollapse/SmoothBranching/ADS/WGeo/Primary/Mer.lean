module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Front
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-!
# Meridian potential

For steering in the reflecting proof (ADS). A smooth axially equivariant
sphere vector field (vector in ambient coordinates), odd for antipodal
parity, can be matched in its meridional component by a gradient.
Importantly, we lose **no width**; we keep the same price for its gradient
as well.

Here is a short proof in zoom calculus via Poisson inversion. The axial
divergence-free error has zero meridional component by an elementary
conservation law (checked entirely in the three rotation fields).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Mer

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Pose Filter Matrix
open KS2 (grad)

/-! ## Sky calculus -/

-- Shared assumptions for this toolbox.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block]
  [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]

open scoped KArith

abbrev V3 := Fin 3 → K

local notation "D" => kRderiv

variable {u : Sky} {v : Flow}

abbrev vec (a : V3) := (KSph.toSph a).val

lemma vec_reg : RegularZ 0 vec {a | ExactPrice 0 a} :=
  ((tightZ_ksph_val 2).comp_univ (tightZ_toSph 2)).regularZ le_rfl

lemma vec_dif (n : KS2) (w : V3) :
    HasDifZ vec n.val w (w - (w ⬝ᵥ n.val) • n.val) := by
  let he := exactPrice_ksph_val n
  have r := HolAt.hasDifZ ⟨_, ((tightZ_krad 3).regularZ le_rfl).hol n.val he⟩ w
  have y := HolAt.hasDifZ ⟨_, vec_reg.hol n.val he⟩ w
  have h : difZ krad n.val w = w ⬝ᵥ n.val := by
    have g : HasDifZ (fun x : V3 => x ⬝ᵥ x) n.val w (w ⬝ᵥ n.val + n.val ⬝ᵥ w) := by
      unfold dotProduct; rw [← Finset.sum_add_distrib]
      exact HasDifZ.sum (fun i _ =>
        let e := (HasDifZ.id (x := n.val) (v := w)).apply i; e.mul e)
    have q := ((r.mul r).congr (.of_forall fun x => by simp only [←sq, krad_sq])).uniq g
    rw [KSph.krad_val, dotProduct_comm n.val] at q
    karith [q]
  have p := ((r.smul y).congr (.of_forall KSph.krad_smul_toSph)).uniq .id
  rw [h, KSph.krad_val, one_smul, vec, KSph.toSph_val_self] at p
  exact y.congr_value (eq_sub_of_add_eq' p)

lemma cross_dot_right (x y : V3) : cross3 x y ⬝ᵥ y = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3, arr3_0, arr3_1, arr3_2]; karith

lemma grad_tan (u : Sky) (n) : n.val ⬝ᵥ grad u n = 0 := by
  rw [dotProduct_comm, grad, cross_dot_right]

lemma chain {X : Type} [Add X] [SMul K X] {x y : X}
    (hu : Reg base u) {f : X → KS2} {w}
    (h : HasDifZ (fun x => (f x).val) x y w) :
    HasDifZ (fun x => u (f x)) x y (w ⬝ᵥ grad u (f x)) := by
  rw [grad, dot_cross, dotProduct_comm]
  exact (hu.hol _ trivial).hasDifZ_comp_ks2 h

lemma D_has (hu : Reg base u) (n i) :
    HasDifZ (fun x => u (KSph.toSph x)) n.val (kRframe i n) (D i u n) :=
  (hu.hol _ trivial).has_kRderiv i

lemma frame_eq (hu : Reg base u) (n i) :
    kRframe i n ⬝ᵥ grad u n = D i u n :=
  (grad_dir hu n _).uniq (D_has hu n i)

def curl (u : Sky) (n : KS2) : V3 := fun i => D i u n

lemma curl_eq (hu : Reg base u) (n) : curl u n = cross3 n.val (grad u n) := by
  funext i
  simpa only [curl, single_dotProduct, one_mul] using show D i u n = Pi.single i 1 ⬝ᵥ _ by
    rw [dot_cross, dot_cross, dotProduct_comm]
    exact (frame_eq hu n i).symm

lemma mixed (hu : Reg base u) (n) : n.val ⬝ᵥ curl u n = 0 := by
  rw [curl_eq hu, dot_cross, dotProduct_comm, cross_dot_right]

lemma grad_odd (hu : Reg base u) (h : ∀ n, u (-n) = u n) (n) : grad u (-n) = -grad u n := by
  have t : n.val ⬝ᵥ grad u (-n) = 0 := by
    simpa [show (-n).val = -n.val from rfl] using grad_tan u (-n)
  funext i
  have d := chain hu (f := fun x => - KSph.toSph x) ((vec_dif n (Pi.single i 1)).neg)
  rw [KSph.toSph_val_self, neg_dotProduct, sub_dotProduct, smul_dotProduct, t,
      smul_zero, sub_zero, single_dotProduct, one_mul] at d
  exact neg_eq_iff_eq_neg.mp ((d.congr (.of_forall fun _ => h _)).uniq (grad_has hu n i))

lemma curl_even (hu : Reg base u) (h : ∀ n, u (-n) = u n) (i n) :
    D i u (-n) = D i u n := by
  change curl u (-n) i = curl u n i
  rw [curl_eq hu, curl_eq hu, grad_odd hu h, show (-n).val = -n.val from rfl]
  simp [cross3]

/-! ## Rotation about the vertical -/

abbrev rot (t : K) := (KS3.az t).rotate
abbrev circle (n : KS2) (t : K) := KS2.rotate (KS3.az t) n

lemma rot_inv (t : K) (w : V3) : rot t *ᵥ rot (-t) *ᵥ w = w := by
  apply ext3 <;> simp only [rot, KS3.az_mulVec, K.sin_neg, K.cos_neg, arr3_0, arr3_1, arr3_2]
  · linear_combination w 0 * K.sin_sq_add_cos_sq t
  · linear_combination w 1 * K.sin_sq_add_cos_sq t

lemma grad_rotate (hu : Reg base u) (h : KS2.Axial u) (t) (n) :
    grad u (circle n t) = rot t *ᵥ grad u n := by
  have a (w) :
      (rot t *ᵥ w) ⬝ᵥ grad u (circle n t) =
        (rot t *ᵥ w) ⬝ᵥ (rot t *ᵥ grad u n) := by
    have d := chain hu (f := fun x => circle (KSph.toSph x) t)
      (x := n.val) (y := w)
      (w := rot t *ᵥ (w - (w ⬝ᵥ n.val) • n.val)) (hasDifZ_pi_iff.mpr fun i =>
        HasDifZ.sum (s := Finset.univ) (fun j _ => ((vec_dif n w).apply j).const_smul (rot t i j)))
    have z : (rot t *ᵥ n.val) ⬝ᵥ grad u (circle n t) = 0 := grad_tan u (circle n t)
    rw [KSph.toSph_val_self, mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct, z,
        smul_zero, sub_zero] at d
    exact ((d.congr (.of_forall fun _ => h t _)).uniq (grad_dir hu n w)).trans
      (KS3.rotate_dot ..).symm
  funext i
  simpa only [rot_inv, single_dotProduct, one_mul] using a (rot (-t) *ᵥ Pi.single i 1)

lemma rot_zero (w : V3) : rot 0 *ᵥ w = w := by
  apply ext3 <;> simp [rot, KS3.az_mulVec, K.sin_zero, K.cos_zero]

lemma circle_zero (n) : circle n 0 = n := Subtype.ext (rot_zero n.val)

def generator (w : V3) := cross3 (Pi.single 2 (1 : K)) w

lemma gen_zero (w : V3) : generator w 0 = -w 1 := by simp [generator, cross3]
lemma gen_one (w : V3) : generator w 1 = w 0 := by simp [generator, cross3]
lemma gen_two (w : V3) : generator w 2 = 0 := by simp [generator, cross3]

lemma orbit (w : V3) (t) :
    HasDifZ (fun x => rot x *ᵥ w) t 1 (generator (rot t *ᵥ w)) := by
  simp only [rot, KS3.az_mulVec]
  have c (a : K) := (HasDifZ.id (x := t) (v := 1)).cos.mul (.const a)
  have s (a : K) := (HasDifZ.id (x := t) (v := 1)).sin.mul (.const a)
  apply hasDifZ_pi_iff.mpr
  intro i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide with rfl|rfl|rfl
  · exact ((c _).sub (s _)).congr_value (by rw [gen_zero, arr3_1]; karith)
  · exact ((s _).add (c _)).congr_value (by rw [gen_one, arr3_0]; karith)
  · rw [gen_two]; exact .const _

lemma circle_dif (hu : Reg base u) (n t) :
    HasDifZ (fun x => u (circle n x)) t 1 (D 2 u (circle n t)) :=
  (chain hu (f := circle n) (w := kRframe 2 (circle n t)) (orbit n.val t)).congr_value
    (frame_eq hu _ _)

lemma axial_iff (hu : Reg base u) : KS2.Axial u ↔ D 2 u = 0 := by
  constructor
  · intro h; funext n
    have d := circle_dif hu n 0
    rw [circle_zero] at d
    exact (d.congr (.of_forall fun _ => h _ _)).uniq (.const _)
  intro h t n
  have g (a b : K) (l : a < b) : u (circle n b) = u (circle n a) := by
    have e : Lifts (circle n) :=
      (tightZ_ks2_rotate.lifts_univ).comp (f := fun t => (KS3.az t, n))
        (KS3.lifts_az.pair (.const n)) (Set.mapsTo_univ ..)
    obtain ⟨_, _, q⟩ := mean_valueZ l
      (hu.liftsOn.comp (e.mono (Set.subset_univ _)) (Set.mapsTo_univ ..))
      (fun x _ => circle_dif hu n x)
    simpa [h, sub_eq_zero] using q
  change u (circle n t) = _
  rcases lt_trichotomy 0 t with l | rfl | l
  · rw [g _ _ l, circle_zero]
  · rw [circle_zero]
  · rw [←g _ _ l, circle_zero]

lemma rot_cross (t : K) (x y : V3) :
    cross3 (rot t *ᵥ x) (rot t *ᵥ y) = rot t *ᵥ cross3 x y := by
  apply ext3 <;> simp only [rot, KS3.az_mulVec, cross3, arr3_0, arr3_1, arr3_2]
  · karith
  · karith
  · linear_combination (x 0 * y 1 - x 1 * y 0) * K.sin_sq_add_cos_sq t

/-! ## Equivariant currents -/

abbrev slot (v : Flow) (i : Fin 3) (n : KS2) := v n i

def divergence (v : Flow) : Sky :=
  D 0 (slot v 0) + D 1 (slot v 1) + D 2 (slot v 2)

structure Good (v : Flow) : Prop where
  reg : RegularZ base v Set.univ
  even (n) : v (-n) = v n
  rot (n t) : v (circle n t) = Mer.rot t *ᵥ v n

lemma Good.sub {w} (h : Good v) (g : Good w) : Good (v-w) :=
  ⟨h.reg.sub g.reg, by simp [h.even, g.even], by simp [h.rot, g.rot, mulVec_sub]⟩

def spin (v : Flow) (n : KS2) := cross3 n.val (v n)

lemma reg_coord : RegularZ base (fun n : KS2 => n.val) Set.univ :=
  (tightZ_ksph_val 2).regularZ positive_base.le

lemma spin_good (h : Stream v) : Good (spin v) where
  reg := by
    apply RegularZ.pi; intro i; fin_cases i
    all_goals
      exact ((reg_coord.apply _).mul (h.reg.apply _)).sub
        ((reg_coord.apply _).mul (h.reg.apply _))
  even n := by simp [spin, h.odd, cross3, show (-n).val = - n.val from rfl]
  rot n t := by unfold spin circle; rw [h.axial]; exact rot_cross ..

lemma gradient_stream (h : Cap base u) : Stream (grad u) :=
  ⟨grad_regular h.reg positive_base.le, grad_odd h.reg h.even.even, grad_rotate h.reg h.axial⟩

lemma curl_good (h : Cap base u) : Good (curl u) :=
  (show curl u = spin (grad u) from funext (curl_eq h.reg)) ▸ spin_good (gradient_stream h)

lemma D_add {b} (hu : Reg base u) (hb : Reg base b) (i) : D i (u+b) = D i u + D i b :=
  funext fun n => ((D_has hu n i).add (D_has hb n i)).difZ

lemma D_sub {b} (hu : Reg base u) (hb : Reg base b) (i) : D i (u-b) = D i u - D i b :=
  funext fun n => ((D_has hu n i).sub (D_has hb n i)).difZ

lemma D_neg (hu : Reg base u) (i) : D i (-u) = -D i u :=
  funext fun n => (D_has hu n i).neg.difZ

namespace Good
variable (h : Good v)
include h

lemma at_slot (i) : Reg base (slot v i) := h.reg.apply i
lemma axial (n i) : D 2 (slot v i) n = generator (v n) i := by
  have a := circle_dif (h.at_slot i) n 0
  rw [circle_zero] at a
  have b := orbit (v n) 0
  rw [rot_zero] at b
  exact a.uniq ((b.apply i).congr (.of_forall fun _ => (congrFun (h.rot ..) i).symm))

lemma term_reg (i) : Reg base (D i (slot v i)) := (h.at_slot i).op (D i) positive_base.le

lemma term_even (i n) : D i (slot v i) (-n) = D i (slot v i) n :=
  curl_even (h.at_slot i) (fun n => congrFun (h.even n) i) i n

lemma latitude : D 2 (divergence v) = 0 := by
  have x : D 2 (slot v 0) = -slot v 1 := funext fun n => (h.axial n _).trans (gen_zero _)
  have y : D 2 (slot v 1) = slot v 0 := funext fun n => (h.axial n _).trans (gen_one _)
  have z : D 2 (slot v 2) = 0 := funext fun n => (h.axial n _).trans (gen_two _)
  rw [divergence, z, add_zero, D_add (h.term_reg _) (h.term_reg _)]
  funext n
  have c (i) := kRderiv_comm 2 i (h.at_slot i).smoothZ (Set.mem_univ n)
  have a := c 0
  have b := c 1
  rw [x, D_neg (h.at_slot _)] at a
  rw [y] at b
  simp [Fin.sum_univ_three, eps3, cross3] at a b
  simp only [Pi.add_apply, Pi.zero_apply]
  karith [a, b]

lemma divergence_cap : Cap base (divergence v) :=
  let r : Reg base (divergence v) := ((h.term_reg _).add (h.term_reg _)).add (h.term_reg _)
  ⟨⟨fun n => by simp [divergence, h.term_even], r⟩, (axial_iff r).mpr h.latitude⟩

lemma divergence_sub {w} (g : Good w) : divergence (v-w) = divergence v - divergence w := by
  unfold divergence
  have e (i) : D i (slot (v-w) i) = D i (slot v i) - D i (slot w i) :=
    D_sub (h.at_slot i) (g.at_slot i) i
  rw [e, e, e]; abel

end Good

def current (v : Flow) (n : KS2) := v n 0 * n.val 1 - v n 1 * n.val 0

lemma current_spin (v : Flow) (n : KS2) :
    current (spin v) n = v n 2 - (v n ⬝ᵥ n.val) * n.val 2 := by
  have h := n.property
  simp only [dotProduct, Fin.sum_univ_three] at h ⊢
  erw [Fin.sum_univ_three] at h
  simp only [current, spin, cross3, arr3_0, arr3_1]
  linear_combination v n 2 * h

namespace Good

variable (h : Good v)
include h

lemma current_reg : Reg base (current v) :=
  ((h.at_slot 0).mul (reg_coord.apply 1)).sub ((h.at_slot 1).mul (reg_coord.apply 0))

lemma current_dif (n i) : D i (current v) n =
    (D i (slot v 0) n * n.val 1 + v n 0 * kRframe i n 1)
      - (D i (slot v 1) n * n.val 0 + v n 1 * kRframe i n 0) := by
  have p := vec_dif n (kRframe i n)
  rw [kRframe, cross_dot_right, zero_smul, sub_zero] at p
  have e := ((D_has (h.at_slot 0) n i).mul (p.apply 1)).sub ((D_has (h.at_slot 1) n i).mul (p.apply 0))
  rw [vec, KSph.toSph_val_self] at e
  exact e.difZ

lemma current_constant (hd : divergence v = 0) (n) : grad (current v) n = 0 := by
  have d := congrFun hd n
  have x := mixed (h.at_slot 0) n
  have y := mixed (h.at_slot 1) n
  simp only [dotProduct, Fin.sum_univ_three, curl, h.axial, gen_zero, gen_one] at x y
  simp [divergence, h.axial, gen_two] at d
  have f : curl (current v) n = 0 := by
    apply ext3 <;> rw [curl, h.current_dif]
    · simp [kRframe, cross3]
      linear_combination n.val 1 * d - y
    · simp [kRframe, cross3]
      linear_combination x - n.val 0 * d
    · rw [h.axial, h.axial, gen_zero, gen_one]
      simp [kRframe, cross3]
      karith
  change cross3 (curl (current v) n) n.val = 0
  apply ext3 <;> simp [f, cross3]

end Good

/-! ## Oscillation -/

lemma segment (hu : Reg base u) (a b : KS2) (h : 0 ≤ a.val ⬝ᵥ b.val) :
    ∃ n w, Price 0 w ∧ u b - u a = w ⬝ᵥ grad u n := by
  let x := a.val
  let d := b.val - a.val
  let s (t : K) := x + t • d
  have pa := (exactPrice_ksph_val a).price
  have pb := (exactPrice_ksph_val b).price
  have pd : Price 0 d := pb.sub pa
  have g : Set.MapsTo s (Set.Icc 0 1) {x | ExactPrice 0 x} := by
    intro t ht
    have p : Price 0 t := Price.one.of_abs_le (by rw [abs_of_nonneg ht.1, abs_one]; exact ht.2)
    refine ⟨pa.add (add_zero (0:ℝ) ▸ p.smul pd), ?_⟩
    have e : 1 ≤ s t ⬝ᵥ (a.val+b.val) := by
      simp only [s, x, d, add_dotProduct, dotProduct_add, smul_dotProduct, sub_dotProduct,
        a.property, b.property, dotProduct_comm b.val a.val, smul_eq_mul]
      karith [h]
    have l : Low 0 (s t ⬝ᵥ (a.val+b.val)) :=
      (show Low 0 (1:K) by zprice []).of_abs_le (by rw [abs_one]; exact e.trans (le_abs_self _))
    zprice [l, pa, pb]
  have ar (t) (ht : t ∈ Set.Icc 0 1) : Arc (fun z => vec (s (t+z*1))) := by
    apply (vec_reg.hol _ (g ht)).arc
      ((Arc.const x).add ((Arc.line t (1:K)).smul (.const d)))
    intro z hz
    change High 0 (_ - _)
    rw [add_sub_add_left_eq_sub, ←sub_smul, add_sub_cancel_left]
    zprice [hz, pd]
  let w (t) := difZ (fun z => vec (s (t+z*1))) 0 1
  obtain ⟨t, ht, e⟩ := mean_valueZ (f := fun t => u (KSph.toSph (s t)))
    (f' := fun t => w t ⬝ᵥ grad u (KSph.toSph (s t))) zero_lt_one
    (hu.liftsOn.comp ((((tightZ_toSph 2).regularZ le_rfl).liftsOn).comp
      ((LiftsOn.const x).add (.smul .id (.const d))) g) (Set.mapsTo_univ ..))
    (fun t ht => chain hu (f := fun y => KSph.toSph (s y))
       (hasDifZ_line_iff.mp ((ar _ (Set.Ioo_subset_Icc_self ht)).hasDifZ zero_mem_delta 1)))
  refine ⟨KSph.toSph (s t), w t, ?_, ?_⟩
  · exact add_zero (0:ℝ) ▸ (ar _ (Set.Ioo_subset_Icc_self ht)).price_difZ
      (fun _ _ => (exactPrice_ksph_val _).price) zero_mem_delta .one
  · simpa only [s, x, d, one_smul, add_sub_cancel, zero_smul, add_zero, KSph.toSph_val_self,
      sub_zero, mul_one] using e

lemma Good.no_current (h : Good v) (hd : divergence v = 0) (n) : current v n = 0 := by
  have f (a : KS2) (x : a.val 0 = 0) (y : a.val 1 = 0) (z : 0 ≤ a.val ⬝ᵥ n.val) :
      current v n = 0 := by
    obtain ⟨m, w, _, e⟩ := segment h.current_reg a n z
    rw [h.current_constant hd, dotProduct_zero, sub_eq_zero] at e
    rw [e, current, x, y]; simp
  let p : KS2 := ⟨Pi.single 2 1, by simp⟩
  rcases le_total 0 (p.val ⬝ᵥ n.val) with l|l
  · exact f p (by simp [p]) (by simp [p]) l
  · exact f (-p) (by change -p.val 0 = _; simp [p]) (by change -p.val 1 = _; simp [p])
      (by change 0 ≤ -p.val ⬝ᵥ _; rwa [neg_dotProduct, neg_nonneg])

lemma osc {q} (hu : Cap base u) (hp : Price q (grad u)) (a b : KS2) : Price q (u b - u a) := by
  have g (n : KS2) (h : 0 ≤ n.val ⬝ᵥ b.val) : Price q (u b - u n) := by
    obtain ⟨_, _, pw, e⟩ := segment hu.reg n b h
    rw [e]
    exact Price.sum (fun _ _ => zero_add q ▸ (pw _).mul (hp _ _))
  rcases le_total 0 (a.val ⬝ᵥ b.val) with l|l
  · exact g _ l
  · rw [←hu.even.even a]; apply g; change 0 ≤ -a.val ⬝ᵥ _
    rwa [neg_dotProduct, neg_nonneg]

/-! ## The potential and its defect -/

variable [Through] [ThroughTheory]

def source (v : Flow) := divergence (spin v)

def potential (v : Flow) := Through.poisson (source v)

lemma source_cap (h : Stream v) : Cap base (source v) := (spin_good h).divergence_cap

lemma source_mean (h : Stream v) : integralZ kProb2 (source v) = 0 := by
  have e (n) : Through.gradAdj v n = -source v n := by
    rw [Through.gradAdj, Fin.sum_univ_three]; rfl
  have t := Through.gradAdj_pair (.const (1:K)) h.reg.smoothZ
  simpa [e, grad_const, integralZ_neg] using t

lemma potential_cap (h : Stream v) : Cap base (potential v) :=
  let s := source_cap h
  let p := Through.smooth_poisson.good 0
  ⟨p.evenZ positive_base.le s.reg, p.axial s.reg.smoothZ s.axial⟩

lemma potential_mean (h : Stream v) : mean (potential v) = 0 :=
  Through.smooth_poisson.mean_zero 0 (source_cap h).reg.smoothZ

lemma defect (h : Stream v) (n) : grad (potential v) n 2 = v n 2 - radial v n * n.val 2 := by
  have a := curl_good (potential_cap h)
  have b := spin_good h
  have e : divergence (curl (potential v) - spin v) = 0 := by
    rw [a.divergence_sub b, sub_eq_zero]
    funext x
    have k := Through.lap_poisson (source_cap h).even x
    rw [source_mean h, sub_zero, KS2.lap, Fin.sum_univ_three] at k
    exact k
  have q := (a.sub b).no_current e n
  rw [show radial v n = v n ⬝ᵥ n.val from rfl, ←current_spin]
  change current (curl (potential v)) n = _
  simp [current] at q ⊢
  karith [q]

lemma vertical_spin (h : Cap base u) (n) : cross3 n.val (grad u n) 2 = 0 := by
  rw [←curl_eq h.reg, curl, (axial_iff h.reg).mp h.axial]; rfl

lemma orthogonal (h : Cap base u) (n) (w : V3)
    (hn : n.val ⬝ᵥ w = 0) (hz : w 2 = 0) : grad u n ⬝ᵥ w = 0 := by
  have v := vertical_spin h n
  unfold dotProduct at hn ⊢
  erw [Fin.sum_univ_three, hz, mul_zero, add_zero] at hn ⊢
  simp only [cross3, arr3_2] at v
  by_cases x : n.val 0 ≠ 0
  · apply mul_left_cancel₀ x
    linear_combination grad u n 0 * hn + w 1 * v
  by_cases y : n.val 1 ≠ 0
  · apply mul_left_cancel₀ y
    linear_combination grad u n 1 * hn - w 0 * v
  simp only [not_not] at x y
  have c : circle n K.pi = n := Subtype.ext (by
    change rot _ *ᵥ _ = _
    apply ext3 <;> simp [rot, KS3.az_mulVec, x, y])
  have e := grad_rotate h.reg h.axial K.pi n
  rw [c, rot, KS3.az_mulVec, K.sin_pi, K.cos_pi] at e
  have a := congrFun e 0; have b := congrFun e 1
  rw [arr3_0] at a
  rw [arr3_1] at b
  rw [show grad u n 0 = 0 by karith [a], show grad u n 1 = 0 by karith [b]]
  simp

lemma projection (h : Stream v) (n) :
    grad (potential v) n ⬝ᵥ (v n - grad (potential v) n) = 0 := by
  let d := radial v n
  have f : n.val ⬝ᵥ (v n - grad (potential v) n - d • n.val) = 0 := by
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, n.property,
      grad_tan, smul_eq_mul, mul_one, sub_zero, dotProduct_comm]; exact sub_self _
  have e := orthogonal (potential_cap h) n _ f (by
    rw [Pi.sub_apply, Pi.sub_apply, defect h, Pi.smul_apply, smul_eq_mul]
    dsimp only [d]; karith)
  rw [dotProduct_sub, dotProduct_smul, dotProduct_comm _ n.val, grad_tan,
      smul_zero, sub_zero] at e
  exact e

lemma projection_price {q} {a b : V3} (h : a ⬝ᵥ (b-a) = 0)
    (p : Price q b) : Price q a := by
  have g : 0 ≤ (b-a) ⬝ᵥ (b-a) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, h, sub_zero, dotProduct_sub, dotProduct_comm _ a] at g
  rw [dotProduct_sub, sub_eq_zero] at h
  intro i
  have l : a i * a i ≤ a ⬝ᵥ a :=
    Finset.single_le_sum (f := fun j => a j * a j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have t : Price (q+q) (b ⬝ᵥ b) := Price.sum fun _ _ => (p _).mul (p _)
  have k := t.of_abs_le (a := a i * a i) (by
    rw [abs_of_nonneg (mul_self_nonneg _)]
    exact (l.trans (by karith [h, g])).trans (le_abs_self _))
  zprice [k]

lemma potential_price {q} (h : Stream v) (p : Price q v) : cash q (potential v) := by
  have c := potential_cap h
  have g : Price q (grad (potential v)) := fun n => projection_price (projection h n) (p n)
  refine ⟨c, fun n => ?_, g⟩
  have b : Price q ((fun _ => potential v n) - potential v) := fun x => osc c g x n
  have z := price_mean (u := (fun _ => potential v n) - potential v) ((LiftsOn.const _).sub c.even.lifts) b
  rw [mean_sub, mean_const, potential_mean h, sub_zero] at z
  exact z

lemma potential_sub {w} (h : Stream v) (g : Stream w) :
    potential (v-w) = potential v - potential w := by
  have k : Stream (v-w) := by
    exact ⟨h.reg.sub g.reg, by simp [h.odd, g.odd]; intros; abel, by simp [h.axial, g.axial, mulVec_sub]⟩
  have e : source (v-w) = source v - source w := by
    have t : spin (v-w) = spin v - spin w := by
      funext n
      apply ext3 <;> simp [spin, cross3] <;> karith
    rw [source, t, (spin_good h).divergence_sub (spin_good g)]; rfl
  apply eq_sub_of_add_eq
  have a := (Through.smooth_poisson.good 0).add
    (source_cap k).reg.smoothZ (source_cap g).reg.smoothZ
  rw [show source (v-w) + source w = source v by rw [e, sub_add_cancel]] at a
  exact a.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Mer
