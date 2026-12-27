module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Sky
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# First minimizing indices
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P2.Iris

open PowerSeries Real
variable (v : AbsPlace)

/-- Certificate for min additive valuation at weight `l`, with first minimizing index. -/
structure Best (l : ℝ) (f : PowerSeries Qbar) (h : ℝ) (i : ℕ) : Prop where
  bound (n : ℕ) : v.abs (coeff n f) ≤ exp (n*l-h)
  strict (n : ℕ) : n < i → v.abs (coeff n f) < exp (n*l-h)
  eq : v.abs (coeff i f) = exp (i*l-h)

variable {v} (hv : ¬ v.IsArch)
include hv

lemma bound_sum {ι : Type*} (S : Finset ι) {f : ι → Qbar} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ S, v.abs (f i) ≤ r) : v.abs (∑ i ∈ S, f i) ≤ r :=
  Finset.sum_induction f (fun x => v.abs x ≤ r) (fun _ _ hx hy => (AbsPlace.nonarch hv ..).trans (max_le hx hy))
    (by simpa) h

lemma lt_sum {ι : Type*} (S : Finset ι) {f : ι → Qbar} {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ S, v.abs (f i) < r) : v.abs (∑ i ∈ S, f i) < r :=
  Finset.sum_induction f (fun x => v.abs x < r) (fun _ _ hx hy =>
    (AbsPlace.nonarch hv ..).trans_lt (max_lt hx hy)) (by simpa) h

variable {l : ℝ} {f g : PowerSeries Qbar} {h k : ℝ} {i j : ℕ}

omit hv in
private lemma exp_pair (a b n : ℕ) (e : a+b=n) :
    exp (a*l-h) * exp (b*l-k) = exp (n*l-(h+k)) := by
  rw [← exp_add,← e,Nat.cast_add]
  ring_nf

lemma Best.mul (F : Best v l f h i) (G : Best v l g k j) :
    Best v l (f*g) (h+k) (i+j) := by
  have strict (n) (hn : n ≤ i+j) (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal n)
      (ne : p ≠ (i,j)) : v.abs (coeff p.1 f * coeff p.2 g) < exp (n*l-(h+k)) := by
    rw [Finset.mem_antidiagonal] at hp
    rw [map_mul,← exp_pair _ _ _ hp]
    rw [Ne,Prod.ext_iff] at ne
    rcases show p.1 < i ∨ p.2 < j by omega with e | e
    · exact mul_lt_mul_of_nonneg_of_pos (F.strict _ e) (G.bound _) (v.abs.nonneg _) (exp_pos _)
    · exact mul_lt_mul' (F.bound _) (G.strict _ e) (v.abs.nonneg _) (exp_pos _)
  constructor
  · intro n
    rw [coeff_mul]
    apply bound_sum hv _ (exp_pos _).le
    intro p hp
    rw [map_mul,← exp_pair _ _ _ (Finset.mem_antidiagonal.mp hp)]
    exact mul_le_mul (F.bound _) (G.bound _) (v.abs.nonneg _) (exp_pos _).le
  · intro n hn
    rw [coeff_mul]
    refine lt_sum hv _ (exp_pos _) fun p hp => strict n hn.le p hp ?_
    rintro rfl
    exact hn.ne (Finset.mem_antidiagonal.mp hp).symm
  · have e : (i,j) ∈ Finset.antidiagonal (i+j) := Finset.mem_antidiagonal.mpr rfl
    rw [coeff_mul,← Finset.sum_erase_add _ _ e,
      (AbsPlace.nonarch hv).add_eq_right_of_lt v.abs.map_neg]
    · rw [map_mul,F.eq,G.eq,exp_pair _ _ _ rfl]
    · rw [map_mul,F.eq,G.eq,exp_pair _ _ _ rfl]
      exact lt_sum hv _ (exp_pos _) fun p hp =>
        strict _ le_rfl p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1

omit hv

/-- Integral unit. -/
structure Air (v : AbsPlace) (f : PowerSeries Qbar) : Prop where
  bound (n : ℕ) : v.abs (coeff n f) ≤ 1
  zero : v.abs (constantCoeff f) = 1

lemma Air.best (F : Air v f) (hl : 0 ≤ l) : Best v l f 0 0 where
  bound n := (F.bound n).trans (one_le_exp_iff.mpr (by rw [sub_zero]; positivity))
  strict := by simp
  eq := by simp [F.zero]

lemma Air.one : Air v 1 where
  bound n := by by_cases h : n = 0 <;> simp [coeff_one,h]
  zero := by simp

lemma Air.ne (F : Air v f) : constantCoeff f ≠ 0 := by
  intro e
  simpa [e] using F.zero

include hv

lemma Air.mul (F : Air v f) (G : Air v g) : Air v (f*g) where
  bound n := by simpa using ((F.best le_rfl).mul hv (G.best le_rfl)).bound n
  zero := by rw [map_mul,map_mul,F.zero,G.zero,mul_one]

lemma Air.inv (F : Air v f) : Air v (f⁻¹) where
  zero := by rw [constantCoeff_inv,map_inv₀,F.zero,inv_one]
  bound n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [coeff_inv]
      split
      · rw [map_inv₀,F.zero,inv_one]
      rw [map_mul,AbsoluteValue.map_neg,map_inv₀,F.zero,inv_one,one_mul]
      apply bound_sum hv _ zero_le_one
      intro p _
      split
      · rw [map_mul]
        exact _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (F.bound _)) (ih _ ‹_›)
      · simp

omit hv

lemma Best.smul (F : Best v l f h i) {a : Qbar} (ha : a ≠ 0) :
    Best v l (a • f) (h-log (v.abs a)) i := by
  have e (n : ℕ) : exp (n*l-(h-log (v.abs a))) = v.abs a * exp (n*l-h) := by
    rw [sub_sub_eq_add_sub,add_sub_right_comm,exp_add,exp_log (v.abs.pos ha),mul_comm]
  constructor
  · intro n
    rw [map_smul,smul_eq_mul,map_mul,e]
    exact mul_le_mul_of_nonneg_left (F.bound n) (v.abs.nonneg _)
  · intro n hn
    rw [map_smul,smul_eq_mul,map_mul,e]
    exact mul_lt_mul_of_pos_left (F.strict n hn) (v.abs.pos ha)
  · rw [map_smul,smul_eq_mul,map_mul,e,F.eq]

lemma best_linear {t : Qbar} (hh : max (v.abs t) (exp (-l)) = exp (-h)) :
    Best v l (X-C t) h (if v.abs t < exp (-l) then 1 else 0) := by
  have u : v.abs t ≤ exp (-h) := hh ▸ le_max_left ..
  have e : 1 ≤ exp (l-h) :=
    one_le_exp_iff.mpr (sub_nonneg.mpr
      (neg_le_neg_iff.mp (exp_le_exp.mp (hh ▸ le_max_right ..))))
  constructor
  · rintro (_ | _ | n)
    · simpa
    · simpa using e
    · simp [coeff_X,(exp_pos _).le]
  · intro n hn
    have hlt : v.abs t < exp (-l) := by split at hn; assumption; omega
    have : n=0 := by simpa [hlt] using hn
    simpa [this] using (show v.abs t < exp (-h) from
      hlt.trans_le (hh ▸ le_max_right ..))
  · split
    · rename_i lt
      rw [max_eq_right lt.le,exp_eq_exp,neg_inj] at hh
      simp [hh]
    · rename_i lt
      simpa using ((max_eq_left (not_lt.mp lt)).symm.trans hh)

end BSD.P2.Iris
end

/-!
## Linear factors in a formal disk

The expansion of a primitive section is a unit times the product of the
linear factors corresponding to its nearby zeros. Rather than explicitly
using a regular model, prove this by forming auxiliary sections (with the
help of projective separators and the disk parameter itself) which already
have this property, and dividing.
-/

@[expose] public noncomputable section

namespace BSD.P2.Pencil
open Real Iris PowerSeries

variable {P : Pencil} {v : AbsPlace} {x : P.Point} {n : ℕ} {s : P.USec}
namespace Disk
open Reduce
variable (d : P.Disk v x) (g : P.Sound v) {y : P.Point}

def loc (y : P.Point) : Qbar := P.nVal v P.very y d.T

lemma loc_self : d.loc x = 0 := by
  rw [loc,← d.constant,d.expansion_T]
  simp

lemma abs_loc (hy : P.chord v x y < 1) : v.abs (d.loc y) = P.chord v x y := by
  rw [← d.isometry (show P.chord v x x < 1 by simp) hy,← loc,d.loc_self,
    zero_sub,AbsoluteValue.map_neg]
  rfl

def line (y : P.Point) : PowerSeries Qbar :=
  if P.chord v x y < 1 then X-C (d.loc y) else 1

def factors (D : P.Point →₀ ℕ) :=
  D.prod fun y i => d.line y ^ i

@[simp] lemma factors_zero : d.factors 0 = 1 := by simp [factors]

lemma factors_pt (y) : d.factors (pt y) = d.line y := by
  rw [factors,pt,Finsupp.prod_single_index (by simp),pow_one]

lemma factors_add (D E : P.Point →₀ ℕ) :
    d.factors (D+E) = d.factors D * d.factors E :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

lemma primitive_coeff (p : P.At n s) (w : P.WholeAt v s) (i)
    (e : v.abs (coeff i (d.expansion n s)) = 1) : P.Primitive v n s := by
  obtain ⟨m,t,h,_,_,eq⟩ := factor_primitive v p (by rintro rfl; simp at e)
  rw [eq,map_smul,map_smul,smul_eq_mul,map_mul] at e
  rw [eq,h.scalar_iff]
  exact le_antisymm (w m) (e.ge.trans (mul_le_of_le_one_right
    (v.abs.nonneg _) (d.integral h.pure h.wholeAt i)))

def ray (a : Qbar) : P.USec := d.T - a • d.E^P.very

lemma stamp_pow (j) :
    P.At j (d.E^j) ∧ d.expansion j (d.E^j) = 1 ∧
      ∀ y, P.chord v x y < 1 → P.nVal v j y (d.E^j) = 1 := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact ⟨Sec.pure_one _,d.one,fun y _ => by simp [nVal_eq]⟩
  | succ j ih =>
    rw [pow_succ,d.mul,ih.2.1,d.expansion_E,one_mul]
    exact ⟨ih.1.mul d.at_E,rfl,fun y hy => by rw [nVal_mul,ih.2.2 _ hy,d.val_E _ hy,one_mul]⟩

lemma ray_expansion (a) :
    d.expansion P.very (d.ray a) = X-C a := by
  rw [ray,map_sub,d.expansion_T,map_smul,(d.stamp_pow _).2.1]
  simp [Algebra.smul_def]

lemma ray_value (a) (hy : P.chord v x y < 1) :
    P.nVal v P.very y (d.ray a) = d.loc y-a := by
  rw [ray,map_sub,map_smul,(d.stamp_pow _).2.2 _ hy,smul_eq_mul,mul_one,loc]

include g in
lemma ray_primitive {a} (ha : v.abs a ≤ 1) : P.Primitive v P.very (d.ray a) := by
  apply d.primitive_coeff (d.at_T.sub ((d.stamp_pow _).1.smul _))
    (d.whole_T.sub g.nonarch ((d.whole_E.pow g.nonarch _).smul ha)) 1
  rw [← ray,ray_expansion]
  simp

private structure Ribbon (D : P.Point →₀ ℕ) (n : ℕ) (s : P.USec) : Prop where
  prim : P.Primitive v n s
  incl : D ≤ s.zeros
  near (y : P.Point) : P.chord v x y < 1 → s.zeros y = D y
  law : ∃ u, Air v u ∧ d.expansion n s = d.factors D * u

lemma factors_far (D : P.Point →₀ ℕ)
    (h : ∀ y, P.chord v x y < 1 → D y = 0) : d.factors D = 1 := by
  unfold factors
  apply Finset.prod_eq_one
  intro y hy
  change d.line y ^ D y = 1
  rw [line,_root_.ite_eq_right (fun lt => Finsupp.mem_support_iff.mp hy (h y lt)),one_pow]

lemma mem_zero (p : P.Primitive v n s) (y) :
    s.zeros y ≠ 0 ↔ P.nVal v n y s = 0 := by
  rw [← Finsupp.mem_support_iff,p.pure.mem_zeros p.ne,order_ne_zero_iff,nVal_eq_zero]

include g

private lemma pad {D : P.Point →₀ ℕ} (p : P.At n s) (w : P.WholeAt v s)
    (e : v.abs (P.nVal v n x s) = 1)
    (incl : P.Primitive v n s → D ≤ s.zeros) : d.Ribbon D n s := by
  have h := g.metric.primitive_val p w x e
  have sz (y) (lt : P.chord v x y < 1) : s.zeros y = 0 := by
    by_contra ne
    apply lt.not_ge
    simpa only [(mem_zero h y).mp ne,sub_zero,e] using g.metric.lip p w x y
  have dz (y) (lt : P.chord v x y < 1) : D y = 0 :=
    Nat.eq_zero_of_le_zero ((incl h y).trans_eq (sz y lt))
  rw [← d.constant] at e
  exact ⟨h,incl h,fun y lt => by rw [sz y lt,dz y lt],_,⟨d.integral p w,e⟩,
    by rw [d.factors_far D dz,one_mul]⟩

private lemma strand (y : P.Point) : ∃ s, d.Ribbon (pt y) P.very s := by
  rcases (P.chord_le_one v x y).eq_or_lt with e|e
  · obtain ⟨s,p,w,z,h⟩ := g.metric.separate y x
    rw [g.metric.chord_comm,e] at h
    exact ⟨s,d.pad g p w h (fun k =>
      (pt_le_iff ..).mpr (by rwa [p.mem_zeros k.ne,order_ne_zero_iff]))⟩
  have h := d.ray_primitive g ((d.abs_loc e).trans_le e.le)
  have one : (d.ray (d.loc y)).zeros y = 1 := by
    rw [← _root_.ENat.natCast_inj,h.pure.zeros_eq h.ne,Nat.cast_one]
    exact d.simple e
  refine ⟨_,h,Finsupp.single_le_iff.mpr one.ge,?_,_,Air.one,
    by rw [ray_expansion,factors_pt,line,_root_.ite_eq_left e,mul_one]⟩
  intro z hz
  by_cases eq : y = z
  · subst z
    simpa only [pt,Finsupp.single_eq_same]
  rw [pt,Finsupp.single_eq_of_ne (Ne.symm eq)]
  by_contra ne
  rw [← Ne.eq_def,mem_zero h,ray_value _ _ hz,sub_eq_zero] at ne
  have hp := P.chord_pos v (Ne.symm eq)
  rw [← d.isometry hz e,← loc,ne,loc,sub_self,map_zero] at hp
  exact lt_irrefl _ hp

private lemma cover (D : P.Point →₀ ℕ) (n : ℕ) :
    ∃ m s, d.Ribbon D (m+n) s := by
  induction D using divisor_induction with
  | zero =>
    obtain ⟨s,p,w,h⟩ := g.metric.pad x (0+n)
    exact ⟨0,s,d.pad g p w (by rw [h,map_one]) (fun _ => fun _ => Nat.zero_le _)⟩
  | step y D ih =>
    obtain ⟨m,t,q⟩ := ih
    obtain ⟨s,p⟩ := d.strand g y
    obtain ⟨u,U,f⟩ := p.law
    obtain ⟨w,W,k⟩ := q.law
    have z := p.prim.pure.zeros_mul p.prim.ne q.prim.pure q.prim.ne
    refine ⟨P.very+m,s*t,?_⟩
    rw [add_assoc]
    exact ⟨g.prod p.prim q.prim,(add_le_add p.incl q.incl).trans_eq z.symm,
      fun y lt => by rw [z,Finsupp.add_apply,Finsupp.add_apply,p.near y lt,q.near y lt],
      _,U.mul g.nonarch W,
      by rw [d.mul,f,k,factors_add]; ring⟩

private lemma ratio (p : P.Primitive v n s) :
    ∃ m t u, P.Primitive v m t ∧
      (∀ y, P.chord v x y < 1 → (t : P.USec).zeros y = 0) ∧
      Air v u ∧ d.expansion m t * d.expansion n s = d.factors s.zeros * u := by
  obtain ⟨m,r,c⟩ := d.cover g s.zeros n
  obtain ⟨t,a,rfl⟩ := g.full m n _ _ p.pure c.prim.pure p.ne (fun y => by
    rw [← order_unit,← order_unit,← p.pure.zeros_eq p.ne,← c.prim.pure.zeros_eq c.prim.ne]
    exact_mod_cast c.incl y)
  obtain ⟨u,U,e⟩ := c.law
  have ne := left_ne_zero_of_mul c.prim.ne
  refine ⟨m,t,u,?_,?_,U, (d.mul _ _ _ _).symm.trans e⟩
  · obtain ⟨_,_,q,_,_,eq⟩ := factor_primitive v a ne
    have h := c.prim
    rw [eq,smul_mul_assoc,(g.prod q p).scalar_iff] at h
    rwa [eq,q.scalar_iff]
  · intro y lt
    simpa [a.zeros_mul ne p.pure p.ne] using c.near y lt

private lemma empty (p : P.Primitive v n s) (h : ∀ y, P.chord v x y < 1 → s.zeros y = 0) :
    Air v (d.expansion n s) := by
  obtain ⟨m,t,u,q,_,U,e⟩ := d.ratio g p
  refine ⟨d.integral p.pure p.wholeAt,le_antisymm
    (by simpa using d.integral p.pure p.wholeAt 0) ?_⟩
  rw [factors_far _ _ h,one_mul] at e
  rw [← U.zero,← e,map_mul,map_mul]
  exact mul_le_of_le_one_left (v.abs.nonneg _) (by simpa using d.integral q.pure q.wholeAt 0)

lemma factor (p : P.Primitive v n s) :
    ∃ u, Air v u ∧ d.expansion n s = d.factors s.zeros * u := by
  obtain ⟨m,t,u,q,h,U,e⟩ := d.ratio g p
  have T := d.empty g q h
  refine ⟨_, U.mul g.nonarch (T.inv g.nonarch),?_⟩
  rw [← mul_assoc,← e,mul_comm (d.expansion m t),mul_assoc,
    PowerSeries.mul_inv_cancel _ T.ne,mul_one]

end Disk
end BSD.P2.Pencil

end
end OAI.NumberTheory.BirchSwinnertonDyer
