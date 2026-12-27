module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Radiant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Boolean


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject
open scoped ENNReal
namespace BSD.P2.Grid.Entropy
open Probe RAb SharedCat

open Radiant
open scoped Rate
open Filter Topology

variable {Q : Probe.{0}} {s : Radiant Q} {S : Type*}

structure Conic (s : Radiant Q) (S : Type*) where
  V : Subobject s.X
  level : S → ℝ → Subobject s.X
  finite (I) : esize (s.piece I V) ≠ ∞
  radial : s.Radial V
  radial_level (i t) : s.Radial (level i t)
  product : s.Product V V V
  product_level (i t u) : s.Product (level i t) (level i u) (level i (t+u))
  anti (i) : Antitone (level i)
  left (i t) : level i t = ⨅ u : Set.Iio t, level i u
  le_V (i t) : level i t ≤ V
  floor : ∃ c > 0, ∀ i I, s.piece I V ≤ level i (-c * I.hi)
  tail : ∃ i, ∃ t < 0, s.piece octave (level i t) = ⊥
  scale (q : Rate) (i t I) :
    rsize (s.piece (q • I) (level i (q.r*t))) =
    rsize (s.piece I (level i t))
  volume : ∃ c : ℝ, ∀ I, rsize (s.piece I V) = c * Real.log (I.hi/I.lo)

namespace Conic

variable (c : Conic s S)

def all (t : ℝ) (D : Finset S) := joint c.V (fun i ↦ c.level i t) D
def slot (I : Span) (t : ℝ) (D : Finset S) := s.piece I (c.all t D)
def weight (I : Span) (t : ℝ) (D : Finset S) := rsize (c.slot I t D)

lemma finite_slot (I t D) : esize (c.slot I t D) ≠ ∞ :=
  roof_down (s.piece_mono _ joint_base) (c.finite _)

lemma slot_mem {U} {x : s.X U} {I t D} :
    (c.slot I t D).part x ↔ s.Here I x ∧ c.V.part x ∧ ∀ i ∈ D, (c.level i t).part x := by
  rw [slot,piece_mem,all,joint_mem]

lemma weight_empty (I t) : c.weight I t ∅ = rsize (s.piece I c.V) := by
  rw [weight,slot,all,joint_empty]

lemma weight_single (I t i) :
    c.weight I t {i} = rsize (s.piece I (c.level i t)) := by
  rw [weight,slot,all,joint_single,inf_eq_right.mpr (c.le_V ..)]

lemma weight_nonneg (I t D) : 0 ≤ c.weight I t D := rsize_nonneg _

lemma scale_single (q : Rate) (I t i) :
    c.weight (q • I) (q.r*t) {i} = c.weight I t {i} := by
  rw [weight_single,weight_single,c.scale]

lemma total_scale (q : Rate) (I) :
    rsize (s.piece (q • I) c.V) = rsize (s.piece I c.V) := by
  obtain ⟨_,h⟩ := c.volume
  rw [h,h,Span.lo_smul,Span.hi_smul,mul_div_mul_left _ _ q.pos.ne']

lemma weight_add {I L R : Span} (h : I.Split L R) (t D) :
    c.weight I t D = c.weight L t D + c.weight R t D :=
  (c.radial.joint (fun _ _ ↦ c.radial_level _ _)).size_split h (c.finite_slot _ _ _)

lemma weight_mono {I J : Span} (h : I ≤ J) (t D) :
    c.weight I t D ≤ c.weight J t D :=
  rsize_mono (inf_le_inf_right _ (s.region_mono h)) (c.finite_slot _ _ _)

lemma weight_left [Length.Complete (LengthInf.Fin Q.RAb)]
    (I D) {t} {ι : Type*} {l : Filter ι} {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) (h : ∀ᶠ i in l, g i ≤ t) :
    Tendsto (fun i ↦ c.weight I (g i) D) l (𝓝 (c.weight I t D)) := by
  apply rsize_left (f := fun t ↦ c.slot I t D)
    (fun _ _ h ↦ s.piece_mono _ (joint_mono le_rfl (fun _ _ ↦ c.anti _ h)))
    (fun _ ↦ s.piece_mono _ joint_base) (c.finite _) _ hg h
  dsimp only [slot,all]
  rw [← piece_limit,← joint_limit]
  simp_rw [iInf_const,← c.left]

end Conic

namespace Radiant

variable (s) {U W : Q.C}

def restrict (f : W ⟶ U) : s.X U →ₙ+* s.X W where
  toFun := s.X.res f
  map_zero' := s.X.res_zero f
  map_add' := s.X.res_add f
  map_mul' := s.res_mul f

lemma power_h {A B : s.X.Part} {n : ℕ} (hn : 1 ≤ n)
    (go : ∀ ⦃V⦄ ⦃x : s.X V⦄, A x → B (power x n)) :
    h A 0 ≤ h B 0 := by
  apply h_le
  intro U x hx
  refine le_trans ?_ (cost_le_h _ (go hx))
  apply cost_mono
  intro V f e
  exact power_eq_zero (fun _ ↦ s.square) hn
    ((map_power (s.restrict f) x n).symm.trans e)

lemma power_size {A B : Subobject s.X} {n : ℕ} (hn : 1 ≤ n)
    (go : ∀ ⦃V⦄ ⦃x : s.X V⦄, A.part x → B.part (power x n))
    (fin : esize B ≠ ∞) : rsize A ≤ rsize B := by
  apply ENNReal.toReal_mono fin
  rw [esize_eq,esize_eq]
  exact s.power_h hn go

end Radiant

/-- Positive integral dilation. -/
def steps (n : ℕ) : Rate := if h : 0 < n then ⟨n,by positivity⟩ else 1

lemma steps_r {n : ℕ} (h : 1 ≤ n) : (steps n).r = n := by
  simp [Rate.r,steps,show 0 < n from h]

lemma steps_one : steps 1 = 1 := Rate.inj.mp (by rw [steps_r le_rfl]; simp)

lemma steps_succ {n : ℕ} (h : 1 ≤ n) : steps (n+1) = 1 + steps n := by
  rw [← Rate.inj,Rate.add,Rate.one,steps_r h,steps_r (by omega)]
  push_cast; ring

lemma Radiant.Here.power {U} {x : s.X U} {I} (h : s.Here I x) {n : ℕ} (hn : 1 ≤ n) :
    s.Here (steps n • I) (Entropy.power x n) := by
  induction n, hn using Nat.le_induction with
  | base => simpa [steps_one]
  | succ n hn ih =>
    rw [power_succ _ hn, steps_succ hn, ← Span.smul_add, one_smul]
    exact h.mul ih

namespace Conic

variable (c : Conic s S)

lemma slot_power {I t D} {U} {x : s.X U} (hx : (c.slot I t D).part x)
    {n : ℕ} (hn : 1 ≤ n) :
    (c.slot (steps n • I) (n*t) D).part (power x n) := by
  rw [slot_mem] at *
  induction n, hn using Nat.le_induction with
  | base => simpa [steps_one]
  | succ n hn ih =>
    refine ⟨hx.1.power (Nat.succ_pos _), ?_⟩
    rw [power_succ _ hn, show (↑(n+1 : ℕ) : ℝ)*t = t + n*t by push_cast; ring]
    exact ⟨c.product hx.2.1 ih.2.1,fun i p ↦ c.product_level _ _ _ (hx.2.2 i p) (ih.2.2 i p)⟩

lemma weaken {i t u U} {x : s.X U} (h : (c.level i t).part x) (le : u ≤ t) :
    (c.level i u).part x := part_mono (c.anti _ le) h

lemma powered {i t U} {x : s.X U} (h : (c.level i t).part x) {n : ℕ} (hn : 1 ≤ n) :
    (c.level i (n*t)).part (power x n) := by
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ n hn ih =>
    rw [power_succ _ hn]
    exact c.weaken (c.product_level _ _ _ h ih) (by push_cast; linarith)

private lemma batch {i t C U} {x : s.X U} {l : ℕ} (hl : 1 ≤ l) (hc : 0 ≤ C)
    (hx : (c.level i (t-C)).part x)
    (bonus : (c.level i (l*t)).part (power x l)) {n : ℕ} (hn : 1 ≤ n) :
    (c.level i (n*t-(l-1)*C)).part (power x n) := by
  have hp : 0 ≤ (l-1:ℝ) := sub_nonneg.mpr (by exact_mod_cast hl)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy n l with lt | rfl | gt
    · have p : n ≤ (l-1:ℝ) := le_sub_iff_add_le.mpr (by exact_mod_cast lt)
      exact c.weaken (c.powered hx hn) (by nlinarith)
    · exact c.weaken bonus (sub_le_self _ (by positivity))
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le gt.le
      have mp : 1 ≤ m := by omega
      rw [power_add _ hl mp]
      exact c.weaken (c.product_level _ _ _ bonus (ih m (by omega) mp)) (by push_cast; linarith)

private lemma binomial {i t B U} {x y : s.X U} (hb : 0 ≤ B)
    (hx : ∀ n : ℕ, 1 ≤ n → (c.level i (n*t-B)).part (power x n))
    (hy : (c.level i t).part y) {n : ℕ} (hn : 1 ≤ n) :
    (c.level i (n*t-B)).part (power (x-y) n) ∧
    ∀ k : ℕ, 1 ≤ k → (c.level i (k*t+(n*t-B))).part (power x k * power (x-y) n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [power_one,Nat.cast_one,one_mul]
    refine ⟨(c.level ..).isGroup_part.sub (by simpa using hx 1 le_rfl)
      (c.weaken hy (sub_le_self _ hb)), fun k hk => ?_⟩
    rw [mul_sub,mul_comm _ x,← power_succ _ hk]
    exact (c.level ..).isGroup_part.sub
      (c.weaken (hx (k+1) (by omega)) (by push_cast; linarith))
      (c.weaken (c.product_level _ _ _ (hx k hk) hy) (by linarith))
  | succ n hn ih =>
    rw [power_succ _ hn,show (↑(n+1 : ℕ) : ℝ)*t-B=t+(n*t-B) by push_cast; ring,sub_mul]
    refine ⟨(c.level ..).isGroup_part.sub (by simpa using ih.2 1 le_rfl)
      (c.product_level _ _ _ hy ih.1), fun k hk => ?_⟩
    rw [mul_sub,← mul_assoc,mul_comm _ x,← power_succ _ hk,mul_left_comm _ y]
    exact (c.level ..).isGroup_part.sub (c.weaken (ih.2 _ (by omega)) (by push_cast; linarith))
      (c.weaken (c.product_level _ _ _ hy (ih.2 k hk)) (by linarith))

lemma res_power {U W} (f : W ⟶ U) (x : s.X U) (n : ℕ) :
    s.X.res f (power x n) = power (s.X.res f x) n := map_power (s.restrict f) x n

private def candidate (I : Span) (i : S) (t : ℝ) (l : ℕ) (hl : 1 ≤ l) : s.X.Part where
  has x := (s.piece I c.V).part x ∧ (c.level i (l*t)).part (power x l)
  zero := ⟨by simp,c.powered (by simp) hl⟩
  res f hx :=
    ⟨(s.piece ..).part.res f hx.1, by rw [← res_power]; exact (c.level ..).part.res f hx.2⟩
  of_loc h :=
    ⟨(s.piece ..).part.of_loc (h.mono fun _ hx ↦ hx.1),
      (c.level ..).part.of_loc (h.mono fun _ hx ↦ by rw [res_power]; exact hx.2)⟩

variable [Length.Complete (LengthInf.Fin Q.RAb)]

lemma reflect {i t I U} {x : s.X U}
    (hx : (s.piece I c.V).part x)
    {l : ℕ} (hl : 1 ≤ l) (sq : (c.level i (l*t)).part (power x l)) :
    (c.level i t).part x := by
  let X := c.candidate I i t l hl
  let A := c.slot I t {i}
  have pin : A ≤ c.level i t := piece_below.trans (joint_ret (Finset.mem_singleton_self i))
  suffices h X A.part ≤ 0 from part_mono pin ((h_eq_zero.mp (nonpos_iff_eq_zero.mp this)) ⟨hx,sq⟩)
  apply (ENNReal.add_le_add_iff_right (c.finite_slot I t {i})).mp
  rw [zero_add,esize_eq]
  apply (h_add_le_sub ..).trans
  rw [← esize_eq, ← ofReal_rsize (c.finite_slot _ _ _)]
  obtain ⟨b,_,low⟩ := c.floor
  let D := max 0 (t-(-b*I.hi))
  let C := ((l:ℝ)-1)*D
  have hd : 0 ≤ D := le_max_left ..
  have hc : 0 ≤ C := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hl)) hd
  let u (n : ℕ) := t - C / n
  have hu : Tendsto u atTop (𝓝 t) := by
    simpa using! (tendsto_const_nhds (x := t)).sub
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  have tu := c.weight_left I {i} hu (Eventually.of_forall fun _ ↦ sub_le_self _ (by positivity))
  apply ge_of_tendsto (ENNReal.tendsto_ofReal tu)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← c.scale_single (steps n),weight,ofReal_rsize (c.finite_slot _ _ _),esize_eq]
  apply s.power_h hn
  intro V z hz
  rw [Part.sub_apply] at hz
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [steps_r hn,show (n:ℝ)*u n=n*t-C by simp [u,mul_sub,mul_div_cancel₀ _ hn'],
    slot,all,joint_single,inf_eq_right.mpr (c.le_V ..)]
  refine (s.piece ..).part.of_loc (hz.mono ?_)
  rintro W f ⟨x,y,hx,hy,e⟩
  have e' : s.X.res f (power z n) = power (s.X.res f z) n := map_power (s.restrict f) z n
  rw [e', ← e,piece_mem]
  have hyv : (s.piece I c.V).part y := part_mono (s.piece_mono _ joint_base) hy
  refine ⟨(piece_mem.mp ((s.piece ..).isGroup_part.sub hx.1 hyv)).1.power hn,
    (c.binomial hc (fun k => c.batch hl hd (part_mono ((low i I).trans (c.anti _ ?_)) hx.1) hx.2)
      (part_mono pin hy) hn).1⟩
  linarith [show t-(-b*I.hi) ≤ D from le_max_right ..]

omit [Length.Complete (LengthInf.Fin Q.RAb)] in
lemma whole_power {I U} {x : s.X U} (hx : (s.piece I c.V).part x)
    {n : ℕ} (hn : 1 ≤ n) : (s.piece (steps n • I) c.V).part (power x n) := by
  have hy : (c.slot I 0 ∅).part x := by rwa [slot,all,joint_empty]
  have h := c.slot_power hy hn
  rwa [slot,all,joint_empty] at h

lemma weight_int {n : ℕ} (hn : 1 ≤ n) (I t D) :
    c.weight (steps n • I) (n*t) D = c.weight I t D := by
  refine le_antisymm ?_ (s.power_size hn (fun _ _ hx => c.slot_power hx hn) (c.finite_slot _ _ _))
  let A := c.slot I t D
  let B := c.slot (steps n • I) (n*t) D
  let X := s.piece I c.V
  let Y := s.piece (steps n • I) c.V
  have dual : h X.part A.part ≤ h Y.part B.part := by
    refine h_le (fun U x hx => le_trans ?_ (cost_le_h _ (c.whole_power hx hn)))
    apply cost_mono
    intro W f eq
    change B.part (s.X.res f _) at eq
    rw [res_power] at eq
    have hx' := X.part.res f hx
    obtain ⟨here,v⟩ := piece_mem.mp hx'
    exact c.slot_mem.mpr ⟨here,v,fun i p => c.reflect hx' hn ((c.slot_mem.mp eq).2.2 i p)⟩
  have ax : A ≤ X := s.piece_mono _ joint_base
  have by' : B ≤ Y := s.piece_mono _ joint_base
  have eq : esize Y = esize X := by
    unfold X Y
    rw [← ofReal_rsize (c.finite _),← ofReal_rsize (c.finite _),total_scale]
  have small : h X.part A.part ≠ ∞ := by
    have le : h X.part A.part ≤ esize X := by
      rw [esize_eq]
      exact h_mono le_rfl bot_le
    exact (le.trans_lt ((c.finite _).lt_top)).ne
  refine ENNReal.toReal_mono (c.finite_slot _ _ _) ((ENNReal.add_le_add_iff_left small).mp ?_)
  rw [esize_eq,esize_eq]
  rw [esize_eq,esize_eq,← Part.bot_eq_zero,
    h_trans_subobject by' bot_le,h_trans_subobject ax bot_le] at eq
  exact (add_le_add dual le_rfl).trans eq.le

end Conic

lemma ratio (q : Rate) : ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ steps n * q = steps m := by
  let n := q.val.den
  let m := q.val.num.toNat
  have hn : 1 ≤ n := q.val.den_pos
  have pos := Rat.num_pos.mpr q.prop
  have hm : 1 ≤ m := by dsimp [m]; omega
  have w : steps n * q = steps m := by
    apply Rate.inj.mp
    rw [Rate.mul,steps_r hn,steps_r hm]
    dsimp [n,m,Rate.r]
    rw [← Int.cast_natCast (R := ℝ) q.val.num.toNat, Int.toNat_of_nonneg pos.le]
    exact_mod_cast q.val.den_mul_eq_num
  exact ⟨n,m,hn,hm,w⟩

namespace Conic

variable (c : Conic s S) [Length.Complete (LengthInf.Fin Q.RAb)]

lemma weight_rat_zero (q : Rate) (I D) : c.weight (q • I) 0 D = c.weight I 0 D := by
  obtain ⟨n,m,hn,hm,h⟩ := ratio q
  rw [← c.weight_int hn, ← c.weight_int hm I, ← mul_smul (steps n) q I,h,mul_zero,mul_zero]

lemma real_bound {x : ℝ} (hx : 0 < x) (I D) :
    c.weight I 0 D ≤ c.weight (I.resize hx) 0 D := by
  obtain ⟨b,hb⟩ := c.volume
  apply le_of_forall_pos_le_add
  intro ε hε
  have ct : ContinuousAt (fun y => b * Real.log (x/y)) x := by fun_prop (disch := positivity)
  obtain ⟨l,hl,small⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ct.eventually (gt_mem_nhds (by simpa [hx.ne'] using hε))))
  obtain ⟨q,hq,qu⟩ := exists_rat_btwn (max_lt hx hl)
  let r : Rate := ⟨q,Rat.cast_pos.mp (lt_of_le_of_lt (le_max_left ..) hq)⟩
  let U := I.resize hx
  have l1 : (r • I).lo ≤ U.lo := mul_le_mul_of_nonneg_right qu.le I.pos.le
  let K : Span := ⟨_,_,(r • I).pos,l1.trans U.valid⟩
  let L : Span := ⟨_,_,(r • I).pos,l1⟩
  rw [← c.weight_rat_zero r]
  refine (c.weight_mono (I := r • I) (J := K)
    ⟨le_rfl,mul_le_mul_of_nonneg_right qu.le I.hip.le⟩ _ _).trans ?_
  rw [c.weight_add (show K.Split L U from ⟨rfl,rfl,rfl⟩),add_comm]
  refine add_le_add le_rfl (show c.weight L 0 D ≤ ε from
    ((rsize_mono (s.piece_mono _ joint_base) (c.finite _)).trans ?_))
  rw [hb,show L.hi/L.lo=x/r.r from mul_div_mul_right x r.r I.pos.ne']
  exact le_of_lt (small ⟨lt_of_le_of_lt (le_max_right ..) hq,qu⟩)

lemma weight_scale_zero {x : ℝ} (hx : 0 < x) (I D) :
    c.weight (I.resize hx) 0 D = c.weight I 0 D := by
  have e : (I.resize hx).resize (inv_pos.mpr hx) = I := by
    ext1 <;> simp [Span.resize,hx.ne']
  exact le_antisymm ((c.real_bound (inv_pos.mpr hx) _ _).trans (by rw [e])) (c.real_bound ..)

end Conic

def fraction (I : Span) : ℝ := Real.log (I.hi / I.lo) / Real.log 2

lemma fraction_nonneg (I) : 0 ≤ fraction I := by
  unfold fraction
  exact div_nonneg (Real.log_nonneg ((one_le_div I.pos).mpr I.valid))
    (Real.log_pos (by norm_num)).le

namespace Conic

variable (c : Conic s S) [Length.Complete (LengthInf.Fin Q.RAb)]

private lemma weight_pow {r : ℝ} (hr : 1 ≤ r) (n : ℕ) (D) :
    c.weight ⟨1,r^n,zero_lt_one,one_le_pow₀ hr⟩ 0 D =
      n * c.weight ⟨1,r,zero_lt_one,hr⟩ 0 D := by
  let I (n : ℕ) : Span := ⟨1,r^n,zero_lt_one,one_le_pow₀ hr⟩
  induction n with
  | zero =>
    simpa [I] using c.weight_add
      (show (I 0).Split (I 0) (I 0) from ⟨rfl,pow_zero _,rfl⟩) 0 D
  | succ n ih =>
    have h : (I (n+1)).Split (I n)
        ((⟨1,r,zero_lt_one,hr⟩ : Span).resize (pow_pos (zero_lt_one.trans_le hr) n)) :=
      ⟨rfl,(mul_one _).symm,(pow_succ ..).symm⟩
    change c.weight (I _) _ _ = _
    rw [c.weight_add h,c.weight_scale_zero]
    change c.weight (I n) _ _ = _ at ih
    rw [ih]; push_cast; ring

private lemma weight_pow_mono {r t : ℝ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    {n m : ℕ} (h : r ^ n ≤ t ^ m) (D) :
    n * c.weight ⟨1,r,zero_lt_one,hr⟩ 0 D ≤ m * c.weight ⟨1,t,zero_lt_one,ht⟩ 0 D := by
  rw [← weight_pow _ hr,← weight_pow _ ht]
  apply weight_mono; exact ⟨le_rfl,h⟩

lemma proportional (I : Span) (D) :
    c.weight I 0 D = fraction I * c.weight octave 0 D := by
  let r := I.hi / I.lo
  have hr : 1 ≤ r := (one_le_div I.pos).mpr I.valid
  let x := Real.log r / Real.log 2
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let w := c.weight ⟨1,r,zero_lt_one,hr⟩ 0 D
  let d := c.weight octave 0 D
  have hd : 0 ≤ d := c.weight_nonneg ..
  have bound (n : ℕ) : n * |w - x*d| ≤ d := by
    obtain ⟨m,l,u⟩ := exists_nat_pow_near (x := r ^ n)
      (one_le_pow₀ hr) (show (1:ℝ)<2 by norm_num)
    have l1 : m*d ≤ n*w := c.weight_pow_mono octave.valid hr (by simpa) _
    have u1 : n*w ≤ (m+1:ℕ)*d := c.weight_pow_mono hr octave.valid (by simpa using u.le) _
    have l2 : m ≤ n*x := by
      dsimp [x]; rw [← mul_div_assoc,le_div_iff₀ p]
      simpa [Real.log_pow] using Real.log_le_log (by positivity) l
    have u2 : n*x ≤ (m+1:ℕ) := by
      dsimp [x]; rw [← mul_div_assoc,div_le_iff₀ p]
      simpa [Real.log_pow] using Real.log_le_log (pow_pos (zero_lt_one.trans_le hr) _) u.le
    push_cast at u1 u2
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_le]
    constructor
    · linarith only [l1,mul_le_mul_of_nonneg_right u2 hd]
    · linarith only [u1,mul_le_mul_of_nonneg_right l2 hd]
  have he : w = x*d := by
    by_contra h
    obtain ⟨n,hn⟩ := exists_nat_gt (d / |w - x*d|)
    exact (bound n).not_gt ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mp hn)
  have hw : c.weight I 0 D = w := by
    rw [← weight_scale_zero c (inv_pos.mpr I.pos)]
    unfold w
    congr 1
    ext1 <;> simp [r,Span.resize,I.pos.ne',div_eq_inv_mul]
  rw [hw,he]; simp [x,r,fraction,d]

lemma bits_span (h : BitIneq (c.weight octave 0)) (I) :
    BitIneq (c.weight I 0) := by
  intro _ _ _ _ _ A B code
  simp_rw [c.proportional I,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h A B code) (fraction_nonneg I)

end Conic

def slim (n : ℕ) : Rate := ⟨1/(n+1:ℚ),by positivity⟩

lemma slim_lim : Tendsto (fun n ↦ (slim n).r) atTop (𝓝 0) := by
  simpa [slim,Rate.r] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

namespace Conic

variable (c : Conic s S) [Length.Complete (LengthInf.Fin Q.RAb)]

lemma pay {I O : Type} [Fintype I] [Fintype O] {A : I → Finset S} {B : O → Finset S}
    (bill : ∀ (J : Span), 1 < J.lo → J.hi < 2 → ∀ t < 0,
      ∑ i, c.weight J 0 (A i) ≤ ∑ j, c.weight octave t (B j)) :
    ∑ i, c.weight octave 0 (A i) ≤ ∑ j, c.weight octave 0 (B j) := by
  let l n := 1 + (slim n).r
  let r n := 2 - (slim n).r
  have hl n : 1 < l n := lt_add_of_pos_right _ (slim n).pos
  have hr n : r n < 2 := sub_lt_self _ (slim n).pos
  have ll : Tendsto l atTop (𝓝 1) := by simpa using slim_lim.const_add 1
  have rr : Tendsto r atTop (𝓝 2) := by simpa using slim_lim.const_sub 2
  let f n := Real.log (r n / l n) / Real.log 2
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lf : Tendsto f atTop (𝓝 1) := by
    simpa [hp.ne'] using ((rr.div ll one_ne_zero).log (by norm_num)).div_const (Real.log 2)
  let t n := -(slim n).r
  have ht n : t n < 0 := neg_neg_of_pos (slim n).pos
  have tg : Tendsto t atTop (𝓝 0) := by simpa using slim_lim.neg
  rw [← one_mul (∑ i, c.weight octave 0 (A i))]
  refine le_of_tendsto_of_tendsto (lf.mul_const _)
    (tendsto_finsetSum _ (fun j _ ↦ c.weight_left _ _ tg (Eventually.of_forall fun n ↦ (ht n).le))) ?_
  filter_upwards [ll.eventually_lt rr (by norm_num)] with n hn
  let J : Span := ⟨l n,r n,zero_lt_one.trans (hl n),hn.le⟩
  simpa only [c.proportional J,← Finset.mul_sum] using! bill J (hl n) (hr n) _ (ht n)

end Conic

end BSD.P2.Grid.Entropy

end OAI.NumberTheory.BirchSwinnertonDyer
