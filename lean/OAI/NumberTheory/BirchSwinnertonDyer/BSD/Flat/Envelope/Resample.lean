module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Preserve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TensorExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Radial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Proto
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Branch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Coefficients
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Height

@[expose] public section
noncomputable section

/-!
# Squared distance losses under resampling
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Envelope.Resample
open H WithLp Fintype

variable {X I K : Type} [Field K]

lemma quad (G : TF X K) (a b c d) :
    G.dist a c ^ 2 + G.dist b d ^ 2 ≤
      G.dist a b ^ 2 + G.dist b c ^ 2 + G.dist d c ^ 2 + G.dist a d ^ 2 := by
  obtain ⟨Y,_,_,_,F,f,_,hf,rfl⟩ :=
    ClassTF.Midpoint.extend (ClassTF.all_midpoint K) (ClassTF.all_has G)
  simp only [TF.pull_dist,hf _ _]
  rw [dist_comm (f d) (f c), dist_comm (f a) (f d)]
  exact (le_add_of_nonneg_right (by positivity)).trans (CAT.quad_strong ..)

abbrev PowSpace (I X : Type) := PiLp 2 fun _ : I => X

abbrev PairSet (s : Finset X) := (↥s × ↥s)
abbrev Word (I : Type) (s : Finset X) := I → PairSet s
abbrev Slice (I : Type) (s : Finset X) := I × Word I s

variable {s : Finset X} [DecidableEq I]

def embed (e : Slice I s) (x : X) : PowSpace I X :=
  toLp 2 fun i => if i = e.1 then x else (e.2 i).1

def loc (t : Finset I) (w : Word I s) : PowSpace I X :=
  toLp 2 fun i => if i ∈ t then ((w i).2:X) else (w i).1

def flip (t : Finset I) : Equiv.Perm (Word I s) :=
  Equiv.piCongrRight fun i => if i ∈ t then Equiv.prodComm .. else Equiv.refl _

open scoped symmDiff

lemma loc_flip (u t : Finset I) (w : Word I s) :
    loc u (flip t w) = loc (t ∆ u) w := by
  ext i
  by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;>
    simp [loc,flip,ht,hu,Finset.mem_symmDiff]

variable [Fintype I]

def cell (s : Finset X) (G : TF (PowSpace I X) K) (t : Finset I) :=
  ∑ w : Word I s, G.dist (loc ∅ w) (loc t w) ^ 2

lemma edge (s : Finset X) (G : TF (PowSpace I X) K) (t u : Finset I) :
    ∑ w : Word I s, G.dist (loc t w) (loc u w)^2 = cell s G (t ∆ u) := by
  rw [← Equiv.sum_comp (flip t)]
  simp only [loc_flip, symmDiff_self]
  rfl

lemma cell_subadd (s : Finset X) (G : TF (PowSpace I X) K) (t u : Finset I) :
    cell s G (t ∆ u) ≤ cell s G t + cell s G u := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun (w : Word I s) _ =>
    quad G (loc ∅ w) (loc t w) (loc (t ∆ u) w) (loc u w)
  simp only [Finset.sum_add_distrib,edge] at h
  have ha : u ∆ (t ∆ u) = t := by rw [symmDiff_comm t]; simp
  have hb (x : Finset I) : ∅ ∆ x = x := bot_symmDiff x
  simp [ha,hb] at h
  linarith

lemma cell_le (s : Finset X) (G : TF (PowSpace I X) K) (t : Finset I) :
    cell s G t ≤ ∑ i ∈ t, cell s G {i} := by
  induction t using Finset.induction with
  | empty => simp [cell]
  | @insert i t hi ih =>
    have e : insert i t = ({i} : Finset I) ∆ t := by
      ext j; by_cases he : j = i <;> simp [Finset.mem_symmDiff, he, hi]
    rw [Finset.sum_insert hi,e]
    exact (cell_subadd ..).trans (add_le_add le_rfl ih)

def deficit (F G : TF X K) (x y : X) := F.dist x y ^ 2 - G.dist x y ^ 2

def bill (s : Finset X) (F G : TF X K) :=
  ∑ p : PairSet s, deficit F G p.1 p.2

def swap (i : I) : Equiv.Perm (Word I s × PairSet s) :=
  Function.Involutive.toPerm (fun z => (Function.update z.1 i z.2, z.1 i)) (by
    intro z; simp)

lemma sum_bill (s : Finset X) (F G : TF (PowSpace I X) K) (i : I) :
    ∑ w : Word I s, bill s (F.pull (embed (i,w))) (G.pull (embed (i,w))) =
      card (PairSet s) * (cell s F {i} - cell s G {i}) := by
  unfold bill
  rw [← sum_prod_type', ← Equiv.sum_comp (swap i)]
  have ha (w : Word I s) (p) : embed (i,Function.update w i p) (w i).1 = loc ∅ w := by
    ext j
    by_cases hj : j = i <;> simp [embed,loc,hj]
  have hb (w : Word I s) (p) : embed (i,Function.update w i p) (w i).2 = loc {i} w := by
    ext j
    by_cases hj : j = i <;> simp [embed,loc,hj]
  rw [sum_prod_type]
  simp [deficit,swap,ha,hb,← Finset.mul_sum,Finset.sum_sub_distrib,cell,mul_sub]

variable [MetricSpace X]

lemma dist_embed (e : Slice I s) (x y : X) :
    dist (embed e x) (embed e y) = dist x y := by
  rw [← Real.sqrt_sq dist_nonneg,dist_sq_pi, Finset.sum_eq_single e.1]
  · simp [embed]
  · intro j _ hj; simp [embed,hj]
  · simp

lemma dist_loc (t : Finset I) (w : Word I s) :
    dist (loc ∅ w) (loc t w)^2 =
      ∑ i ∈ t, dist ((w i).1:X) (w i).2 ^ 2 := by
  rw [dist_sq_pi, ← Finset.sum_subset (Finset.subset_univ t)]
  · exact Finset.sum_congr rfl fun i hi => by simp [loc,hi]
  · intro i _ hi; simp [loc,hi]

variable (s) {F : TF (PowSpace I X) K} (hf : F.Realizes)
include hf

lemma cell_full (t : Finset I) : ∑ i ∈ t, cell s F {i} = cell s F t := by
  simp only [cell,hf _ _,dist_loc,Finset.sum_singleton]
  rw [Finset.sum_comm]

lemma total (G : TF (PowSpace I X) K) :
    ∑ e : Slice I s, bill s (F.pull (embed e)) (G.pull (embed e)) ≤
      card (PairSet s) *
        ∑ w : Word I s, deficit F G (loc ∅ w) (loc Finset.univ w) := by
  rw [sum_prod_type]
  simp only [sum_bill, ← Finset.mul_sum,Finset.sum_sub_distrib,deficit]
  rw [cell_full s hf]
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (cell_le s G _)) (by positivity)

def Dia (s : Finset X) (C : ℕ) : Prop :=
  ∀ x y : s, dist (x:X) y ≤ C * (Real.log 2 / 2)

omit hf in
lemma dia_exists : ∃ C, Dia s C := by
  obtain ⟨r,h⟩ := (Set.finite_range (fun p : PairSet s => dist (p.1:X) p.2)).bddAbove
  obtain ⟨C,hC⟩ := exists_nat_gt (r / (Real.log 2 / 2))
  exact ⟨C, fun x y => le_trans (h ⟨(x,y),rfl⟩)
    ((div_lt_iff₀ (half_pos log_two_pos)).mp hC).le⟩

lemma loc_le {C m : ℕ} (hC : Dia s C) (hc : card I = m^2) (w : Word I s) :
    F.dist (loc ∅ w) (loc Finset.univ w) ≤ m * (C * (Real.log 2 / 2)) := by
  refine le_of_sq_le_sq ?_ (by have := log_two_pos; positivity)
  rw [hf,dist_loc,mul_pow, ← Nat.cast_pow, ← hc, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hC ..) _

end BSD.Flat.Envelope.Resample

/-!
# Resample slices to obtain exact local distances

Use quadrilateral inequality for squared distance deficits (cube inequality above).
If there are many bad slices, sum their penalized balance costs.
The penalty can be charged to long wires, with height sublinear
in the number of slices.
-/

namespace BSD.Flat.Envelope
open H Fintype Real _root_.Filter Filter Topology

variable {K X I : Type} [Field K]

lemma loss_pi [Fintype I] (F G : TF X K) {a : I → Ten X K} (ha : ∀ i, (a i).NZ) :
    loss F G (Ten.pi a) = ∑ i, loss F G (a i) := by
  simp [loss,TF.real_pi _ _ ha,finsum_eq_sum_of_fintype,Finset.sum_sub_distrib]

lemma loss_pow (F G : TF X K) (a : Ten X K) (n : ℕ) :
    loss F G (a ^ n) = n * loss F G a := by
  simp [loss,TF.real_pow,mul_sub]

open Resample
variable [NumberField K] [Places K]

namespace Local

variable {F G : TF X K} {v : FPlace K} {r : ℝ} {hr : 0 < r} (h : Local F v hr G)
include h

lemma deficit_nonneg (x y : X) : 0 ≤ deficit F G x y :=
  sub_nonneg.mpr (pow_le_pow_left₀ (G.dist_nonneg ..) (h.dist ..) _)

lemma bill_nonneg (s) : 0 ≤ bill s F G :=
  Finset.sum_nonneg fun _ _ => h.deficit_nonneg ..

lemma deficit_le {s : Finset X} {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    deficit F G x y ≤ bill s F G := by
  have hd (p : PairSet s) : deficit F G p.1 p.2 ≤ bill s F G :=
    Finset.single_le_sum (f := fun q : PairSet s => deficit F G q.1 q.2)
      (fun _ _ => h.deficit_nonneg ..) (Finset.mem_univ p)
  exact hd (⟨x,hx⟩,⟨y,hy⟩)

lemma wire_cost (x y : X) {B : ℝ} (hx : F.dist x y ≤ B * (log 2 / 2)) :
    deficit F G x y ≤ B * loss F G (Ten.wire K x y Bool) := by
  rw [deficit, sq_sub_sq,loss, TF.real_wire, TF.real_wire,Nat.card_eq_fintype_card,
    card_bool,Nat.cast_ofNat,← sub_mul, mul_comm _ (log 2), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (h.dist ..))
  linarith only [h.dist x y,hx]

end Local

namespace Resample

variable (n : ℕ) (s : Finset X)

def eps := fun n : ℕ => 1 / ((n:ℝ) + 1)

lemma eps_pos : 0 < eps n := by unfold eps; positivity

lemma eps_le_one : eps n ≤ 1 :=
  (div_le_iff₀ (by positivity)).mpr (by simp)

lemma eps_tendsto : Tendsto eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def fee (d : Demand X K) (F G : TF X K) :=
  loss F G d.t + ((n:ℝ)+1)*bill s F G

structure Approx (d : Demand X K) (F : TF X K) (p : FPlace K → TF X K) : Prop where
  loc (v : FPlace K) : v ∈ d.s → Local F v d.pos (p v)
  le : ∑ v ∈ d.s, wf v * fee n s d F (p v) ≤ d.r*d.t.logHeight + eps n

namespace Approx

variable {n s} {d : Demand X K} {F : TF X K} {p : FPlace K → TF X K}
variable (h : Approx n s d F p)
include h

lemma cost : ∑ v ∈ d.s, wf v * loss F (p v) d.t ≤ d.r*d.t.logHeight + eps n :=
  (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by positivity) ((h.loc v hv).bill_nonneg _)))
    (wf_pos v).le).trans h.le

lemma gap {v : FPlace K} (hv : v ∈ d.s) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    deficit F (p v) x y ≤ eps n * ((d.r*d.t.logHeight + 1)/wf v) := by
  rw [eps,one_div,← div_eq_inv_mul,le_div_iff₀' (by positivity),(le_div_iff₀' (wf_pos v))]
  trans wf v * fee n s d F (p v)
  · exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ((h.loc v hv).deficit_le hx hy)
        (by positivity)).trans (le_add_of_nonneg_left ((h.loc v hv).loss_nonneg d.test)))
      (wf_pos v).le
  · refine (Finset.single_le_sum (f := fun w => wf w * fee n s d F (p w)) ?_ hv).trans
      (h.le.trans (add_le_add le_rfl (eps_le_one _)))
    exact fun w hw => mul_nonneg (wf_pos w).le (add_nonneg ((h.loc w hw).loss_nonneg d.test)
      (mul_nonneg (by positivity) ((h.loc w hw).bill_nonneg _)))

end Approx

variable (d : Demand X K)

def kappa (K : Type) [Field K] [NumberField K] [Places K] :=
  (Ten.wire K () () Bool).logHeight

def weight (C : ℕ) := (n+1) * card (PairSet s) * C

def overhead (C : ℕ) : ℝ :=
  d.r * weight n s C * kappa K

section Bound

variable [Fintype I] [DecidableEq I]

abbrev link (K : Type) [Field K] (w : Word I s) :=
  Ten.wire K (loc ∅ w) (loc Finset.univ w) Bool

variable (a : Finset (Slice I s))

def regular : Ten (PowSpace I X) K :=
  Ten.pi fun e : a => d.t.push (embed e.val)

lemma regular_test : Test (regular s d a) := Test.pi fun _ => d.test.push _

lemma regular_height : (regular s d a).logHeight = a.card*d.t.logHeight := by
  rw [regular,Ten.logHeight_pi (fun _ => (d.test.push _).nz)]
  change ∑ _e : a, d.t.logHeight = _
  simp

lemma regular_loss (F G) : loss F G (regular s d a) =
    ∑ e ∈ a, loss (F.pull (embed e)) (G.pull (embed e)) d.t := by
  rw [regular,loss_pi _ _ (fun _ => (d.test.push _).nz), ← Finset.sum_attach a]
  rfl

def cache (I K : Type) [Fintype I] [DecidableEq I] [Field K] : Ten (PowSpace I X) K :=
  Ten.pi (link s K)

lemma cache_test : Test (cache s I K) := Test.pi fun _ => Test.wire ..

lemma cache_height : (cache s I K).logHeight = card (Word I s) * kappa K := by
  rw [cache,Ten.logHeight_pi]
  · change ∑ _w : Word I s, kappa K = _
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  · exact fun _ => Ten.wire_nz _ _ _

variable (C m : ℕ)

def bundle : Ten (PowSpace I X) K :=
  regular s d a * cache s I K ^ (m * weight n s C)

lemma bundle_test : Test (bundle n s d a C m) :=
  (regular_test ..).mul ((cache_test _).pow _)

lemma bundle_height : d.r * (bundle n s d a C m).logHeight =
    a.card * (d.r * d.t.logHeight) + (card (Word I s) * (m:ℝ))*overhead n s d C := by
  rw [bundle,Ten.logHeight_mul (regular_test ..).nz (((cache_test _).pow _).nz),
    Ten.logHeight_pow (cache_test _).nz,regular_height,cache_height,Nat.cast_mul,overhead]
  ring

variable [MetricSpace X] {s C m} {F : TF (PowSpace I X) K}
variable (hf : F.Realizes) (hC : Dia s C) (hc : card I = m^2)
include hf hC hc

lemma cache_bound {v G} (h : Local F v d.pos G) :
    ∑ e ∈ a, bill s (F.pull (embed e)) (G.pull (embed e)) ≤
      card (PairSet s) * ((m * (C:ℝ)) * loss F G (cache s I K)) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ a)
    (fun _ _ _ => (h.pull _).bill_nonneg _)).trans ((total s hf G).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cache,loss_pi, Finset.mul_sum]
  · refine Finset.sum_le_sum fun w _ => h.wire_cost _ _ ?_
    rw [mul_assoc]
    exact loc_le s hf hC hc w
  · exact fun _ => Ten.wire_nz _ _ _

lemma bundle_bound {v G} (h : Local F v d.pos G) :
    ∑ e ∈ a, fee n s d (F.pull (embed e)) (G.pull (embed e)) ≤
      loss F G (bundle n s d a C m) := by
  rw [bundle,loss_mul _ _ (regular_test ..).nz (((cache_test _).pow _).nz),regular_loss,loss_pow]
  simp only [fee,Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (cache_bound d a hf hC hc h) (by positivity)).trans ?_)
  unfold weight
  push_cast
  exact le_of_eq (by ring)

lemma bad_bound (hb : HasBalance False F)
    (ha : ∀ e ∈ a, ¬∃ p, Approx n s d (F.pull (embed e)) p) :
    (a.card:ℝ) * eps n ≤ (card (Word I s)*(m:ℝ)) * overhead n s d C := by
  let t := bundle n s d a C m
  obtain ⟨p,hp⟩ := hb.answer ⟨t,bundle_test ..,d.s,d.r,d.pos⟩
  rw [← add_le_add_iff_left ((a.card:ℝ)*(d.r*d.t.logHeight)), ← bundle_height]
  refine le_trans ?_ hp.budget
  trans ∑ e ∈ a, ∑ v ∈ d.s, wf v *
      fee n s d (F.pull (embed e)) ((p v).pull (embed e))
  · rw [← mul_add, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he => le_of_not_gt fun hl => ha e he ?_
    exact ⟨_,⟨fun v hv => (hp.loc v hv).pull _,hl.le⟩⟩
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (bundle_bound n d a hf hC hc (hp.loc v hv)) (wf_pos v).le

lemma exists_slice (hb : HasBalance False F) (hs : s.Nonempty) (hm : 0 < (m:ℝ))
    (D : Finset (Demand X K)) (hD : ∑ d ∈ D, overhead n s d C < (m:ℝ)*eps n) :
    ∃ e : Slice I s, ∀ d ∈ D, ∃ p, Approx n s d (F.pull (embed e)) p := by
  classical
  let : Nonempty (↥s) := hs.to_subtype
  let bad d := Finset.univ.filter fun e : Slice I s => ¬∃ p, Approx n s d (F.pull (embed e)) p
  by_contra! h
  have hsub : Finset.univ ⊆ D.biUnion bad := by
    intro e he
    obtain ⟨d,hd,h'⟩ := h e
    exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨he,not_exists.mpr h'⟩⟩
  have hcard : card (Slice I s) ≤ ∑ d ∈ D, (bad d).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hlt : (card (Slice I s):ℝ) * eps n < (card (Word I s)*(m:ℝ)) * (m*eps n) := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hD (by positivity))
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (eps_pos _).le).trans ?_
    rw [Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ =>
      bad_bound n d _ hf hC hc hb (fun _ he => (Finset.mem_filter.mp he).2)
  rw [card_prod,hc,Nat.cast_mul,Nat.cast_pow] at hlt
  linarith only [hlt]

end Bound

variable [MetricSpace X]
variable (hp : ∀ i, Provides K (PowSpace (Fin i) X))
include hp

lemma finite (hs : s.Nonempty) (D : Finset (Demand X K)) :
    ∃ F : TF X K, F.Triv ∧ F.Realizes ∧ ∀ d ∈ D, ∃ p, Approx n s d F p := by
  obtain ⟨C,hC⟩ := dia_exists s
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 ((∑ d ∈ D, overhead n s d C)/eps n))
  obtain ⟨F,hf,hb⟩ := hp (m^2)
  obtain ⟨e,he⟩ := exists_slice n hf hC (card_fin _) hb hs (max_lt_iff.mp hm).1
    D ((div_lt_iff₀ (eps_pos _)).mp (max_lt_iff.mp hm).2)
  exact ⟨F.pull (embed e),(F.pull_triv _).mpr hb.triv,
    fun x y => by rw [TF.pull_dist,hf,dist_embed],he⟩

theorem provides [Nonempty X] : Provides K X True := by
  classical
  let x : X := Classical.ofNonempty
  let I := ℕ × Finset X × Finset (Demand X K)
  choose f ht hr ha using (fun i : I =>
    finite i.1 (insert x i.2.1) hp (Finset.insert_nonempty ..) i.2.2)
  let u : Ultrafilter I := Ultrafilter.of atTop
  obtain ⟨F,hl⟩ := TF.ultralimit u f
    (fun z => ⟨_,Eventually.of_forall fun i => le_of_eq (congrArg (· z) (ht i))⟩)
    (fun y z => ⟨_,Eventually.of_forall fun i => (hr i y z).le⟩)
  refine ⟨F,limit_realizes hl hr,TF.isClosed_triv.mem_of_tendsto hl
    (Eventually.of_forall ht), fun d => ?_⟩
  let p i := if h : d ∈ i.2.2 then (ha i d h).choose else fun _ => F
  have hp' : ∀ᶠ i in (u : Filter I), Approx i.1 (insert x i.2.1) d (f i) (p i) :=
    Ultrafilter.of_le _ ((eventually_ge_atTop ((0,∅,{d}):I)).mono fun i hi => by
      have h : d ∈ i.2.2 := hi.2.2 (Finset.mem_singleton_self _)
      rw [show p i = _ from _root_.dite_eq_left h]
      exact (ha i d h).choose_spec)
  have heps : Tendsto (fun i => eps i.1) (u : Filter I) (𝓝 0) :=
    eps_tendsto.comp (tendsto_atTop.2 fun n => Ultrafilter.of_le _
      ((eventually_ge_atTop ((n,∅,∅):I)).mono fun _ hi => hi.1))
  refine answer_limit u d p hl (fun v hv => hp'.mono fun _ hi => (hi.loc v hv).logVal)
    (fun v hv => ⟨0, fun t h => hp'.mono fun _ hi => by simpa using (hi.loc v hv).le t h⟩)
    (fun ε he => (hp'.and (heps.eventually (ge_mem_nhds he))).mono fun _ hi =>
      hi.1.cost.trans (add_le_add le_rfl hi.2))
    fun _ v hv y z ε he => ?_
  have hm (b : X) : ∀ᶠ i in (u : Filter I), b ∈ insert x i.2.1 :=
    Ultrafilter.of_le _ ((eventually_ge_atTop ((0,{b},∅):I)).mono fun _ hi =>
      Finset.mem_insert_of_mem (hi.2.1 (Finset.mem_singleton_self _)))
  filter_upwards [hp',hm y,hm z,
    (heps.mul_const ((d.r*d.t.logHeight+1)/wf v)).eventually
      (ge_mem_nhds (by simpa using he))] with i hi hy hz hu
  exact sub_le_iff_le_add'.mp ((hi.gap hv hy hz).trans hu)

end Resample

variable (K)

/-- Height + twists + resampling yield the pre-concentration system. -/
theorem space_proto (B D : Type) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [Fintype D] :
    ∃ F : TF (Space B D) K, Proto Space.dilate F := by
  obtain ⟨F,hf,hb,hd⟩ := space_radial.homog space_mul
    (Resample.provides (fun i => space_pi K B D (Fin i)))
  exact ⟨F,hb.proto hf hd⟩

theorem exists_proto : ProtoExists K :=
  fun n => space_proto K (ProtoBase n) (ProtoD n)

end BSD.Flat.Envelope

end OAI.NumberTheory.BirchSwinnertonDyer
