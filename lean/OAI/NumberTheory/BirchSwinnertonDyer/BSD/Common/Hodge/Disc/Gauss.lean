module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Disc
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Gauss filtration at radius one

Weight of pⁿ[a] is (n+v(a), v(a)), lexicographically.
Build an additive filtration `Raw` on A_inf[1/p]
by sums of A_inf multiples of monomials with weights ≥ a bound,
and its closure `band` on the Banach ring `Disc`.

* integer bounds recover gauge balls.
* the closed filtration is again multiplicative and restricts
  to the raw filtration on A_inf[1/p].
* a monomial does not belong to any higher step. In the proof
  terms of exponent >n are grouped together as p^{n+1} A_inf,
  and terms of exponent ≤n are grouped together as
  [b] times rational, for some v(b)>v(a).
  Now use saturation w.r.t. powers of p of divisibility by [b].
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Disc

abbrev G := ℝ ×ₗ ℝ

def w : G →+ ℝ where
  toFun g := (ofLex g).1
  map_zero' := rfl
  map_add' _ _ := rfl

def tail : G →+ ℝ where
  toFun g := (ofLex g).2
  map_zero' := rfl
  map_add' _ _ := rfl

def scale : ℝ →+ G where
  toFun r := toLex (r,0)
  map_zero' := rfl
  map_add' x y := by change _ = toLex (x+y,0+0); rw [add_zero]

lemma wt_le {g h : G} : g ≤ h ↔ w g < w h ∨ w g = w h ∧ tail g ≤ tail h :=
  Prod.Lex.le_iff

lemma wt_lt {g h : G} : g < h ↔ w g < w h ∨ w g = w h ∧ tail g < tail h :=
  Prod.Lex.lt_iff

lemma w_mono : Monotone w := fun _ _ h => (wt_le.mp h).elim le_of_lt (fun h => h.1.le)

lemma wt_ext {g h : G} (hw : w g = w h) (ht : tail g = tail h) : g = h :=
  ofLex.injective (Prod.ext hw ht)

@[simp] lemma w_scale (r : ℝ) : w (scale r) = r := rfl
@[simp] lemma tail_scale (r : ℝ) : tail (scale r) = 0 := rfl

lemma scale_le {g : G} (h : 0 ≤ tail g) {r : ℝ} :
    scale r ≤ g ↔ r ≤ w g := by
  rw [wt_le, w_scale, tail_scale, and_iff_left h]
  exact le_iff_lt_or_eq.symm

lemma exists_nat_scale_gt (g : G) : ∃ n : ℕ, g < scale n :=
  let ⟨n,hn⟩ := exists_nat_gt (w g)
  ⟨n, wt_lt.mpr (.inl hn)⟩

/-- A nonzero monomial pⁿ[a]. -/
structure Mon (p : Nat.Primes) where
  n : ℤ
  a : TiltInt p
  ne : a ≠ 0

open InvertP

variable {p : Nat.Primes}

instance : NormOneClass (Disc p) where
  norm_one := by
    refine le_antisymm (by simpa using norm_ainf p 1) ?_
    rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr (one_ne_zero (α := Disc p)))]
    simpa using norm_mul_le (1 : Disc p) 1

namespace Mon
variable (M N : Mon p)

def eval : Disc p := pp p M.n * algebraMap _ _ (AInf.teich M.a)

lemma rational : Rational M.eval :=
  (Rational.pp p _).mul (Rational.ainf _)

def v : ℝ :=
  (Tilt.v M.a.val).untop (Tilt.v.ne_top_iff.mpr (fun h => M.ne (Subtype.ext h)))

lemma valp : Tilt.v M.a.val = M.v := (WithTop.coe_untop ..).symm

lemma v_nonneg : 0 ≤ M.v := by
  rw [← WithTop.coe_le_coe, ← M.valp]
  exact (valp_nonneg p).mpr M.a.property

def wt : G := toLex (M.n+M.v,M.v)

@[simp] lemma w_wt : w M.wt = M.n + M.v := rfl
@[simp] lemma tail_wt : tail M.wt = M.v := rfl

lemma scale_le (r : ℝ) : scale r ≤ M.wt ↔ r ≤ M.n + M.v :=
  Disc.scale_le M.v_nonneg

lemma n_eq : M.n = w M.wt - tail M.wt := by rw [w_wt, tail_wt, add_sub_cancel_right]

lemma n_eq_of_wt (h : M.wt = N.wt) : M.n = N.n := by
  rw [← Int.cast_inj (α := ℝ), M.n_eq, N.n_eq, h]

instance : Mul (Mon p) where
  mul M N := ⟨M.n + N.n, M.a*N.a, mul_ne_zero M.ne N.ne⟩

lemma n_mul : (M*N).n = M.n + N.n := rfl
lemma a_mul : (M*N).a = M.a*N.a := rfl

lemma eval_mul : (M*N).eval = M.eval * N.eval := by
  rw [eval, n_mul, pp_add, a_mul, map_mul, map_mul, mul_mul_mul_comm]; rfl

lemma v_mul : (M*N).v = M.v + N.v := by
  rw [← WithTop.coe_eq_coe, WithTop.coe_add, ← M.valp, ← N.valp, ← (M*N).valp]
  exact Tilt.v.map_mul _ _

lemma wt_mul : (M*N).wt = M.wt + N.wt := by
  apply wt_ext
  · simp only [map_add, w_wt, n_mul, v_mul, Int.cast_add]
    exact add_add_add_comm ..
  · rw [map_add, tail_wt, tail_wt, tail_wt, v_mul]

variable (p)

def P (j : ℤ) : Mon p := ⟨j, 1, one_ne_zero⟩

lemma eval_P (j : ℤ) : (P p j).eval = pp p j := by simp [eval, P]

lemma wt_P (j : ℤ) : (P p j).wt = scale j := by
  have hv : (P p j).v = 0 := by
    rw [← WithTop.coe_eq_coe, ← valp]
    exact Tilt.v.map_one
  apply wt_ext
  · rw [w_wt, hv, add_zero]; rfl
  · rw [tail_wt, hv]; rfl

def Z : Mon p := ⟨-1, pFlat p, by
  intro h
  have := v_pFlat p
  rw [h, show (0 : TiltInt p).val = 0 by rfl, AddValuation.map_zero] at this
  exact WithTop.top_ne_coe (a := (1 : ℝ)) this⟩

lemma eval_Z : (Z p).eval = Disc.Z p := rfl

lemma v_Z : (Z p).v = 1 := by
  rw [← WithTop.coe_eq_coe, ← valp]
  exact v_pFlat p

lemma w_Z : w (Z p).wt = 0 := by rw [w_wt, v_Z]; simp [Z]

lemma wt_Z : 0 ≤ (Z p).wt := by
  rw [wt_le, w_Z, map_zero, map_zero, tail_wt, v_Z]
  exact .inr ⟨rfl,zero_le_one⟩

variable {p}

lemma norm_eval (h : 0 ≤ M.wt) : ‖M.eval‖ ≤ 1 := by
  rcases le_total 0 M.n with hn | hn
  · rw [eval, norm_pp_mul]
    have : rad p M.n ≤ 1 := by rw [← rad_zero p]; exact (rad_anti p).antitone hn
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) this) (norm_ainf p _)
  obtain ⟨n,hn⟩ : ∃ n : ℕ, M.n = -n := ⟨(-M.n).toNat, by omega⟩
  obtain ⟨a,ha⟩ : pFlat p ^ n ∣ M.a := by
    rw [← valp_le_iff_dvd p, M.valp]
    change Tilt.v ((pFlat p).val ^ n) ≤ _
    rw [AddValuation.map_pow, v_pFlat, ← WithTop.coe_one, ← WithTop.coe_nsmul,
      WithTop.coe_le_coe, nsmul_eq_mul, mul_one]
    rwa [← map_zero scale, scale_le, hn, Int.cast_neg, Int.cast_natCast, add_comm,
      ← sub_eq_add_neg, sub_nonneg] at h
  have he : M.eval = Disc.Z p ^ n * algebraMap _ _ (AInf.teich a) := by
    rw [eval, hn, ha, map_mul, map_pow, map_mul, map_pow, Disc.Z, mul_pow, ← mul_assoc,
      ← algebraMap_zpow, ← algebraMap_zpow, ← map_pow (algebraMap ℚ_[p] _),
      zpow_neg, zpow_natCast, zpow_neg, zpow_one, inv_pow]
    rfl
  rw [he]
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_ainf p _))
  exact (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) (norm_Z p))

end Mon

/-- Raw additive filtration. -/
inductive Raw (g : G) : Disc p → Prop
  | zero : Raw g 0
  | atom (M : Mon p) (h : g ≤ M.wt) (a : AInf p) : Raw g (M.eval * algebraMap _ _ a)
  | add {x y} (hx : Raw g x) (hy : Raw g y) : Raw g (x+y)

variable {g h : G} {x y : Disc p}

namespace Raw

lemma weaken (hx : Raw g x) (hh : h ≤ g) : Raw h x := by
  induction hx with
  | zero => exact .zero
  | atom M h a => exact .atom M (hh.trans h) a
  | add _ _ ix iy => exact .add ix iy

lemma neg (hx : Raw g x) : Raw g (-x) := by
  induction hx with
  | zero => rw [neg_zero]; exact .zero
  | atom M h a => simpa only [map_neg, mul_neg] using atom M h (-a)
  | add _ _ ix iy => rw [neg_add]; exact .add ix iy

lemma sub (hx : Raw g x) (hy : Raw g y) : Raw g (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma mul (hx : Raw g x) (hy : Raw h y) : Raw (g+h) (x*y) := by
  induction hx with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ i j => rw [add_mul]; exact i.add j
  | atom M gx a =>
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ i j => rw [mul_add]; exact i.add j
    | atom N gy b =>
      rw [mul_mul_mul_comm, ← map_mul, ← Mon.eval_mul]
      exact .atom _ (by rw [Mon.wt_mul]; exact add_le_add gx gy) _

lemma eval (M : Mon p) : Raw M.wt M.eval := by simpa using atom M le_rfl 1

lemma ainf (a : AInf p) : Raw 0 (algebraMap _ (Disc p) a) := by
  simpa only [Mon.eval_P, pp_zero, one_mul, Mon.wt_P, Int.cast_zero, map_zero]
    using atom (Mon.P p 0) le_rfl a

lemma Z (p : Nat.Primes) : Raw 0 (Z p) :=
  (eval (Mon.Z p)).weaken (Mon.wt_Z p)

lemma rational (hx : Raw g x) : Rational x := by
  induction hx with
  | zero => simpa using Rational.ainf (0 : AInf p)
  | atom M _ a => exact M.rational.mul (.ainf a)
  | add _ _ i j => exact i.add j

lemma norm_le_one (hx : Raw 0 x) : ‖x‖ ≤ 1 := by
  induction hx with
  | zero => simp
  | atom M h a =>
    exact (norm_mul_le ..).trans (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (M.norm_eval h)) (norm_ainf p _))
  | add _ _ i j =>
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le i j)

lemma of_norm_le_one (hx : Rational x) (hn : ‖x‖ ≤ 1) : Raw 0 x :=
  raw_induction ainf (Z p) sub (fun hx hy => (hx.mul hy).weaken (by simp)) hx hn

lemma pp_mul (hx : Raw g x) (j : ℤ) : Raw (scale j + g) (pp p j * x) := by
  simpa only [Mon.wt_P, Mon.eval_P] using (eval (Mon.P p j)).mul hx

lemma norm_le {j : ℤ} (hx : Raw (scale j) x) : ‖x‖ ≤ rad p j := by
  have hh := hx.pp_mul (-j)
  rw [Int.cast_neg, map_neg, neg_add_cancel] at hh
  rw [← pp_mul_cancel p j x, norm_pp_mul]
  exact mul_le_of_le_one_right (rad_pos p j).le hh.norm_le_one

lemma of_norm_le {j : ℤ} (hx : Rational x) (hn : ‖x‖ ≤ rad p j) :
    Raw (scale j) x := by
  have h := of_norm_le_one ((Rational.pp p (-j)).mul hx) (by
    rwa [← mul_le_mul_iff_right₀ (rad_pos p j), ← norm_pp_mul, pp_mul_cancel, mul_one])
  simpa only [pp_mul_cancel, add_zero] using h.pp_mul j

end Raw

def rawBand (p : Nat.Primes) (g : G) : AddSubgroup (Disc p) where
  carrier := {x | Raw g x}
  zero_mem' := .zero
  add_mem' := Raw.add
  neg_mem' := Raw.neg

/-- Gauss filtration on the Banach ring. -/
def band (p : Nat.Primes) (g : G) : AddSubgroup (Disc p) :=
  (rawBand p g).topologicalClosure

lemma Raw.mem (hx : Raw g x) : x ∈ band p g :=
  (rawBand p g).le_topologicalClosure hx

lemma band_anti (p : Nat.Primes) : Antitone (band p) :=
  fun _ _ h => AddSubgroup.topologicalClosure_mono (fun _ hx => Raw.weaken hx h)

lemma isClosed_band (p : Nat.Primes) (g : G) : IsClosed (band p g : Set (Disc p)) :=
  (rawBand p g).isClosed_topologicalClosure

lemma band_induction {P : Disc p → Prop} (hc : IsClosed {x | P x})
    (h : ∀ x, Raw g x → P x) (hx : x ∈ band p g) : P x :=
  closure_minimal (s := (rawBand p g : Set (Disc p))) (fun x => h x) hc hx

lemma mul_mem_band (hx : x ∈ band p g) (hy : y ∈ band p h) : x*y ∈ band p (g+h) :=
  band_induction (P := fun x => x*y ∈ band p (g+h))
    ((isClosed_band ..).preimage (continuous_id.mul continuous_const))
    (fun x hx' => band_induction (P := fun y => x*y ∈ band p (g+h))
      ((isClosed_band ..).preimage (continuous_const.mul continuous_id))
      (fun _ hy' => (hx'.mul hy').mem) hy) hx

lemma raw_of_mem (hr : Rational x) (hx : x ∈ band p g) : Raw g x := by
  obtain ⟨n,hn⟩ := exists_nat_scale_gt g
  obtain ⟨y,hy,h⟩ := Metric.mem_closure_iff (s := (rawBand p g : Set (Disc p))) |>.mp hx _ (rad_pos p n)
  change Raw g y at hy
  rw [dist_eq_norm] at h
  exact sub_add_cancel x y ▸ ((Raw.of_norm_le (hr.sub hy.rational) h.le).weaken
    (by simpa using hn.le)).add hy

lemma scale_iff (x : Disc p) (j : ℤ) : x ∈ band p (scale j) ↔ ‖x‖ ≤ rad p j := by
  constructor
  · exact band_induction (P := fun x => ‖x‖ ≤ rad p j)
      (isClosed_le continuous_norm continuous_const) (fun _ hx => hx.norm_le)
  · intro hx
    apply (Metric.mem_closure_iff (s := (rawBand p (scale j) : Set (Disc p)))).mpr
    intro ε hε
    obtain ⟨m,hmin⟩ := ((tendsto_rad_natCast p).eventually
      (gt_mem_nhds (lt_min hε (rad_pos p j)))).exists
    obtain ⟨hm,hm'⟩ := lt_min_iff.mp hmin
    obtain ⟨y,hy,h⟩ := approx x m
    refine ⟨y,Raw.of_norm_le hy ?_, by rw [dist_eq_norm]; exact lt_of_le_of_lt h hm⟩
    rw [← sub_sub_self x y]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx (by rw [norm_neg]; exact h.trans hm'.le))

/-! ### Monomial exactness -/

private def Split (r : ℝ) (x : Disc p) : Prop :=
  ∃ (b : TiltInt p) (y : Disc p) (z : AInf p),
    (r : WithTop ℝ) < Tilt.v b.val ∧ Rational y ∧
    x = algebraMap _ _ (AInf.teich b) * y + algebraMap _ _ ((p : AInf p)*z)

namespace Split

variable {r : ℝ}

private lemma high (r : ℝ) (z : AInf p) :
    Split r (algebraMap _ (Disc p) ((p : AInf p)*z)) :=
  ⟨0,_,z,by simp,Rational.ainf 0,by simp⟩

private lemma add (hx : Split r x) (hy : Split r y) : Split r (x+y) := by
  obtain ⟨b,x,z,hb,hx,rfl⟩ := hx
  obtain ⟨c,y,w,hc,hy,rfl⟩ := hy
  obtain ⟨a,ha,⟨e,rfl⟩,⟨f,rfl⟩⟩ : ∃ a : TiltInt p, (r : WithTop ℝ) < Tilt.v a.val ∧ a ∣ b ∧ a ∣ c :=
    (le_total (Tilt.v b.val) (Tilt.v c.val)).elim
      (fun h => ⟨_,hb,dvd_refl _,(valp_le_iff_dvd p _ _).mp h⟩)
      (fun h => ⟨_,hc,(valp_le_iff_dvd p _ _).mp h,dvd_refl _⟩)
  refine ⟨_,_,z+w,ha, ((Rational.ainf (AInf.teich e)).mul hx).add
    ((Rational.ainf (AInf.teich f)).mul hy), ?_⟩
  rw [add_add_add_comm, mul_add (p : AInf p), map_add, mul_add]
  simp only [map_mul, mul_assoc]

private lemma of_raw (hx : Raw g x) (hg : toLex (r,r) < g) : Split r x := by
  induction hx with
  | zero => simpa using high r (0 : AInf p)
  | add _ _ i j => exact i.add j
  | atom M h z =>
    rcases le_or_gt M.n 0 with hn | hn
    · refine ⟨M.a,_,0,?_,(Rational.pp p M.n).mul (Rational.ainf z), ?_⟩
      · rw [M.valp, WithTop.coe_lt_coe]
        rcases wt_lt.mp (lt_of_lt_of_le hg h) with h | h
        · rw [Mon.w_wt] at h
          exact lt_of_lt_of_le h (add_le_of_nonpos_left (by exact_mod_cast hn))
        · exact h.2
      · rw [Mon.eval, mul_zero, map_zero, add_zero, mul_comm (pp ..), mul_assoc]
    · obtain ⟨n,hn'⟩ : ∃ n : ℕ, M.n = 1+n := ⟨(M.n-1).toNat, by omega⟩
      have hi := high r ((p : AInf p)^n * (AInf.teich M.a * z))
      rw [Mon.eval, hn', pp_add, pp_one, pp_natCast, mul_assoc, mul_assoc]
      simpa only [map_mul, map_pow, map_natCast] using hi

private lemma lt_of_teich {a : TiltInt p} (h : Split r (algebraMap _ (Disc p) (AInf.teich a))) :
    (r : WithTop ℝ) < Tilt.v a.val := by
  obtain ⟨b,y,z,hb,hy,h⟩ := h
  rw [← sub_eq_iff_eq_add, ← map_sub] at h
  have hd := map_dvd AInf.red (hy.saturated h)
  rw [AInf.red_teich, map_sub, AInf.red_teich, map_mul, map_natCast,
    CharP.cast_eq_zero, zero_mul, sub_zero] at hd
  exact lt_of_lt_of_le hb ((valp_le_iff_dvd p _ _).mpr hd)

end Split

theorem monomial_exact (M : Mon p) (g : G) :
    M.eval ∈ band p g ↔ g ≤ M.wt := by
  refine ⟨fun h => ?_, fun h => ((Raw.eval M).weaken h).mem⟩
  by_contra! hg
  have he : toLex (M.v,M.v) = scale (-M.n) + M.wt := by
    apply wt_ext
    · rw [map_add, w_scale, Mon.w_wt, neg_add_cancel_left]; rfl
    · rw [map_add, tail_scale, Mon.tail_wt, zero_add]; rfl
  have hr := (raw_of_mem M.rational h).pp_mul (-M.n)
  rw [Mon.eval, pp_neg_mul_cancel, Int.cast_neg] at hr
  have := (Split.of_raw (r := M.v) hr (he ▸ add_lt_add_right hg _)).lt_of_teich
  rw [M.valp] at this
  exact lt_irrefl _ this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Disc
