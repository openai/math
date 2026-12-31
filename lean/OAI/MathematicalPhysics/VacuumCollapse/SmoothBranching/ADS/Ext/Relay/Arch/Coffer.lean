module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Third derivative budgets

We track three derivatives as needed for using the arch trajectories
as references for launching strips. The third derivative can be more
expensive; we keep that allowance constant through the calculations
here. Composition is estimated via a Hessian of a first derivative
with moving direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ Set Filter
open scoped FastAdd ZoomCalc.Fast

variable [Zoom]
variable {X A B C : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

/-- Value and first two derivatives cost p; third derivatives can cost p*L. -/
structure Coffer (L : K) (f : X → A) (x : X) (p : K) : Prop where
  lo : 1 ≤ L
  one : 1 ≤ p
  coin : Coin f x p p p
  third (v) : size v ≤ 1 → size (iterZ 3 f x v) ≤ p*L

namespace Coffer
open scoped ZoomCalc.KRing KArith

variable {L : K} {f : X → A} {x : X} {p q r : K}

theorem nonneg (h : Coffer L f x p) : 0 ≤ p :=
  zero_le_one.trans h.one

theorem hol (h : Coffer L f x p) : HolAt f x :=
  h.coin.hol

theorem congr {g} (h : Coffer L f x p) (e : f =ᶠ[nhdsZ x] g) :
    Coffer L g x p :=
  ⟨h.lo, h.one, h.coin.congr e,
   fun v hv => by rw [← iterZ_congr e]; exact h.third v hv⟩

variable [GenericTheory]

theorem mono (h : Coffer L f x p) (e : p ≤ q) : Coffer L f x q :=
  ⟨h.lo, h.one.trans e, h.coin.mono e e e,
   fun v hv => (h.third v hv).trans
     (mul_le_mul_of_nonneg_right e (zero_le_one.trans h.lo))⟩

theorem const (lo : 1 ≤ L) {y : A} (hp : 1 ≤ p) (hy : size y ≤ p) :
    Coffer L (fun _ => y) x p := by
  have pn := zero_le_one.trans hp
  refine ⟨lo, hp, (Coin.const y).mono hy pn pn, fun v _ => ?_⟩
  simp only [iterZ_three,ddZ,difZ_const,size_zero]
  exact mul_nonneg pn (zero_le_one.trans lo)

theorem scalar (lo : 1 ≤ L) {y : K} (hp : 1 ≤ p) (hy : |y| ≤ p) :
    Coffer L (fun _ => y) x p :=
  const lo hp ((size_k y).trans_le hy)

theorem id (lo : 1 ≤ L) (hp : 1 ≤ p) (hx : size x ≤ p) :
    Coffer L (fun y => y) x p := by
  have pn := zero_le_one.trans hp
  refine ⟨lo, hp, (Coin.id x).mono hx hp pn, fun v _ => ?_⟩
  simp only [iterZ_three,ddZ,difZ_id,difZ_const,size_zero]
  exact mul_nonneg pn (zero_le_one.trans lo)

/-- It's enough to exhibit the Hessian bound on each first derivative. -/
theorem of_slope (lo : 1 ≤ L) (hp : 1 ≤ p) (h : Coin f x p p p)
    (hs : ∀ v, size v ≤ 1 → Coin (fun y => difZ f y v) x p p (p*L)) :
    Coffer L f x p := by
  refine ⟨lo, hp, h, fun v hv => ?_⟩
  rw [iterZ_three, ddZ_eq]
  have hv' := size_pi_le_iff.mp hv
  refine (hs _ (hv' 2)).iter_unit (size_pi_le_iff.mpr fun i => ?_)
  fin_cases i
  · exact hv' 0
  · exact hv' 1

variable [ArcTheory]

theorem slope (h : Coffer L f x p) {v} (hv : size v ≤ 1) :
    Coin (fun y => difZ f y v) x p p (p*L) := by
  exact Coin.derivative_of_unit h.hol (fun _ => h.coin.dif_unit)
    (fun _ => h.coin.iter_unit) h.third hv

/-! ## Composition -/

omit [GenericTheory] in
/-- Hessian of derivative including the direction as a variable. -/
theorem ddZ_tangent (h : HolAt f x) (u a b c d) :
    ddZ (fun y : X × X => difZ f y.1 y.2) (x,u) (a,b) (c,d) =
      (ddZ (fun y => difZ f y c) x a u + ddZ f x b c) + ddZ f x a d := by
  rw [show ddZ f x b c = _ from Eq.refl (difZ (fun y => difZ f y c) x b),
      ← difZ_tangent (h.holAt_difZ_const c)]
  apply HasDifZ.difZ
  refine ((((h.holAt_difZ_const c).holAt_difZ u).hasDifZ _).add
    (HasDifZ.id.fst.comp (h.holAt_difZ_const d))).congr ?_
  filter_upwards [(HolAt.id.fst (x := (x,u))).contAtZ.tendsto.eventually h.eventually] with y hy
  rw [difZ_tangent hy _ c d, ddZ_comm hy c]
  rfl

private theorem tangent_coin (h : Coffer L f x p) {u} (hu : size u ≤ q) :
    Coin (fun y : X × X => difZ f y.1 y.2) (x,u) (p*q) (p*q+p) (p*L*q+p+p) := by
  have pn := h.nonneg
  have ln := zero_le_one.trans h.lo
  have bnd {a b} (ha : size a ≤ 1) (hb : size b ≤ 1) :
      size (ddZ f x a b) ≤ p := by
    rw [ddZ_eq]
    refine h.coin.iter_unit (size_pi_le_iff.mpr fun i => ?_)
    fin_cases i
    · exact ha
    · exact hb
  refine Coin.of_unit (h.hol.holAt_difZ _)
    ((h.coin.dif _).trans (mul_le_mul_of_nonneg_left hu pn)) ?_ ?_
  · intro ⟨a,b⟩ hab
    have ha := (size_fst_le _).trans hab
    have hb := (size_snd_le _).trans hab
    rw [difZ_tangent h.hol]
    exact (size_add_le ..).trans (add_le_add
      ((h.coin.sec ..).trans (mul_le_mul (mul_le_of_le_one_right pn ha) hu
        (size_nonneg _) pn))
      (h.coin.dif_unit hb))
  · intro v hv
    rw [iterZ_two]
    have h0 := size_pi_le_iff.mp hv 0
    have h1 := size_pi_le_iff.mp hv 1
    generalize v 0 = b at *
    generalize v 1 = d at *
    rcases b with ⟨a,b⟩
    rcases d with ⟨c,d⟩
    have ha := (size_fst_le _).trans h0
    have hb := (size_snd_le _).trans h0
    have hc := (size_fst_le _).trans h1
    have hd := (size_snd_le _).trans h1
    rw [ddZ_tangent h.hol]
    refine (size_add_le ..).trans (add_le_add
      ((size_add_le ..).trans (add_le_add ?_ (bnd hb hc))) (bnd ha hd))
    exact ((h.slope hc).sec ..).trans (mul_le_mul
      (mul_le_of_le_one_right (mul_nonneg pn ln) ha) hu
      (size_nonneg _) (mul_nonneg pn ln))

theorem comp {g : A → B} (hg : Coffer L g (f x) q) (hf : Coffer L f x p) :
    Coffer L (fun x => g (f x)) x (5*q*p^3) := by
  have n := hf.nonneg
  have n' := hg.nonneg
  have nL := zero_le_one.trans hf.lo
  have t := le_mul_of_one_le_right n' hf.one
  have t2 := le_mul_of_one_le_right (n'.trans t) hf.one
  have t3 := le_mul_of_one_le_right ((n'.trans t).trans t2) hf.one
  have roof : q*p^2+q*p ≤ 5*q*p^3 := by karith [hg.one,t,t2,t3]
  have head : q*p ≤ 5*q*p^3 := by karith [n',t,t2,t3]
  refine of_slope hf.lo ((hg.one.trans t).trans head)
    ((hg.coin.comp hf.coin).mono (t.trans head) head roof) ?_
  intro v hv
  have op := (hg.tangent_coin (hf.coin.dif_unit hv)).comp (f := fun y => (f y, difZ f y v))
    ((hf.coin.mono le_rfl le_rfl (le_mul_of_one_le_right n hf.lo)).pair (hf.slope hv))
  refine ((op.mono head ?_ ?_).congr ?_)
  · karith [roof]
  · karith [t3*nL,t2*nL,hf.lo*n'*n*n]
  · filter_upwards [hf.hol.eventually,
      hf.hol.contAtZ.tendsto.eventually hg.hol.eventually] with y fy gy
    exact (gy.difZ_comp fy v).symm

/-! ## Linear operations -/

theorem add {g : X → A} (hf : Coffer L f x p) (hg : Coffer L g x q) :
    Coffer L (fun x => f x + g x) x (p+q) :=
  ⟨hf.lo, hf.one.trans (le_add_of_nonneg_right hg.nonneg), hf.coin.add hg.coin,
   fun v hv => by
     rw [hf.hol.iterZ_add hg.hol, add_mul]
     exact (size_add_le ..).trans (add_le_add (hf.third v hv) (hg.third v hv))⟩

theorem neg (h : Coffer L f x p) :
    Coffer L (fun x => -f x) x p :=
  ⟨h.lo, h.one, h.coin.neg,
   fun v hv => by
     rw [h.hol.iterZ_neg, size_neg]
     exact h.third v hv⟩

theorem sub {g : X → A} (hf : Coffer L f x p) (hg : Coffer L g x q) :
    Coffer L (fun x => f x - g x) x (p+q) :=
  (hf.add hg.neg).congr (.of_forall fun _ => (sub_eq_add_neg ..).symm)

omit [GenericTheory] in
theorem linear (h : Coffer L f x p) (ℓ : A →ₗ[K] B)
    (he : ∀ y, size (ℓ y) ≤ size y) :
    Coffer L (fun x => ℓ (f x)) x p :=
  ⟨h.lo, h.one, h.coin.linear_one ℓ he,
   fun v hv => by
     rw [h.hol.iterZ_linear]
     exact (he _).trans (h.third v hv)⟩

theorem fst {f : X → A × B} (h : Coffer L f x p) :
    Coffer L (fun x => (f x).1) x p :=
  h.linear (LinearMap.fst ..) size_fst_le

theorem snd {f : X → A × B} (h : Coffer L f x p) :
    Coffer L (fun x => (f x).2) x p :=
  h.linear (LinearMap.snd ..) size_snd_le

theorem pair {g : X → B} (hf : Coffer L f x p) (hg : Coffer L g x p) :
    Coffer L (fun x => (f x,g x)) x p :=
  ⟨hf.lo, hf.one, hf.coin.pair hg.coin,
   fun v hv => by
     rw [hf.hol.iterZ_pair hg.hol]
     exact size_prod_le (hf.third v hv) (hg.third v hv)⟩

theorem pair_add {g : X → B} (hf : Coffer L f x p) (hg : Coffer L g x q) :
    Coffer L (fun x => (f x,g x)) x (p+q) :=
  (hf.mono (le_add_of_nonneg_right hg.nonneg)).pair
    (hg.mono (le_add_of_nonneg_left hf.nonneg))

variable {m n : Type}

theorem apply [Finite n] {f : X → n → A} (h : Coffer L f x p) (i : n) :
    Coffer L (fun x => f x i) x p :=
  h.linear (LinearMap.proj i) fun y => size_apply_le y i

theorem pi [Finite n] [Nonempty n] {f : X → n → A}
    (h : ∀ i, Coffer L (fun x => f x i) x p) : Coffer L f x p := by
  inhabit n
  have hc := Coin.pi fun i => (h i).coin
  refine ⟨(h default).lo, (h default).one, hc,
    fun v hv => size_pi_le_iff.mpr fun i => ?_⟩
  rw [← hc.hol.iterZ_apply]
  exact (h i).third v hv

/-! ## Product rules -/

theorem bilinear {g : X → B} (hf : Coffer L f x p) (hg : Coffer L g x q)
    (T : A →ₗ[K] B →ₗ[K] C) (hr : 1 ≤ r)
    (hb : ∀ y z, size (T y z) ≤ r * size y * size z) :
    Coffer L (fun x => T (f x) (g x)) x (8*r*p*q) := by
  have rn := zero_le_one.trans hr
  have lo : 1 ≤ r*(p*q) := one_le_mul_of_one_le_of_one_le hr
    (one_le_mul_of_one_le_of_one_le hf.one hg.one)
  refine of_slope hf.lo (by karith [lo]) ?_ ?_
  · exact (hf.coin.bilinear hg.coin T rn hb).mono (by karith [lo])
      (by karith [lo]) (by karith [lo])
  · intro v hv
    have l := (hf.slope hv).bilinear hg.coin T rn hb
    have s := hf.coin.bilinear (hg.slope hv) T rn hb
    refine ((l.add s).mono (by karith [lo]) (by karith [lo])
      (by karith [rn*hf.nonneg*hg.nonneg*hf.lo])).congr ?_
    filter_upwards [hf.hol.eventually,hg.hol.eventually] with y fy gy
    exact (fy.difZ_bilinear gy T v).symm

theorem smul {f : X → K} {g : X → A} (hf : Coffer L f x p) (hg : Coffer L g x q) :
    Coffer L (fun x => f x • g x) x (8*p*q) := by
  have h := hf.bilinear hg (LinearMap.lsmul K A) le_rfl fun y z => by
    rw [one_mul,size_k]
    exact (size_smul y z).le
  rw [mul_one] at h
  exact h

theorem mul {f g : X → K} (hf : Coffer L f x p) (hg : Coffer L g x q) :
    Coffer L (fun x => f x * g x) x (8*p*q) :=
  hf.smul hg

theorem sq {f : X → K} (hf : Coffer L f x p) :
    Coffer L (fun x => (f x)^2) x (8*p*p) :=
  (hf.mul hf).congr (.of_forall fun _ => (pow_two _).symm)

open scoped Matrix

theorem dot [Fintype n] {f g : X → n → K}
    (hf : Coffer L f x p) (hg : Coffer L g x q)
    (hr : 1 ≤ r) (hn : (Fintype.card n : K) ≤ r) :
    Coffer L (fun x => f x ⬝ᵥ g x) x (8*r*p*q) := by
  refine hf.bilinear hg (dotProductBilin (A:=K) (m:=n) K K) hr fun y z => ?_
  rw [mul_assoc,size_k]
  exact (abs_dotProduct_le y z).trans (mul_le_mul_of_nonneg_right hn
    (mul_nonneg (size_nonneg _) (size_nonneg _)))

theorem mulVec [Fintype n] [Finite m] {f : X → Matrix m n K} {g : X → n → K}
    (hf : Coffer L f x p) (hg : Coffer L g x q)
    (hr : 1 ≤ r) (hn : (Fintype.card n : K) ≤ r) :
    Coffer L (fun x => f x *ᵥ g x) x (8*r*p*q) := by
  refine hf.bilinear hg (Matrix.mulVecBilin (A:=K) (m:=m) (n:=n) K K) hr fun y z => ?_
  rw [mul_assoc]
  exact (size_mulVec_le y z).trans (mul_le_mul_of_nonneg_right hn
    (mul_nonneg (size_nonneg _) (size_nonneg _)))

/-! ## Scalar functions -/

theorem of_deriv {f f' : K → K} {x} (lo : 1 ≤ L) (hp : 1 ≤ p)
    (cf : Coin f x p p p) (cf' : Coin f' x p p p)
    (he : ∀ᶠ y in nhdsZ x, HasDifZ f y 1 (f' y)) :
    Coffer L f x p := by
  refine of_slope lo hp cf fun v hv => ?_
  rw [size_k] at hv
  have cv := cf'.scale v hv
  rw [one_mul] at cv
  refine (cv.mono le_rfl le_rfl (le_mul_of_one_le_right
    (zero_le_one.trans hp) lo)).congr ?_
  filter_upwards [he,cf.hol.eventually] with y h hy
  rw [hy.difZ_eq_smul, h.difZ]

theorem recip {x : K} (lo : 1 ≤ L) (hp : 1 ≤ p) (hx : x ≠ 0) (hx' : |x⁻¹| ≤ p) :
    Coffer L (fun x => x⁻¹) x (6*p^4) := by
  obtain ⟨i,hi⟩ := exists_low hx
  have pw (n : ℕ) (hn : n ≤ 4) : p^n ≤ p^4 := pow_le_pow_right₀ hp hn
  have e := pw 1 (by decide)
  have e2 := pw 2 (by decide)
  have e3 := pw 3 (by decide)
  have c := Coin.recip hx hx'
  refine of_deriv (f' := fun x => -((x⁻¹)^2)) lo (by karith [e,hp])
    (c.mono (by karith [e,hp]) (by karith [e,e2,hp]) (by karith [e,e3,hp]))
    (c.sq.neg.mono (by karith [e,e2,hp]) (by karith [e,e3,hp]) (by karith)) ?_
  filter_upwards [eventually_high_nhdsZ i] with y hy
  have ne : y ≠ 0 := fun eq => (hy.abs_lt hi).ne (by rw [eq,zero_sub,abs_neg])
  exact (HasDifZ.id.inv ne).congr_value (by kring)

theorem inv {f : X → K} (hf : Coffer L f x p) (hq : 1 ≤ q)
    (hx : f x ≠ 0) (hx' : |(f x)⁻¹| ≤ q) :
    Coffer L (fun x => (f x)⁻¹) x (5*(6*q^4)*p^3) :=
  (recip hf.lo hq hx hx').comp hf

omit [GenericTheory] [ArcTheory] in
theorem div_mul {f g : X → K} (h : Coffer L (fun x => f x * (g x)⁻¹) x p) :
    Coffer L (fun x => f x / g x) x p :=
  h.congr (.of_forall fun _ => (div_eq_mul_inv ..).symm)

variable [ElemTheory]

theorem root {x : K} (lo : 1 ≤ L) (hp : 1 ≤ p) (hx : 0 < x)
    (hq : K.sqrt x ≤ p) (hr : (2*K.sqrt x)⁻¹ ≤ p) :
    Coffer L K.sqrt x (12*p^5) := by
  obtain ⟨i,hi⟩ := exists_low hx.ne'
  have pw (n : ℕ) (hn : n ≤ 5) : p^n ≤ p^5 := pow_le_pow_right₀ hp hn
  have v : p ≤ 12*p^5 := by karith [pw 1 (by decide),hp]
  have w : 2*p^3 ≤ 12*p^5 := by karith [pw 3 (by decide),v,hp]
  have c := Coin.root hx hq hr
  have n := mul_pos zero_lt_two (K.sqrt_pos.mpr hx)
  have d := (c.scale 2 (abs_of_pos zero_lt_two).le).inv n.ne'
    ((abs_of_pos (inv_pos.mpr n)).trans_le hr)
  refine of_deriv lo (hp.trans v) (c.mono v v w)
    (d.mono v (by karith [w]) (by karith)) ?_
  filter_upwards [eventually_high_nhdsZ i] with y hy
  have h := (abs_lt.mp ((hy.abs_lt hi).trans_eq (abs_of_pos hx))).1
  exact (HasDifZ.id.sqrt (by karith [h])).congr_value (one_div _)

theorem sqrt {f : X → K} (hf : Coffer L f x p) (hq : 1 ≤ q)
    (hx : 0 < f x) (hv : K.sqrt (f x) ≤ q) (hr : (2*K.sqrt (f x))⁻¹ ≤ q) :
    Coffer L (fun x => K.sqrt (f x)) x (5*(12*q^5)*p^3) :=
  (root hf.lo hq hx hv hr).comp hf

theorem sine (lo : 1 ≤ L) (x : K) : Coffer L K.sin x 1 :=
  of_deriv lo le_rfl (Coin.sine x) (Coin.cosine x)
    (.of_forall fun _ => HasDifZ.id.sin.congr_value (mul_one _))

theorem cosine (lo : 1 ≤ L) (x : K) : Coffer L K.cos x 1 :=
  of_deriv lo le_rfl (Coin.cosine x) (Coin.sine x).neg
    (.of_forall fun _ => HasDifZ.id.cos.congr_value (mul_one _))

end Coffer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
