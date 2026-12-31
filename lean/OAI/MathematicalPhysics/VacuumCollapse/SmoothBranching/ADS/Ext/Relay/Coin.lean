module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Pointwise second derivative bounds

`Coin f x a b c` bounds a function, its first derivative and
its Hessian at one point, with explicit constants, in coordinatewise
maximum norm and associated operator norms. This is for the zoom
geometry estimates, where smoothness at each point comes with
analyticity in a whole neighborhood, possibly tiny.

No liftability is required for the calculus rules here. For Taylor
along a segment the *function* must lift (the *derivative* needn't;
see end). The estimates in `Coin` are on arbitrary vectors.
Use `Coin.of_unit`, `coin.iter_unit` etc. to interface with estimates
using normalized directions.

To budget an expression, apply pointwise rules forward, take
`.mono` periodically and bound all three positive polynomial
expressions, e.g. automatically with `ksolve`. For `sqrt`, `inv`
supply side conditions with bounds on reciprocal (`sqrt`:
`(2*sqrt x)⁻¹`, also bound `sqrt x`). For division, use
`(coin1.mul (coin2.inv …)).div_mul`. Use `.value` to override
a value bound (e.g., sharpen it using cancellation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith

open Set Filter ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ
open scoped FastAdd ZoomCalc.Fast

variable [Zoom]
variable {X A B C : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

/-- Hessian on two vectors; first slot outer. -/
def ddZ (f : X → A) (x v w : X) : A :=
  difZ (fun y => difZ f y w) x v

/-- Pointwise estimates. -/
structure Coin (f : X → A) (x : X) (a b c : K) : Prop where
  hol : HolAt f x
  nb : 0 ≤ b
  nc : 0 ≤ c
  val : size (f x) ≤ a
  dif (v) : size (difZ f x v) ≤ b * size v
  sec (v w) : size (ddZ f x v w) ≤ c * size v * size w

variable {f : X → A} {x : X} {a b c d e p q r : K}

/-! ## Hessian identities -/

section
omit [Cart X] [Cart A] [Arcs X] [Arcs A] [Prices X]

theorem iterZ_two (f : X → A) (x : X) (v) :
    iterZ 2 f x v = ddZ f x (v 0) (v 1) := by
  simp only [iterZ_succ, iterZ_zero]; rfl

theorem ddZ_eq (f : X → A) (x v w) :
    ddZ f x v w = iterZ 2 f x ![v,w] :=
  (iterZ_two f x ![v,w]).symm

theorem iterZ_three (f : X → A) (x : X) (v) :
    iterZ 3 f x v = ddZ (fun y => difZ f y (v 2)) x (v 0) (v 1) := by
  simp only [iterZ_succ, iterZ_zero]
  rfl

end

section
variable [ArcTheory]

theorem ddZ_comm (hf : HolAt f x) (v w) :
    ddZ f x v w = ddZ f x w v :=
  hf.difZ_comm ..

/-- Derivative of the derivative with moving point and direction. -/
theorem difZ_tangent (hf : HolAt f x) (y v w) :
    difZ (fun z : X × X => difZ f z.1 z.2) (x,y) (v,w) =
      ddZ f x v y + difZ f x w := by
  rw [show (v,w) = (v,0) + (0,w) by ext <;> simp,
    (hf.holAt_difZ y).difZ_dir_add]
  refine congrArg₂ (· + ·) (difZ_congr_line (.of_forall fun _ => ?_)) ?_
  · simp
  · calc
      _ = difZ hf.difZLinear y w :=
        difZ_congr_line (.of_forall fun _ => by simp [hf.difZLinear_apply])
      _ = _ := (HasDifZ.id.linear hf.difZLinear).difZ

theorem ddZ_comp {g : A → B} (hg : HolAt g (f x)) (hf : HolAt f x) (v w) :
    ddZ (fun x => g (f x)) x v w =
      ddZ g (f x) (difZ f x v) (difZ f x w) +
      difZ g (f x) (ddZ f x v w) := by
  rw [← difZ_tangent hg]
  apply HasDifZ.difZ
  refine (((hf.hasDifZ v).pair ((hf.holAt_difZ_const w).hasDifZ v)).comp
    (hg.holAt_difZ _)).congr ?_
  filter_upwards [hf.eventually,hf.contAtZ.tendsto.eventually hg.eventually] with y hf hg
  exact (hg.difZ_comp hf w).symm

theorem ddZ_bilinear {g : X → B} (hf : HolAt f x) (hg : HolAt g x)
    (L : A →ₗ[K] B →ₗ[K] C) (v w) :
    ddZ (fun x => L (f x) (g x)) x v w =
      (L (ddZ f x v w) (g x) + L (difZ f x w) (difZ g x v)) +
      (L (difZ f x v) (difZ g x w) + L (f x) (ddZ g x v w)) := by
  apply HasDifZ.difZ
  refine ((((hf.holAt_difZ_const w).hasDifZ v).bilinear (hg.hasDifZ v) L).add
    ((hf.hasDifZ v).bilinear ((hg.holAt_difZ_const w).hasDifZ v) L)).congr ?_
  filter_upwards [hf.eventually,hg.eventually] with y hf hg
  exact (hf.difZ_bilinear hg L w).symm

end

namespace Coin
open scoped ZoomCalc.KRing

/-! ## Basic operations -/

variable [GenericTheory]

theorem na (h : Coin f x a b c) : 0 ≤ a :=
  (size_nonneg _).trans h.val

theorem mono (h : Coin f x a b c) (ha : a ≤ p) (hb : b ≤ q) (hc : c ≤ r) :
    Coin f x p q r :=
  ⟨h.hol, h.nb.trans hb, h.nc.trans hc, h.val.trans ha,
   fun v => (h.dif v).trans (mul_le_mul_of_nonneg_right hb (size_nonneg _)),
   fun v w => (h.sec v w).trans (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right hc (size_nonneg _)) (size_nonneg _))⟩

omit [GenericTheory] in
theorem value (h : Coin f x a b c) (hp : size (f x) ≤ p) : Coin f x p b c :=
  { h with val := hp }

omit [GenericTheory] in
theorem congr {g : X → A} (h : Coin f x a b c) (e : f =ᶠ[nhdsZ x] g) :
    Coin g x a b c :=
  ⟨h.hol.congr e, h.nb, h.nc,
   (eq_of_eventuallyEq_nhdsZ e) ▸ h.val,
   fun v => difZ_congr e v ▸ h.dif v,
   fun v w => by rw [ddZ_eq, ← iterZ_congr e, ← ddZ_eq]; exact h.sec v w⟩

theorem const (y : A) : Coin (fun _ => y) x (size y) 0 0 :=
  ⟨.const _, le_rfl, le_rfl, le_rfl,
   fun _ => by rw [difZ_const, size_zero, zero_mul],
   fun _ _ => by simp [ddZ,difZ_const,size_zero]⟩

theorem const' (y : A) (ha : size y ≤ a) : Coin (fun _ => y) x a 0 0 :=
  (const y).value ha

theorem scalar (y : K) (ha : |y| ≤ a) : Coin (fun _ => y) x a 0 0 :=
  const' _ ((size_k _).trans_le ha)

theorem id (x : X) : Coin (fun y => y) x (size x) 1 0 :=
  ⟨.id, zero_le_one, le_rfl, le_rfl,
   fun _ => by rw [difZ_id, one_mul],
   fun _ _ => by simp only [ddZ,difZ_id,difZ_const,size_zero,zero_mul,le_rfl]⟩

variable [ArcTheory]

omit [GenericTheory] [ArcTheory] in
private theorem norm_mul {x y z w : K} (hx : x ≤ z) (hy : y ≤ w)
    (nx : 0 ≤ x) (ny : 0 ≤ y) : x*y ≤ z*w :=
  mul_le_mul hx hy ny (nx.trans hx)

theorem comp {g : A → B} (hg : Coin g (f x) p q r) (hf : Coin f x a b c) :
    Coin (fun x => g (f x)) x p (q*b) (r*b^2 + q*c) := by
  refine ⟨hg.hol.comp hf.hol, mul_nonneg hg.nb hf.nb,
    add_nonneg (mul_nonneg hg.nc (sq_nonneg _)) (mul_nonneg hg.nb hf.nc),
    hg.val, ?_, ?_⟩
  · intro v
    rw [hg.hol.difZ_comp hf.hol, mul_assoc]
    exact (hg.dif _).trans (mul_le_mul_of_nonneg_left (hf.dif v) hg.nb)
  · intro v w
    rw [ddZ_comp hg.hol hf.hol]
    have hm := norm_mul (hf.dif v) (hf.dif w) (size_nonneg _) (size_nonneg _)
    refine (size_add_le ..).trans ((add_le_add (hg.sec ..) (hg.dif _)).trans ?_)
    rw [mul_assoc r]
    exact (add_le_add (mul_le_mul_of_nonneg_left hm hg.nc)
      (mul_le_mul_of_nonneg_left (hf.sec v w) hg.nb)).trans_eq (by karith)

theorem neg (hf : Coin f x a b c) : Coin (fun x => -f x) x a b c :=
  ⟨hf.hol.neg, hf.nb, hf.nc,
   by rw [size_neg]; exact hf.val,
   fun _ => by rw [hf.hol.difZ_neg,size_neg]; exact hf.dif _,
   fun _ _ => by rw [ddZ_eq,hf.hol.iterZ_neg,size_neg,← ddZ_eq]; exact hf.sec ..⟩

theorem add {g : X → A} (hf : Coin f x a b c) (hg : Coin g x p q r) :
    Coin (fun x => f x + g x) x (a+p) (b+q) (c+r) :=
  ⟨hf.hol.add hg.hol, add_nonneg hf.nb hg.nb, add_nonneg hf.nc hg.nc,
   (size_add_le ..).trans (add_le_add hf.val hg.val),
   fun v => by
     rw [hf.hol.difZ_add hg.hol, add_mul]
     exact (size_add_le ..).trans (add_le_add (hf.dif _) (hg.dif _)),
   fun v w => by
     rw [ddZ_eq,hf.hol.iterZ_add hg.hol,← ddZ_eq,← ddZ_eq,add_mul,add_mul]
     exact (size_add_le ..).trans (add_le_add (hf.sec ..) (hg.sec ..))⟩

theorem sub {g : X → A} (hf : Coin f x a b c) (hg : Coin g x p q r) :
    Coin (fun x => f x - g x) x (a+p) (b+q) (c+r) :=
  (hf.add hg.neg).congr (.of_forall fun _ => (sub_eq_add_neg ..).symm)

omit [GenericTheory] in
theorem linear (hf : Coin f x a b c) (L : A →ₗ[K] B) (hp : 0 ≤ p)
    (h : ∀ y, size (L y) ≤ p * size y) :
    Coin (fun x => L (f x)) x (p*a) (p*b) (p*c) :=
  ⟨hf.hol.linear L, mul_nonneg hp hf.nb, mul_nonneg hp hf.nc,
   (h _).trans (mul_le_mul_of_nonneg_left hf.val hp),
   fun _ => by
     rw [hf.hol.difZ_linear, mul_assoc]
     exact (h _).trans (mul_le_mul_of_nonneg_left (hf.dif _) hp),
   fun _ _ => by
     rw [ddZ_eq,hf.hol.iterZ_linear,← ddZ_eq,mul_assoc p,mul_assoc p]
     exact (h _).trans (mul_le_mul_of_nonneg_left (hf.sec ..) hp)⟩

theorem scale (hf : Coin f x a b c) (s : K) (hp : |s| ≤ p) :
    Coin (fun x => s • f x) x (p*a) (p*b) (p*c) := by
  refine hf.linear (LinearMap.lsmul K A s) ((abs_nonneg _).trans hp) fun y =>
    (size_smul s y).trans_le (mul_le_mul_of_nonneg_right hp (size_nonneg _))

omit [GenericTheory] in
theorem linear_one (hf : Coin f x a b c) (L : A →ₗ[K] B)
    (h : ∀ y, size (L y) ≤ size y) :
    Coin (fun x => L (f x)) x a b c := by
  simpa only [one_mul] using hf.linear L zero_le_one (fun _ => (h _).trans_eq (one_mul _).symm)

theorem bilinear {g : X → B} (hf : Coin f x a b c) (hg : Coin g x p q r)
    (L : A →ₗ[K] B →ₗ[K] C) (hd : 0 ≤ d)
    (h : ∀ y z, size (L y z) ≤ d * size y * size z) :
    Coin (fun x => L (f x) (g x)) x (d*(a*p)) (d*(b*p+a*q)) (d*(c*p+2*b*q+a*r)) := by
  have H {y z s t} (hy : size y ≤ s) (hz : size z ≤ t) :
      size (L y z) ≤ d * (s * t) :=
    (h _ _).trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left
      (norm_mul hy hz (size_nonneg _) (size_nonneg _)) hd))
  refine ⟨hf.hol.bilinear hg.hol L,
    mul_nonneg hd (add_nonneg (mul_nonneg hf.nb hg.na) (mul_nonneg hf.na hg.nb)),
    mul_nonneg hd (add_nonneg (add_nonneg (mul_nonneg hf.nc hg.na)
      (mul_nonneg (mul_nonneg zero_le_two hf.nb) hg.nb)) (mul_nonneg hf.na hg.nc)),
    H hf.val hg.val, ?_, ?_⟩
  · intro v
    rw [hf.hol.difZ_bilinear hg.hol]
    exact (size_add_le ..).trans ((add_le_add (H (hf.dif _) hg.val)
      (H hf.val (hg.dif _))).trans_eq (by karith))
  · intro v w
    rw [ddZ_bilinear hf.hol hg.hol]
    apply (size_add_le ..).trans
    apply (add_le_add (size_add_le ..) (size_add_le ..)).trans
    exact (add_le_add (add_le_add (H (hf.sec ..) hg.val) (H (hf.dif _) (hg.dif _)))
      (add_le_add (H (hf.dif _) (hg.dif _)) (H hf.val (hg.sec ..)))).trans_eq (by karith)

theorem smul {f : X → K} {g : X → A}
    (hf : Coin f x a b c) (hg : Coin g x p q r) :
    Coin (fun x => f x • g x) x (a*p) (b*p+a*q) (c*p+2*b*q+a*r) := by
  have h := hf.bilinear hg (LinearMap.lsmul K A) zero_le_one fun y z => by
    rw [one_mul,size_k]
    exact (size_smul y z).le
  rw [one_mul,one_mul,one_mul] at h
  exact h

theorem mul {f g : X → K} (hf : Coin f x a b c) (hg : Coin g x p q r) :
    Coin (fun x => f x * g x) x (a*p) (b*p+a*q) (c*p+2*b*q+a*r) :=
  hf.smul hg

theorem sq {f : X → K} (hf : Coin f x a b c) :
    Coin (fun x => (f x)^2) x (a*a) (b*a+a*b) (c*a+2*b*b+a*c) :=
  (hf.mul hf).congr (.of_forall fun _ => (pow_two _).symm)

/-! ## Products, vectors -/

theorem fst {f : X → A × B} (hf : Coin f x a b c) :
    Coin (fun x => (f x).1) x a b c :=
  hf.linear_one (LinearMap.fst ..) size_fst_le

theorem snd {f : X → A × B} (hf : Coin f x a b c) :
    Coin (fun x => (f x).2) x a b c :=
  hf.linear_one (LinearMap.snd ..) size_snd_le

theorem pair {g : X → B} (hf : Coin f x a b c) (hg : Coin g x a b c) :
    Coin (fun x => (f x,g x)) x a b c :=
  ⟨hf.hol.pair hg.hol, hf.nb, hf.nc, size_prod_le hf.val hg.val,
   fun v => by
     rw [hf.hol.difZ_pair hg.hol]; exact size_prod_le (hf.dif v) (hg.dif v),
   fun v w => by
     rw [ddZ_eq,hf.hol.iterZ_pair hg.hol,← ddZ_eq,← ddZ_eq]
     exact size_prod_le (hf.sec v w) (hg.sec v w)⟩

variable {m n : Type}

theorem apply [Finite n] {f : X → n → A} (hf : Coin f x a b c) (i : n) :
    Coin (fun x => f x i) x a b c :=
  hf.linear_one (LinearMap.proj i) fun y => size_apply_le y i

theorem pi [Finite n] [Nonempty n] {f : X → n → A}
    (h : ∀ i, Coin (fun x => f x i) x a b c) : Coin f x a b c := by
  inhabit n
  have hf := holAt_pi_iff.mpr fun i => (h i).hol
  refine ⟨hf, (h default).nb, (h default).nc, size_pi_le_iff.mpr (fun i => (h i).val),
    fun v => size_pi_le_iff.mpr fun i => ?_,
    fun v w => size_pi_le_iff.mpr fun i => ?_⟩
  · rw [← hf.difZ_apply]; exact (h i).dif _
  · rw [ddZ_eq,← hf.iterZ_apply,← ddZ_eq]; exact (h i).sec ..

open scoped Matrix

theorem dot [Fintype n] {f g : X → n → K} (hf : Coin f x a b c) (hg : Coin g x p q r)
    (hd : (Fintype.card n : K) ≤ d) :
    Coin (fun x => f x ⬝ᵥ g x) x (d*(a*p)) (d*(b*p+a*q)) (d*(c*p+2*b*q+a*r)) := by
  refine hf.bilinear hg (dotProductBilin (A:=K) (m:=n) K K)
    ((Nat.cast_nonneg _).trans hd) fun y z => ?_
  rw [mul_assoc,size_k]
  exact (abs_dotProduct_le y z).trans (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (size_nonneg _) (size_nonneg _)))

theorem mulVec [Fintype n] [Finite m] {f : X → Matrix m n K} {g : X → n → K}
    (hf : Coin f x a b c) (hg : Coin g x p q r) (hd : (Fintype.card n : K) ≤ d) :
    Coin (fun x => f x *ᵥ g x) x (d*(a*p)) (d*(b*p+a*q)) (d*(c*p+2*b*q+a*r)) := by
  refine hf.bilinear hg (Matrix.mulVecBilin (A:=K) (m:=m) (n:=n) K K)
    ((Nat.cast_nonneg _).trans hd) fun y z => ?_
  rw [mul_assoc]
  exact (size_mulVec_le y z).trans (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (size_nonneg _) (size_nonneg _)))

/-! ## Derivative estimates on the unit ball -/

omit [GenericTheory] [ArcTheory] in
theorem dif_unit (hf : Coin f x a b c) {v} (hv : size v ≤ 1) :
    size (difZ f x v) ≤ b :=
  (hf.dif v).trans (mul_le_of_le_one_right hf.nb hv)

omit [ArcTheory] in
theorem iter_unit (hf : Coin f x a b c) {v : Fin 2 → X} (hv : size v ≤ 1) :
    size (iterZ 2 f x v) ≤ c := by
  rw [iterZ_two]
  exact (hf.sec ..).trans ((mul_le_of_le_one_right (mul_nonneg hf.nc (size_nonneg _))
    ((size_apply_le v 1).trans hv)).trans
    (mul_le_of_le_one_right hf.nc ((size_apply_le v 0).trans hv)))

omit [ArcTheory] in
theorem unit_vector (v : X) : ∃ w, size w ≤ 1 ∧ size v • w = v := by
  rcases eq_or_ne v 0 with rfl|hne
  · exact ⟨0, (size_zero).trans_le zero_le_one, smul_zero _⟩
  have h := size_pos.mpr hne
  refine ⟨_, ?_, smul_inv_smul₀ h.ne' v⟩
  rw [size_smul,abs_inv,abs_of_pos h,inv_mul_cancel₀ h.ne']

theorem dif_of_unit (hf : HolAt f x) (h : ∀ v, size v ≤ 1 → size (difZ f x v) ≤ b)
    (v) : size (difZ f x v) ≤ b * size v := by
  obtain ⟨w,hw,e⟩ := unit_vector v
  have em := hf.difZ_dir_smul (size v) w
  rw [e] at em
  rw [em,size_smul,abs_of_nonneg (size_nonneg _),mul_comm b]
  exact mul_le_mul_of_nonneg_left (h w hw) (size_nonneg _)

theorem sec_of_unit (hf : HolAt f x)
    (h : ∀ v, size v ≤ 1 → size (iterZ 2 f x v) ≤ c)
    (v w) : size (ddZ f x v w) ≤ c * size v * size w := by
  rw [ddZ_comm hf]
  refine dif_of_unit (hf.holAt_difZ_const v) (fun w hw => ?_) _
  change size (ddZ f x w v) ≤ _
  rw [ddZ_comm hf]
  refine dif_of_unit (hf.holAt_difZ_const w) (fun v hv => ?_) _
  change size (ddZ f x v w) ≤ _
  rw [ddZ_eq]
  apply h _ (size_pi_le_iff.mpr _)
  intro i
  fin_cases i
  · exact hv
  · exact hw

theorem of_unit (hf : HolAt f x) (hv : size (f x) ≤ a)
    (hd : ∀ v, size v ≤ 1 → size (difZ f x v) ≤ b)
    (hs : ∀ v, size v ≤ 1 → size (iterZ 2 f x v) ≤ c) :
    Coin f x a b c :=
  ⟨hf,
   (size_nonneg _).trans (hd 0 ((size_zero).trans_le zero_le_one)),
   (size_nonneg _).trans (hs 0 ((size_zero).trans_le zero_le_one)),
   hv, dif_of_unit hf hd, sec_of_unit hf hs⟩

theorem derivative_of_unit (hf : HolAt f x)
    (h1 : ∀ v, size v ≤ 1 → size (difZ f x v) ≤ a)
    (h2 : ∀ v, size v ≤ 1 → size (iterZ 2 f x v) ≤ b)
    (h3 : ∀ v, size v ≤ 1 → size (iterZ 3 f x v) ≤ c)
    {v} (hv : size v ≤ 1) :
    Coin (fun y => difZ f y v) x a b c := by
  refine Coin.of_unit (hf.holAt_difZ_const _) (h1 v hv)
    (fun w hw => ?_) (fun u hu => ?_)
  · change size (ddZ f x w v) ≤ _
    rw [ddZ_eq]
    refine h2 _ (size_pi_le_iff.mpr fun i => ?_)
    fin_cases i
    · exact hw
    · exact hv
  · rw [iterZ_two, ← show _ = ddZ (fun y => difZ f y v) x (u 0) (u 1) from
      iterZ_three f x ![u 0,u 1,v]]
    refine h3 _ (size_pi_le_iff.mpr fun i => ?_)
    fin_cases i
    · exact size_pi_le_iff.mp hu 0
    · exact size_pi_le_iff.mp hu 1
    · exact hv

/-! ## Scalar outer functions -/

theorem of_scalar {g g' : K → K} {x : K} (hg : HolAt g x)
    (hd : ∀ᶠ y in nhdsZ x, HasDifZ g y 1 (g' y))
    (hs : HasDifZ g' x 1 e)
    (hv : |g x| ≤ a) (hb : |g' x| ≤ b) (hc : |e| ≤ c) :
    Coin g x a b c := by
  refine ⟨hg, (abs_nonneg _).trans hb, (abs_nonneg _).trans hc,
    (size_k _).trans_le hv, ?_, ?_⟩
  · intro v
    rw [hg.difZ_eq_smul,(of_eventually_nhdsZ hd).difZ,size_smul,size_k,size_k,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  · intro v w
    have e1 (v w) : ddZ g x v w = v • ddZ g x 1 w :=
      (hg.holAt_difZ_const _).difZ_eq_smul _
    have e2 : ddZ g x 1 1 = e :=
      (hs.congr (hd.mono fun _ hy => hy.difZ.symm)).difZ
    rw [ddZ_comm hg, e1, ddZ_comm hg, e1, e2,
      size_smul,size_smul,size_k,size_k,size_k,mul_comm,mul_comm |v|]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (abs_nonneg _)) (abs_nonneg _)

omit [GenericTheory] [ArcTheory] in
private theorem ev_ne {x : K} (h : x ≠ 0) :
    ∀ᶠ y in nhdsZ x, y ≠ 0 := by
  obtain ⟨p,hp⟩ := exists_low h
  filter_upwards [eventually_high_nhdsZ p] with y hy
  intro e
  have := hy.abs_lt hp
  rw [e,zero_sub,abs_neg] at this
  exact lt_irrefl _ this

theorem recip {x : K} (hx : x ≠ 0) (hp : |x⁻¹| ≤ p) :
    Coin (fun x => x⁻¹) x p (p^2) (2*p^3) := by
  refine of_scalar (.inv .id hx)
    ((ev_ne hx).mono fun _ hy => HasDifZ.id.inv hy)
    (e := 2*(x⁻¹)^3) ?_ hp ?_ ?_
  · refine ((HasDifZ.const _).div (HasDifZ.id.pow 2) (pow_ne_zero _ hx)).congr_value ?_
    rw [Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl]
    kring
  · rw [div_eq_mul_inv, neg_mul, one_mul, ← inv_pow, abs_neg, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hp _
  · rw [abs_mul, abs_of_pos zero_lt_two, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp _) zero_le_two

theorem inv {f : X → K} (hf : Coin f x a b c)
    (hne : f x ≠ 0) (hp : |(f x)⁻¹| ≤ p) :
    Coin (fun x => (f x)⁻¹) x p (p^2 * b) (2*p^3*b^2+p^2*c) :=
  (recip hne hp).comp hf

omit [GenericTheory] [ArcTheory] in
theorem div_mul {f g : X → K} (h : Coin (fun x => f x * (g x)⁻¹) x a b c) :
    Coin (fun x => f x / g x) x a b c :=
  h.congr (.of_forall fun _ => (div_eq_mul_inv ..).symm)

section
variable [ElemTheory]

theorem root {x : K} (hx : 0 < x) (hq : K.sqrt x ≤ q) (hp : (2*K.sqrt x)⁻¹ ≤ p) :
    Coin K.sqrt x q p (2*p^3) := by
  obtain ⟨i,hi⟩ := exists_low hx.ne'
  have hs := K.sqrt_pos.mpr hx
  have hn := mul_pos zero_lt_two hs
  refine of_scalar ⟨_, hol_sqrt hi⟩ (g' := fun x => 1/(2*K.sqrt x))
    ?_ (e := -(2*((2*x.sqrt)⁻¹)^3)) ?_ ((abs_of_pos hs).trans_le hq) ?_ ?_
  · filter_upwards [eventually_high_nhdsZ i] with y hy
    have := (hy.abs_lt hi).trans_eq (abs_of_pos hx)
    exact HasDifZ.id.sqrt (by karith [(abs_lt.mp this).1])
  · refine ((HasDifZ.const _).div ((HasDifZ.const _).mul
      (HasDifZ.id.sqrt hx)) hn.ne').congr_value ?_
    kring
  · rw [one_div, abs_of_pos (inv_pos.mpr hn)]
    exact hp
  · rw [abs_neg, abs_of_pos (mul_pos zero_lt_two (pow_pos (inv_pos.mpr hn) _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr hn).le hp _) zero_le_two

theorem sqrt {f : X → K} (hf : Coin f x a b c)
    (hx : 0 < f x) (hq : K.sqrt (f x) ≤ q) (hp : (2*K.sqrt (f x))⁻¹ ≤ p) :
    Coin (fun x => K.sqrt (f x)) x q (p*b) (2*p^3*b^2+p*c) :=
  (root hx hq hp).comp hf

omit [GenericTheory] [ArcTheory] in
private theorem deriv_sin (x : K) : HasDifZ K.sin x 1 x.cos :=
  HasDifZ.id.sin.congr_value (mul_one _)

omit [GenericTheory] [ArcTheory] in
private theorem deriv_cos (x : K) : HasDifZ K.cos x 1 (-x.sin) :=
  HasDifZ.id.cos.congr_value (mul_one _)

theorem sine (x : K) : Coin K.sin x 1 1 1 :=
  of_scalar ⟨_,hol_sin x⟩ (.of_forall deriv_sin) (deriv_cos x)
    (K.abs_sin_le_one _) (K.abs_cos_le_one _)
    ((abs_neg _).trans_le (K.abs_sin_le_one _))

theorem cosine (x : K) : Coin K.cos x 1 1 1 :=
  of_scalar ⟨_,hol_cos x⟩ (.of_forall deriv_cos) (deriv_sin x).neg
    (K.abs_cos_le_one _) ((abs_neg _).trans_le (K.abs_sin_le_one _))
    ((abs_neg _).trans_le (K.abs_cos_le_one _))

theorem sin {f : X → K} (hf : Coin f x a b c) :
    Coin (fun x => K.sin (f x)) x 1 b (b^2+c) := by
  simpa only [one_mul] using (sine _).comp hf

theorem cos {f : X → K} (hf : Coin f x a b c) :
    Coin (fun x => K.cos (f x)) x 1 b (b^2+c) := by
  simpa only [one_mul] using (cosine _).comp hf

end
end Coin

/-! ## Taylor bound

Since the field isn't order complete, we require liftability of the
function. Importantly, we don't need to show the *derivative* lifts:
we can run a barrier argument at a minimum of a liftable function.
-/

namespace Coin
section Scalar
variable {g g' : K → K}

private theorem desc {x : K} (hd : HasDifZ g x 1 d) (hn : d < 0) :
    ∃ r > 0, ∀ y ∈ Icc (x-r) (x+r),
      (x < y → g y < g x) ∧ (y < x → g x < g y) := by
  obtain ⟨p,hp⟩ := exists_low hn.ne
  have lim := hd.limZ_slopeZ.tendsto.eventually (eventually_high_nhdsZ p)
  obtain ⟨q,hq⟩ := eventually_nhdsZ_iff.mp lim
  refine ⟨mon q, mon_pos q, fun y hy => ?_⟩
  let t := y - x
  have ht : Price q (t-0) := by
    rw [sub_zero]
    apply (Price.mon q).of_abs_le
    rw [abs_of_pos (mon_pos _)]
    exact abs_le.mpr ⟨by unfold t; karith [hy.1], by unfold t; karith [hy.2]⟩
  have h := (abs_lt.mp ((hq _ ht).abs_lt hp)).2
  rw [abs_of_neg hn] at h
  have h' : slopeZ g x 1 t < 0 := by karith [h]
  have he := smul_slopeZ g x 1 t
  rw [smul_eq_mul, smul_eq_mul, mul_one, show x + t = y by unfold t; karith] at he
  constructor
  · intro l
    exact sub_neg.mp (he ▸ mul_neg_of_pos_of_neg (sub_pos.mpr l) h')
  · intro l
    exact sub_pos.mp (he ▸ mul_pos_of_neg_of_neg (sub_neg.mpr l) h')

variable [GenericTheory] [IntegrationTheory]

private theorem barrier (lift : LiftsOn g (Icc 0 1))
    (ends : g 0 = g 1)
    (dif : ∀ x ∈ Icc (0:K) 1, HasDifZ g x 1 (g' x)) (start : g' 0 = 0)
    (neg : ∀ x ∈ Icc (0:K) 1, ∃ d < 0, HasDifZ g' x 1 d) : False := by
  have compact : CompactZ (Icc (0:K) 1) := by
    rw [← unitZ_set_k]; exact unitZ.compact_set
  have min_left : ∃ x ∈ Ico (0:K) 1, IsMinOn g (Icc 0 1) x := by
    obtain ⟨x,hx,h⟩ := compact.exists_isMinOn ⟨0,le_rfl,zero_le_one⟩ lift
    rcases hx.2.lt_or_eq with l|e
    · exact ⟨x, ⟨hx.1,l⟩, h⟩
    · subst x
      exact ⟨0, ⟨le_rfl, zero_lt_one⟩, fun _ hy => ends.trans_le (h hy)⟩
  obtain ⟨x,⟨hx,l⟩,h⟩ := min_left
  obtain ⟨d,hn,hd⟩ := neg x ⟨hx,l.le⟩
  obtain ⟨r,hr,H⟩ := desc hd hn
  have mvt {a b} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :=
    let s := Icc_subset_Icc ha hb
    mean_valueZ hab (lift.mono s) (fun _ ht => dif _ (s (Ioo_subset_Icc_self ht)))
  have lt : x-r < x := sub_lt_self _ hr
  have gt : x < x+r := lt_add_of_pos_right _ hr
  rcases le_or_gt (g' x) 0 with hx'|hx'
  · have hb := lt_min gt l
    obtain ⟨t,⟨ht,ht'⟩,he⟩ := mvt hx hb (min_le_right ..)
    have hn := (H t ⟨(lt.trans ht).le,ht'.le.trans (min_le_left ..)⟩).1 ht
    have hn' := he.trans_lt (mul_neg_of_neg_of_pos (hn.trans_le hx') (sub_pos.mpr hb))
    exact (sub_neg.mp hn').not_ge (h ⟨hx.trans hb.le,min_le_right ..⟩)
  · have lx : 0 < x := hx.lt_of_ne (fun e => hx'.ne' (e ▸ start))
    have ha := max_lt lt lx
    obtain ⟨t,⟨ht,ht'⟩,he⟩ := mvt (le_max_right ..) ha l.le
    have hp := (H t ⟨(le_max_left ..).trans ht.le,(ht'.trans gt).le⟩).2 ht'
    have hp' := (mul_pos (hx'.trans hp) (sub_pos.mpr ha)).trans_eq he.symm
    exact (sub_pos.mp hp').not_ge (h ⟨le_max_right ..,ha.le.trans l.le⟩)

theorem taylor_upper (lift : LiftsOn g (Icc 0 1))
    (dif : ∀ x ∈ Icc (0:K) 1, HasDifZ g x 1 (g' x))
    (sec : ∀ x ∈ Icc (0:K) 1, ∃ d ≤ c, HasDifZ g' x 1 d) :
    g 1 - g 0 - g' 0 ≤ c/2 := by
  let m := g 1 - g 0 - g' 0
  apply le_of_not_gt
  intro (h : c/2 < m)
  refine barrier (g := fun x => g x - g' 0 * x - m * (x*x))
    (g' := fun x => g' x - g' 0 - (m+m)*x)
    ((lift.sub (.mul (.const _) .id)).sub (.mul (.const _) (.mul .id .id)))
    (by unfold m; karith) (fun x hx => ?_) (by karith) (fun x hx => ?_)
  · exact (((dif _ hx).sub ((HasDifZ.const _).mul .id)).sub
      ((HasDifZ.const _).mul (.mul .id .id))).congr_value (by karith)
  · obtain ⟨d,hd,hdif⟩ := sec _ hx
    exact ⟨_, by karith [hd,h], (hdif.sub (.const _)).sub ((HasDifZ.const _).mul .id)⟩

theorem taylor_abs (lift : LiftsOn g (Icc 0 1))
    (dif : ∀ x ∈ Icc (0:K) 1, HasDifZ g x 1 (g' x))
    (sec : ∀ x ∈ Icc (0:K) 1, ∃ d, |d| ≤ c ∧ HasDifZ g' x 1 d) :
    |g 1 - g 0 - g' 0| ≤ c/2 := by
  rw [abs_le]
  constructor
  · have h := taylor_upper lift.neg (fun _ h => (dif _ h).neg) (c:=c)
      (fun x hx => by
        obtain ⟨_,h,hd⟩ := sec _ hx
        exact ⟨_, (neg_le_abs _).trans h, hd.neg⟩)
    karith [h]
  · apply taylor_upper lift dif
    intro x hx
    obtain ⟨_,h,hd⟩ := sec _ hx
    exact ⟨_, (le_abs_self _).trans h, hd⟩

end Scalar

variable [GenericTheory] [IntegrationTheory]
variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem taylor_unit {g g' : K → A} (lift : LiftsOn g (Icc 0 1))
    (dif : ∀ x ∈ Icc (0:K) 1, HasDifZ g x 1 (g' x))
    (sec : ∀ x ∈ Icc (0:K) 1, ∃ d, size d ≤ c ∧ HasDifZ g' x 1 d) :
    size (g 1 - g 0 - g' 0) ≤ c/2 := by
  have hc : 0 ≤ c :=
    let ⟨_,h,_⟩ := sec 0 ⟨le_rfl,zero_le_one⟩
    (size_nonneg _).trans h
  refine size_le_iff.mpr ⟨div_nonneg hc zero_le_two, fun i => ?_⟩
  rw [map_sub,map_sub]
  refine taylor_abs (lift.coord.apply i)
    (fun _ h => ((dif _ h).linear coord.toLinearMap).apply i) ?_
  intro x hx
  obtain ⟨_,h,hd⟩ := sec _ hx
  exact ⟨_, (abs_coord_le_size ..).trans h, (hd.linear coord.toLinearMap).apply i⟩

variable [ArcTheory]

omit [GenericTheory] [IntegrationTheory] [ArcTheory]
    [Cart X] [Arcs X] [Prices X] [Arcs A] [Cart A]
    [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S] in
private theorem along {v : X} {t : K} {a : A}
    (h : HasDifZ f (x+t • v) v a) :
    HasDifZ (fun t : K => f (x+t • v)) t 1 a :=
  h.congr_line (.of_forall fun _ => by rw [smul_eq_mul,mul_one,add_smul,add_assoc])

/-- Taylor bound by Hessian on a segment. -/
theorem taylor_line {v : X}
    (lift : LiftsOn (fun t : K => f (x+t • v)) (Icc 0 1))
    (hol : ∀ t ∈ Icc (0:K) 1, HolAt f (x+t • v))
    (sec : ∀ t ∈ Icc (0:K) 1, size (ddZ f (x+t • v) v v) ≤ c) :
    size (f (x+v) - f x - difZ f x v) ≤ c/2 := by
  have h := taylor_unit lift (fun _ ht => along ((hol _ ht).hasDifZ _)) (fun t ht =>
    ⟨ddZ f (x+t • v) v v, sec t ht, along (((hol _ ht).holAt_difZ_const v).hasDifZ v)⟩)
  simpa only [one_smul,zero_smul,add_zero] using h

variable {R : Type} [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]

theorem taylor {y : X} {T : Set X}
    (lift : LiftsOn f T)
    (coin : ∀ z ∈ T, Coin f z a b c)
    (seg : ∀ t ∈ Icc (0:K) 1, x+t • (y-x) ∈ T) :
    size (f y - f x - difZ f x (y-x)) ≤ c * size (y-x)^2 / 2 := by
  have h := taylor_line
    (lift.comp ((LiftsOn.const x).add (.smul .id (.const _))) (fun _ ht => seg _ ht))
    (fun _ ht => (coin _ (seg _ ht)).hol)
    (fun _ ht => (coin _ (seg _ ht)).sec _ _)
  rw [add_sub_cancel, mul_assoc] at h
  rw [pow_two]
  exact h

/-- Control first variation at one point, via values at that point
and one other point with a bound on the second variation in between. -/
theorem interpolate {v : X} {T : Set X} (hd : 0 ≤ d)
    (lift : LiftsOn f T)
    (coin : ∀ z ∈ T, Coin f z a b c)
    (seg : ∀ t ∈ Icc (0:K) 1, x+t • (d • v) ∈ T) :
    d * size (difZ f x v) ≤ c * (d * size v)^2 / 2 + 2 * a := by
  let y := x + d • v
  have e : y - x = d • v := add_sub_cancel_left ..
  have cx : Coin f x a b c := coin _ (by
    simpa only [zero_smul,add_zero] using seg 0 ⟨le_rfl,zero_le_one⟩)
  have cy : Coin f y a b c := coin _ (by
    simpa only [one_smul] using seg 1 ⟨zero_le_one,le_rfl⟩)
  have h := taylor (x:=x) (y:=y) lift coin (fun t ht => by rw [e]; exact seg t ht)
  rw [size_sub_rev, e, size_smul, abs_of_nonneg hd] at h
  have hy := (size_le_size_sub_add _ _).trans (add_le_add h
    ((size_sub_le _ _).trans (add_le_add cy.val cx.val)))
  rw [cx.hol.difZ_dir_smul, size_smul, abs_of_nonneg hd, ← two_mul] at hy
  exact hy

theorem interpolate_unit {v : X} {T : Set X} (hd : 0 ≤ d) (hv : size v ≤ 1)
    (lift : LiftsOn f T)
    (coin : ∀ z ∈ T, Coin f z a b c)
    (seg : ∀ t ∈ Icc (0:K) 1, x+t • (d • v) ∈ T) :
    d * size (difZ f x v) ≤ c * d^2 / 2 + 2 * a := by
  have nc := (coin _ (seg _ ⟨le_rfl,zero_le_one⟩)).nc
  exact (interpolate hd lift coin seg).trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg hd (size_nonneg _)) (mul_le_of_le_one_right hd hv) _) nc) zero_le_two) le_rfl)

end Coin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
