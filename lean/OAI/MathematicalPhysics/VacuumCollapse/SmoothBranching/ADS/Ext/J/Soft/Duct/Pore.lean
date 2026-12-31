module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Reed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Differential operators for the high angular gap problem

We're in the elliptic high angular part of the soft belt analysis
(ADS `jbelt). Here we assemble operators around the slow pilot, **in
physical coordinates**, and prove their basic rules. We include a
differential cost `d`: a quiet coefficient is priced at `-d * geo`
and a pore loses `d * w` operating on fields at width `w`.

The main pore here will be the wave-gauge-fixed Hessian, a second
order operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

open scoped XPay

abbrev Scalar := K4 → KC
abbrev Vec := Fin 4 → KC
abbrev Mat := Matrix (Fin 4) (Fin 4) KC

abbrev geo (s : Stage) := s.fy s.b'

lemma geo_pos (s : Stage) : 0 < geo s := by xpay s.weight_pos []

abbrev Close (s : Stage) (G H : Rest) (δ : ℝ) := ClosePilot G H (δ + 2*geo s)

structure Quiet (s : Stage) (d : ℕ) (c : Rest → Scalar) : Prop where
  uniform {G} : Calm s G → UniformZ (geo s) (c G)
  still {G} : Calm s G → Still (c G)
  price {G} : Calm s G → Price (-((d:ℝ) * geo s)) (c G)
  lip {G H δ} : Calm s G → Calm s H → Close s G H δ →
    Price (δ - d * geo s) (c G - c H)

variable {s : Stage} {G H : Rest} {w p q δ : ℝ} {d e : ℕ} {a b : Rest → Scalar}

omit [Zoom] [Request] [Design] [Forecast] in
lemma spend {d e : ℕ} (h : d ≤ e) {w v : ℝ} (hw : 0 ≤ w) (hv : w ≤ v) :
    (d:ℝ)*w ≤ e*v :=
  mul_le_mul (by exact_mod_cast h) hv hw (by positivity)

section
omit [Request] [Design] [Forecast]
variable {x y X Y : Scalar}

lemma lip_add (hx : Price p (x-X)) (hy : Price p (y-Y)) :
    Price p (x+y-(X+Y)) := by
  rw [add_sub_add_comm]; exact hx.add hy

lemma lip_neg (hx : Price p (x-X)) : Price p (-x - -X) := by
  rw [show -x - -X = -(x-X) by abel]
  exact hx.neg

lemma lip_mul (hx : Price (δ+p) (x-X)) (hy : Price (δ+q) (y-Y))
    (hX : Price p X) (hg : Price q y) :
    Price (δ+p+q) (x*y-X*Y) := by
  rw [show x*y-X*Y=(x-X)*y+X*(y-Y) by ring]
  exact (hx.mul hg).add ((hX.mul hy).mono (by linarith))

variable [ArcTheory]

lemma price_D (h : UniformZ w x) (hx : Price p x) (i) : Price (p-w) (Cal.D i x) := by
  rw [← add_zero p]
  refine h.price_difZ hx ?_
  change Price 0 (Pi.single i (1 : K) : K4)
  intro j; rw [Pi.single_apply]; split; exact .one; exact .zero

lemma lip_D (h : UniformZ w x) (k : UniformZ w y) (hx : Price p (x-y)) (i) :
    Price (p-w) (Cal.D i x - Cal.D i y) := by
  rw [← show Cal.D i (x-y) = Cal.D i x - Cal.D i y from
    funext fun z => (h.holAt z).difZ_sub (k.holAt z) _]
  exact price_D (h.sub' k) hx i

end

namespace Quiet

lemma mono (ha : Quiet s d a) (he : d ≤ e) : Quiet s e a :=
  let h := spend he (geo_pos s).le le_rfl
  ⟨ha.uniform, ha.still, fun g => (ha.price g).mono (neg_le_neg h),
    fun g k l => (ha.lip g k l).mono (by linarith only [h])⟩

lemma const {c : KC} (hc : Price 0 c) : Quiet s 0 (fun _ _ => c) :=
  ⟨fun _ => .const _, fun _ => .const _, fun _ _ => hc.mono (by simp),
    fun _ _ _ => by rw [sub_self]; exact .zero⟩

lemma zero : Quiet s d (fun _ _ => 0) := (const .zero).mono d.zero_le

lemma half : Quiet s 0 (fun _ _ => EE.half) := const (by simpa [EE.half] using Loom.price_half)

lemma add (ha : Quiet s d a) (hb : Quiet s d b) :
    Quiet s d (fun G X => a G X + b G X) :=
  ⟨fun g => (ha.uniform g).add' (hb.uniform g), fun g => (ha.still g).add (hb.still g),
    fun g => (ha.price g).add (hb.price g), fun g k l => lip_add (ha.lip g k l) (hb.lip g k l)⟩

lemma neg (ha : Quiet s d a) : Quiet s d (fun G X => -a G X) :=
  ⟨fun g => (ha.uniform g).neg', fun g X y u k hk => congrArg _ (ha.still g X y u k hk),
    fun g => (ha.price g).neg, fun g k l => lip_neg (ha.lip g k l)⟩

lemma mul (ha : Quiet s d a) (hb : Quiet s e b) :
    Quiet s (d+e) (fun G X => a G X * b G X) :=
  ⟨fun g => (ha.uniform g).mul' (hb.uniform g), fun g => (ha.still g).mul (hb.still g),
    fun g => ((ha.price g).mul (hb.price g)).mono (by push_cast; linarith),
    fun g k l => (lip_mul (ha.lip g k l) (hb.lip g k l) (ha.price k)
      (hb.price g)).mono (by push_cast; linarith)⟩

lemma sum {ι : Type*} {s' : Finset ι} {c : Rest → K4 → ι → KC}
    (h : ∀ i, Quiet s d (fun G X => c G X i)) :
    Quiet s d (fun G X => ∑ i ∈ s', c G X i) := by
  classical
  induction s' using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma D [ArcTheory] [TransferTheory] [FilterTheory] (ha : Quiet s d a) (i) :
    Quiet s (d+1) (fun G => Cal.D i (a G)) :=
  ⟨fun g => (ha.uniform g).difZ_dir _, fun g => (ha.still g).D i,
    fun g => (price_D (ha.uniform g) (ha.price g) i).mono (by push_cast; linarith),
    fun g k l => (lip_D (ha.uniform g) (ha.uniform k) (ha.lip g k l)
      i).mono (by push_cast; linarith)⟩

lemma price_gc (h : Calm s G) : Price 0 G.gc :=
  fun X i j => ((h.timber.g_price X).entry i j).ofK

lemma price_gc_sub (h : Close s G H δ) : Price δ (G.gc-H.gc) :=
  fun X i j => by
    have v := ((h.1 X).entry i j).ofK
    rw [Pi.sub_apply, Matrix.sub_apply, KC.ofK_sub] at v
    exact v.mono (by linarith only [geo_pos s])

lemma gc (i j) : Quiet s 0 (fun G X => G.gc X i j) :=
  ⟨fun h => (h.timber.uniform.entry _ _).ofK,
    fun h X y u k hk => by rw [Rest.gc, Rest.gc, h.timber.valid.still X y u k hk],
    fun h X => ((price_gc h X).entry _ _).mono (by simp),
    fun _ _ l X => ((price_gc_sub l X).entry _ _).mono (by simp)⟩

lemma lam : Quiet s 0 (fun G _ => (G.lam : KC)) :=
  ⟨fun _ => .const _, fun _ => .const _,
    fun h _ => h.timber.lam_price.ofK.mono (by simp),
    fun _ _ l _ => by
      have v := l.2.ofK
      rw [KC.ofK_sub] at v
      exact v.mono (by push_cast; linarith only [geo_pos s])⟩

variable [ProfileTheory]

lemma coat (h : Calm s G) : G.CoatLaw (geo s) (geo s) :=
  (h.timber.valid.coat h.timber.uniform).field

lemma det (h : Calm s G) (X) : ExactPrice 0 (G.gc X).det :=
  h.timber.valid.fieldCost.det X

lemma price_inv (h : Calm s G) (X) : Price 0 (G.gc X)⁻¹ := by
  simpa using (price_gc h X).matrix_invZ (det h X).low

lemma unit (h : Calm s G) (X) : IsUnit (G.gc X).det :=
  isUnit_iff_ne_zero.mpr (det h X).ne_zero

lemma inv (i j) : Quiet s 0 (fun G X => (G.gc X)⁻¹ i j) where
  uniform h := by simpa using (coat h).inv.uniform.entry i j
  still h := ((coat h).inv.still.apply i).apply j
  price h X := ((price_inv h X).entry i j).mono (by simp)
  lip {G H δ} g h l X := by
    have v : Price δ ((G.gc X)⁻¹ - (H.gc X)⁻¹) := by
      let a := G.gc X; let b := H.gc X
      have e : a⁻¹ - b⁻¹ = -(a⁻¹ * (a-b) * b⁻¹) := by
        rw [mul_sub, sub_mul, a.nonsing_inv_mul (unit g X), one_mul, mul_assoc,
          b.mul_nonsing_inv (unit h X), mul_one, neg_sub]
      rw [e]
      exact (((price_inv g X).matMul (price_gc_sub l X)).matMul
        (price_inv h X)).neg.mono (by simp)
    exact (v.entry i j).mono (by simp)

lemma vol (h : Calm s G) (X) : ExactPrice 0 (G.mu X) :=
  h.timber.valid.fieldCost.mu X

omit [ProfileTheory] in
lemma cost (h : Calm s G) (X) : G.CostAt (geo s) 0 X :=
  ⟨h.timber.uniform.hol X, fun Y _ => by rw [neg_zero]; exact h.timber.g_price Y,
    by rw [neg_zero]; exact h.timber.lam_price⟩

lemma port₀ (a : Invoice.Port)
    (h : ∀ {G}, Calm s G → ∀ X, ExactPrice 0 (G.base X a)) :
    Quiet s 0 (fun G X => G.base X a) :=
  ⟨fun g => by simpa using (coat g).base.uniform.apply a, fun g => (coat g).base.still.apply a,
    fun g X => (h g X).price.mono (by simp),
    fun g k l X => (g.timber.valid.fieldCost.price_base_sub k.timber.valid
      (geo_pos s).le le_rfl (cost g X) (cost k X) (fun Y _ => l.1 Y) l.2 a).mono
        (by push_cast; linarith)⟩

lemma mu : Quiet s 0 Rest.mu := port₀ .vol vol

lemma mu_inv : Quiet s 0 (fun G X => (G.mu X)⁻¹) where
  uniform h := by simpa using (coat h).mu_inv.uniform
  still h := (coat h).mu_inv.still
  price h X := (vol h X).inv.price.mono (by simp)
  lip {G H δ} g h l X := by
    change Price _ ((G.mu X)⁻¹ - (H.mu X)⁻¹)
    rw [inv_sub_inv (vol g X).ne_zero (vol h X).ne_zero]
    rw [div_eq_mul_inv, ← neg_sub (G.mu X)]
    exact ((mu.lip g h l X).neg.mul ((vol g X).mul (vol h X)).inv.price).mono (by simp)

variable [ArcTheory] [TransferTheory] [FilterTheory]

lemma port (a : Invoice.Port) : Quiet s a.weight (fun G X => G.base X a) := by
  cases a with
  | metric a =>
    cases a with
    | v i j => exact gc i j
    | d k i j => exact (gc i j).D k
    | dd k l i j => exact ((gc i j).D l).D k
  | di => exact port₀ _ fun h X => by simpa [Rest.base,Invoice.base] using (det h X).inv
  | vol => exact mu
  | lam => exact lam.mono (by decide)
  | aux => exact zero

lemma recipe {x : Invoice.Base KC → KC} (h : Invoice.Coeff d e x) :
    Quiet s d (fun G X => x (G.base X)) := by
  induction h with
  | atom a => exact port a
  | zero => exact zero
  | one => exact const .one
  | half => exact half
  | mono _ _ ih => exact ih
  | neg _ ih => exact ih.neg
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

end Quiet

/-- Scalar differential operator on matrix fields. -/
inductive Pore (s : Stage) : ℕ → (Rest → MF → Scalar) → Prop where
  | entry (i j) : Pore s 0 (fun _ f X => f X i j)
  | add {d x y} (hx : Pore s d x) (hy : Pore s d y) :
      Pore s d (fun G f X => x G f X + y G f X)
  | mul {d e x b} (hx : Pore s d x) (hb : Quiet s e b) :
      Pore s (d+e) (fun G f X => b G X * x G f X)
  | D {d x} (hx : Pore s d x) (i) : Pore s (d+1) (fun G f => Cal.D i (x G f))
  | congr {d x y} (hx : Pore s d x) (he : ∀ {G}, Calm s G → x G = y G) : Pore s d y

variable {x y : Rest → MF → Scalar} {f g : MF}

omit [Request] [Design] [Forecast] in
lemma integral_entry {A : Type} (μ : MeasureZ A) (F : A → Mat) (i j) :
    integralZ μ F i j = ∫ᶻ a, F a i j ∂μ := by
  change integralZ (B := Fin 4 → Fin 4 → KC) μ F i j = _
  erw [integralZ_apply,integralZ_apply]

namespace Pore

lemma mono (hx : Pore s d x) (h : d ≤ e) : Pore s e x := by
  simpa only [one_mul,Nat.add_sub_of_le h] using
    hx.mul ((Quiet.const .one).mono (Nat.zero_le (e-d)))

lemma neg (hx : Pore s d x) : Pore s d (fun G f X => -x G f X) := by
  simpa only [neg_one_mul,add_zero] using hx.mul (Quiet.const .one).neg

lemma zero : Pore s d (fun _ _ _ => 0) := by
  simpa only [zero_mul,zero_add] using
    (entry (s:=s) 0 0).mul (Quiet.zero (d:=d))

lemma mul_right (hx : Pore s d x) (hb : Quiet s e b) :
    Pore s (d+e) (fun G f X => x G f X * b G X) :=
  (hx.mul hb).congr fun _ => funext fun _ => funext fun _ => mul_comm _ _

lemma sub (hx : Pore s d x) (hy : Pore s d y) :
    Pore s d (fun G f X => x G f X - y G f X) := by
  simp_rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma sum {ι : Type*} {s' : Finset ι} {c : Rest → MF → K4 → ι → KC}
    (h : ∀ i, Pore s d (fun G f X => c G f X i)) :
    Pore s d (fun G f X => ∑ i ∈ s', c G f X i) := by
  classical
  induction s' using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

variable [ArcTheory] [TransferTheory] [FilterTheory]

lemma uniform (hx : Pore s d x) (h : Calm s G) (hw : geo s ≤ w)
    (hf : UniformZ w f) : UniformZ w (x G f) := by
  induction hx with
  | entry i j => exact hf.entry i j
  | add _ _ ih ik => exact ih.add' ik
  | mul _ hb ih => exact ((hb.uniform h).mono' hw).mul' ih
  | D _ _ ih => exact ih.difZ_dir _
  | congr _ he ih => rwa [← he h]

lemma reg (hx : Pore s d x) (h : Calm s G) (hf : Reg f) : Reg (x G f) :=
  let ⟨_,u⟩ := hf
  ⟨_, hx.uniform h (le_max_left ..) (u.mono' (le_max_right ..))⟩

lemma price (hx : Pore s d x) (h : Calm s G) (hw : geo s ≤ w)
    (hf : UniformZ w f) (hp : Price p f) : Price (p-d*w) (x G f) := by
  induction hx with
  | entry i j => exact fun X => ((hp X).entry i j).mono (by simp)
  | add _ _ ih ik => exact ih.add ik
  | @mul _ e _ _ _ hb ih =>
    exact ((hb.price h).mul ih).mono (by
      push_cast; linarith only [spend (le_refl e) (geo_pos s).le hw])
  | D hx i ih =>
    exact (price_D (hx.uniform h hw hf) ih i).mono (by push_cast; linarith)
  | congr _ he ih => rwa [← he h]

lemma lip (hx : Pore s d x) (h : Calm s G) (k : Calm s H) (l : Close s G H δ)
    (hw : geo s ≤ w) (hf : UniformZ w f) (hp : Price p f) :
    Price (δ+(p-d*w)) (x G f - x H f) := by
  induction hx with
  | entry => rw [sub_self]; exact .zero
  | add _ _ ih ik => exact lip_add ih ik
  | @mul _ e _ _ hx hb ih =>
    exact (lip_mul (hb.lip h k l) ih (hb.price k) (hx.price h hw hf hp)).mono (by
      push_cast; linarith only [spend (le_refl e) (geo_pos s).le hw])
  | D hx i ih =>
    exact (lip_D (hx.uniform h hw hf) (hx.uniform k hw hf) ih i).mono (by push_cast; linarith)
  | congr _ he ih => rwa [← he h, ← he k]

lemma flo (hx : Pore s d x) (h : Calm s G) (hf : Reg f) {l} (hl : Flo l f) :
    Flo l (x G f) := by
  induction hx with
  | entry i j => exact hl.entry i j
  | add _ _ ih ik => exact ih.add ik
  | mul _ hb ih =>
    intro X y u k hk
    dsimp only
    rw [hb.still h X y u k hk, ih X y u k hk, mul_smul_comm]
  | D hx i ih => exact ih.D (hx.reg h hf).holAt i
  | congr _ he ih => rwa [← he h]

lemma linear_add (hx : Pore s d x) (h : Calm s G) (hf : Reg f) (hg : Reg g) :
    x G (f+g) = x G f + x G g := by
  induction hx with
  | entry => rfl
  | add _ _ ih ik =>
    funext X; simp only [Pi.add_apply, ih, ik]; exact add_add_add_comm _ _ _ _
  | mul _ _ ih => funext X; simp only [Pi.add_apply, ih, mul_add]
  | D hx _ ih =>
    dsimp only
    rw [ih]
    exact funext fun X => ((hx.reg h hf).holAt X).difZ_add ((hx.reg h hg).holAt X) _
  | congr _ he ih => rwa [← he h]

lemma linear_smul (hx : Pore s d x) (h : Calm s G) (hf : Reg f) (c : KC) :
    x G (c • f) = c • x G f := by
  induction hx with
  | entry => rfl
  | add _ _ ih ik => funext X; simp only [Pi.smul_apply, ih, ik, smul_add]
  | mul _ _ ih => funext X; simp only [Pi.smul_apply, ih, mul_smul_comm]
  | D hx _ ih =>
    dsimp only
    rw [ih]
    exact funext fun X => ((hx.reg h hf).holAt X).difZ_linear (LinearMap.mul K KC c) _
  | congr _ he ih => rwa [← he h]

omit [ArcTheory] [TransferTheory] [FilterTheory] in
lemma eqOn (hx : Pore s d x) (h : Calm s G) {U} (hu : WideZ U) (he : Set.EqOn f g U) :
    Set.EqOn (x G f) (x G g) U := by
  induction hx with
  | entry => intro X hx; dsimp only; rw [he hx]
  | add _ _ ih ik => intro X hx; dsimp only; rw [ih hx,ik hx]
  | mul _ _ ih => intro X hx; dsimp only; rw [ih hx]
  | D _ i ih =>
    obtain ⟨_,hh⟩ := hu
    intro X hx
    apply difZ_congr
    exact Filter.mem_of_superset (disc_mem_nhdsZ ..) (fun _ hy => ih (hh X hx hy))
  | congr _ he ih => rwa [← he h]

lemma rows {A R : Type} [Reps A R] {U : Set A} {v : A → MF}
    (hx : Pore s d x) (h : Calm s G) (hw : geo s ≤ w)
    (hu : ∀ i ∈ U, UniformZ w (v i)) (hl : Rows v U) :
    Rows (fun i => x G (v i)) U := by
  induction hx with
  | entry i j => exact hl.entry i j
  | add _ _ ih ik => exact ih.add ik
  | mul _ hb ih => exact ((hb.uniform h).lifts.comp LiftsOn.id.snd
      (fun _ _ => trivial)).mul ih
  | D hx i ih => exact Bell.rows_D (fun j hj => (hx.uniform h hw (hu j hj)).hol) ih i
  | congr _ he ih => rwa [← he h]

lemma integral [IntegrationTheory] {A R : Type} [Reps A R] {μ : MeasureZ A}
    [μ.Finite] {v : A → MF} (hx : Pore s d x) (h : Calm s G) (hw : geo s ≤ w)
    (hu : ∀ i ∈ μ.set, UniformZ w (v i)) (hl : Rows v μ.set) :
    x G (fun X => ∫ᶻ i, v i X ∂μ) = fun X => ∫ᶻ i, x G (v i) X ∂μ := by
  induction hx with
  | entry => exact funext fun X => integral_entry ..
  | add _ _ ih ik => funext X; simp only [ih,ik,integralZ_add]
  | mul _ _ ih =>
    funext X; simp only [ih]; exact (integralZ_const_mul_c ..).symm
  | @D _ x hx i ih =>
    dsimp only
    rw [ih]
    funext X
    exact (hasDifZ_integralZ_finite_hol (f := fun X j => x G (v j) X)
      (fun j hj => (hx.uniform h hw (hu j hj)).hol X)
      (fun Y _ => (hx.rows h hw hu hl).evalOn .id (.const Y) (fun _ => id))
      (.disc _ _) _).difZ
  | congr _ he ih => rwa [← he h]

end Pore

/-- Matrix pore. -/
structure Dais (s : Stage) (d : ℕ) (o : Rest → MF → MF) : Prop where
  entry : ∀ i j, Pore s d (fun G f X => o G f X i j)

namespace Dais
variable {o : Rest → MF → MF}

lemma eqOn (ho : Dais s d o) (h : Calm s G) {U} (hu : WideZ U) (he : Set.EqOn f g U) :
    Set.EqOn (o G f) (o G g) U :=
  fun _ hx => Matrix.ext fun i j => (ho.entry i j).eqOn h hu he hx

variable [ArcTheory] [TransferTheory] [FilterTheory]

lemma add (ho : Dais s d o) (h : Calm s G) (hf : Reg f) (hg : Reg g) :
    o G (f+g) = o G f + o G g :=
  funext fun X => Matrix.ext fun i j => congrFun ((ho.entry i j).linear_add h hf hg) X

lemma smul (ho : Dais s d o) (h : Calm s G) (hf : Reg f) (c : KC) :
    o G (c • f) = c • o G f :=
  funext fun X => Matrix.ext fun i j => congrFun ((ho.entry i j).linear_smul h hf c) X

lemma zero (ho : Dais s d o) (h : Calm s G) : o G 0 = 0 := by
  simpa using ho.smul h .zero 0

lemma sub (ho : Dais s d o) (h : Calm s G) (hf : Reg f) (hg : Reg g) :
    o G (f-g) = o G f - o G g :=
  eq_sub_of_add_eq (by rw [← ho.add h (hf.sub hg) hg,sub_add_cancel])

lemma reg (ho : Dais s d o) (h : Calm s G) (hf : Reg f) : Reg (o G f) :=
  .matrix fun i j => (ho.entry i j).reg h hf

lemma flo (ho : Dais s d o) (h : Calm s G) (hf : Reg f) {l} (hl : Flo l f) :
    Flo l (o G f) :=
  .matrix fun i j => (ho.entry i j).flo h hf hl

lemma uniform (ho : Dais s d o) (h : Calm s G) (hw : geo s ≤ w)
    (hf : UniformZ w f) : UniformZ w (o G f) :=
  .matrix fun i j => (ho.entry i j).uniform h hw hf

lemma price (ho : Dais s d o) (h : Calm s G) (hw : geo s ≤ w)
    (hf : UniformZ w f) (hp : Price p f) : Price (p-d*w) (o G f) :=
  fun X i j => (ho.entry i j).price h hw hf hp X

lemma lip (ho : Dais s d o) (h : Calm s G) (k : Calm s H) (l : Close s G H δ)
    (hw : geo s ≤ w) (hf : UniformZ w f) (hp : Price p f) :
    Price (δ+(p-d*w)) (o G f - o H f) :=
  fun X i j => (ho.entry i j).lip h k l hw hf hp X

lemma vanish (ho : Dais s d o) (h : Calm s G) {U} (hu : WideZ U) (he : Set.EqOn f 0 U) :
    Set.EqOn (o G f) 0 U := by
  simpa only [ho.zero h] using ho.eqOn h hu he

variable {A R : Type} [Reps A R] {v : A → MF}

lemma rows {U} (ho : Dais s d o) (h : Calm s G) (hw : geo s ≤ w)
    (hu : ∀ i ∈ U, UniformZ w (v i)) (hl : Rows v U) :
    Rows (fun i => o G (v i)) U :=
  LiftsOn.matrix fun i j => (ho.entry i j).rows h hw hu hl

lemma integral [IntegrationTheory] {μ : MeasureZ A}
    [μ.Finite] (ho : Dais s d o) (h : Calm s G) (hw : geo s ≤ w)
    (hu : ∀ i ∈ μ.set, UniformZ w (v i)) (hl : Rows v μ.set) :
    o G (fun X => ∫ᶻ i, v i X ∂μ) = fun X => ∫ᶻ i, o G (v i) X ∂μ := by
  funext X; apply Matrix.ext; intro i j
  rw [integral_entry]
  exact congrFun ((ho.entry i j).integral h hw hu hl) X

end Dais

lemma dais_L [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] : Dais s 2 Rest.L := by
  have hj a : Pore s a.weight (fun _ f X => jet4 f X a) := by
    cases a with
    | v i j => exact .entry i j
    | d k i j => exact (Pore.entry i j).D k
    | dd k l i j => exact ((Pore.entry i j).D l).D k
  refine ⟨fun i j => Pore.congr ?_ (fun h =>
    funext fun f => funext fun X => (h.timber.valid.expand_L ..).symm)⟩
  exact .sum fun a => ((hj a).mul ((Invoice.kernel_L a i j).recipe |> Quiet.recipe)).mono
    (by cases a <;> exact Nat.le_refl _)

/-! ## Wave gauge -/

abbrev VF := K4 → Vec

abbrev turn (G : Rest) (X : K4) (h : Mat) :=
  EE.rev (G.gc X) (G.gc X)⁻¹ h

def density (G : Rest) (X : K4) (h : Mat) :=
  G.mu X • EE.raise (G.gc X)⁻¹ (turn G X h)

def S (G : Rest) (f : MF) : MF :=
  fun X => density G X (f X)

def undress (G : Rest) (f : MF) : MF :=
  fun X => (G.mu X)⁻¹ • turn G X (EE.raise (G.gc X) (f X))

abbrev div (G : Rest) (f : MF) : VF := EE.Spot.divDen G.gc f

abbrev lie (G : Rest) (Z : VF) := EE.Spot.lieCov Z G.gc

def V (G : Rest) (f : MF) : VF :=
  fun X => (G.mu X)⁻¹ • div G (S G f) X

def gauge (G : Rest) (f : MF) := lie G (V G f)

/-- Gauge-fixed extension of the operator. -/
def P (G : Rest) (f : MF) := G.L f - S G (gauge G f)

variable {o : Rest → MF → MF}

lemma dais_id : Dais s 0 (fun _ f => f) := ⟨Pore.entry⟩

lemma Dais.raise (ho : Dais s d o) {b : Rest → MF}
    (hb : ∀ i j, Quiet s 0 (fun G X => b G X i j)) :
    Dais s d (fun G f X => EE.raise (b G X) (o G f X)) :=
  ⟨fun i j => by
    simp_rw [EE.raise,Matrix.mul_apply]
    exact .sum fun k => (Pore.sum fun a => (ho.entry a k).mul (hb i a)).mul_right (hb k j)⟩

lemma Dais.scale (ho : Dais s d o) (hb : Quiet s 0 b) :
    Dais s d (fun G f X => b G X • o G f X) :=
  ⟨fun i j => (ho.entry i j).mul hb⟩

section
variable [ProfileTheory]

lemma Dais.turn (ho : Dais s d o) :
    Dais s d (fun G f X => turn G X (o G f X)) := by
  have t : Pore s d (fun G f X => EE.half * EE.pair (G.gc X)⁻¹ (o G f X)) := by
    unfold EE.pair
    refine Pore.mul ?_ Quiet.half
    exact .sum fun i => .sum fun j => (ho.entry i j).mul (Quiet.inv i j)
  exact ⟨fun i j => (ho.entry i j).sub (t.mul_right (Quiet.gc i j))⟩

lemma Dais.density (ho : Dais s d o) : Dais s d (fun G f => S G (o G f)) :=
  (ho.turn.raise (b:=fun G X => (G.gc X)⁻¹) Quiet.inv).scale Quiet.mu

lemma dais_S : Dais s 0 S := dais_id.density

lemma dais_undress : Dais s 0 undress :=
  (dais_id.raise (b:=Rest.gc) Quiet.gc).turn.scale Quiet.mu_inv

variable [ArcTheory] [TransferTheory] [FilterTheory]

lemma Quiet.christ (i j k) :
    Quiet s 1 (fun G X => EE.Spot.christ G.gc X i j k) := by
  simp_rw [EE.Spot.christ, EE.christ, sub_eq_add_neg]
  refine Quiet.half.mul (e:=1) ?_
  exact .sum fun a => (Quiet.inv i a).mul ((((Quiet.gc k a).D j).add
    ((Quiet.gc j a).D k)).add ((Quiet.gc j k).D a).neg)

lemma Dais.div (ho : Dais s d o) (i) :
    Pore s (d+1) (fun G f X => div G (o G f) X i) := by
  unfold Duct.div EE.Spot.divDen EE.divDen
  refine Pore.add (.sum fun a => (ho.entry a i).D a) ?_
  exact .sum fun a => .sum fun b => (ho.entry a b).mul (Quiet.christ i a b)

lemma pore_V (i) : Pore s 1 (fun G f X => V G f X i) :=
  (dais_S.div i).mul Quiet.mu_inv

lemma dais_gauge : Dais s 2 gauge := by
  refine ⟨fun i j => ?_⟩
  simp_rw [gauge, lie, EE.Spot.lieCov, EE.lieCov, Matrix.of_apply]
  exact .sum fun a => (((pore_V a).mul_right ((Quiet.gc i j).D a)).add
    (((pore_V a).D i).mul_right (Quiet.gc a j))).add
      (((pore_V a).D j).mul_right (Quiet.gc i a))

lemma dais_P : Dais s 2 P :=
  ⟨fun i j => (dais_L.entry i j).sub (dais_gauge.density.entry i j)⟩

end

section
variable {X : K4}

section
omit [Request] [Design] [Forecast]

lemma density_zero : density G X 0 = 0 := by
  rw [density,turn, EE.rev_zero, EE.raise_zero, smul_zero]

lemma density_smul (c : KC) (b) : density G X (c • b) = c • density G X b := by
  simp only [density,turn,EE.rev_smul,EE.raise_smul]
  exact smul_comm _ _ _

lemma density_sub (a b) : density G X (a-b) = density G X a - density G X b := by
  simp only [density,turn,EE.rev_sub,EE.raise_sub,smul_sub]

lemma undress_smul (c : Scalar) (f) :
    undress G (fun X => c X • f X) = fun X => c X • undress G f X := by
  funext X; simp only [undress,turn,EE.raise_smul,EE.rev_smul]; exact smul_comm _ _ _

end

variable [ProfileTheory]

lemma metric (h : Calm s G) (X) : EE.IsMetric (G.gc X) :=
  ⟨h.timber.valid.field.sym_gc X, Quiet.unit h X⟩

lemma sym_S (h : Calm s G) (hf : SymF f) : SymF (S G f) := by
  intro X
  have hs := (metric h X).isSymm
  exact (EE.raise_isSymm hs.inv (EE.rev_isSymm hs _ (hf X))).smul _

lemma sym_undress (h : Calm s G) (hf : SymF f) : SymF (undress G f) := by
  intro X
  have hs := (metric h X).isSymm
  exact (EE.rev_isSymm hs _ (EE.raise_isSymm hs (hf X))).smul _

lemma sym_gauge (h : Calm s G) (f) : SymF (gauge G f) :=
  h.timber.valid.field.sym_lie _

lemma sym_P (h : Calm s G) (hf : Reg f) (hs : SymF f) : SymF (P G f) :=
  (h.timber.valid.field.sym_L hf hs).sub (sym_S h (sym_gauge h f))

lemma undress_S (h : Calm s G) (f) : undress G (S G f) = f := by
  funext X
  rw [undress, S, density, turn, EE.raise_smul, (metric h X).lower_raise,
    EE.rev_smul, (metric h X).rev_rev (by simp), inv_smul_smul₀ (Quiet.vol h X).ne_zero]

lemma S_undress (h : Calm s G) (f) : S G (undress G f) = f := by
  funext X
  rw [S, density, turn, undress, EE.rev_smul, (metric h X).rev_rev (by simp),
    EE.raise_smul, (metric h X).raise_lower, smul_inv_smul₀ (Quiet.vol h X).ne_zero]

lemma pair_S (h : Calm s G) (f g : MF) (X) :
    EE.pair (f X) (S G g X) = EE.pair (S G f X) (g X) := by
  simp only [S,density,turn,EE.rev,EE.raise_sub,EE.raise_smul,(metric h X).raise_self,
    EE.pair_smul,EE.smul_pair,EE.pair_sub,EE.sub_pair]
  rw [EE.pair_raise (metric h X).isSymm.inv, EE.pair_comm (f X)]
  ring

lemma pair_lie [Cal.ZoomTheory] [EE.Theory] (h : Calm s G) (hf : Reg f) (hs : SymF f)
    {z : VF} (hz : Reg z) (X) :
    EE.pair (f X) (lie G z X) = 2 *
      (EE.Spot.div (fun y => f y *ᵥ G.gc y *ᵥ z y) X - div G f X ⬝ᵥ G.gc X *ᵥ z X) :=
  (h.timber.valid.field.metricAt_c X).pair_lieCov
    ⟨Cal.niceM_zoom.mpr (hf.holAt X), Filter.Eventually.of_forall hs⟩
    (Cal.niceV_zoom.mpr (hz.holAt X))

end

section
variable {l : Label} [ArcTheory] [TransferTheory] [FilterTheory]

lemma Pore.profile (hx : Pore s d x) (h : Calm s G) (hf : Profile l f) :
    Profile l (x G f) := by
  induction hx with
  | entry i j => exact hf.entry i j
  | add _ _ ih ik => exact ih.add ik
  | mul _ hb ih => exact ih.still_mul (hb.still h) ⟨_,hb.uniform h⟩
  | D _ i ih => exact ih.D i
  | congr _ he ih => rwa [← he h]

lemma Dais.profile (ho : Dais s d o) (h : Calm s G) (hf : Profile l f) :
    Profile l (o G f) :=
  .matrix fun i j => (ho.entry i j).profile h hf

omit [Request] [Design] [Forecast] [ArcTheory] [TransferTheory] [FilterTheory] in
private lemma profile_sum {v : K4 → Vec} (hv : ∀ i, Profile l (fun X => v X i)) :
    Profile l (fun X => ∑ i, v X i) := by
  rw [show (fun X => ∑ i, v X i) = ∑ i, (fun X => v X i) from
    funext fun X => (Finset.sum_apply X _ (fun i X => v X i)).symm]
  exact .sum fun i _ => hv i

variable [ProfileTheory]

lemma reg_V (h : Calm s G) (hf : Reg f) : Reg (V G f) :=
  .pi fun i => (pore_V i).reg h hf

variable [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory]

private lemma couple_gauge (h : Calm s G) (hf : Profile (-l) f) (hg : Profile l g)
    (sf : SymF f) :
    couple f (S G (gauge G g)) =
      2 * -pave (fun X => G.mu X * (V G f X ⬝ᵥ G.gc X *ᵥ V G g X)) := by
  let Z (X) := G.gc X *ᵥ V G g X
  let j (X) := S G f X *ᵥ Z X
  have hs := dais_S.profile h hf
  have hj : pave (EE.Spot.div j) = 0 := by
    have hz (i) : Profile l (fun X => Z X i) := profile_sum fun a =>
      ((pore_V a).profile h hg).still_mul ((Quiet.gc i a).still h)
        ⟨_,(Quiet.gc i a).uniform h⟩
    unfold EE.Spot.div
    rw [pave_sum]
    exact Finset.sum_eq_zero fun i _ => Profile.pave_D (by
      rw [← neg_add_cancel l]
      exact profile_sum fun a => (hs.entry i a).mul (hz a)) i
  have eq (X) : EE.pair (f X) (S G (gauge G g) X) =
      2 * (EE.Spot.div j X - G.mu X * (V G f X ⬝ᵥ Z X)) := by
    have e : div G (S G f) X = G.mu X • V G f X := by
      rw [V,smul_inv_smul₀ (Quiet.vol h X).ne_zero]
    rw [pair_S h, gauge, pair_lie h hs.reg (sym_S h sf) (reg_V h hg.reg), e, smul_dotProduct]
    rfl
  unfold couple
  simp only [eq,pave_const_mul,pave_sub,hj,zero_sub,Z]

lemma couple_P (h : Calm s G) (hf : Profile (-l) f) (hg : Profile l g)
    (sf : SymF f) (sg : SymF g) :
    couple f (P G g) = couple g (P G f) := by
  rw [P,P,couple_sub_right,couple_sub_right,
    h.timber.valid.field.couple_L hf.reg hg.reg hf.flo hg.flo sf sg (.inl hf.short),
    couple_gauge h hf hg sf, couple_gauge h (by simpa using hg) hf sg]
  have e (X) : V G f X ⬝ᵥ G.gc X *ᵥ V G g X = V G g X ⬝ᵥ G.gc X *ᵥ V G f X := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      (metric h X).isSymm.eq]
  simp_rw [e]

end

/-! ## Principal symbol
Only the rank-one second jet is needed, not a full reduced Ricci
formula. We evaluate on a scalar multiplier `m` vanishing to second
order with prescribed second jet `-c p⊗p`.
-/

section
variable {X : K4} {c : KC} {r : Vec}
variable {m n : Scalar}

omit [Request] [Design] [Forecast]

/-- First-order zero with symbol `-b r`. -/
structure Lead (X : K4) (r : Vec) (m : Scalar) (b : KC) : Prop where
  reg : Reg m
  zero : m X = 0
  d (i) : Cal.D i m X = -r i * b

/-- Second-order zero with Hessian `-c r⊗r`. -/
structure Ripple (X : K4) (r : Vec) (c : KC) (m : Scalar) : Prop where
  reg : Reg m
  zero : m X = 0
  d (i) : Cal.D i m X = 0
  dd (i j) : Cal.D i (Cal.D j m) X = -r i * (c * r j)

lemma Ripple.first (h : Ripple X r c m) : Lead X r m 0 :=
  ⟨h.reg,h.zero,fun i => by rw [h.d, mul_zero]⟩

variable [ArcTheory]

lemma D_add (hm : Reg m) (hn : Reg n) (i X) :
    Cal.D i (fun X => m X + n X) X = Cal.D i m X + Cal.D i n X :=
  (hm.holAt X).difZ_add (hn.holAt X) _

lemma D_mul (hm : Reg m) (hn : Reg n) (i X) :
    Cal.D i (fun X => m X * n X) X = Cal.D i m X * n X + m X * Cal.D i n X :=
  (hm.holAt X).difZ_mul (hn.holAt X) _

lemma Lead.add {b} (hm : Lead X r m c) (hn : Lead X r n b) :
    Lead X r (fun X => m X + n X) (c+b) :=
  ⟨hm.reg.add hn.reg, by rw [hm.zero,hn.zero,add_zero],
    fun i => by rw [D_add hm.reg hn.reg,hm.d,hn.d,mul_add]⟩

lemma Lead.sum {ι : Type*} {s' : Finset ι} {m : K4 → ι → KC} {b : ι → KC}
    (hm : ∀ i, Lead X r (fun X => m X i) (b i)) :
    Lead X r (fun X => ∑ i ∈ s', m X i) (∑ i ∈ s', b i) := by
  classical
  induction s' using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨.zero,rfl,fun i => ?_⟩
    rw [mul_zero]; exact difZ_const ..
  | @insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hm i).add ih

lemma Lead.mul (hm : Lead X r m c) (hn : Reg n) :
    Lead X r (fun X => m X * n X) (c * n X) :=
  ⟨hm.reg.mul hn, by rw [hm.zero,zero_mul], fun i => by
    rw [D_mul hm.reg hn,hm.zero,zero_mul,add_zero,hm.d,mul_assoc]⟩

lemma Lead.left (hm : Lead X r m c) (hn : Reg n) :
    Lead X r (fun X => n X * m X) (n X * c) := by
  simp_rw [mul_comm (n _)]
  exact hm.mul hn

variable [TransferTheory] [FilterTheory]

lemma Ripple.deriv (h : Ripple X r c m) (i) : Lead X r (Cal.D i m) (c * r i) :=
  ⟨h.reg.D _,h.d i,fun j => h.dd j i⟩

lemma Ripple.mul (h : Ripple X r c m) (hn : Reg n) :
    Ripple X r (c * n X) (fun X => m X * n X) := by
  refine ⟨h.reg.mul hn, by rw [h.zero,zero_mul], fun i => ?_, fun i j => ?_⟩
  · rw [D_mul h.reg hn,h.zero,h.d]; ring
  · rw [funext (D_mul h.reg hn j)]
    rw [(((h.deriv j).mul hn).add (h.first.mul (hn.D j))).d]; ring

end

abbrev tinting (m : Scalar) (f : MF) : MF := fun X => m X • f X

section
variable {X : K4} {c : KC} {r : Vec} {m : Scalar}
variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]

namespace Ripple

lemma L_eq (hm : Ripple X r c m) (h : Calm s G) (hf : Reg f) (sf : SymF f) :
    G.L (tinting m f) X = density G X (EE.ricciSymbol (G.gc X)⁻¹ r (c • f X)) := by
  let k := tinting m f
  have t i j := hm.mul (hf.entry i j)
  have h0 : k X = 0 := by simp [k,tinting,hm.zero]
  have h1 : EE.Spot.dm k X = 0 := funext fun l => Matrix.ext fun i j => (t i j).d l
  have h2 : EE.Spot.ddm k X = EE.plane r (c • f X) := by
    funext l a; apply Matrix.ext; intro i j
    simp only [EE.plane,Matrix.smul_apply,smul_eq_mul]
    exact ((t i j).dd l a).trans (by ring)
  unfold Rest.L EE.Spot.linDensity
  unfold k at h0 h1 h2
  rw [h0,h1,h2,EE.linDensity_plane _ _ _ (metric h X).isSymm.inv _ _ _ ((sf X).smul _)]
  rfl

lemma lead_div (hm : Ripple X r c m) (h : Calm s G) (hf : Reg f) (sf : SymF f) (i) :
    Lead X r (fun Y => div G (tinting m f) Y i) (((c • f X) *ᵥ r) i) := by
  let k := tinting m f
  have t i j : Ripple X r (c * f X i j) (fun Y => k Y i j) :=
    hm.mul (hf.entry i j)
  have ch a b := ((t a b).first.left ⟨_,(Quiet.christ i a b).uniform h⟩)
  have sym a : f X a i = f X i a := sf.apply X _ _
  have d a : Lead X r (fun Y => EE.Spot.dm k Y a a i) ((c • f X) i a * r a) := by
    rw [Matrix.smul_apply,← sym]
    exact (t a i).deriv a
  simpa only [mul_zero,Finset.sum_const_zero,add_zero] using!
    (Lead.sum (s':=Finset.univ) d).add (Lead.sum (s':=Finset.univ)
      (fun a => Lead.sum (s':=Finset.univ) (ch a)))

lemma gauge_eq (hm : Ripple X r c m) (h : Calm s G) (hf : Reg f) (sf : SymF f) :
    gauge G (tinting m f) X =
      -EE.sym r (EE.gaugeSymbol (G.gc X)⁻¹ r (c • f X)) := by
  let b := EE.gaugeSymbol (G.gc X)⁻¹ r (c • f X)
  let a := (G.gc X)⁻¹ *ᵥ b
  let z := V G (tinting m f)
  have e : (G.mu X)⁻¹ • ((c • S G f X) *ᵥ r) = a := by
    unfold S a b
    rw [← density_smul, density, turn, Matrix.smul_mulVec,
      inv_smul_smul₀ (Quiet.vol h X).ne_zero, EE.raise, (metric h X).gaugeSymbol_rev]
    simp_rw [← Matrix.mulVec_mulVec]
  have hz i : Lead X r (fun Y => z Y i) (a i) := by
    rw [← e]
    unfold z V
    rw [show S G (tinting m f) = tinting m (S G f) from funext fun _ => density_smul ..]
    exact (hm.lead_div h (dais_S.reg h hf) (sym_S h sf) i).left
      ⟨_,Quiet.mu_inv.uniform h⟩
  have hz0 i : z X i = 0 := (hz i).zero
  have dz i j : EE.Spot.dv z X i j = -r i * a j := (hz j).d i
  have low : G.gc X *ᵥ a = b := by
    rw [Matrix.mulVec_mulVec,(metric h X).mul_inv,Matrix.one_mulVec]
  change lie G z X = -EE.sym r b
  rw [← low]
  apply Matrix.ext
  intro i j
  simp only [lie,EE.Spot.lieCov,EE.lieCov,EE.sym,Matrix.neg_apply,Matrix.of_apply,hz0,dz,
    Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(metric h X).isSymm.apply j k]; ring

lemma symbol (hm : Ripple X r c m) (h : Calm s G) (hf : Reg f) (sf : SymF f) :
    P G (tinting m f) X = c • (r ⬝ᵥ (G.gc X)⁻¹ *ᵥ r) • S G f X := by
  rw [P,Pi.sub_apply,hm.L_eq h hf sf,S,hm.gauge_eq h hf sf,← density_sub,EE.ricciSymbol,
    sub_neg_eq_add,sub_add_cancel,density_smul,density_smul,smul_comm]
  rfl

end Ripple
end

/-! ## Interpolate two frequency scales
This will give control of the defect around the principal symbol.
The gauged operator acts at full frequency, but after modulation
one can get a slow-rate result by evaluation on a slow carrier too.
-/

section
variable {φ : K4 → K} {t : K}

def crest (φ : K4 → K) (t : K) : Scalar := fun X => KC.phase (t * φ X)

def castP (G : Rest) (φ : K4 → K) (t : K) (f : MF) : MF :=
  tinting (crest φ (-t)) (P G (tinting (crest φ t) f))

abbrev grad (φ : K4 → K) (X : K4) : Vec := fun i => ((Cal.D i φ X : K) : KC)

abbrev norm2 (G : Rest) (X : K4) (r : Vec) : KC :=
  r ⬝ᵥ (G.gc X)⁻¹ *ᵥ r

section
omit [Request] [Design] [Forecast]

lemma crest_cancel (φ : K4 → K) (t) (X) :
    crest φ (-t) X * crest φ t X = 1 := by
  rw [crest,crest,← KC.phase_add,neg_mul,neg_add_cancel,KC.phase_zero]

lemma castP_eq (G : Rest) (φ : K4 → K) (t) (f) :
    P G (tinting (crest φ t) f) = tinting (crest φ t) (castP G φ t f) := by
  funext X
  rw [tinting,castP,tinting,smul_smul,mul_comm,crest_cancel,one_smul]

variable [ArcTheory] {m n : Scalar}

lemma D_sub (hm : Reg m) (hn : Reg n) (i X) :
    Cal.D i (m-n) X = Cal.D i m X - Cal.D i n X :=
  (hm.holAt X).difZ_sub (hn.holAt X) _

lemma D_smul (hm : Reg m) (c : KC) (i X) :
    Cal.D i (c • m) X = c * Cal.D i m X :=
  (hm.holAt X).difZ_linear (LinearMap.mul K KC c) _

variable [ElemTheory]

lemma D_crest (hr : Reg φ) (t : K) (i X) :
    Cal.D i (crest φ t) X = (t:KC) * crest φ t X * (KC.I * grad φ X i) := by
  let v : K4 := Pi.single i 1
  calc
    _ = difZ KC.phase (t • φ X) (t • difZ φ X v) := by
      rw [← (hr.holAt X).difZ_const_smul]
      exact (UniformZ.phase.holAt _).difZ_comp ((hr.const_smul t).holAt X) v
    _ = _ := by
      rw [(hasDifZ_phase _ _).difZ, smul_eq_mul,smul_eq_mul,KC.ofK_mul]
      change crest φ t X * KC.I * ((t:KC) * grad φ X i) = _
      ring

variable [TransferTheory] [FilterTheory]

lemma crest_ripple (hr : Reg φ) (ht : t ≠ 0) (h1 : Reg (crest φ 1))
    (h2 : Reg (crest φ t)) (X) :
    Ripple X (grad φ X) (1 - (t:KC))
      ((crest φ (-1) X • crest φ 1 - 1) -
        (t:KC)⁻¹ • (crest φ (-t) X • crest φ t - 1)) := by
  let w r := crest φ (-r) X • crest φ r
  let j i Y := KC.I * grad φ Y i
  let b := (t:KC)⁻¹
  let m := w 1 - 1 - b • (w t - 1)
  have ha : Reg (w 1) := h1.const_smul _
  have hd : Reg (w t) := h2.const_smul _
  have ho : Reg (1 : Scalar) := Reg.const _
  have wx r : w r X = 1 := crest_cancel ..
  have e r (h : Reg (crest φ r)) i Y :
      Cal.D i (w r) Y = (r:KC) * w r Y * j i Y := by
    simp only [w,D_smul h,D_crest hr,j,Pi.smul_apply,smul_eq_mul]; ring
  have bt : b * (t:KC) = 1 := inv_mul_cancel₀ (by simpa)
  have dm i : Cal.D i m = fun Y => (w 1 Y - w t Y) * j i Y := by
    funext Y
    unfold m
    rw [D_sub (ha.sub ho) ((hd.sub ho).const_smul _),D_smul (hd.sub ho),
      D_sub ha ho,D_sub hd ho, show Cal.D i (1 : Scalar) Y = 0 from difZ_const ..,
      e 1 h1,e t h2,KC.ofK_one,sub_zero,sub_zero,← mul_assoc b,
      ← mul_assoc b,bt]; ring
  change Ripple X _ _ m
  refine ⟨(ha.sub ho).sub ((hd.sub ho).const_smul _), by simp [m,wx],
    fun i => by simp [dm,wx], ?_⟩
  intro i k
  have hj : Reg (j k) := (Reg.const _).mul (hr.D k).ofK
  rw [dm]
  change Cal.D i (fun Y => (w 1 - w t) Y * j k Y) X = _
  rw [D_mul (ha.sub hd) hj,D_sub ha hd,e 1 h1,e t h2,Pi.sub_apply,wx,wx,KC.ofK_one]
  dsimp only [j]
  linear_combination ((1-(t:KC))*grad φ X i*grad φ X k)*KC.I_mul_I

end

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]

lemma interpolate (hr : Reg φ) (ht : t ≠ 0) (h1 : Reg (crest φ 1))
    (h2 : Reg (crest φ t)) (h : Calm s G) (hf : Reg f) (sf : SymF f) (X) :
    castP G φ 1 f X - P G f X -
      (t:KC)⁻¹ • (castP G φ t f X - P G f X) =
      (1-(t:KC)) • norm2 G X (grad φ X) • S G f X := by
  unfold norm2
  rw [← (crest_ripple hr ht h1 h2 X).symbol h hf sf]
  let a r := crest φ (-r) X
  let b := (t:KC)⁻¹
  let w r := crest φ r
  let v r := tinting (w r) f
  have e : tinting ((a 1 • w 1 - 1) - b • (a t • w t - 1)) f =
      a 1 • v 1 - f - b • (a t • v t - f) := by
    funext Y
    simp [v, tinting,sub_smul,mul_smul]
  have r1 : Reg (v 1) := h1.smul hf
  have rt : Reg (v t) := h2.smul hf
  change _ = P G (tinting ((a 1 • w 1 - 1) - b • (a t • w t - 1)) f) X
  have ha := r1.const_smul (a 1)
  have hc := rt.const_smul (a t)
  rw [e,dais_P.sub h (ha.sub hf) ((hc.sub hf).const_smul _),
    dais_P.smul h (hc.sub hf),dais_P.sub h ha hf,dais_P.sub h hc hf,
    dais_P.smul h r1,dais_P.smul h rt]
  rfl

end

/-! ## Cleaning up the gauge -/

section
variable {U : Set K4} {z : VF}

section
omit [Request] [Design] [Forecast]

lemma D_eqOn {m n : Scalar} (hu : WideZ U) (h : Set.EqOn m n U) (i) :
    Set.EqOn (Cal.D i m) (Cal.D i n) U := by
  intro X hx; apply difZ_congr
  obtain ⟨_,e⟩ := hu
  exact Filter.mem_of_superset (disc_mem_nhdsZ ..) (fun _ hy => h (e X hx hy))

lemma D_van {m : Scalar} (hu : WideZ U) (h : Set.EqOn m 0 U) (i) :
    Set.EqOn (Cal.D i m) 0 U :=
  fun _ hx => (D_eqOn hu h i hx).trans (difZ_const ..)

lemma lie_van (hu : WideZ U) (h : Set.EqOn z 0 U) :
    Set.EqOn (lie G z) 0 U := by
  intro X hx
  have v i : z X i = 0 := congrFun (h hx) i
  have d i j : EE.Spot.dv z X i j = 0 :=
    D_van (m:=fun Y => z Y j) hu (fun _ hy => congrFun (h hy) j) i hx
  apply Matrix.ext
  simp [lie,EE.Spot.lieCov,EE.lieCov,v,d]

lemma lieDen_van (hu : WideZ U) (h : Set.EqOn f 0 U) :
    Set.EqOn (EE.Spot.lieDen z f) 0 U := by
  intro X hx
  have v i j : f X i j = 0 := congrArg (fun a => a i j) (h hx)
  have d i j k : EE.Spot.dm f X i j k = 0 :=
    D_van (m:=fun Y => f Y j k) hu (fun _ hy => congrArg (fun a => a j k) (h hy)) i hx
  apply Matrix.ext
  simp [EE.Spot.lieDen, EE.lieDen,v,d]

end

variable [ProfileTheory]

lemma L_lie_van (h : Calm s G) (hu : WideZ U) (hv : ∀ X ∈ U, G.Vacuum X) (hz : Reg z) :
    Set.EqOn (G.L (lie G z)) 0 U := by
  have k := h.timber.valid.field
  rw [lie,k.L_lie hz]
  exact lieDen_van hu (fun X hx => k.density_zero (hv X hx))

variable [ArcTheory] [TransferTheory] [FilterTheory]

lemma div_add (h : Calm s G) (hf : Reg f) (hg : Reg g) :
    div G (f+g) = div G f + div G g :=
  funext fun X => funext fun i => congrFun ((dais_id.div i).linear_add h hf hg) X

/-- The gauge error solves the same elliptic equation, homogeneous,
if the given RHS satisfies Bianchi. -/
lemma clean (h : Calm s G) (hu : WideZ U) (hv : ∀ X ∈ U, G.Vacuum X)
    (hf : Reg f) (sf : SymF f) (he : Set.EqOn (div G (P G f)) 0 U) :
    Set.EqOn (P G (gauge G f)) 0 U := by
  let k := gauge G f
  have van : Set.EqOn (V G k) 0 U := by
    have b := div_add h (dais_P.reg h hf) (dais_S.reg h (dais_gauge.reg h hf))
    rw [show P G f + S G k = G.L f by exact sub_add_cancel ..] at b
    intro X hx
    have t : div G (G.L f) X = 0 := h.timber.valid.field.div_L hf sf (hv X hx)
    rw [b,Pi.add_apply,he hx,Pi.zero_apply,zero_add] at t
    unfold k; rw [V,t,smul_zero]; rfl
  intro X hx
  have u : G.L k X = 0 := L_lie_van h hu hv (reg_V h hf) hx
  have y : gauge G k X = 0 := lie_van hu van hx
  change P G k X = 0
  rw [P,Pi.sub_apply,u,S,y,density_zero,sub_self]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct
