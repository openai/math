module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTape

/-!
# Sleeves and jets

Algebra for the two-width estimates used in approximating the pilot
and working within oscillator bands.

* Upgrading from widths on the section to widths on a box.
* Algebra and differentiation with sleeves (stationary).
* Taylor stripes in the normal direction.
* Calculus of two-jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Set

variable [Zoom]

/-! ## Widths of equivariant fields

The carriers in Y, U are trivial to handle; what matters is the
pair of widths at the zero section. For instance differentiation
always preserves those widths.
-/

section

variable {A : Type} [Arcs A] {f : K4 → A} {x s : K}

theorem hol_slice_of_box {w : Fin 4 → ℝ} (h : Hol f (box w (section4 x s))) :
    Hol (onSlice f) (disc (w 2) x ×ˢ disc (w 3) s) := by
  refine h.comp (.linear .id secLin) (fun z hz i => ?_)
  fin_cases i
  · exact mem_disc_self (x := (0 : K))
  · exact mem_disc_self (x := (0 : K))
  · exact hz.1
  · exact hz.2

theorem hol_slice_of_disc {w} (h : Hol f (disc w (section4 x s))) :
    Hol (onSlice f) (disc w x ×ˢ disc w s) :=
  hol_slice_of_box (w := fun _ => w) (h.mono fun _ hz => high_pi_iff.mpr hz)

theorem Still.hol_box (hf : Still f) {w : Fin 4 → ℝ} {X : K4}
    (h : Hol (onSlice f) (disc (w 2) (X 2) ×ˢ disc (w 3) (X 3))) :
    Hol f (box w X) :=
  (h.comp (U := box w X) (.pair (.apply .id 2) (.apply .id 3)) (fun _ hz => ⟨hz 2,hz 3⟩)).congr
    fun _ _ => hf.section_eq _

variable [ElemTheory] {l : Label}
         [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [Module KC A] [IsScalarTower K KC A]

namespace Flo

theorem hol_box (hf : Flo l f) {w : Fin 4 → ℝ} {X : K4}
    (h : Hol (onSlice f) (disc (w 2) (X 2) ×ˢ disc (w 3) (X 3)))
    (hb : Price (-w 0) l.b) (hq : Price (-w 1) l.q) :
    Hol f (box w X) := by
  let φ (Y : K4) := l.b * Y 0 + l.q * Y 1
  have hp : Hol (fun Y => KC.phase (φ Y)) (box w X) := by
    refine (hol_phase (φ X)).comp
      (.add (.mul (.const _) (.apply .id 0)) (.mul (.const _) (.apply .id 1)))
      (fun Y hY => ?_)
    simp only [φ, mem_disc, add_sub_add_comm, ← mul_sub]
    exact High.add
      ((hb.mul_high (hY 0)).mono (q := 0) (neg_add_cancel _).ge)
      ((hq.mul_high (hY 1)).mono (neg_add_cancel _).ge)
  refine (hp.smul' (h.comp (.pair (.apply .id 2) (.apply .id 3))
    (fun _ hz => ⟨hz 2,hz 3⟩))).congr ?_
  intro Y _
  simpa only [ph, φ, onSlice, mul_zero, add_zero] using (hf.from_section Y).symm

theorem hol_disc (hf : Flo l f) {w : ℝ} {X : K4}
    (h : Hol (onSlice f) (disc w (X 2) ×ˢ disc w (X 3)))
    (hb : Price (-w) l.b) (hq : Price (-w) l.q) :
    Hol f (disc w X) :=
  (hf.hol_box (w := fun _ => w) h hb hq).mono (fun _ hz i => (mem_disc.mp hz).apply i)

open scoped Matrix

theorem hol_D [ArcTheory] (hf : Flo l f) {r w : ℝ}
    (h : Hol (onSlice f) (disc r x ×ˢ disc w s)) (i : Fin 4) :
    Hol (onSlice (Cal.D i f)) (disc r x ×ˢ disc w s) := by
  obtain ⟨a,ha⟩ := ZoomCalc.exists_price l.b
  obtain ⟨b,hb⟩ := ZoomCalc.exists_price l.q
  let v := ![-a,-b,r,w]
  have h' : Hol f (box v (section4 x s)) :=
    hf.hol_box h (show Price (- -a) _ from ha.mono (neg_neg _).le)
      (show Price (- -b) _ from hb.mono (neg_neg _).le)
  exact hol_slice_of_box (h'.hol_difZ_const (.box ..) _)

end Flo
end

/-! ## Sleeves -/

namespace Sleeve
open scoped Matrix

variable {A S B T : Type} [Arcs A] [Reps A S] [Arcs B] [Reps B T]
         {f g : K4 → A} {r w : ℝ}

theorem hol_box (hf : Sleeve r w f) (X : K4) (a b : ℝ) :
    Hol f (box ![a,b,r,w] X) :=
  hf.still.hol_box (hf.hol ..)

theorem mono (hf : Sleeve r w f) {r' w'} (hr : r ≤ r') (hw : w ≤ w') :
    Sleeve r' w' f :=
  ⟨hf.still, hf.lifts, fun x s => (hf.hol x s).mono (prod_mono (disc_anti hr) (disc_anti hw))⟩

theorem uniform (hf : Sleeve r w f) : UniformZ (max r w) f :=
  ⟨hf.lifts, fun X =>
    (hf.still.hol_box (w := fun _ => max r w) (X := X)
      ((hf.mono (le_max_left ..) (le_max_right ..)).hol ..)).mono
      fun _ hz i => (mem_disc.mp hz).apply i⟩

theorem reg (hf : Sleeve r w f) : Reg f := ⟨_,hf.uniform⟩

theorem of_uniform (hf : Still f) (h : UniformZ w f) : Sleeve w w f :=
  ⟨hf,h.lifts, fun _ _ => hol_slice_of_disc (h.hol _)⟩

theorem iff_reg :
    Sleeve r w f ↔ Still f ∧ Reg f ∧
      ∀ x s : K, Hol (onSlice f) (disc r x ×ˢ disc w s) :=
  ⟨fun h => ⟨h.still,h.reg,h.hol⟩, fun ⟨a,b,c⟩ => ⟨a,b.lifts,c⟩⟩

theorem const (c : A) : Sleeve r w (fun _ => c) :=
  ⟨.const _, .const _, fun _ _ => .const _⟩

theorem zero [Zero A] : Sleeve r w (0 : K4 → A) := const 0

theorem x : Sleeve r w (fun X => X 2) := by
  refine ⟨?_, .apply .id 2, fun _ _ => .fst .id⟩
  intro X y u k _
  exact add_zero (X 2)

theorem angle {u : K → A} (hu : UniformZ w u)
    (h : ∀ s k, IntK k → u (s + k * (2*K.pi)) = u s) :
    Sleeve r w (fun X => u (X 3)) := by
  refine ⟨?_, LiftsOn.post (.apply .id 3) hu.lifts,
    fun _ s => (hu.hol s).comp (.snd .id) (fun _ hz => hz.2)⟩
  intro X y v k hk
  change u (X 3 + 2*K.pi*k) = _
  rw [mul_comm _ k]
  exact h _ k hk

theorem post (hf : Sleeve r w f) {g : A → B} (gl : Lifts g) (gh : Hol g univ) :
    Sleeve r w (fun X => g (f X)) :=
  ⟨hf.still.post _, hf.lifts.post gl, fun x s => gh.comp_univ (hf.hol x s)⟩

theorem pair {g : K4 → B} (hf : Sleeve r w f) (hg : Sleeve r w g) :
    Sleeve r w (fun X => (f X, g X)) :=
  ⟨hf.still.pair hg.still, hf.lifts.pair hg.lifts, fun x s => (hf.hol x s).pair (hg.hol x s)⟩

section
variable {ι : Type} {E D : ι → Type} [∀ i, Arcs (E i)] [∀ i, Reps (E i) (D i)]
         {u : K4 → ∀ i, E i}

theorem apply (hu : Sleeve r w u) (i : ι) : Sleeve r w (fun X => u X i) :=
  hu.post (.apply .id i) (.apply .id i)

theorem pi (hu : ∀ i, Sleeve r w (fun X => u X i)) : Sleeve r w u :=
  ⟨.pi (fun i => (hu i).still), .pi (fun i => (hu i).lifts),
   fun x s => hol_pi_iff.mpr fun i => (hu i).hol x s⟩

theorem pi_iff : Sleeve r w u ↔ ∀ i, Sleeve r w (fun X => u X i) := ⟨apply, pi⟩
end

section
variable {m n : Type} {u : K4 → Matrix m n A}

theorem matrix_iff : Sleeve r w u ↔ ∀ i j, Sleeve r w (fun X => u X i j) :=
  (pi_iff (u := fun X i j => u X i j)).trans (forall_congr' fun _ => pi_iff)

theorem entry (hu : Sleeve r w u) : ∀ i j, Sleeve r w (fun X => u X i j) :=
  matrix_iff.mp hu

theorem matrix (hu : ∀ i j, Sleeve r w (fun X => u X i j)) : Sleeve r w u :=
  matrix_iff.mpr hu

end

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem linear [AddCommGroup B] [Module K B] [Prices B] [Cart B]
    [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    (hf : Sleeve r w f) (L : A →ₗ[K] B) : Sleeve r w (fun X => L (f X)) :=
  hf.post (.linear .id L) (.linear .id L)

theorem add (hf : Sleeve r w f) (hg : Sleeve r w g) :
    Sleeve r w (fun X => f X + g X) :=
  ⟨hf.still.add hg.still, hf.lifts.add hg.lifts, fun x s => (hf.hol x s).add (hg.hol x s)⟩

theorem neg (hf : Sleeve r w f) : Sleeve r w (fun X => -f X) :=
  hf.post (.neg .id) (.neg .id)

theorem sub (hf : Sleeve r w f) (hg : Sleeve r w g) :
    Sleeve r w (fun X => f X - g X) :=
  ⟨hf.still.sub hg.still, hf.lifts.sub hg.lifts, fun x s => (hf.hol x s).sub (hg.hol x s)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : K4 → ι → A}
    (h : ∀ i ∈ s, Sleeve r w (fun X => f X i)) :
    Sleeve r w (fun X => ∑ i ∈ s, f X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem D [ArcTheory] [TransferTheory] [FilterTheory]
    (hf : Sleeve r w f) (i : Fin 4) : Sleeve r w (Cal.D i f) :=
  ⟨hf.still.D i, (hf.reg.D i).lifts, fun x s =>
    hol_slice_of_box
      ((hf.hol_box (section4 x s) 0 0).hol_difZ_const (WideZ.box ..) _)⟩

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem smul [AddCommGroup B] [Module K B] [Prices B] [Cart B]
    [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    [Module A B] [IsScalarTower K A B] [SMulCommClass K A B]
    {g : K4 → B} (hf : Sleeve r w f) (hg : Sleeve r w g) :
    Sleeve r w (fun X => f X • g X) :=
  ⟨hf.still.smul hg.still, (hf.reg.smul hg.reg).lifts,
   fun x s => (hf.hol x s).smul' (hg.hol x s)⟩

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem mul (hf : Sleeve r w f) (hg : Sleeve r w g) :
    Sleeve r w (fun X => f X * g X) :=
  hf.smul hg

theorem pow (hf : Sleeve r w f) (n : ℕ) : Sleeve r w (fun X => f X ^ n) :=
  ⟨hf.still.post _, (hf.reg.pow n).lifts, fun x s => (hf.hol x s).pow n⟩

theorem matMul {m n l : Type} [Fintype n]
    {f : K4 → Matrix m n A} {g : K4 → Matrix n l A}
    (hf : Sleeve r w f) (hg : Sleeve r w g) :
    Sleeve r w (fun X => f X * g X) :=
  matrix (fun i j => sum (fun k _ => (hf.entry i k).mul (hg.entry k j)))

end

section
variable [CommRing A] [Module K A] [Prices A] [Cart A]
         [IsScalarTower K A A] [SMulCommClass K A A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem prod {ι : Type*} {s : Finset ι} {f : K4 → ι → A}
    (hf : ∀ i ∈ s, Sleeve r w (fun x => f x i)) :
    Sleeve r w (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self ..)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : Type} [Fintype n] [DecidableEq n]
         {f : K4 → Matrix n n A}

theorem det (hf : Sleeve r w f) : Sleeve r w (fun x => (f x).det) := by
  simp only [Matrix.det_apply']
  exact sum (fun _ _ => mul (.const _) (prod (fun _ _ => hf.entry _ _)))

theorem adjugate (hf : Sleeve r w f) : Sleeve r w (fun x => (f x).adjugate) := by
  refine matrix (fun i j => ?_)
  simp only [Matrix.adjugate_apply]
  refine det (matrix (fun a b => ?_))
  by_cases h : a = j
  · simp only [h, Matrix.updateRow_self]
    exact .const _
  simp only [Matrix.updateRow_ne h]
  exact hf.entry _ _

end

section
variable {p : ℝ} [ArcTheory]
         [Field A] [Module K A] [Prices A] [Cart A]
         [IsScalarTower K A A] [SMulCommClass K A A] [PriceOne A] [PriceMul A] [PriceInv A]
         [Inv S] [RepsInv A S]

theorem inv (hf : Sleeve r w f) (hp : ∀ x, ExactPrice p (f x)) :
    Sleeve r w (fun x => (f x)⁻¹) :=
  ⟨hf.still.post _, hf.lifts.inv (fun x _ => (hp x).low.ne_zero),
    fun x s => (hf.hol x s).inv fun _ _ => hp _⟩

variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem div (hf : Sleeve r w f) (hg : Sleeve r w g) (hp : ∀ x, ExactPrice p (g x)) :
    Sleeve r w (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hp)

theorem inv_matrix {n : Type} [Fintype n] [DecidableEq n]
    {f : K4 → Matrix n n A} (hf : Sleeve r w f) (hp : ∀ x, ExactPrice p (f x).det) :
    Sleeve r w (fun x => (f x)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hf.det.inv hp).smul hf.adjugate

end

theorem ofK {f : K4 → K} (hf : Sleeve r w f) :
    Sleeve r w (fun X => (f X : KC)) :=
  hf.linear (Algebra.linearMap K KC)

open scoped ComplexConjugate in
theorem conjKC {f : K4 → KC} (hf : Sleeve r w f) :
    Sleeve r w (fun X => conj (f X)) :=
  hf.linear (starLinearEquiv K (A := KC)).toLinearMap

theorem sqrt [ElemTheory] {f : K4 → K} {p} (hf : Sleeve r w f)
    (hp : ∀ X, ExactPrice p (f X)) :
    Sleeve r w (fun X => (f X).sqrt) :=
  ⟨hf.still.post _, hf.lifts.sqrt, fun x s _ h hz =>
    (hf.hol x s h hz).sqrt (hp _).low (fun _ _ => (hp _).price.sub (hp _).price)⟩

end Sleeve

/-! ## Taylor stripes -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A]

/-- Coefficient of a normal power on the zero section. -/
@[expose] def stripe (f : K4 → A) (n : ℕ) (s : K) : A :=
  coeffZ (fun x => f (section4 x s)) n

variable {f : K4 → A}

theorem Still.stripe_period (hf : Still f) (n : ℕ) (s k : K) (hk : IntK k) :
    stripe f n (s + k * (2 * K.pi)) = stripe f n s := by
  have e (x) : section4 x (s + k * (2 * K.pi)) = section4 x s + shift4 0 0 k := by
    rw [mul_comm k]
    ext i; fin_cases i <;> simp [section4, shift4]
  simp only [stripe, e, hf _ _ _ _ hk]

theorem stripe_eq [PriceGroup A] (f : K4 → A) (n : ℕ) (s : K) :
    stripe f n s = (n.factorial : K)⁻¹ • iterZ n f (section4 0 s) (fun _ => Pi.single 2 1) := by
  rw [stripe, coeffZ, iterZ_change (P := fun x => section4 x s)
    (w := fun _ => Pi.single 2 1)]
  intro i x t
  ext j; fin_cases j <;> simp [section4]

variable [Arcs A] [Cart A]
         {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
         [ArcTheory] [TransferTheory] [FilterTheory]

theorem Reg.stripe (hf : Reg f) (n : ℕ) : Reg (stripe f n) := by
  have h : Reg (fun X => iterZ n f X (fun _ => Pi.single 2 1)) := by
    induction n with
    | zero => simpa only [iterZ_zero]
    | succ n ih =>
      simp only [iterZ_succ]
      exact ih.D 2
  exact ((h.sec.fix_fst 0).const_smul _).cong (fun s => (stripe_eq ..).symm)

theorem Sleeve.stripe {r w} (hf : Sleeve r w f) (n : ℕ) :
    UniformZ w (stripe f n) := by
  refine ⟨(hf.reg.stripe n).lifts, fun s => ?_⟩
  have h : Sleeve r w (fun X => iterZ n f X (fun _ => Pi.single 2 1)) := by
    induction n with
    | zero => simpa only [iterZ_zero]
    | succ n ih =>
      simp only [iterZ_succ]
      exact ih.D 2
  rw [show J.stripe f n = _ from funext (stripe_eq f n)]
  exact Hol.smul (.const _) ((h.hol 0 s).comp (.pair (.const _) .id)
    (fun _ hz => ⟨mem_disc_self, hz⟩))

end

namespace Stripe
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
         [ArcTheory] {f : K → A} {r p : ℝ}

/-- Scaling of Taylor coefficients. -/
theorem scale (hf : HolAt f 0) (c : K) (n : ℕ) :
    coeffZ (fun t => f (t * c)) n = c^n • coeffZ f n := by
  obtain ⟨w,hf⟩ := hf
  have h (m : ℕ) : Hol (fun x => iterZ m f x (fun _ => 1)) (disc w 0) := by
    induction m with
    | zero => simpa only [iterZ_zero]
    | succ m ih =>
      simp only [iterZ_succ]
      exact ih.hol_difZ_const (.disc ..) _
  suffices s : ∀ x ∈ disc w 0, iterZ n f x (fun _ => c) = c^n • iterZ n f x (fun _ => 1) by
    simpa only [smul_eq_mul, zero_add, s 0 mem_disc_self, coeffZ,
      smul_comm ((n.factorial : K)⁻¹) (c^n)] using coeffZ_line f 0 c n
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [iterZ_succ, iterZ_succ, difZ_congr (Filter.eventually_of_mem
      (mem_nhdsZ.mpr ((WideZ.disc ..).near hx)) ih),
      ((h n).at_disc hx).difZ_const_smul, ((h n).at_disc hx).difZ_eq_smul c,
      smul_smul, ← pow_succ]

section
variable (hf : Hol f (disc r 0)) (hp : ∀ x ∈ disc r 0, Price p (f x))
include hf hp

omit [AddCommGroup A] [Module K A] [Cart A] [ArcTheory] in
private theorem scaled :
    Arc (fun t => f (t * mon r)) ∧ ∀ t ∈ delta, Price p (f (t * mon r)) := by
  constructor
  · simpa only [zero_add, smul_eq_mul] using hf.line (.mon _)
  · intro t ht
    simpa only [zero_add, smul_eq_mul] using hp _ (mapsTo_line_disc _ (.mon _) ht)

theorem price_coeff (n : ℕ) :
    Price (p-n*r) (coeffZ f n) := by
  obtain ⟨ha,ha'⟩ := scaled hf hp
  have h := ha.price_coeffZ ha' n
  rw [scale (hf.at_disc mem_disc_self)] at h
  rw [sub_eq_neg_add]
  simpa only [inv_smul_smul₀ (pow_ne_zero n (mon_pos r).ne')]
    using ((ExactPrice.mon r).pow n).low.inv.smul h

theorem taylor {q x} (h : r < q) (hx : Price q x) (n : ℕ) :
    Price (p+n*(q-r)) (f x - ∑ i ∈ Finset.range n, x^i • coeffZ f i) := by
  obtain ⟨ha,ha'⟩ := scaled hf hp
  have g := ha.price_sub_sum_range ha' (sub_pos.mpr h) (hx.div (ExactPrice.mon r).low) n
  simpa only [scale (hf.at_disc mem_disc_self), smul_smul, ← mul_pow,
    div_mul_cancel₀ _ (mon_pos r).ne'] using g

end

end Stripe

/-! ## Jets of tensor fields -/

open Filter
open scoped ComplexConjugate

section
variable {f g : MF} {l : Label} {r w : ℝ}

/-- Use a component calculus through jet entries. -/
theorem jet4_induction (P : (K4 → KC) → Prop)
    (h : ∀ i j, P (fun X => f X i j))
    (d : ∀ {u}, P u → ∀ i, P (Cal.D i u))
    (a) : P (fun X => jet4 f X a) := by
  cases a with
  | v i j => exact h i j
  | d k i j => exact d (h i j) k
  | dd k l i j => exact d (d (h i j) l) k

theorem Short.jet4 (h : Short f) : Short (jet4 f) :=
  .pi (jet4_induction Short h.entry (fun u => u.D))

theorem Still.jet4 (h : Still f) : Still (jet4 f) :=
  .pi (jet4_induction Still h.entry (fun u => u.D))

theorem jet4_zero : jet4 0 = 0 := by
  funext X a
  refine jet4_induction (fun u => ∀ X, u X = 0) (fun _ _ _ => rfl) ?_ a X
  intro u hu i Y
  rw [funext hu]
  exact difZ_const ..

theorem jet4_congr {X} (h : f =ᶠ[nhdsZ X] g) :
    jet4 f X = jet4 g X := by
  have hc (i j) : (fun Y => f Y i j) =ᶠ[nhdsZ X] fun Y => g Y i j :=
    h.mono fun Y e => congrArg (fun m => m i j) e
  funext a
  cases a with
  | v i j => have h := eq_of_eventuallyEq_nhdsZ (hc i j); exact h
  | d k i j => exact difZ_congr (hc i j) (Pi.single k 1)
  | dd k l i j =>
    change Cal.D k (Cal.D l _) X = Cal.D k (Cal.D l _) X
    apply difZ_congr
    filter_upwards [eventually_eventually_nhdsZ (hc i j)] with y hy
    exact difZ_congr hy _

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Reg.jet4 (h : Reg f) : Reg (jet4 f) :=
  .pi (jet4_induction Reg h.entry (fun u => u.D))

theorem Flo.jet4 (h : Flo l f) (hf : Reg f) : Flo l (jet4 f) :=
  .pi (fun a => (jet4_induction (fun u => Reg u ∧ Flo l u)
    (fun i j => ⟨hf.entry i j, h.entry i j⟩)
    (fun hu k => ⟨hu.1.D k, hu.2.D hu.1.holAt k⟩) a).2)

theorem Sleeve.jet4 (h : Sleeve r w f) : Sleeve r w (jet4 f) :=
  .pi (jet4_induction (Sleeve r w) h.entry (fun u => u.D))

theorem Profile.jet4 (h : Profile l f) : Profile l (jet4 f) :=
  .pi (jet4_induction (Profile l) h.entry (fun u => u.D))

end

section

variable [ArcTheory] {X : K4} {f g : MF}

omit [ArcTheory] in
private theorem holAt_entry (hf : HolAt f X) (i j) :
    HolAt (fun Y => f Y i j) X :=
  (HolAt.apply (F := fun Y i j => f Y i j) hf i).apply j

private theorem DD_add {u v : K4 → KC} (hu : HolAt u X) (hv : HolAt v X) (k l) :
    Cal.D k (Cal.D l (u+v)) X = Cal.D k (Cal.D l u) X + Cal.D k (Cal.D l v) X := by
  refine Eq.trans ?_ ((hu.holAt_difZ_const _).difZ_add (hv.holAt_difZ_const _) _)
  apply difZ_congr
  filter_upwards [hu.eventually,hv.eventually] with y hy hy'
  exact hy.difZ_add hy' _

private theorem DD_linear {u : K4 → KC} (hu : HolAt u X) (L : KC →ₗ[K] KC) (k l) :
    Cal.D k (Cal.D l (fun Y => L (u Y))) X = L (Cal.D k (Cal.D l u) X) := by
  refine Eq.trans ?_ ((hu.holAt_difZ_const _).difZ_linear L _)
  apply difZ_congr
  filter_upwards [hu.eventually] with y hy
  exact hy.difZ_linear L _

theorem jet4_add (hf : HolAt f X) (hg : HolAt g X) :
    jet4 (f+g) X = jet4 f X + jet4 g X := by
  funext a
  cases a with
  | v => rfl
  | d k i j => exact (holAt_entry hf i j).difZ_add (holAt_entry hg i j) (Pi.single k 1)
  | dd k l i j => exact DD_add (holAt_entry hf i j) (holAt_entry hg i j) k l

theorem jet4_map (hf : HolAt f X) (L : KC →ₗ[K] KC) (a) :
    jet4 (fun Y => (f Y).map L) X a = L (jet4 f X a) := by
  cases a with
  | v => rfl
  | d k i j => exact (holAt_entry hf i j).difZ_linear L (Pi.single k 1)
  | dd k l i j => exact DD_linear (holAt_entry hf i j) L k l

theorem jet4_smul (hf : HolAt f X) (c : KC) : jet4 (c • f) X = c • jet4 f X := by
  let L : KC →ₗ[K] KC := c • LinearMap.id
  have Lapply (x) : L x = c • x := LinearMap.smul_apply ..
  have e : c • f = fun Y => (f Y).map L := by
    ext Y i j : 2
    simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.map_apply, Lapply]
  funext a
  rw [e, jet4_map hf, Lapply, Pi.smul_apply]

theorem jet4_bar (hf : HolAt f X) (a) : jet4 (bar f) X a = conj (jet4 f X a) :=
  jet4_map hf (starLinearEquiv K).toLinearMap a

theorem jet4_neg (hf : HolAt f X) : jet4 (-f) X = -jet4 f X :=
  funext (jet4_map hf (-LinearMap.id))

theorem jet4_sub (hf : HolAt f X) (hg : HolAt g X) :
    jet4 (f-g) X = jet4 f X - jet4 g X := by
  rw [sub_eq_add_neg, jet4_add hf (g := -g) hg.neg, jet4_neg hg, sub_eq_add_neg]

end

section
variable [ArcTheory]

theorem price_partial_disc {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A]
    {f : K4 → A} {X Y : K4} {p w : ℝ} (hf : Hol f (disc w X))
    (hp : ∀ Z ∈ disc w X, Price p (f Z)) (hy : Y ∈ disc w X) (i) :
    Price (p-w) (Cal.D i f Y) := by
  have h : Price 0 (Pi.single i 1 : K4) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have e := hf.price_difZ_disc hp hy h
  rw [add_zero] at e
  exact e

theorem price_jet4 {f : MF} {X : K4} {p w : ℝ} (hw : 0 ≤ w)
    (hf : Hol f (disc w X)) (hp : ∀ Z ∈ disc w X, Price p (f Z)) :
    Price (p-2*w) (jet4 f X) := by
  have hg (i j) : Hol (fun Y => f Y i j) (disc w X) :=
    (Hol.apply (F := fun Y i j => f Y i j) hf i).apply j
  have h (i j Y) (hy : Y ∈ disc w X) (k) :=
    price_partial_disc (hg i j) (fun Z hz => (hp Z hz).entry i j) hy k
  intro a
  cases a with
  | v i j => exact ((hp _ mem_disc_self).entry i j).mono (by linarith only [hw])
  | d k i j => exact (h i j _ mem_disc_self k).mono (by linarith only [hw])
  | dd k l i j =>
    rw [two_mul, ← sub_sub]
    exact price_partial_disc ((hg i j).hol_difZ_const (.disc ..) _)
      (fun Y hy => h i j Y hy l) mem_disc_self k

end

/-! ## Operator coefficients -/

namespace Invoice.Coeff

variable {f : Base KC → KC} {d n : ℕ}

theorem lifts (hf : Coeff d n f) : Lifts f := by
  induction hf with
  | atom a => exact .apply .id a
  | zero | one | half => exact .const _
  | mono _ _ i => exact i
  | neg _ i => exact i.neg
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem hol (hf : Coeff d n f) : Hol f univ := by
  induction hf with
  | atom a => exact .apply .id a
  | zero | one | half => exact .const _
  | mono _ _ i => exact i
  | neg _ i => exact i.neg
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem sleeve (hf : Coeff d n f) {g : K4 → Base KC} {r w} (hg : Sleeve r w g) :
    Sleeve r w (fun X => f (g X)) :=
  hg.post hf.lifts hf.hol

end Invoice.Coeff

namespace Rest

theorem Valid.coat {G : Rest} (h : G.Valid) {w} (hw : UniformZ w G.g) :
    G.Coat w w :=
  ⟨h,.of_uniform h.still hw⟩

theorem Coat.mono {G : Rest} {r w r' w'} (h : G.Coat r w)
    (hr : r ≤ r') (hw : w ≤ w') :
    G.Coat r' w' :=
  ⟨h.toValid,h.sleeve.mono hr hw⟩

end Rest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
