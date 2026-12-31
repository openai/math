module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Calculus on rays and Hamiltonian identities

More calculus tools for the ray estimates in ADS (`tprivate`). We group
common lifting and width hypotheses on a padded extent under `Reg`.
We also collect some analytic and algebraic tools associated with
the ray coordinates.

In the second part we prove exact duality for such coordinates: see
`Ruling.dual`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

section
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

open Set ZoomCalc.BigZ
open ZoomCalc.Cart (size_nonneg size_zero)

variable {X A B R S T : Type} {w p : ℝ}

/-! ## Regions with margin -/

/-- A region containing its microscopic padding. -/
def Pad [Sub X] [Prices X] (w : ℝ) (U : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ U → disc w x ⊆ U

/-- Largest padded region inside. -/
def core [Sub X] [Prices X] (w : ℝ) (U : Set X) : Set X :=
  {x | disc w x ⊆ U}

section

variable [Sub X] [Prices X] {U : Set X}

theorem Pad.univ : Pad w (Set.univ : Set X) :=
  fun _ _ _ _ => trivial

theorem Pad.near (h : Pad w U) {x} (hx : x ∈ U) : NearZ x U :=
  ⟨_, h hx⟩

theorem Pad.prod [Sub A] [Prices A] {V : Set A} (hx : Pad w U) (ha : Pad w V) :
    Pad w (U ×ˢ V) :=
  fun _ hz _ hy => ⟨hx hz.1 (mem_disc.mp hy).fst, ha hz.2 (mem_disc.mp hy).snd⟩

end

section

variable [AddCommGroup X] [Prices X] [PriceGroup X] {U : Set X}

theorem core_pad : Pad w (core w U) :=
  fun _ hx _ hy => (disc_subset hy).trans hx

theorem core_subset : core w U ⊆ U :=
  fun _ hx => hx mem_disc_self

end

/-! ## Regularity -/

variable [Zoom]

/-- Functions lifting and having local width `w` everywhere on a
region with margin. -/
structure Reg [AddCommGroup X] [Prices X] [Arcs X] [Reps X R] [Arcs A] [Reps A S]
    (w : ℝ) (U : Set X) (f : X → A) : Prop where
  pad : Pad w U
  lifts : LiftsOn f U
  hol {x} : x ∈ U → Hol f (disc w x)

namespace Reg

variable [AddCommGroup X] [Prices X] [Arcs X] [Reps X R]
variable [Arcs A] [Reps A S] [Arcs B] [Reps B T]
variable {U : Set X} {x : X} {f g : X → A}

theorem atZ (hf : Reg w U f) (hx : x ∈ U) : HolAt f x :=
  ⟨_, hf.hol hx⟩

theorem mono (hf : Reg w U f) {U'} (h : U' ⊆ U) (hp : Pad w U') : Reg w U' f :=
  ⟨hp, hf.lifts.mono h, fun hx => hf.hol (h hx)⟩

theorem congr (hf : Reg w U f) (e : EqOn f g U) : Reg w U g :=
  ⟨hf.pad, hf.lifts.congr e, fun hx => (hf.hol hx).congr (e.mono (hf.pad hx))⟩

theorem comp [AddCommGroup A] [Prices A] {V : Set A} {g : A → B} (hg : Reg w V g)
    (hp : Pad w U) (hl : LiftsOn f U) (hs : ∀ x ∈ U, Stable w x f)
    (hm : MapsTo f U V) : Reg w U (fun x => g (f x)) :=
  ⟨hp, hg.lifts.comp hl hm, fun hx => (hg.hol (hm hx)).comp (hs _ hx).hol (hs _ hx).maps⟩

theorem id (hp : Pad w U) : Reg w U (fun x => x) :=
  ⟨hp, .id, fun _ => .id⟩

theorem const (hp : Pad w U) (a : A) : Reg w U (fun _ => a) :=
  ⟨hp, .const _, fun _ => .const _⟩

theorem fst {f : X → A × B} (h : Reg w U f) :
    Reg w U (fun x => (f x).1) :=
  ⟨h.pad, h.lifts.fst, fun hx => (h.hol hx).fst⟩

theorem snd {f : X → A × B} (h : Reg w U f) :
    Reg w U (fun x => (f x).2) :=
  ⟨h.pad, h.lifts.snd, fun hx => (h.hol hx).snd⟩

theorem pair {g : X → B} (hf : Reg w U f) (hg : Reg w U g) :
    Reg w U (fun x => (f x, g x)) :=
  ⟨hf.pad, hf.lifts.pair hg.lifts, fun hx => (hf.hol hx).pair (hg.hol hx)⟩

theorem apply {ι : Type} {f : X → ι → A} (h : Reg w U f) (i : ι) :
    Reg w U (fun x => f x i) :=
  ⟨h.pad, h.lifts.apply i, fun hx => (h.hol hx).apply i⟩

theorem pi {ι : Type} [Nonempty ι] {f : X → ι → A}
    (h : ∀ i, Reg w U (fun x => f x i)) : Reg w U f :=
  ⟨(h (Classical.arbitrary _)).pad, .pi (fun i => (h i).lifts),
    fun hx => hol_pi_iff.mpr (fun i => (h i).hol hx)⟩

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
  [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem add (hf : Reg w U f) (hg : Reg w U g) :
    Reg w U (fun x => f x + g x) :=
  ⟨hf.pad, hf.lifts.add hg.lifts, fun hx => (hf.hol hx).add (hg.hol hx)⟩

theorem neg (hf : Reg w U f) : Reg w U (fun x => -f x) :=
  ⟨hf.pad, hf.lifts.neg, fun hx => (hf.hol hx).neg⟩

theorem sub (hf : Reg w U f) (hg : Reg w U g) :
    Reg w U (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

variable {c d : X → K}

theorem smul (hc : Reg w U c) (hf : Reg w U f) :
    Reg w U (fun x => c x • f x) :=
  ⟨hf.pad, hc.lifts.smul hf.lifts, fun hx => (hc.hol hx).smul (hf.hol hx)⟩

theorem mul (hc : Reg w U c) (hd : Reg w U d) :
    Reg w U (fun x => c x * d x) :=
  hc.smul hd

theorem divConst (hc : Reg w U c) (k : K) :
    Reg w U (fun x => c x / k) := by
  simp only [div_eq_mul_inv]; exact hc.mul (.const hc.pad _)

variable {m n : Type} [Fintype n] {u v : X → n → K}

theorem dot (hu : Reg w U u) (hv : Reg w U v) :
    Reg w U (fun x => u x ⬝ᵥ v x) :=
  ⟨hu.pad, LiftsOn.sum (fun i _ => (hu.lifts.apply i).mul (hv.lifts.apply i)),
    fun hx => (hu.hol hx).dotZ (hv.hol hx)⟩

theorem mulVec {M : X → Matrix m n K} (hM : Reg w U M) (hu : Reg w U u) :
    Reg w U (fun x => M x *ᵥ u x) :=
  ⟨hu.pad, hM.lifts.mulVec hu.lifts, fun hx => (hM.hol hx).mulVecZ (hu.hol hx)⟩

variable [ArcTheory]

theorem matInv [DecidableEq n] {M : X → Matrix n n K} (hM : Reg w U M)
    (h : ∀ x ∈ U, ExactPrice p (M x).det) : Reg w U (fun x => (M x)⁻¹) :=
  ⟨hM.pad, ⟨fun a => (hM.lifts.model a)⁻¹,
    fun _ hx _ hr => (hM.lifts.models hx hr).inv_mat (h _ hx).ne_zero⟩,
    fun hx => (hM.hol hx).matrix_invZ (fun _ hy => h _ (hM.pad hx hy))⟩

variable [Module K X] [Cart X] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  [TransferTheory] [FilterTheory]

omit [ArcTheory] in
theorem tangent_lifts (hf : Reg w U f) :
    LiftsOn (fun z => difZ f z.1 z.2) (U ×ˢ univ) :=
  hf.lifts.difZ_local (fun _ hx => ⟨hf.pad hx, hf.hol hx⟩)

theorem dif {v : X → X} (hf : Reg w U f) (hv : Reg w U v) :
    Reg w U (fun x => difZ f x (v x)) :=
  ⟨hf.pad,
    hf.tangent_lifts.comp (f := fun x => (x,v x)) (LiftsOn.id.pair hv.lifts)
      (fun _ hx => ⟨hx, trivial⟩),
    fun hx => ((hf.hol hx).hol_difZ (.disc ..)).comp (f := fun x => (x,v x))
      (.pair .id (hv.hol hx)) (fun _ hy => ⟨hy, trivial⟩)⟩

variable {V : Set (Space K)}

theorem partialReg {f : Space K → A} (hf : Reg w V f) (i : Fin 4) :
    Reg w V (pd i f) :=
  hf.dif (.const hf.pad _)

theorem gradReg {f : Space K → K} (hf : Reg w V f) :
    Reg w V (grad f) :=
  .pi (fun i => hf.partialReg i)

end Reg

/-! ### On products -/

section

variable [AddCommGroup X] [Prices X] [Arcs X] [Reps X R]
variable [AddCommGroup A] [Prices A] [Arcs A] [Reps A S]
variable [Arcs B] [Reps B T] {U : Set X} {V : Set A}
variable {f : X × A → B}

theorem Reg.left [Module K A] [Cart A]
    (hf : Reg w (U ×ˢ V) f) {a} (hp : Pad w U) (ha : a ∈ V) :
    Reg w U (fun x => f (x,a)) :=
  hf.comp hp (.pair .id (.const _)) (fun _ _ => .pair .id (.const _))
    (fun _ hx => ⟨hx, ha⟩)

theorem Reg.right [Module K X] [Cart X]
    (hf : Reg w (U ×ˢ V) f) {x} (hx : x ∈ U) (hp : Pad w V) :
    Reg w V (fun a => f (x,a)) :=
  hf.comp hp (.pair (.const _) .id) (fun _ _ => .pair (.const _) .id)
    (fun _ ha => ⟨hx, ha⟩)

end

section

variable [AddCommGroup X] [Module K X] [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Prices B] [Module K B] [Arcs B] [Cart B]

theorem dif_left (f : X × A → B) (x a v) :
    difZ (fun y => f (y,a)) x v = difZ f (x,a) (v,0) := by
  apply difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  exact congrArg f (Prod.ext rfl (by simp))

theorem dif_right (f : X × A → B) (x a v) :
    difZ (fun b => f (x,b)) a v = difZ f (x,a) (0,v) := by
  apply difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  exact congrArg f (Prod.ext (by simp) rfl)

variable [Prices X] [Arcs X] [Cart X] [Prices A] [Arcs A] [Cart A] [ArcTheory]

theorem dif_split {f : X × A → B} {x a} (hf : HolAt f (x,a)) (u v) :
    difZ f (x,a) (u,v) =
      difZ (fun y => f (y,a)) x u + difZ (fun b => f (x,b)) a v := by
  rw [dif_left, dif_right, ← hf.difZ_dir_add]
  simp

variable [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]
  [TransferTheory] [FilterTheory]

theorem Reg.partialRight {f : X × Space K → B} {U} (hf : Reg w U f) (i) :
    Reg w U (fun z => pd i (fun a => f (z.1,a)) z.2) :=
  (hf.dif (.const hf.pad (0,Pi.single i 1))).congr (fun _ _ => (dif_right ..).symm)

end

/-! ## Ordinary mean value estimates -/

theorem core_convex [AddCommGroup X] [Module K X] [Prices X]
    {U : Set X} (h : Convex K U) : Convex K (core w U) := by
  intro x hx y hy a b ha hb hab z hz
  let d := z - (a • x + b • y)
  have hd : High w d := hz
  have hm u : d + u ∈ disc w u := by
    rw [mem_disc, add_sub_cancel_right]; exact hd
  have := h (hx (hm x)) (hy (hm y)) ha hb hab
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, sub_add_cancel] at this
  exact this

variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

section

variable [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [IntegrationTheory] [GenericTheory]

private theorem mvt {f g : K → A} {L : K}
    (hl : LiftsOn f (Icc 0 1))
    (hd : ∀ t ∈ Icc 0 1, HasDifZ f t 1 (g t))
    (hp : ∀ t ∈ Icc 0 1, size (g t) ≤ L) :
    size (f 1 - f 0) ≤ L := by
  refine Cart.size_le_iff.mpr ⟨(size_nonneg _).trans (hp 0 ⟨le_rfl,zero_le_one⟩), fun i => ?_⟩
  obtain ⟨t,ht,he⟩ := mean_valueZ (f' := fun t => Cart.coord (g t) i)
    zero_lt_one (hl.coord.apply i)
    (fun t ht =>
      ((hd t (Ioo_subset_Icc_self ht)).linear Cart.coord.toLinearMap).apply i)
  rw [map_sub, Pi.sub_apply, he, sub_zero, mul_one]
  exact (Cart.abs_coord_le_size _ _).trans (hp _ (Ioo_subset_Icc_self ht))

variable [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R] [ArcTheory]

/-- Bound a difference in terms of a directional derivative bound. -/
theorem mvt_size {f : X → A} {U x y} {L : K}
    (hl : LiftsOn f U) (hh : ∀ z ∈ U, HolAt f z)
    (hm : ∀ t ∈ Icc (0 : K) 1, y + t • (x - y) ∈ U)
    (hd : ∀ z ∈ U, size (difZ f z (x-y)) ≤ L) :
    size (f x - f y) ≤ L := by
  have line (t : K) : HasDifZ (fun s : K => y + s • (x - y)) t 1 (x - y) := by
    simpa only [one_smul, smul_zero, add_zero, zero_add] using
      (HasDifZ.const y).add ((HasDifZ.id (x := t) (v := 1)).smul (.const (x-y)))
  have := mvt (g := fun t => difZ f (y + t • (x-y)) (x-y))
    (hl.comp ((LiftsOn.const y).add (LiftsOn.id.smul (.const (x-y)))) (fun t => hm t))
    (fun t ht => (line t).comp (hh _ (hm t ht)))
    (fun t ht => hd _ (hm t ht))
  simpa only [one_smul, zero_smul, add_zero, add_sub_cancel] using this

end

/-- Converse move: from secant to tangent. -/
theorem tangent_size [GenericTheory] {f : X → A} {x v b} {L : K}
    (hd : HasDifZ f x v b)
    (hl : ∀ y ∈ disc w x, size (f y - f x) ≤ L * size (y-x)) :
    size b ≤ L * size v := by
  by_contra! h
  have hpos := sub_pos.mpr h
  obtain ⟨p,hp⟩ := exists_exact hpos.ne'
  obtain ⟨q,hq⟩ := exists_price v
  obtain ⟨r,hr⟩ := hd (p+1)
  obtain ⟨s, hs⟩ := exists_gt (max r (w-q))
  obtain ⟨hsr,hsw⟩ := max_lt_iff.mp hs
  let t := mon s
  have ht : 0 < t := mon_pos _
  let a := t⁻¹ • (f (x + t • v) - f x)
  have ha : High p (a-b) :=
    (hr t ((Price.mon s).mono hsr.le) ht.ne').high (lt_add_one p)
  have hz : size (a-b) < size b - L * size v :=
    (le_abs_self _).trans_lt (((Cart.high_size.mpr ha).abs_lt hp.low).trans_eq
      (abs_of_pos hpos))
  have hb : size a ≤ L * size v := by
    have hm : x + t • v ∈ disc w x := by
      rw [mem_disc, add_sub_cancel_left]
      exact ((Price.mon s).smul hq).high (sub_lt_iff_lt_add.mp hsw)
    have := hl _ hm
    rw [add_sub_cancel_left, Cart.size_smul, abs_of_pos ht, mul_left_comm] at this
    rw [Cart.size_smul, abs_inv, abs_of_pos ht]
    exact (inv_mul_le_iff₀ ht).mpr this
  rw [size_sub_rev] at hz
  karith [size_sub_size_le b a, hb, hz]

/-! ## Four-input partials -/

section

variable {f g : Space K → A} {x : Space K}

theorem price_axis (i : Fin 4) : Price 0 (Pi.single i 1 : Space K) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem size_axis [GenericTheory] (i : Fin 4) :
    size (Pi.single i 1 : Space K) = 1 := by
  rw [size_single, Cart.size_k, abs_one]

variable [ArcTheory]

theorem has_pd (hf : HolAt f x) (i) : HasDifZ f x (Pi.single i 1) (pd i f x) :=
  hf.hasDifZ _

theorem holAt_pd (hf : HolAt f x) (i) : HolAt (pd i f) x :=
  hf.holAt_difZ_const _

theorem pd_comm (hf : HolAt f x) (i j) :
    pd i (pd j f) x = pd j (pd i f) x :=
  hf.difZ_comm ..

theorem dif_pd (hf : HolAt f x) (v) :
    difZ f x v = ∑ i, v i • pd i f x := by
  have h : (∑ i, v i • (Pi.single i 1 : Space K)) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  exact (congrArg _ h.symm).trans ((hf.difZ_dir_sum ..).trans
    (Finset.sum_congr rfl fun _ _ => hf.difZ_dir_smul ..))

theorem dif_price (hf : HolAt f x) {p q : ℝ} {v} (hv : Price p v)
    (hd : ∀ i, Price q (pd i f x)) :
    Price (p+q) (difZ f x v) := by
  rw [dif_pd hf]
  exact Price.sum fun i _ => (hv.apply i).smul (hd i)

theorem stable_pd (hh : Hol f (disc w x))
    (h : ∀ z ∈ disc w x, ∀ i, Price 0 (pd i f z)) :
    Stable w x f :=
  Stable.of_deriv hh fun z hz v hv => by
    simpa only [zero_add] using dif_price (hh.at_disc hz) hv (h z hz)

variable [GenericTheory] {L : K}

theorem dif_size (hf : HolAt f x) (v) (hd : ∀ i, size (pd i f x) ≤ L) :
    size (difZ f x v) ≤ (4 * L) * size v := by
  rw [dif_pd hf, mul_assoc, mul_comm L]
  have h i : size (v i • pd i f x) ≤ size v * L :=
    (Cart.size_smul ..).trans_le (mul_le_mul (abs_apply_le_size ..) (hd i)
      (size_nonneg _) (size_nonneg _))
  simpa using size_sum_le_of_le (s := Finset.univ) (fun i _ => h i)

/-- A convenient C¹ comparison. -/
theorem pd_sub_size (hf : HolAt f x) (hg : HolAt g x)
    (h : ∀ y ∈ disc w x, size ((f y-g y) - (f x-g x)) ≤ L * size (y-x)) (i) :
    size (pd i f x - pd i g x) ≤ L := by
  simpa only [size_axis, mul_one] using tangent_size ((has_pd hf i).sub (has_pd hg i)) h

variable [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S] [IntegrationTheory]

theorem Reg.lip {U} (hf : Reg w U f) (hc : Convex K U) {y} (hx : x ∈ U) (hy : y ∈ U)
    (hd : ∀ z ∈ U, ∀ i, size (pd i f z) ≤ L) :
    size (f x - f y) ≤ (4 * L) * size (x-y) :=
  mvt_size hf.lifts (fun _ => hf.atZ) (fun _ => hc.add_smul_sub_mem hy hx)
    (fun z hz => dif_size (hf.atZ hz) _ (hd z hz))

end

/-! ## Two-point differencing -/

/-- A difference budget as in `Pair`, but without charging for values. -/
structure Gap (g : Grade) (δ : K) (i : ℤ) (x y : A) : Prop where
  diff : size (x-y) ≤ δ * g.pow i

variable {g : Grade} {δ : K} {i j k : ℤ}

section

variable {x y u v : A}

theorem Pair.toGap (h : Pair g δ i x y) : Gap g δ i x y := ⟨h.diff⟩

theorem Gap.pair (h : Gap g δ i x y) (hx : Bound g i x) (hy : Bound g i y) :
    Pair g δ i x y := ⟨hx,hy,h.diff⟩

/-- To prove Lipschitz control it suffices to prove a gap implication. -/
theorem lip_from_gap {a b : X} (h : ∀ δ, Gap g δ i x y → Gap g δ j a b) :
    size (a-b) ≤ g.pow (j-i) * size (x-y) := by
  rw [sub_eq_add_neg j, ← g.mul, ← g.inv, mul_assoc, mul_comm]
  exact (h _ ⟨by rw [mul_comm _ (g.pow i), mul_inv_cancel_left₀ (g.pp i).ne']⟩).diff

namespace Gap

variable [GenericTheory]

theorem self (h : 0 ≤ δ) : Gap g δ i x x :=
  ⟨by rw [sub_self, size_zero]; exact mul_nonneg h (g.nn _)⟩

theorem nn (h : Gap g δ i x y) : 0 ≤ δ :=
  nonneg_of_mul_nonneg_left ((size_nonneg _).trans h.diff) (g.pp _)

theorem weaken (h : Gap g δ i x y) (e : j ≤ i) : Gap g δ j x y :=
  ⟨h.diff.trans (mul_le_mul_of_nonneg_left (g.mono e) h.nn)⟩

theorem neg (h : Gap g δ i x y) : Gap g δ i (-x) (-y) :=
  ⟨by rw [neg_sub_neg, size_sub_rev]; exact h.diff⟩

theorem add (hx : Gap g δ i x y) (hu : Gap g δ i u v) :
    Gap g δ (i-1) (x+u) (y+v) := by
  constructor
  rw [add_sub_add_comm]
  refine (Cart.size_add_le ..).trans ((add_le_add hx.diff hu.diff).trans ?_)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (g.twice i) hx.nn

theorem minus (hx : Gap g δ i x y) (hu : Gap g δ j u v) :
    Gap g δ (min i j-1) (x-u) (y-v) := by
  rw [sub_eq_add_neg x, sub_eq_add_neg y]
  exact (hx.weaken (min_le_left ..)).add (hu.neg.weaken (min_le_right ..))

theorem prod {a b : X} (hx : Gap g δ i x y) (ha : Gap g δ i a b) :
    Gap g δ i (x,a) (y,b) :=
  ⟨size_prod_le hx.diff ha.diff⟩

theorem fst {a b : A × X} (h : Gap g δ i a b) : Gap g δ i a.1 b.1 :=
  ⟨(size_fst_le (a-b)).trans h.diff⟩

theorem snd {a b : A × X} (h : Gap g δ i a b) : Gap g δ i a.2 b.2 :=
  ⟨(size_snd_le (a-b)).trans h.diff⟩

variable {m : Type} [Finite m]

theorem apply {a b : m → A} (h : Gap g δ i a b) (l : m) : Gap g δ i (a l) (b l) :=
  ⟨(size_apply_le (a-b) _).trans h.diff⟩

theorem pi [Nonempty m] {a b : m → A} (h : ∀ l, Gap g δ i (a l) (b l)) :
    Gap g δ i a b :=
  ⟨size_pi_le_iff.mpr fun l => (h l).diff⟩

omit [GenericTheory] in
theorem lip {a b : X} (h : Gap g δ i x y)
    (hd : size (a-b) ≤ g.pow j * size (x-y)) :
    Gap g δ (i+j) a b := by
  refine ⟨hd.trans ((mul_le_mul_of_nonneg_left h.diff (g.nn _)).trans ?_)⟩
  rw [mul_left_comm, g.mul, add_comm j]

end Gap
end

section

variable [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [ArcTheory] [GenericTheory] [IntegrationTheory]
  {U : Set (Space K)} {f : Space K → A} {x y : Space K}

theorem Reg.lip_gap (hf : Reg w U f) (hc : Convex K U)
    (hx : x ∈ U) (hy : y ∈ U) (hg : Gap g δ i x y)
    (hd : ∀ z ∈ U, ∀ l, Bound g j (pd l f z)) :
    Gap g δ (i+(j-1)) (f x) (f y) :=
  hg.lip ((hf.lip hc hx hy (fun z hz l => (hd z hz l).val)).trans
    (mul_le_mul_of_nonneg_right (by karith [g.step j, g.nn j]) (size_nonneg _)))

theorem Reg.lip_pair (hf : Reg w U f) (hc : Convex K U)
    (hx : x ∈ U) (hy : y ∈ U) (hg : Gap g δ i x y)
    (hb : ∀ z ∈ U, Bound g k (f z))
    (hd : ∀ z ∈ U, ∀ l, Bound g j (pd l f z)) :
    Pair g δ (min k (i+(j-1))) (f x) (f y) :=
  ((hf.lip_gap hc hx hy hg hd).weaken (min_le_right ..)).pair
    ((hb x hx).weaken (min_le_left ..)) ((hb y hy).weaken (min_le_left ..))

end

/-! ## Jacobians, gradients and the flat metric -/

theorem jac_vec [ArcTheory] {f : Space K → Space K} {x} (hf : HolAt f x) (v) :
    jac f x *ᵥ v = difZ f x v := by
  rw [dif_pd hf]
  funext i
  simp only [Matrix.mulVec, dotProduct, jac, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem grad_dot [ArcTheory] {f : Space K → K} {x} (hf : HolAt f x) (v) :
    grad f x ⬝ᵥ v = difZ f x v := by
  rw [dif_pd hf, dotProduct_comm]
  rfl

theorem symmetric_hessian [ArcTheory] {f : Space K → K} {x} (hf : HolAt f x) :
    (jac (grad f) x).IsSymm := by
  have h : HolAt (grad f) x := by
    obtain ⟨p,hp⟩ := hf
    exact ⟨p, hol_pi_iff.mpr fun _ => hp.hol_difZ_const (.disc ..) _⟩
  have e (i j) : pd i (pd j f) x = pd i (grad f) x j :=
    ((has_pd h i).apply j).difZ
  exact Matrix.ext fun i j => (e i j).symm.trans ((pd_comm hf i j).trans (e j i))

theorem dot_vec {m : Type} [Fintype m] {M : Matrix m m K}
    (h : M.IsSymm) (v z) :
    v ⬝ᵥ (M *ᵥ z) = (M *ᵥ v) ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h]

theorem dif_component_of_symm [ArcTheory] {d : Space K → Space K} {x}
    (h : HolAt d x) (hs : (jac d x).IsSymm) (v i) :
    difZ d x v i = pd i d x ⬝ᵥ v := by
  rw [← jac_vec h]
  have e : jac d x i = pd i d x := funext fun j => hs.apply j i
  rw [← e]
  rfl

section

variable {n : Type} [DecidableEq n] [Fintype n] {M N : Matrix n n K}

/-- Both prices zero and an inverse identity imply no loss on
the determinant. -/
theorem det_exact (hM : Price 0 M) (hN : Price 0 N) (e : M * N = 1) :
    ExactPrice 0 M.det := by
  have hp := hM.detZ
  have hq := hN.detZ
  rw [mul_zero] at hp hq
  refine ⟨hp, fun hi => ExactPrice.one.low (show High 0 (1:K) from ?_)⟩
  have hh := hi.mul_price hq
  rwa [zero_add, ← Matrix.det_mul, e, Matrix.det_one] at hh

end

variable [GenericTheory]

theorem eta_size : size (keta 4) ≤ 1 := by
  refine size_matrixK_le zero_le_one fun i j => ?_
  rw [keta, Matrix.diagonal_apply]
  split
  · split <;> simp
  · simp

theorem eta_vec_size (x : Space K) :
    size (keta 4 *ᵥ x) = size x := by
  have h (y) : size (keta 4 *ᵥ y) ≤ size y := by
    refine size_vector_le (size_nonneg _) fun i => ?_
    rw [keta, Matrix.mulVec_diagonal]
    split <;> simpa using abs_apply_le_size y i
  refine le_antisymm (h x) ?_
  have := h (keta 4 *ᵥ x)
  rwa [Matrix.mulVec_mulVec, keta_mul_self, Matrix.one_mulVec] at this

/-- Loose inverse bounds near Minkowski. -/
structure Sound (M : Square K) : Prop where
  size_bound : size M ≤ 10
  inv_bound : size M⁻¹ ≤ 10
  det : ExactPrice 0 M.det

theorem Sound.price {M} (h : Sound M) : Price 0 M :=
  price_of_size (h.size_bound.trans (by karith))

omit [GenericTheory] in
theorem Sound.unit {M} (h : Sound M) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr h.det.ne_zero

theorem sound_of_near {M : Square K} (h : size (M - keta 4) ≤ 0.01) :
    Sound M := by
  have hs := (size_le_size_sub_add M (keta 4)).trans
    ((add_le_add h eta_size).trans (show _ ≤ (10 : K) by karith))
  have hr : size (1 - keta 4 * M) ≤ 0.1 := by
    rw [← keta_mul_self 4, ← mul_sub]
    apply (size_matMul_le_of_le eta_size ((size_sub_rev _ M).trans_le h)).trans
    rw [Fintype.card_fin, Nat.cast_ofNat]
    karith
  have ht : Fintype.card (Fin 4) * size (1 - keta 4 * M) ≤ 0.4 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    karith [hr]
  have hr' := ht.trans_lt (show _ < (1 : K) by karith)
  have hi := unit_of_approx_inverse hr'
  have hb : size M⁻¹ ≤ 10 := by
    apply (size_inv_le hr').trans
    rw [div_le_iff₀ (sub_pos.mpr hr')]
    karith [eta_size, ht]
  have hten : (10 : K) ≤ 10^20 := by karith
  exact ⟨hs,hb,det_exact (price_of_size (hs.trans hten))
    (price_of_size (hb.trans hten)) (Matrix.mul_nonsing_inv M hi)⟩

theorem Bound.eta (g : Grade) : Bound g 0 (keta 4) :=
  ⟨eta_size.trans_eq g.zero.symm⟩

omit [GenericTheory] in
theorem inv_perturb {M : Square K} (hm : Sound M) :
    M⁻¹ - keta 4 = -(M⁻¹ * (M - keta 4) * keta 4) := by
  rw [mul_sub, Matrix.nonsing_inv_mul _ hm.unit, sub_mul, one_mul, mul_assoc,
    keta_mul_self, mul_one, neg_sub]

theorem Pair.inv_perturb {M N : Square K}
    (h : Pair g δ i (M - keta 4) (N - keta 4))
    (hm : Sound M) (hn : Sound N) (hi : 0 ≤ i) :
    Pair g δ (i-6) (M⁻¹ - keta 4) (N⁻¹ - keta 4) := by
  have eta := (Bound.eta g).self h.nn
  have h1 := (h.weaken hi).add eta
  rw [sub_add_cancel, sub_add_cancel] at h1
  have h2 : Pair g δ (-2) M⁻¹ N⁻¹ :=
    h1.matInv hm.unit hn.unit hm.inv_bound hn.inv_bound
  rw [Bow.inv_perturb hm, Bow.inv_perturb hn]
  exact ((h2.matMul h).matMul eta).neg.weaken (by omega)

/-! ## Vector helpers -/

omit [Zoom] [GenericTheory] in
theorem four {P : Fin 4 → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i
  · exact p0
  · exact p1
  · exact p2
  · exact p3

section

variable {a b c d a' b' c' d' r : K}

theorem size_vec (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r) (hd : |d| ≤ r) :
    size ![a,b,c,d] ≤ r :=
  size_vector_le_iff.mpr (four ha hb hc hd)

theorem Pair.vec (ha : Pair g δ i a a') (hb : Pair g δ i b b')
    (hc : Pair g δ i c c') (hd : Pair g δ i d d') :
    Pair g δ i ![a,b,c,d] ![a',b',c',d'] :=
  .pi (four ha hb hc hd)

theorem Gap.vec (ha : Gap g δ i a a') (hb : Gap g δ i b b')
    (hc : Gap g δ i c c') (hd : Gap g δ i d d') :
    Gap g δ i ![a,b,c,d] ![a',b',c',d'] :=
  .pi (four ha hb hc hd)

end

omit [GenericTheory]
variable {Y : Type} {a b c d : Y → K} {x v : Y}

theorem lifts_vec [Reps Y R] {U : Set Y} (ha : LiftsOn a U) (hb : LiftsOn b U)
    (hc : LiftsOn c U) (hd : LiftsOn d U) :
    LiftsOn (fun t => ![a t, b t, c t, d t]) U :=
  .pi (four ha hb hc hd)

theorem has_vec [Add Y] [SMul K Y] {a' b' c' d'}
    (ha : HasDifZ a x v a') (hb : HasDifZ b x v b')
    (hc : HasDifZ c x v c') (hd : HasDifZ d x v d') :
    HasDifZ (fun t => ![a t, b t, c t, d t]) x v ![a',b',c',d'] :=
  hasDifZ_pi_iff.mpr (four ha hb hc hd)

variable [AddCommGroup Y] [Prices Y] [Arcs Y]

theorem Stable.vec (ha : Stable w x a) (hb : Stable w x b)
    (hc : Stable w x c) (hd : Stable w x d) :
    Stable w x (fun t => ![a t, b t, c t, d t]) :=
  .pi (four ha hb hc hd)

theorem Soft.vec (ha : Soft w x a) (hb : Soft w x b)
    (hc : Soft w x c) (hd : Soft w x d) :
    Soft w x (fun t => ![a t, b t, c t, d t]) :=
  .pi (four ha hb hc hd)

end

/-!
# Part II: exact Hamiltonian identities for private beams

For a regular metric in a zone of positions, this file gives
properties of the Hamiltonian and its vector field, and the exact
duality in ray coordinates assuming they follow the Hamiltonian flow.
The proof of duality uses propagation of zeros in an interval
with zero derivative (using liftability), first for the energy and
then for components of an optical covector in label coordinates.

This is for ADS `tprivate`. The crucial point is that propagation
is exact for the true metric; small error estimates in shooting
are by contrast used just for existence and geometry control.

-/

open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

open Set

/-- Phase space. -/
abbrev Phase := Space K × Space K

/-! ## Metric medium -/

/-- A regular metric medium at a given width. -/
structure Medium (w : ℝ) (U : Set (Space K)) (γ : Metric K) : Prop where
  reg : Reg w U γ
  sound {x} : x ∈ U → Sound (γ x)
  symm {x} : x ∈ U → (γ x).IsSymm

variable {w : ℝ} {U : Set (Space K)} {γ : Metric K}

/-- Energy in phase space. -/
def energy (γ : Metric K) (y : Phase) : K :=
  ham γ y.1 y.2

theorem energy_eq (γ : Metric K) (y : Phase) :
    y.2 ⬝ᵥ (field γ y).1 = 2 * energy γ y := by
  simp only [field, energy, ham, dotProduct_neg]
  karith

theorem has_div_const {X : Type} [Add X] [SMul K X] {f : X → K} {x v b}
    (hf : HasDifZ f x v b) (k : K) : HasDifZ (fun t => f t / k) x v (b / k) := by
  simpa only [div_eq_mul_inv, mul_zero, add_zero] using hf.mul (.const k⁻¹)

variable [ArcTheory]

namespace Medium
variable (h : Medium w U γ)
include h

theorem reg_inv : Reg w U (fun x => (γ x)⁻¹) :=
  h.reg.matInv (fun _ hx => (h.sound hx).det)

theorem reg_velocity : Reg w (U ×ˢ univ) (fun y => (field γ y).1) :=
  have hp : Pad w (U ×ˢ univ : Set Phase) := h.reg.pad.prod .univ
  have hi := h.reg_inv.comp hp (LiftsOn.id.fst) (fun _ _ => Stable.id.fst)
    (fun _ hy => hy.1)
  (hi.mulVec (Reg.id hp).snd).neg

theorem reg_energy : Reg w (U ×ˢ univ) (energy γ) :=
  (((Reg.id h.reg_velocity.pad).snd.dot h.reg_velocity).divConst 2).congr
    (fun _ _ => by simp only [energy_eq]; karith)

/-- Formula for momentum rates along rays. -/
theorem field_snd {y : Phase} (hy : y.1 ∈ U) (i) :
    (field γ y).2 i =
      -((field γ y).1 ⬝ᵥ (pd i γ y.1 *ᵥ (field γ y).1) / 2) := by
  have hi := (has_pd (h.reg.atZ hy) i).matrix_invZ (h.sound hy).det.ne_zero
  have ham' := (has_div_const
    ((HasDifZ.const y.2).dotZ (hi.mulVecZ (.const y.2))).neg 2).difZ
  simp only [zero_dotProduct, zero_add, Matrix.mulVec_zero, add_zero,
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, neg_neg] at ham'
  -- Move one inverse to act on the testing covector.
  rw [dot_vec (h.symm hy).inv] at ham'
  simp only [field, grad, pd, Pi.neg_apply, Matrix.mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg]
  exact congrArg Neg.neg ham'

omit [ArcTheory] in
private theorem dif_ham_momentum {y : Phase} (hy : y.1 ∈ U) (v) :
    difZ (ham γ y.1) y.2 v = (field γ y).1 ⬝ᵥ v := by
  have hi := HasDifZ.id (x := y.2) (v := v)
  have hp := (has_div_const (hi.dotZ ((HasDifZ.const (γ y.1)⁻¹).mulVecZ hi)).neg 2).difZ
  simp only [Matrix.zero_mulVec, zero_add] at hp
  rw [dotProduct_comm v, dot_vec (h.symm hy).inv y.2] at hp
  refine hp.trans ?_
  simp only [field, neg_dotProduct]
  karith

/-- The defining symplectic pairing. -/
theorem dif_energy {y : Phase} (hy : y.1 ∈ U) (v : Phase) :
    difZ (energy γ) y v = (field γ y).1 ⬝ᵥ v.2 - (field γ y).2 ⬝ᵥ v.1 := by
  have hz : HolAt (ham γ · y.2) y.1 :=
    (h.reg_energy.left h.reg.pad (mem_univ y.2)).atZ hy
  refine (dif_split (x := y.1) (a := y.2) (h.reg_energy.atZ ⟨hy,trivial⟩) v.1 v.2).trans ?_
  change difZ (ham γ · y.2) _ _ + difZ (ham γ y.1) _ _ = _
  rw [h.dif_ham_momentum hy, ← grad_dot hz]
  simp only [field, neg_dotProduct]
  karith

theorem reg_field [TransferTheory] [FilterTheory] :
    Reg w (U ×ˢ univ) (field γ) := by
  refine h.reg_velocity.pair (Reg.neg (Reg.pi (fun i => ?_)))
  exact (h.reg_energy.dif (.const h.reg_energy.pad (Pi.single i 1,0))).congr
    (fun _ _ => (dif_left ..).symm)

end Medium

/-! ## Rulings -/

section

omit [ArcTheory]

theorem setTime_self (a) : setTime a (a 3) = a :=
  funext (four rfl rfl rfl rfl)

theorem setTime_setTime (a s t) :
    setTime (setTime a s) t = setTime a t := rfl

theorem launch_setTime (a t) :
    launch (setTime a t) = launch a := rfl

theorem label_sub (a : Space K) :
    a - setTime a 0 = a 3 • (Pi.single 3 1 : Space K) := by
  rw [← Pi.single_smul, smul_eq_mul, mul_one]
  funext i
  rw [Pi.sub_apply, Pi.single_apply]
  revert i
  refine four (sub_self _) (sub_self _) (sub_self _) (sub_zero _)

/-- Agreement of partials from agreement near a point. -/
theorem pd_congr {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    {S : Set (Space K)} {a} (hn : NearZ a S)
    {f g : Space K → A} (e : EqOn f g S) (i) :
    pd i f a = pd i g a := by
  apply difZ_congr
  filter_upwards [mem_nhdsZ.mpr hn] with x hx
  exact e hx

theorem pd_zero {S : Set (Space K)} {a} (hn : NearZ a S)
    {f : Space K → K} (e : ∀ b ∈ S, f b = 0) (i) :
    pd i f a = 0 :=
  (pd_congr hn (g := fun _ => 0) (fun b => e b) i).trans (HasDifZ.const 0).difZ

end

/-- A first integral is constant along a ruling. -/
theorem ruling_const [GenericTheory] [IntegrationTheory] {f : Space K → K} {S}
    (hc : Convex K S) (hl : LiftsOn f S) (hh : ∀ a ∈ S, HolAt f a)
    (hd : ∀ a ∈ S, pd 3 f a = 0)
    {a} (ha : a ∈ S) (hb : setTime a 0 ∈ S) :
    f a = f (setTime a 0) := by
  refine sub_eq_zero.mp (Cart.size_eq_zero.mp ?_)
  refine le_antisymm ?_ (Cart.size_nonneg _)
  apply mvt_size hl hh (fun _ => hc.add_smul_sub_mem hb ha)
  intro z hz
  rw [label_sub, (hh z hz).difZ_dir_smul]
  change size (_ • pd 3 f z) ≤ 0
  rw [hd z hz, smul_zero, Cart.size_zero]

/-! ## Exact optical duality in ray coordinates -/

variable {m : Mount K} {S : Set (Space K)} {x p : Space K → Space K}

/-- A regular family of rays, given by coordinates solving the
ODE. Includes null launches but not yet the conclusion on the launch
components of the pullback covector, which also requires reasoning
about derivatives. -/
structure Ruling (w : ℝ) (U S : Set (Space K)) (m : Mount K) (γ : Metric K)
    (x p : Space K → Space K) : Prop extends med : Medium w U γ where
  convex : Convex K S
  start {a} : a ∈ S → setTime a 0 ∈ S
  pos : Reg w S x
  cov : Reg w S p
  zone {a} : a ∈ S → x a ∈ U
  init {a} : a ∈ S →
    (x (setTime a 0), p (setTime a 0)) = (launch a, m.momentum γ a)
  null_launch {a} : a ∈ S → ham γ (launch a) (m.momentum γ a) = 0
  derive {a} : a ∈ S → (pd 3 x a, pd 3 p a) = field γ (x a, p a)

namespace Ruling

variable (h : Ruling w U S m γ x p) {a : Space K}
include h

omit [ArcTheory] in
theorem lower (ha : a ∈ S) : γ (x a) *ᵥ pd 3 x a = -p a := by
  have e : pd 3 x a = -((γ (x a))⁻¹ *ᵥ p a) := (Prod.ext_iff.mp (h.derive ha)).1
  rw [e, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (h.sound (h.zone ha)).unit, Matrix.one_mulVec]

/-- Energy derivative in labels. -/
private theorem pd_energy (ha : a ∈ S) (i) :
    pd i (fun b => energy γ (x b, p b)) a =
      pd 3 x a ⬝ᵥ pd i p a - pd 3 p a ⬝ᵥ pd i x a := by
  have hd := ((has_pd (h.pos.atZ ha) i).pair (has_pd (h.cov.atZ ha) i)).comp
    (h.reg_energy.atZ ⟨h.zone ha,trivial⟩)
  rw [h.dif_energy (y := (x a,p a)) (h.zone ha), ← h.derive ha] at hd
  exact hd.difZ

variable [GenericTheory] [IntegrationTheory]

theorem zero_energy (ha : a ∈ S) : energy γ (x a,p a) = 0 := by
  have hr := h.pos.pair h.cov
  have he := h.reg_energy
  have : energy γ (x a,p a) = energy γ (x (setTime a 0),p (setTime a 0)) := by
    apply ruling_const (f := fun b => energy γ (x b,p b)) h.convex
      (he.lifts.comp hr.lifts (fun _ hb => ⟨h.zone hb,trivial⟩))
      (fun _ hb => (he.atZ ⟨h.zone hb,trivial⟩).comp (hr.atZ hb)) _ ha (h.start ha)
    intro b hb
    rw [h.pd_energy hb, dotProduct_comm, sub_self]
  rw [this, h.init ha]
  exact h.null_launch ha

/-- The pulled-back covector vanishes on the ruling direction. -/
theorem along (ha : a ∈ S) : p a ⬝ᵥ pd 3 x a = 0 := by
  have e := energy_eq γ (x a,p a)
  rw [← h.derive ha, h.zero_energy ha, mul_zero] at e
  exact e

/-- Hence it is stationary along rulings in all components. -/
theorem stationary (ha : a ∈ S) (i) :
    pd 3 (fun b => p b ⬝ᵥ pd i x b) a = 0 := by
  have e := h.pd_energy ha i
  have hn := h.pos.pad.near ha
  rw [pd_zero hn (fun _ => h.zero_energy), dotProduct_comm] at e
  have hx := h.pos.atZ ha
  have d (j k) : pd j (fun b => p b ⬝ᵥ pd k x b) a =
      pd j p a ⬝ᵥ pd k x a + p a ⬝ᵥ pd j (pd k x) a :=
    ((has_pd (h.cov.atZ ha) j).dotZ (has_pd (holAt_pd hx k) j)).difZ
  rw [d, ← sub_eq_zero.mp e.symm, pd_comm hx, ← d]
  exact pd_zero hn (fun _ => h.along) i

theorem conserved [TransferTheory] [FilterTheory] (ha : a ∈ S) (i) :
    p a ⬝ᵥ pd i x a = p (setTime a 0) ⬝ᵥ pd i x (setTime a 0) :=
  have hr := h.cov.dot (h.pos.partialReg i)
  ruling_const h.convex hr.lifts (fun _ => hr.atZ) (fun _ hb => h.stationary hb i)
    ha (h.start ha)

end Ruling

/-! ### Identifying at launch -/

section

omit [ArcTheory]

theorem has_launch (a v) : HasDifZ launch a v (launch v) :=
  have h := HasDifZ.id (x := a) (v := v)
  has_vec (h.apply 0) (h.apply 1) (.const _) (h.apply 2)

theorem has_setTime (a v t) :
    HasDifZ (fun b => setTime b t) a v (setTime v 0) :=
  have h := HasDifZ.id (x := a) (v := v)
  has_vec (h.apply 0) (h.apply 1) (h.apply 2) (.const _)

private theorem keep {v : Space K} (hv : v 3 = 0) : setTime v 0 = v := by
  rw [← hv, setTime_self]

end

omit [ArcTheory] in
theorem dot_four (u v : Space K) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := Fin.sum_univ_four _

omit [ArcTheory] in
theorem momentum_launch (m : Mount K) (γ : Metric K) (a v) :
    m.momentum γ a ⬝ᵥ launch v = m.opt a ⬝ᵥ v := by
  simp only [Mount.momentum, add_dotProduct, single_dotProduct]
  change _ + _ * 0 = _
  rw [mul_zero, add_zero, dot_four, dot_four]
  change 1 * v 0 + -m.b * v 1 + 0 * 0 + (-m.vel a 3) * v 2 =
    1 * v 0 + -m.b * v 1 + (-m.vel a 3) * v 2 + 0 * v 3
  rw [zero_mul, zero_mul, add_zero, add_zero]

namespace Ruling

variable (h : Ruling w U S m γ x p) {a : Space K}
include h

theorem pd_init (ha : a ∈ S) {i : Fin 4} (hi : i ≠ 3) :
    pd i x (setTime a 0) = launch (Pi.single i 1) := by
  have hd := (has_setTime a (Pi.single i 1) 0).comp (h.pos.atZ (h.start ha))
  have hv : (Pi.single i 1 : Space K) 3 = 0 := Pi.single_eq_of_ne hi.symm _
  rw [keep hv] at hd
  exact hd.difZ.symm.trans ((pd_congr (f := fun b => x (setTime b 0)) (g := launch)
    (h.pos.pad.near ha)
    (fun _ hb => (Prod.ext_iff.mp (h.init hb)).1) i).trans (has_launch _ _).difZ)

variable [GenericTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem pullback_opt (ha : a ∈ S) (i) : p a ⬝ᵥ pd i x a = m.opt a i := by
  by_cases hi : i = 3
  · rw [hi, h.along ha]
    rfl
  · have hp : p (setTime a 0) = m.momentum γ a := (Prod.ext_iff.mp (h.init ha)).2
    rw [h.conserved ha, h.pd_init ha hi, hp, momentum_launch, dotProduct_single, mul_one]

/-- Optical duality in the form used in `Ray`. -/
theorem dual (ha : a ∈ S) (i) :
    pd 3 x a ⬝ᵥ (γ (x a) *ᵥ pd i x a) = -m.opt a i := by
  rw [dot_vec (h.symm (h.zone ha)), h.lower ha, neg_dotProduct, h.pullback_opt ha]

end Ruling

/-! ## Rendering

On padded domains we can render derivatives using the common scale.
The ODE renderer for the Hamiltonian field can then follow rays without
needing any of the auxiliary gauge choices used for proving their existence.
-/

section

omit [ArcTheory]
variable {n : Type}

theorem reads_single [DecidableEq n] {a : K} {b : Hy ℝ}
    (i : n) (h : Reads a b) :
    Reads (Pi.single i a : n → K) (Pi.single i b) := by
  intro j
  simp only [Pi.single_apply]
  split
  · exact h
  · exact Reads.zero

theorem reads_dot [Fintype n] {a b : n → K} {c d : Hy (n → ℝ)}
    (ha : Reads a c) (hb : Reads b d) :
    Reads (a ⬝ᵥ b) (c ⬝ᵥ d) :=
  Reads.sum fun i _ => (ha.apply i).mul (hb.apply i)

theorem reads_vec {a b c d : K} {a' b' c' d' : Hy ℝ}
    (ha : Reads a a') (hb : Reads b b') (hc : Reads c c') (hd : Reads d d') :
    Reads ![a,b,c,d] (![a',b',c',d']) := by
  intro i
  revert i
  exact four ha hb hc hd

end

/-- The rendering scale is read and suitable for width w. -/
def Fine (w : ℝ) (T : Hy ℝ) : Prop :=
  ∃ (τ : K) (p : ℝ), Reads τ T ∧ ExactPrice p τ ∧ 0 < p ∧ w ≤ p

omit [ArcTheory] in
theorem Fine.of_tiny {τ : K} {T : Hy ℝ} (hw : 0 ≤ w)
    (ht : Reads τ T) (htiny : High w τ) (hne : τ ≠ 0) :
    Fine w T :=
  let ⟨p,hp⟩ := exists_exact hne
  have h : w < p := lt_of_not_ge fun h => hp.low (htiny.mono h)
  ⟨_,_,ht,hp,hw.trans_lt h,h.le⟩

variable {T : Hy ℝ}

/-- Real renderer of a partial. -/
def rawPd {S : Type} [AddCommGroup S] [Module ℝ S]
    (t : ℝ) (i : Fin 4) (F : Space ℝ → S) (x : Space ℝ) : S :=
  Render.difZ t F x (Pi.single i 1)

omit [ArcTheory] in
theorem Reg.pd_model [TransferTheory] [FilterTheory]
    {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    {f : Space K → A} {F : Hy (Space ℝ → S)}
    (hf : Reg w U f) (hm : ModelsOn f F U) (ht : Fine w T) (i) :
    ModelsOn (pd i f) (rawPd T i F) U :=
  let ⟨_,_,hr,he,hp,hw⟩ := ht
  fun _ hx _ h => (hm.mono (hf.pad hx)).render_difZ
    (hf.hol hx) hr he hp hw h (reads_single _ Reads.one)

/-- Real renderer of Hamiltonian vector field. -/
def rawField (t : ℝ) (G : Metric ℝ) (z : Space ℝ × Space ℝ) : Space ℝ × Space ℝ :=
  let v := -((G z.1)⁻¹ *ᵥ z.2)
  (v, fun i => -(v ⬝ᵥ (rawPd t i G z.1 *ᵥ v) / 2))

variable {G : Hy (Metric ℝ)}

theorem Medium.field_model [TransferTheory] [FilterTheory] (h : Medium w U γ)
    (hm : ModelsOn γ G U) (ht : Fine w T) :
    ModelsOn (field γ) (rawField T G) (U ×ˢ univ) := by
  intro y hy z hz
  have hv : Reads (field γ y).1 (-((G z.1)⁻¹ *ᵥ z.2)) :=
    (((hm hy.1 hz.fst).inv_mat (h.sound hy.1).det.ne_zero).mulVec hz.snd).neg
  refine ⟨hv, ?_⟩
  intro i
  rw [h.field_snd hy.1]
  exact ((reads_dot hv ((h.reg.pd_model hm ht i hy.1 hz.fst).mulVec hv)).div
    (Reads.ofNat 2) (by norm_num)).neg

omit [ArcTheory] in
theorem Pad.room [GenericTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {D : Set A} {I : Set K} {y : K → A}
    (h : Pad w D) (hm : ∀ t ∈ I, y t ∈ D) :
    TubeRoomZ I (fun _ => D) y := by
  obtain ⟨p,hp⟩ := exists_gt w
  exact ⟨mon p, mon_pos p, fun _ ht _ hx =>
    h (hm _ ht) (high_of_size ((Price.mon p).high hp) hx)⟩

/-- Real renderer for a ray prefix. -/
def rawFollow (t : ℝ) (G : Metric ℝ) (z : Space ℝ × Space ℝ) (s : ℝ) :
    Space ℝ × Space ℝ :=
  Render.flow (fun _ => rawField t G) 0 z s

theorem Medium.follow [TransferTheory] [FilterTheory] [GenericTheory] [SolveTheory]
    (h : Medium w U γ)
    (hm : ModelsOn γ G U) (ht : Fine w T)
    {y : K → Phase} {s : K}
    (hy : FlowZ (fun _ => field γ) y (uIcc 0 s)) (hu : ∀ t ∈ uIcc 0 s, (y t).1 ∈ U)
    {Z : Hy (Space ℝ × Space ℝ)} {S' : Hy ℝ}
    (hz : Reads (y 0) Z) (hs : Reads s S') :
    Reads (y s) (rawFollow T G Z S') := by
  have hp : Pad w (U ×ˢ univ : Set Phase) := h.reg.pad.prod .univ
  exact hy.reads (fun _ hw _ hr => h.field_model hm ht hw.2 hr.snd)
    (hp.room (fun _ ht => ⟨hu _ ht,trivial⟩)) Reads.zero hz hs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow
