module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Gauged
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Pavilion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Short-chamber radial correction

Proofs for `Core` and `Gauged` (flux recovery and one correction step).
Also a comparison estimate: two solutions accurate in the Einstein
and gauge equations and agreeing at the inlet remain close throughout
the chamber.

We give:

* a variable-rate mixed derivative estimate;
* the pointwise symbol calculation and quantitative errors;
* the correction and comparison proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Transverse regularity in a short chamber

Under the hypotheses of `Core`, transverse derivatives are small relative to a bound on the
normal derivative, provided they start suitably small at the inlet. This is proved even with
variable transverse rates; there is no requirement, say, that the product of a uniform chamber
length with a uniform worst transverse rate be small. Instead we integrate the transverse
rate along paths.

This implies that a normal ODE controls the whole Hessian up to small error. We will also
use the variable-rate argument directly to recover smallness of flux from divergence.
-/

section
namespace Strip
open ZoomCalc EE.Spot
open scoped Matrix

variable [Zoom] {s : Strip} {x : Point} {p q : ℝ}

/-! ## Regularity tools -/

theorem Short.cover (hs : s.Short) (hx : x ∈ s.zone) : ∃ U ∈ s.boxes, x ∈ U := by
  obtain ⟨U, hU, a, r, _, hx, _, h, _⟩ := hs.test x hx 0
  exact ⟨U, hU, hx ▸ h zero_mem_delta⟩

theorem Short.disc (hs : s.Short) (hx : x ∈ s.zone) :
    disc s.width x ⊆ s.zone := by
  obtain ⟨U, hU, hx⟩ := hs.cover hx
  exact (hs.stable U hU x hx).trans (hs.boxes U hU)

variable {A R : Type} [Prices A] {f g : Point → A}

theorem Pays.mono (h : s.Pays p f) (le : q ≤ p) : s.Pays q f :=
  fun x hx => (h x hx).mono le

theorem AtInlet.mono (h : s.AtInlet p f) (le : q ≤ p) : s.AtInlet q f :=
  fun x hx => (h x hx).mono le

variable [Arcs A] [Reps A R]

theorem Reg.onDisc (hf : s.Reg f) (hs : s.Short) (hx : x ∈ s.zone) :
    Hol f (disc s.width x) := by
  obtain ⟨U, hU, hx⟩ := hs.cover hx
  exact (hf.hol U hU).mono (hs.stable U hU x hx)

theorem Reg.atZ (hf : s.Reg f) (hs : s.Short) (hx : x ∈ s.zone) : HolAt f x :=
  ⟨_, hf.onDisc hs hx⟩

theorem Reg.congr (hf : s.Reg f) (hs : s.Short) (e : Set.EqOn f g s.zone) : s.Reg g where
  hol U hU := (hf.hol U hU).congr (e.mono (hs.boxes U hU))
  lifts := hf.lifts.congr e
  pays := hf.pays.imp fun _ h x hx => e hx ▸ h x hx

theorem Reg.apply {ι : Type} {f : Point → ι → A} (hf : s.Reg f) (i) :
    s.Reg (fun x => f x i) where
  hol U hU := (hf.hol U hU).apply _
  lifts := hf.lifts.apply _
  pays := hf.pays.imp fun _ h x hx => (h x hx).apply _

theorem Reg.pi {ι : Type} [Finite ι] {f : Point → ι → A}
    (h : ∀ i, s.Reg (fun x => f x i)) : s.Reg f where
  hol U hU _ ha ht i := (h i).hol U hU ha ht
  lifts := .pi fun i => (h i).lifts
  pays := by
    choose p hp using fun i => (h i).pays
    obtain ⟨q, hq⟩ := (Set.finite_range p).bddBelow
    exact ⟨q, fun x hx => price_pi_iff.mpr fun i => (hp i x hx).mono (hq (Set.mem_range_self i))⟩

variable [AddCommGroup A] [Module K A] [Cart A]

theorem Reg.const (a : A) : s.Reg (fun _ => a) where
  hol _ _ := .const _
  lifts := .const _
  pays := (exists_price a).imp fun _ h _ _ => h

section
variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
theorem Reg.add (hf : s.Reg f) (hg : s.Reg g) : s.Reg (fun x => f x + g x) where
  hol U hU := (hf.hol U hU).add (hg.hol U hU)
  lifts := hf.lifts.add hg.lifts
  pays := by
    obtain ⟨p, h⟩ := hf.pays
    obtain ⟨q, l⟩ := hg.pays
    exact ⟨min p q, fun x hx =>
      ((h x hx).mono (min_le_left ..)).add ((l x hx).mono (min_le_right ..))⟩

theorem Reg.neg (hf : s.Reg f) : s.Reg (fun x => -f x) where
  hol U hU := (hf.hol U hU).neg
  lifts := hf.lifts.neg
  pays := hf.pays.imp fun _ h x hx => (h x hx).neg

theorem Reg.sub (hf : s.Reg f) (hg : s.Reg g) : s.Reg (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Reg.smul {g : Point → K} (hg : s.Reg g) (hf : s.Reg f) :
    s.Reg (fun x => g x • f x) where
  hol U hU := (hg.hol U hU).smul (hf.hol U hU)
  lifts := hg.lifts.smul hf.lifts
  pays := by
    obtain ⟨p, h⟩ := hg.pays
    obtain ⟨q, l⟩ := hf.pays
    exact ⟨p+q, fun x hx => (h x hx).smul (l x hx)⟩

theorem Reg.mul {g f : Point → K} (hg : s.Reg g) (hf : s.Reg f) :
    s.Reg (fun x => g x * f x) :=
  hg.smul hf

theorem Reg.sum {ι : Type*} {u : Finset ι} {F : Point → ι → A}
    (h : ∀ i ∈ u, s.Reg (fun x => F x i)) : s.Reg (fun x => ∑ i ∈ u, F x i) := by
  classical
  induction u using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

/-- Budget for the local integration element. -/
def gain (s : Strip) (x : Point) := max s.len (s.rate x + 100000 * s.fee)

variable [ArcTheory]

/-- Recover an estimate from normal derivative and initial value. -/
theorem Short.integrate [IntegrationTheory] (hs : s.Short) (hf : s.Reg f) (hi : s.AtInlet p f)
    (h : ∀ y ∈ s.zone, Price (p - s.gain y) (s.N f y)) : s.Pays p f := by
  intro x hx
  obtain ⟨a, l, al, _, a0, rfl, am, ad, hg⟩ := hs.path x hx
  rw [← sub_add_cancel (f (a 1)) (f (a 0))]
  refine Price.add ?_ (hi _ a0)
  apply Cart.price_iff.mpr
  intro i
  let pr : A →ₗ[K] K := LinearMap.proj i ∘ₗ Cart.coord.toLinearMap
  have d t (ht : t ∈ Set.Ioo 0 1) :
      HasDifZ (fun t => pr (f (a t))) t 1 (pr (l t • s.N f (a t))) := by
    have hy := hf.atZ hs (am (Set.Ioo_subset_Icc_self ht))
    have e := (ad t ht).comp hy
    rw [hy.difZ_dir_smul] at e
    exact e.linear pr
  obtain ⟨t, ht, e⟩ := mean_valueZ zero_lt_one ((hf.lifts.comp al am).linear pr) d
  change Price p (pr _)
  rw [map_sub, e, sub_zero, mul_one]
  have ht' := Set.Ioo_subset_Icc_self ht
  have h' : Price p (l t • s.N f (a t)) := by
    have hg : Price (s.gain (a t)) (l t) := hg t ht'
    simpa only [add_sub_cancel] using hg.smul (h _ (am ht'))
  exact Cart.price_iff.mp h' i

end

/-! ## Testing transverse derivatives -/

open Cal (D)

def T (s : Strip) (i : Fin 4) (f : Point → A) (x : Point) : A :=
  D i f x - s.c x i • s.N f x

variable [ArcTheory]

theorem T_eq (s : Strip) (i) (h : HolAt f x) :
    s.T i f x = difZ f x (s.tangent x (Pi.single i 1)) := by
  rw [tangent, dotProduct_single_one, h.difZ_dir_sub, h.difZ_dir_smul]
  rfl

/-- Transverse derivative bound from the test arcs. -/
theorem Short.price_T (hs : s.Short) (hf : s.Reg f) (h : s.Pays p f) (hx : x ∈ s.zone) (i) :
    Price (p - s.rate x) (s.T i f x) := by
  obtain ⟨U, hU, a, r, hr, rfl, ha, am, hd⟩ := hs.test x hx i
  have f0 := hf.atZ hs hx
  have e := (hd.comp f0).difZ
  rw [f0.difZ_dir_smul, ← s.T_eq i f0] at e
  have hf' := (hf.hol U hU ha am).price_difZ
    (fun t ht => h _ (hs.boxes U hU (am ht))) zero_mem_delta (v := 1) (.one)
  rw [e] at hf'
  zprice [hf', hr]

/-! ## Commutators -/

theorem holAt_D (h : HolAt f x) (i) : HolAt (D i f) x :=
  h.holAt_difZ_const _

theorem holAt_N (h : HolAt f x) (hn : HolAt s.n x) : HolAt (s.N f) x :=
  HolAt.comp (f := fun y => (y, s.n y)) (g := fun z => difZ f z.1 z.2)
    (h.holAt_difZ _) (.pair .id hn)

theorem difZ_N (h : HolAt f x) (hn : HolAt s.n x) (w : Point) :
    difZ (s.N f) x w =
      difZ (fun y => difZ f y w) x (s.n x) + difZ f x (difZ s.n x w) := by
  let d (z : Point × Point) := difZ f z.1 z.2
  have hd : HolAt d (x, s.n x) := h.holAt_difZ _
  have e := HolAt.difZ_comp (f := fun y => (y, s.n y)) (x := x) hd (.pair .id hn) w
  rw [HolAt.id.difZ_pair hn, difZ_id,
    show (w, difZ s.n x w) = (w, 0) + (0, difZ s.n x w) by simp, hd.difZ_dir_add] at e
  refine e.trans (congrArg₂ _ ?_ ?_)
  · have l := HolAt.difZ_comp (f := fun y => (y, s.n x)) (x := x) hd (.pair .id (.const _)) w
    rw [HolAt.id.difZ_pair (.const _), difZ_id, difZ_const] at l
    exact l.symm.trans (h.difZ_comm ..)
  · have l := HolAt.difZ_comp (f := fun y => (x, y)) (x := s.n x) hd (.pair (.const _) .id)
      (difZ s.n x w)
    rw [HolAt.difZ_pair (.const _) .id, difZ_id, difZ_const] at l
    refine l.symm.trans ?_
    have l' := HolAt.id.difZ_linear (x := s.n x) h.difZLinear (difZ s.n x w)
    rw [difZ_id] at l'
    exact l'

theorem N_D (h : HolAt f x) (hn : HolAt s.n x) (i) :
    s.N (D i f) x = D i (s.N f) x - difZ f x (D i s.n x) := by
  rw [eq_sub_iff_add_eq]
  exact (difZ_N h hn _).symm

theorem N_T (h : HolAt f x) (hn : HolAt s.n x) (hc : HolAt s.c x) (i) :
    s.N (s.T i f) x =
      s.T i (s.N f) x - difZ f x (D i s.n x) - s.N s.c x i • s.N f x := by
  have hl := holAt_N h hn
  calc
    _ = s.N (D i f) x - (s.N s.c x i • s.N f x + s.c x i • s.N (s.N f) x) := by
      have e := (holAt_D h i).difZ_sub ((hc.apply i).smul hl) (s.n x)
      rw [(hc.apply i).difZ_smul hl, hc.difZ_apply] at e
      exact e
    _ = _ := by rw [N_D h hn]; unfold T; abel

theorem difZ_sum_D (h : HolAt f x) (v : Point) :
    difZ f x v = ∑ i, v i • D i f x := by
  simp_rw [Cal.D_zoom, ← h.difZ_dir_smul, ← h.difZ_dir_sum,
    ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

theorem price_difZ (h : HolAt f x) {v : Point} (hv : Price q v)
    (hf : ∀ i, Price p (D i f x)) : Price (q + p) (difZ f x v) := by
  rw [difZ_sum_D h]
  exact .sum fun i _ => (hv.apply i).smul (hf i)

theorem dv_eq {f : Point → Point} (h : HolAt f x) :
    dv f x = fun i => D i f x := by
  funext i j
  exact h.difZ_apply j _

variable {k : Point → Mat}

theorem difZ_entry (h : HolAt k x) (i j) (v) :
    difZ (fun y => k y i j) x v = difZ k x v i j :=
  h.difZ_linear (Matrix.entryLinearMap K K i j) v

theorem dm_eq (h : HolAt k x) : dm k x = fun i => D i k x := by
  ext i j l
  exact difZ_entry h j l _

theorem ddm_eq (h : HolAt k x) : ddm k x = fun i j => D i (D j k) x := by
  funext i j
  ext a b
  refine Eq.trans ?_ (difZ_entry (holAt_D h j) a b (Pi.single i 1))
  refine difZ_congr (f := fun y => dm k y j a b) ?_ _
  exact h.eventually.mono fun y hy => difZ_entry hy a b (Pi.single j 1)

theorem Short.price_Dn (hs : s.Short) (hx : x ∈ s.zone) (i) :
    Price (-s.base) (D i s.n x) := by
  have h := hs.pay_dn x hx
  rw [dv_eq (hs.n.atZ hs hx)] at h
  exact h.apply i

omit [Zoom] [ArcTheory] in
/-- Iterating an improvement up to a specified threshold. -/
theorem improve {P : ℝ → Prop} {d : ℝ} (hd : 0 < d) (h : ∃ r, P r)
    (step : ∀ r q, q ≤ p → q ≤ r + d → P r → P q) : P p := by
  obtain ⟨r, h⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt ((p-r)/d)
  have hp := (div_lt_iff₀ hd).mp hn
  have aux (m : ℕ) : P (min p (r + m*d)) := by
    induction m with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, add_zero] using
        step _ (min p r) (min_le_left ..) (by price [hd]) h
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      exact step _ _ (min_le_left ..) (by price [hd]) ih
  simpa only [min_eq_left (by price [hp] : p ≤ r + n*d)] using aux n

variable [TransferTheory] [FilterTheory]
section
variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Reg.difZ {v : Point → Point} (hf : s.Reg f) (hs : s.Short) (hv : s.Reg v) :
    s.Reg (fun x => difZ f x (v x)) where
  hol U hU _ ha ht :=
    (hf.hol U hU).arc_difZ ⟨_, hs.stable U hU⟩ ha (hv.hol U hU ha ht) ht
  lifts := (hf.lifts.difZ_local fun _ hx => ⟨hs.disc hx, hf.onDisc hs hx⟩).comp
    (f := fun x => (x, v x)) (.pair .id hv.lifts) fun _ hx => ⟨hx, trivial⟩
  pays := by
    obtain ⟨p, hp⟩ := hf.pays
    obtain ⟨q, hq⟩ := hv.pays
    exact ⟨p+q-s.width, fun x hx => (hf.onDisc hs hx).price_difZ_disc
      (fun _ hy => hp _ (hs.disc hx hy)) (by simp) (hq x hx)⟩

theorem Reg.d (hf : s.Reg f) (hs : s.Short) (i) : s.Reg (D i f) :=
  hf.difZ hs (.const _)

theorem Reg.n (hf : s.Reg f) (hs : s.Short) : s.Reg (s.N f) :=
  hf.difZ hs hs.n

theorem Reg.t (hf : s.Reg f) (hs : s.Short) (i) : s.Reg (s.T i f) :=
  (hf.d hs i).sub ((hs.c.apply i).smul (hf.n hs))

/-! ## Mixed estimate -/

variable [IntegrationTheory]

/-- If the normal derivative is bounded, each transverse derivative has an improved bound.

Commute the transverse and normal derivatives. The main term is estimated by testing on the
transverse arcs; the cost uses the variable rate, integrated against the short path element.
The commutator terms with baseline-rate coefficients may involve the transverse derivatives,
but these are handled simultaneously in a bootstrap. -/
theorem Short.mixed (hs : s.Short) (hf : s.Reg f)
    (hn : s.Pays p (s.N f)) (hq : q ≤ p + 50000 * s.fee)
    (hi : ∀ i, s.AtInlet q (s.T i f)) :
    ∀ i, s.Pays q (s.T i f) := by
  refine improve (P := fun r => ∀ i, s.Pays r (s.T i f)) hs.fee ?_ ?_
  · have h : s.Reg (fun x i => s.T i f x) := .pi (hf.t hs)
    exact h.pays.imp fun _ hr i x hx => (hr x hx).apply i
  intro r u hu hr old i
  refine hs.integrate (hf.t hs i) ((hi i).mono hu) ?_
  intro x hx
  have hf' := hf.atZ hs hx
  rw [N_T hf' (hs.n.atZ hs hx) (hs.c.atZ hs hx)]
  unfold gain
  have dn := hn x hx
  refine Price.sub (.sub ((hs.price_T (hf.n hs) hn hx i).mono ?_) ?_)
    ((((hs.pay_Nc x hx).apply i).smul dn).mono ?_)
  · price [hu, hq, hs.fee]
  · have dd (j) : Price (min r (-s.fee+p)) (D j f x) := by
      rw [← sub_add_cancel (D j f x) (s.c x j • s.N f x)]
      exact ((old j x hx).mono (min_le_left ..)).add
        ((((hs.pay_c x hx).apply j).smul dn).mono (min_le_right ..))
    exact (price_difZ hf' (hs.price_Dn hx i) dd).mono (by price [hr, hu, hq, hs.fee, hs.len])
  · price [hu, hq, hs.fee, hs.len]

/-- Recover a full first derivative bound. -/
theorem Short.grad (hs : s.Short) (hf : s.Reg f)
    (hn : s.Pays p (s.N f)) (hq : q ≤ p - s.fee)
    (hi : ∀ i, s.AtInlet q (D i f)) (i) : s.Pays q (D i f) := by
  have hcn (i x) (hx : x ∈ s.zone) : Price q (s.c x i • s.N f x) :=
    (((hs.pay_c x hx).apply i).smul (hn x hx)).mono (by price [hq])
  have hi' i : s.AtInlet q (s.T i f) := fun x hx => (hi i x hx).sub (hcn i x (hs.inlet hx))
  intro x hx
  rw [← sub_add_cancel (D i f x) (s.c x i • s.N f x)]
  exact (hs.mixed hf hn (by price [hq, hs.fee]) hi' i x hx).add (hcn i x hx)

end

omit [TransferTheory] [FilterTheory] in
theorem difZ_N_sum (h : HolAt f x) (hn : HolAt s.n x) (w : Point) :
    difZ (s.N f) x w = (∑ j, s.n x j • difZ (D j f) x w) + difZ f x (difZ s.n x w) := by
  rw [difZ_N h hn, difZ_sum_D (h.holAt_difZ_const w)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_)
  exact h.difZ_comm ..

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem price_unit (i : Fin 4) : Price 0 (Pi.single i 1 : Point) := by
  refine price_pi_iff.mpr fun j => ?_
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Short.price_tangent (hs : s.Short) (hx : x ∈ s.zone) (i) :
    Price (-2*s.fee) (s.tangent x (Pi.single i 1)) := by
  rw [tangent, dotProduct_single_one]
  zprice [hs.fee, hs.pay_c x hx, hs.pay_n x hx, price_unit i]

/-! ## Shape of the Hessian -/

/-- Launch bounds at the inlet as in `Primitive`, restated using transverse derivatives. -/
structure Launch (s : Strip) (p : ℝ) (k : Point → Mat) : Prop where
  reg : s.Reg k
  pay : s.AtInlet (p + 2*s.len) k
  d : ∀ i, s.AtInlet (p + s.len) (D i k)
  mixed : ∀ i j, s.AtInlet (p + 10000*s.fee) (s.T i (D j k))

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Launch.mono (h : s.Launch p k) (hq : q ≤ p) : s.Launch q k where
  reg := h.reg
  pay := h.pay.mono (by price [hq])
  d i := (h.d i).mono (by price [hq])
  mixed i j := (h.mixed i j).mono (by price [hq])

omit [TransferTheory] [FilterTheory] in
theorem Primitive.launch (hs : s.Short) {b : Point → Mat} (h : s.Primitive p b k) :
    s.Launch p k where
  reg := h.reg
  pay := h.inlet
  d i x hx := by
    have l := h.inlet_d x hx
    rw [dm_eq (h.reg.atZ hs (hs.inlet hx))] at l
    exact l.apply i
  mixed i j x hx := by
    have hk := h.reg.atZ hs (hs.inlet hx)
    have l := h.inlet_mixed i j x hx
    simp only [ddm_eq hk] at l
    rw [T_eq _ _ (holAt_D hk _), difZ_sum_D (holAt_D hk _)]
    exact l

omit [TransferTheory] [FilterTheory] in
theorem Launch.mixed_N (hs : s.Short) (h : s.Launch p k) (i) :
    s.AtInlet (p + 9000*s.fee) (s.T i (s.N k)) := by
  intro x hx
  have hy := hs.inlet hx
  have hk := h.reg.atZ hs hy
  have hn := hs.n.atZ hs hy
  rw [T_eq _ _ (holAt_N hk hn), difZ_N_sum hk hn]
  refine Price.add (.sum fun j _ => ?_) ?_
  · rw [← s.T_eq i (holAt_D hk j)]
    exact (((hs.pay_n x hy).apply j).smul (h.mixed i j x hx)).mono (by price [hs.fee])
  · exact (price_difZ hk (price_difZ hn (hs.price_tangent hy i) (hs.price_Dn hy))
      (fun j => h.d j x hx)).mono (by price [hs.fee, hs.len])

/-- Double-normal model Hessian. -/
def normalSq (c : Point) (H : Mat) (i j : Fin 4) : Mat := c i • c j • H

section

variable [IntegrationTheory]

private theorem Launch.lower (hs : s.Short) (h : s.Launch p k)
    (hn : s.Pays p (s.N (s.N k))) :
    s.Pays (p - 2*s.fee + 2*s.len) k ∧
    ∀ j, s.Pays (p - 2*s.fee + s.len) (D j k) := by
  have hn₁ : s.Pays (p - s.fee + s.len) (s.N k) := by
    refine hs.integrate (h.reg.n hs) (fun x hx => ?_) (fun x hx => (hn x hx).mono ?_)
    · exact (price_difZ (h.reg.atZ hs (hs.inlet hx)) (hs.pay_n x (hs.inlet hx))
        (fun i => h.d i x hx)).mono (by price [])
    · unfold gain
      price [hs.fee]
  constructor
  · refine hs.integrate h.reg (h.pay.mono (by price [hs.fee]))
      (fun x hx => (hn₁ x hx).mono ?_)
    unfold gain
    price [hs.fee]
  · exact hs.grad h.reg hn₁ (by price []) fun j => (h.d j).mono (by price [hs.fee])

private theorem Launch.ND (hs : s.Short) (h : s.Launch p k)
    (hn : s.Pays p (s.N (s.N k))) (j) :
    ∀ x ∈ s.zone, Price (p + 9000*s.fee) (s.N (D j k) x - s.c x j • s.N (s.N k) x) := by
  have ht := hs.mixed (h.reg.n hs) hn (by price [hs.fee]) (h.mixed_N hs) j
  intro x hx
  have hk := h.reg.atZ hs hx
  rw [N_D hk (hs.n.atZ hs hx), sub_right_comm]
  refine (ht x hx).sub ?_
  exact (price_difZ hk (hs.price_Dn hx j) (fun i => (h.lower hs hn).2 i x hx)).mono
    (by price [hs.fee, hs.len])

/-- Up to an error of improved price the Hessian has rank-one form.
First use the mixed estimate on the normal derivative and then on each derivative. -/
theorem Launch.shape (hs : s.Short) (h : s.Launch p k)
    (hn : s.Pays p (s.N (s.N k))) :
    ∀ x ∈ s.zone, Price (p + 8000*s.fee) (ddm k x - normalSq (s.c x) (s.N (s.N k) x)) := by
  have nd (j) : s.Pays (p - s.fee) (s.N (D j k)) := by
    intro x hx
    rw [← sub_add_cancel (s.N (D j k) x) (s.c x j • s.N (s.N k) x)]
    exact ((h.ND hs hn j x hx).mono (by price [hs.fee])).add
      ((((hs.pay_c x hx).apply j).smul (hn x hx)).mono (by price []))
  intro x hx
  rw [ddm_eq (h.reg.atZ hs hx)]
  refine price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => ?_
  have t := hs.mixed (h.reg.d hs j) (nd j) (by price [hs.fee]) (fun i => h.mixed i j) i x hx
  change Price _ (D i (D j k) x - s.c x i • s.c x j • _)
  rw [← sub_add_sub_cancel (D i (D j k) x) (s.c x i • s.N (D j k) x), ← smul_sub]
  exact (t.mono (by price [hs.fee])).add
    ((((hs.pay_c x hx).apply i).smul (h.ND hs hn j x hx)).mono (by price [hs.fee]))

theorem Launch.band (hs : s.Short) (h : s.Launch p k)
    (hn : s.Pays p (s.N (s.N k))) : s.Band (p - 2*s.fee) k where
  pay := (h.lower hs hn).1
  pay_d x hx := by
    rw [dm_eq (h.reg.atZ hs hx)]
    exact price_pi_iff.mpr fun j => (h.lower hs hn).2 j x hx
  pay_dd x hx := by
    rw [← sub_add_cancel (ddm k x) (normalSq (s.c x) (s.N (s.N k) x))]
    refine ((h.shape hs hn x hx).mono (by price [hs.fee])).add
      (price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => ?_)
    have hc := hs.pay_c x hx
    exact ((hc.apply i).smul ((hc.apply j).smul (hn x hx))).mono (by price [])

end

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Band.mono (h : s.Band p k) (hq : q ≤ p) : s.Band q k where
  pay := h.pay.mono (by price [hq])
  pay_d := h.pay_d.mono (by price [hq])
  pay_dd := h.pay_dd.mono hq

omit [TransferTheory] [FilterTheory] in
theorem SymmOn.N (h : s.SymmOn k) (hs : s.Short) (hk : s.Reg k) : s.SymmOn (s.N k) := by
  intro x hx
  refine .ext fun i j => ?_
  have hf := hk.atZ hs hx
  rw [Strip.N, ← difZ_entry hf, ← difZ_entry hf]
  exact difZ_congr ⟨_, fun y hy => (h y (hs.disc hx hy)).apply i j⟩ _

theorem SymmOn.NN (h : s.SymmOn k) (hs : s.Short) (hk : s.Reg k) :
    s.SymmOn (s.N (s.N k)) :=
  (h.N hs hk).N hs (hk.n hs)

theorem Reg.dm (h : s.Reg k) (hs : s.Short) : s.Reg (dm k) :=
  (Reg.pi (f := fun x j => D j k x) (h.d hs)).congr hs fun _ hx =>
    (dm_eq (h.atZ hs hx)).symm

theorem Reg.ddm (h : s.Reg k) (hs : s.Short) : s.Reg (ddm k) :=
  (Reg.pi (f := fun x i j => D i (D j k) x)
    (fun i => .pi fun j => (h.d hs j).d hs i)).congr hs fun _ hx =>
      (ddm_eq (h.atZ hs hx)).symm

theorem Reg.dv {k : Point → Point} (h : s.Reg k) (hs : s.Short) : s.Reg (dv k) :=
  (Reg.pi (f := fun x j => D j k x) (h.d hs)).congr hs fun _ hx =>
    (dv_eq (h.atZ hs hx)).symm

/-! ## Flux -/

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Reg.matrix {k : Point → Mat} (h : ∀ i j, s.Reg (fun x => k x i j)) : s.Reg k :=
  Reg.pi (f := fun x i j => k x i j) fun i => Reg.pi (h i)

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Reg.entry (h : s.Reg k) (i j) : s.Reg (fun x => k x i j) :=
  (Reg.apply (f := fun x i j => k x i j) h i).apply j

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Reg.flux (h : s.Reg k) (hs : s.Short) : s.Reg (s.flux k) := by
  refine Reg.pi fun i => ?_
  change s.Reg (fun x => ∑ j, k x i j * s.c x j)
  exact Reg.sum fun j _ => (h.entry i j).mul (hs.c.apply j)

omit [TransferTheory] [FilterTheory] in
private theorem N_flux (hs : s.Short) (h : s.Reg k) (hy : s.SymmOn k)
    (hx : x ∈ s.zone) (i : Fin 4) :
    s.N (s.flux k) x i = (∑ j, dm k x j j i) - (∑ j, s.T j k x j i) +
      (k x *ᵥ s.N s.c x) i := by
  have hk := h.atZ hs hx
  have e : s.N (s.flux k) x = s.N k x *ᵥ s.c x + k x *ᵥ s.N s.c x :=
    hk.difZ_bilinear (hs.c.atZ hs hx) (Matrix.mulVecBilin K K) _
  rw [e, Pi.add_apply, dm_eq hk, ← Finset.sum_sub_distrib]
  refine congrArg (· + _) ?_
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_sub_cancel,
    (hy.N hs h x hx).apply i j, mul_comm]

omit [TransferTheory] [FilterTheory] in
theorem Short.flux_improves [IntegrationTheory] (hs : s.Short) {g : Point → Mat}
    (hg : s.Pays (-s.base - 100*s.fee) (christ g))
    (hy : s.SymmOn k) (h : s.Reg k) (hp : s.Pays p k)
    (hd : s.Pays (p - s.base) (divDen g k))
    (he : s.AtInlet (p + 10000*s.fee) (s.flux k)) :
    s.Pays (p + 10000*s.fee) (s.flux k) := by
  refine hs.integrate (h.flux hs) he fun x hx => price_pi_iff.mpr fun i => ?_
  rw [N_flux hs h hy hx]
  unfold gain
  have hf := hs.fee
  have hl := hs.len
  refine Price.add (.sub ?_ (.sum fun j _ => (price_matrix_iff.mp
    (hs.price_T h hp hx j) j i).mono (by price [hf]))) ?_
  · have c : ∑ j, dm k x j j i =
        divDen g k x i - ∑ a, ∑ b, christ g x i a b * k x a b := by
      unfold divDen EE.divDen
      rw [add_sub_cancel_right]
    rw [c]
    exact (((hd x hx).apply i).mono (by price [hf, hl])).sub (.sum fun a _ =>
      .sum fun b _ => (((((hg x hx).apply i).apply a).apply b).mul
        (price_matrix_iff.mp (hp x hx) a b)).mono (by price [hf, hl]))
  · zprice [hp x hx, hs.pay_Nc x hx, hf, hl]

end Strip
end

/-!
## Correcting the Einstein density and the normal derivative of a gauge

Pointwise calculation.

* Jets and the derivative of the gauge.
* The exact effect of adding a rank-one Hessian at fixed first jet.
* Inversion of this principal symbol (up to the flux obstruction).
* Quantitative estimates, tracking closeness of two jets.
-/

section

open ZoomCalc EE
open scoped Matrix

variable [Zoom]

/-! ## Gauge formula -/

/-- Metric and its derivatives through order two. -/
structure Jet where
  g : Mat
  d : Fin 4 → Mat
  dd : Fin 4 → Fin 4 → Mat

namespace Jet
open scoped TensorRing.Gen

variable (j b : Jet)

def u := j.g⁻¹
def du (i) := linInv j.u (j.d i)
def vol := K.sqrt |j.g.det|
def gamma := christ j.u j.d
def dgamma := dChrist j.u j.d j.dd

def ein (Λ : K) := density Λ j.vol j.g j.u j.d j.dd
def tau := DeT.trace j.u (j.gamma - b.gamma)
def w := j.g *ᵥ j.tau b
def dw (i : Fin 4) := j.d i *ᵥ j.tau b +
  j.g *ᵥ (DeT.trace (j.du i) (j.gamma - b.gamma) +
    DeT.trace j.u (j.dgamma i - b.dgamma i))

def ofField (f : Point → Mat) (x : Point) : Jet :=
  ⟨f x, Spot.dm f x, Spot.ddm f x⟩

section
open Cal

variable [Cal.ZoomTheory] {f bg : Point → Mat} {x : Point}

private def AtD (x : Point) (p : Fin 4) (f : Point → K) (a : K) : Prop :=
  nice f x ∧ D p f x = a

section
variable {p : Fin 4} {g k : Point → K} {a b : K}

private theorem AtD.add (h : AtD x p g a) (l : AtD x p k b) :
    AtD x p (fun y => g y + k y) (a + b) :=
  ⟨h.1.add l.1, by rw [D_add h.1 l.1, h.2, l.2]⟩

private theorem AtD.sub (h : AtD x p g a) (l : AtD x p k b) :
    AtD x p (fun y => g y - k y) (a - b) :=
  ⟨h.1.sub l.1, by rw [D_sub h.1 l.1, h.2, l.2]⟩

private theorem AtD.left (h : AtD x p g a) (c : K) :
    AtD x p (fun y => c * g y) (c * a) :=
  ⟨(nice_const _).mul h.1, by rw [D_const_mul _ h.1, h.2]⟩

private theorem AtD.mul (h : AtD x p g a) (l : AtD x p k b) :
    AtD x p (fun y => g y * k y) (a * k x + g x * b) :=
  ⟨h.1.mul l.1, by rw [D_mul h.1 l.1, h.2, l.2]⟩

private theorem AtD.sum {k : Point → Fin 4 → K} {b : Fin 4 → K}
    (h : ∀ i, AtD x p (fun y => k y i) (b i)) :
    AtD x p (fun y => ∑ i, k y i) (∑ i, b i) :=
  ⟨nice_sum fun i => (h i).1, by rw [D_sum]; simp only [(h _).2]; exact fun i => (h i).1⟩

end

private theorem atD_u (hf : niceM f x) (hd : (f x).det ≠ 0) (p i j) :
    AtD x p (fun y => (ofField f y).u i j) ((ofField f x).du p i j) :=
  ⟨hf.inv hd i j, congrArg (fun M : Mat => M i j) (Spot.dm_inv hf hd p)⟩

private theorem atD_gamma (hf : niceM f x) (hd : (f x).det ≠ 0) (p i j k) :
    AtD x p (fun y => (ofField f y).gamma i j k) ((ofField f x).dgamma p i j k) := by
  have h (i j k) : AtD x p (fun y => (ofField f y).d i j k)
      ((ofField f x).dd p i j k) :=
    ⟨Spot.nice_dm hf i j k, rfl⟩
  simp only [gamma, dgamma, dChrist, linChrist, christ, Pi.add_apply]
  rw [add_comm, ← mul_add, ← Finset.sum_add_distrib]
  exact (AtD.sum fun a => (atD_u hf hd p i a).mul
    (((h j k a).add (h k j a)).sub (h a j k))).left _

private theorem atD_tau (hf : niceM f x) (hd : (f x).det ≠ 0)
    (hb : niceM bg x) (hb' : (bg x).det ≠ 0) (p i) :
    let j := ofField f x
    let b := ofField bg x
    AtD x p (fun y => (ofField f y).tau (ofField bg y) i)
      (DeT.trace (j.du p) (j.gamma - b.gamma) i +
        DeT.trace j.u (j.dgamma p - b.dgamma p) i) := by
  simp only [tau, DeT.trace, ← Finset.sum_add_distrib]
  exact .sum fun _ => .sum fun _ => .mul (atD_u hf hd ..)
    (.sub (atD_gamma hf hd ..) (atD_gamma hb hb' ..))

theorem nice_w (hf : niceM f x) (hd : (f x).det ≠ 0)
    (hb : niceM bg x) (hb' : (bg x).det ≠ 0) :
    niceV (DeT.w f bg) x :=
  hf.mulVec fun i => (atD_tau hf hd hb hb' 0 i).1

theorem dv_w (hf : niceM f x) (hd : (f x).det ≠ 0)
    (hb : niceM bg x) (hb' : (bg x).det ≠ 0) :
    Spot.dv (DeT.w f bg) x = (ofField f x).dw (ofField bg x) := by
  funext p
  refine (Spot.dv_mulVec hf (fun i => (atD_tau hf hd hb hb' p i).1) p).trans ?_
  rw [dw]
  congr 2
  exact funext fun i => (atD_tau hf hd hb hb' p i).2

end

/-! ## Effect of a rank-one Hessian -/

def quad (c : Point) (H : Mat) : Jet :=
  { j with dd := j.dd - plane c H }

variable {j} {H : Mat}

def E (j : Jet) (c : Point) (H : Mat) := -(j.vol • symbol j.g j.u c H)
def G (j : Jet) (c : Point) (H : Mat) := gaugeSymbol j.u c H

theorem quad_ein (hg : IsMetric j.g) (hh : H.IsSymm) (Λ : K) (c : Point) :
    (j.quad c H).ein Λ = j.ein Λ + j.E c H := by
  have e := density_dd_add Λ j.vol j.g j.g⁻¹ j.d (j.dd - plane c H) (plane c H)
  rw [sub_add_cancel, linDensity_plane _ _ _ hg.inv.isSymm _ _ _ hh] at e
  rw [E, ← sub_eq_add_neg]
  exact (eq_sub_of_add_eq e.symm)

private theorem trace_add (u : Mat) (a b) :
    DeT.trace u (a+b) = DeT.trace u a + DeT.trace u b := by
  ext
  simp only [DeT.trace, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem trace_plane {u : Mat} (hu : u.IsSymm) (hh : H.IsSymm) (c : Point) (i) :
    DeT.trace u (christ u (-plane c H i)) = u *ᵥ (c i • gaugeSymbol u c H) := by
  ext
  simp only [DeT.trace, christ, Pi.neg_apply, plane, Matrix.neg_apply, Matrix.smul_apply,
    gaugeSymbol, pair, Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply, half]
  tensor_ring over ℚ [hu.apply, hh.apply]

theorem quad_dw (hg : IsMetric j.g) (hh : H.IsSymm) (c : Point) (i) :
    (j.quad c H).dw b i = j.dw b i + c i • j.G c H := by
  have l : (j.quad c H).dgamma i =
      j.dgamma i + christ j.g⁻¹ (-plane c H i) := by
    unfold dgamma dChrist linChrist
    change christ j.u (j.dd i - plane c H i) + _ = _
    rw [sub_eq_add_neg, (christ_linear _).map_add, add_right_comm]
    rfl
  rw [dw, l, add_sub_right_comm, trace_add, ← add_assoc, Matrix.mulVec_add, ← add_assoc]
  change j.dw b i + j.g *ᵥ DeT.trace j.g⁻¹ _ = _
  rw [trace_plane hg.inv.isSymm hh, Matrix.mulVec_mulVec, hg.mul_inv, Matrix.one_mulVec]
  rfl

/-! ## Inversion of the principal symbol

`down` converts density units to negative twice-Ricci units.
-/

variable (j)

def down (F : Mat) := (-j.vol⁻¹) • rev j.g j.g⁻¹ (raise j.g F)
def up (R : Mat) := (-j.vol) • raise j.g⁻¹ (rev j.g j.g⁻¹ R)

def sq (c : Point) := Strip.sq j.g c

/-- The impulse used in the radial correction. -/
def strike (c : Point) (F : Mat) (v : Point) :=
  (j.sq c)⁻¹ • (j.down F + sym c v)

/-- Reduced negative twice-Ricci defect. -/
def loss (c : Point) (H F : Mat) (v : Point) :=
  j.sq c • H - (j.down F + sym c v)

variable {j}

theorem loss_strike {c : Point} (hq : j.sq c ≠ 0) (H F : Mat) (v : Point) :
    j.loss c H F v = j.sq c • (H - j.strike c F v) := by
  rw [loss, strike, smul_sub, smul_inv_smul₀ hq]

theorem down_up (hg : IsMetric j.g) (hz : j.vol ≠ 0) (R) :
    j.down (j.up R) = R := by
  rw [down, up, raise_smul, hg.lower_raise, rev_smul, hg.rev_rev (Fintype.card_fin _),
    smul_smul, neg_mul_neg, inv_mul_cancel₀ hz, one_smul]

theorem up_down (hg : IsMetric j.g) (hz : j.vol ≠ 0) (F) :
    j.up (j.down F) = F := by
  rw [up, down, rev_smul, hg.rev_rev (Fintype.card_fin _), raise_smul, hg.raise_lower,
    smul_smul, neg_mul_neg, mul_inv_cancel₀ hz, one_smul]

theorem E_eq (j : Jet) (c : Point) (H) :
    j.E c H = j.up (j.sq c • H - sym c (j.G c H)) := by
  rw [up, neg_smul]
  rfl

theorem recover (hg : IsMetric j.g) (hz : j.vol ≠ 0) {c : Point} (hq : j.sq c ≠ 0) (H) :
    j.strike c (j.E c H) (j.G c H) = H := by
  rw [strike, E_eq, down_up hg hz, sub_add_cancel, inv_smul_smul₀ hq]

theorem E_sub (hg : IsMetric j.g) (hz : j.vol ≠ 0) (c : Point) (H F) (v : Point) :
    j.E c H - F = j.up (j.loss c H F v - sym c (j.G c H - v)) := by
  rw [loss, (sym_linear c).map_sub, ← sub_sub, sub_sub_sub_cancel_right,
    sub_right_comm, E_eq]
  conv => lhs; rhs; rw [← up_down hg hz F]
  simp only [up, rev_sub, raise_sub, smul_sub]

private theorem G_down (hg : IsMetric j.g) (c : Point) (F) :
    j.G c (j.down F) = (-j.vol⁻¹) • (j.g *ᵥ (F *ᵥ c)) := by
  rw [down, G, (gaugeSymbol_linear ..).map_smul, u, hg.gaugeSymbol_rev,
    hg.rev_rev (Fintype.card_fin _), raise, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ j.g,
    hg.mul_inv, Matrix.one_mulVec, Matrix.mulVec_mulVec]

private theorem G_sym (hg : IsMetric j.g) (c v : Point) :
    j.G c (sym c v) = j.sq c • v := by
  suffices ∀ m : Mat, m.IsSymm → gaugeSymbol m c (sym c v) = (c ⬝ᵥ (m *ᵥ c)) • v from
    this _ hg.inv.isSymm
  intro m hm
  ext
  simp only [gaugeSymbol, Matrix.mulVec, sym, Matrix.of_apply, pair, dotProduct,
    Pi.sub_apply, Pi.smul_apply, half]
  tensor_ring over ℚ [hm.apply]

/-- The gauge error is controlled by the reduced defect and flux. -/
theorem G_sub (hg : IsMetric j.g) (c : Point) (H F) (v : Point) :
    j.sq c • (j.G c H - v) = j.G c (j.loss c H F v) - j.vol⁻¹ • (j.g *ᵥ (F *ᵥ c)) := by
  have l : IsLinearMap K (j.G c) := gaugeSymbol_linear _ _
  rw [loss, l.map_sub, l.map_add, G_down hg, G_sym hg, l.map_smul, smul_sub, neg_smul]
  abel

end Jet

/-! ## Quantitative bookkeeping for differences -/

/-- Two values with a price bound and improved price on their difference. -/
structure Close {α : Type} [Prices α] [Sub α] (r p : ℝ) (a b : α) : Prop where
  left : Price p a
  right : Price p b
  error : Price (p+r) (a-b)

namespace Close
variable {r p q : ℝ}
variable {α : Type} [Prices α] [AddCommGroup α] [Module K α] [Arcs α] [Cart α]
  {a b c d : α}

theorem refl (h : Price p a) : Close r p a a :=
  ⟨h, h, by rw [sub_self]; exact .zero⟩

omit [Zoom] [Module K α] [Arcs α] [Cart α] in
theorem mono (h : Close r p a b) (l : q ≤ p) : Close r q a b :=
  ⟨h.left.mono l, h.right.mono l, h.error.mono (by price [l])⟩

theorem of_left (hr : 0 ≤ r) (ha : Price p a) (h : Price (p+r) (a-b)) : Close r p a b :=
  ⟨ha, by simpa using ha.sub (h.mono (by price [hr])), h⟩

theorem add (h : Close r p a b) (f : Close r p c d) : Close r p (a+c) (b+d) :=
  ⟨h.left.add f.left, h.right.add f.right,
    by rw [add_sub_add_comm]; exact h.error.add f.error⟩

theorem neg (h : Close r p a b) : Close r p (-a) (-b) :=
  ⟨h.left.neg, h.right.neg, by rw [← neg_sub']; exact h.error.neg⟩

theorem sub (h : Close r p a b) (f : Close r p c d) : Close r p (a-c) (b-d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add f.neg

theorem smul {x y : K} (h : Close r p x y) (f : Close r q a b) :
    Close r (p+q) (x • a) (y • b) := by
  refine ⟨h.left.smul f.left, h.right.smul f.right, ?_⟩
  rw [← sub_add_sub_cancel _ (y • a), ← sub_smul, ← smul_sub]
  exact ((h.error.smul f.left).mono (by price [])).add
    ((h.right.smul f.error).mono (by price []))

theorem mul {x y a b : K} (h : Close r p x y) (f : Close r q a b) :
    Close r (p+q) (x*a) (y*b) :=
  h.smul f

theorem sum {ι : Type} [Fintype ι] {a b : ι → α} (h : ∀ i, Close r p (a i) (b i)) :
    Close r p (∑ i, a i) (∑ i, b i) :=
  ⟨.sum fun i _ => (h i).left, .sum fun i _ => (h i).right,
    by rw [← Finset.sum_sub_distrib]; exact .sum fun i _ => (h i).error⟩

omit [Zoom] [Module K α] [Arcs α] [Cart α] in
theorem pi {a b : Fin 4 → α} (h : ∀ i, Close r p (a i) (b i)) :
    Close r p a b :=
  ⟨price_pi_iff.mpr fun i => (h i).left, price_pi_iff.mpr fun i => (h i).right,
    price_pi_iff.mpr fun i => (h i).error⟩

omit [Zoom] [Module K α] [Arcs α] [Cart α] in
theorem app {a b : Fin 4 → α} (h : Close r p a b) (i) : Close r p (a i) (b i) :=
  ⟨h.left.apply i, h.right.apply i, h.error.apply i⟩

variable {A B C D : Mat}

theorem mat (h : ∀ i j, Close r p (A i j) (B i j)) : Close r p A B :=
  pi fun i => pi (h i)

theorem entry (h : Close r p A B) (i j) : Close r p (A i j) (B i j) :=
  (app (a := A) (b := B) h i).app j

theorem mulMat (h : Close r p A B) (f : Close r q C D) : Close r (p+q) (A*C) (B*D) :=
  mat fun i j => sum fun k => (h.entry i k).mul (f.entry k j)

theorem mulVec (h : Close r p A B) {x y : Point} (f : Close r q x y) :
    Close r (p+q) (A *ᵥ x) (B *ᵥ y) :=
  pi fun i => sum fun j => (h.entry i j).mul (f.app j)

theorem pair (h : Close r p A B) (f : Close r q C D) :
    Close r (p+q) (EE.pair A C) (EE.pair B D) :=
  sum fun i => sum fun j => (h.entry i j).mul (f.entry i j)

theorem raise (h : Close r p A B) (f : Close r q C D) :
    Close r (p+q+p) (EE.raise A C) (EE.raise B D) :=
  (h.mulMat f).mulMat h

theorem det (h : Close r p A B) : Close r (4*p) A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  refine sum fun σ => ?_
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact ((refl (Price.intCast _)).mul
    ((((h.entry ..).mul (h.entry ..)).mul (h.entry ..)).mul (h.entry ..))).mono (by price [])

theorem price_inv (h : Price (-p) A) (d : Low p A.det) : Price (-4*p) A⁻¹ := by
  exact (h.matrix_invZ d).mono (by rw [Fintype.card_fin]; price [])

theorem inv (hp : 0 ≤ p) (h : Close r (-p) A B) (d : Low p A.det) (e : Low p B.det) :
    Close r (-9*p) A⁻¹ B⁻¹ := by
  have a := price_inv h.left d
  have b := price_inv h.right e
  refine ⟨a.mono (by price [hp]), b.mono (by price [hp]), ?_⟩
  rw [Matrix.inv_sub_inv, ← neg_sub A B]
  · zprice [h.error, a, b]
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
    exact iff_of_true d.ne_zero.isUnit e.ne_zero.isUnit

theorem vol (hp : 0 ≤ p) (h : Close r (-p) A B) (d : Low p A.det) :
    Close r (-5*p) (K.sqrt |A.det|) (K.sqrt |B.det|) := by
  refine ⟨h.det.left.abs.sqrt.mono (by price [hp]),
    h.det.right.abs.sqrt.mono (by price [hp]), ?_⟩
  have g : Price (4* -p + r)
      ((K.sqrt |A.det| + K.sqrt |B.det|) * (K.sqrt |A.det| - K.sqrt |B.det|)) := by
    rw [← sq_sub_sq, K.sq_sqrt (abs_nonneg _), K.sq_sqrt (abs_nonneg _)]
    exact h.det.error.of_abs_le (abs_abs_sub_abs_le_abs_sub ..)
  zprice +sign [g, d.abs.sqrt (abs_nonneg _), K.sqrt_nonneg |A.det|, K.sqrt_nonneg |B.det|, hp]

theorem price_half : Price 0 (EE.half : K) := by
  rw [EE.half, map_inv₀, map_ofNat]
  zprice []

theorem half_mul {x y : K} (h : Close r p x y) :
    Close r p (EE.half * x) (EE.half * y) :=
  ((refl price_half).mul h).mono (by price [])

theorem christ (h : Close r p A B) {x y : Fin 4 → Mat} (f : Close r q x y) :
    Close r (p+q) (EE.christ A x) (EE.christ B y) :=
  pi fun i => pi fun j => pi fun k => half_mul (sum fun a =>
    (h.entry i a).mul ((((f.app j).entry k a).add ((f.app k).entry j a)).sub
      ((f.app a).entry j k)))

theorem trace (h : Close r p A B) {x y} (f : Close r q x y) :
    Close r (p+q) (DeT.trace A x) (DeT.trace B y) :=
  pi fun k => sum fun i => sum fun j => (h.entry i j).mul (((f.app k).app i).app j)

end Close

namespace Jet

/-- Price profile of a jet. Fee `f` controls purely algebraic losses, baseline
rate `b` also accounts for derivatives. -/
structure Tame (f b : ℝ) (j : Jet) : Prop where
  fee : 0 ≤ f
  base : 0 ≤ b
  g : Price (-f) j.g
  det : Low f j.g.det
  d : Price (-b) j.d
  dd : Price (-2*b) j.dd

/-- Two tame jets with closeness. -/
structure Near (f b r : ℝ) (j k : Jet) : Prop where
  fee : 0 ≤ f
  base : 0 ≤ b
  det : Low f j.g.det
  det' : Low f k.g.det
  g : Close r (-f) j.g k.g
  d : Close r (-b) j.d k.d
  dd : Close r (-2*b) j.dd k.dd

variable {f b r : ℝ} {j k l l' : Jet}

theorem Tame.refl (h : Tame f b j) (r) : Near f b r j j :=
  ⟨h.fee, h.base, h.det, h.det, .refl h.g, .refl h.d, .refl h.dd⟩

namespace Near
variable (h : Near f b r j k)
include h

theorem u : Close r (-9*f) j.u k.u := h.g.inv h.fee h.det h.det'
theorem vol : Close r (-5*f) j.vol k.vol := h.g.vol h.fee h.det

theorem du (i) : Close r (-b-18*f) (j.du i) (k.du i) :=
  (h.u.raise (h.d.app i)).neg.mono (by price [])

theorem gamma : Close r (-b-9*f) j.gamma k.gamma :=
  (h.u.christ h.d).mono (by price [])

theorem dgamma (i) : Close r (-2*b-18*f) (j.dgamma i) (k.dgamma i) :=
  ((h.u.christ (h.dd.app i)).mono (by price [h.fee])).add (((h.du i).christ h.d).mono (by price []))

private theorem tau (hb : Near f b r l l') :
    Close r (-b-18*f) (j.tau l) (k.tau l') :=
  (h.u.trace (h.gamma.sub hb.gamma)).mono (by price [])

theorem w (hb : Near f b r l l') :
    Close r (-b-19*f) (j.w l) (k.w l') :=
  (h.g.mulVec (h.tau hb)).mono (by price [])

theorem dw (hb : Near f b r l l') :
    Close r (-2*b-28*f) (j.dw l) (k.dw l') := by
  refine Close.pi fun i => ((((h.d.app i).mulVec (h.tau hb)).mono
    (by price [h.fee]))).add ?_
  have t := (h.du i).trace (h.gamma.sub hb.gamma)
  have s := h.u.trace ((h.dgamma i).sub (hb.dgamma i))
  exact (h.g.mulVec (t.add (s.mono (by price [])))).mono (by price [])

private theorem riemann (a b' c d) :
    Close r (-2*b-18*f)
      (riemannUp j.u j.d j.dd a b' c d) (riemannUp k.u k.d k.dd a b' c d) := by
  have dg i x y z := (((h.dgamma i).app x).app y).app z
  have g x y z := ((h.gamma.app x).app y).app z
  exact ((dg ..).sub (dg ..)).add (Close.sum fun i =>
    (((g a c i).mul (g i d b')).sub ((g a d i).mul (g i c b'))).mono (by price []))

theorem ein {Λ : K} (hΛ : Price (-f) Λ) :
    Close r (-2*b-51*f) (j.ein Λ) (k.ein Λ) := by
  have ric : Close r (-2*b-18*f)
      (ricci j.u j.d j.dd) (ricci k.u k.d k.dd) :=
    .mat fun a c => .sum fun i => h.riemann i a i c
  have scalar := (h.u.pair ric).half_mul
  have t := (Close.refl (r := r) hΛ).mono (q := -9*f+(-2*b-18*f)) (by price [h.fee, h.base])
  have s := (t.sub scalar).smul h.g
  have e := (ric.mono (q := -9*f+(-2*b-18*f)+ -f) (by price [h.fee])).add s
  exact (((Close.refl (p := 0) (a := (2:K)) (by zprice [])).mul h.vol).smul
    (h.u.raise e)).mono (by price [])

end Near

/-! ## Noncharacteristic estimates -/

variable {p q : ℝ} {c v : Point} {F : Mat}

theorem price_sym (h : Price p c) (l : Price q v) : Price (p+q) (sym c v) :=
  price_matrix_iff.mpr fun i j => ((h.apply i).mul (l.apply j)).add
    (((l.apply i).mul (h.apply j)).mono (by price []))

theorem price_pair {A : Mat} (h : Price p A) (l : Price q F) :
    Price (p+q) (pair A F) :=
  ((Close.refl (r := 0) h).pair (.refl l)).left

/-- Mild fee losses for a metric with a noncharacteristic normal. -/
structure Safe (f : ℝ) (j : Jet) (c : Point) : Prop where
  fee : 0 ≤ f
  g : Price (-f) j.g
  symm : j.g.IsSymm
  det : Low f j.g.det
  normal : Price (-f) c
  sq : Low f (j.sq c)

namespace Safe
variable (h : Safe f j c)
include h

theorem metric : IsMetric j.g := ⟨h.symm, h.det.ne_zero.isUnit⟩
theorem inv : Price (-4*f) j.g⁻¹ := Close.price_inv h.g h.det
theorem low_vol : Low (f/2) j.vol := h.det.abs.sqrt (abs_nonneg _)

theorem vol : Price (-5*f) j.vol :=
  ((Close.refl (r := 0) h.g).vol h.fee h.det).left

theorem high_sq : Price (-6*f) (j.sq c) := by
  unfold Jet.sq Strip.sq
  zprice [h.inv, h.normal]

theorem reverse (l : Price p F) :
    Price (p-5*f) (rev j.g j.g⁻¹ F) := by
  unfold rev
  zprice [l, h.fee, Close.price_half, h.g, price_pair h.inv l]

theorem up (l : Price p F) : Price (p-18*f) (j.up F) := by
  unfold Jet.up raise
  zprice [h.inv, h.vol, h.reverse l]

theorem down (l : Price p F) : Price (p-8*f) (j.down F) := by
  have l' : Price (p-2*f) (raise j.g F) := by
    unfold raise
    zprice [l, h.g]
  unfold Jet.down
  zprice [h.low_vol, h.reverse l', h.fee]

theorem strike (l : Price p F) (m : Price p v) :
    Price (p-9*f) (j.strike c F v) := by
  unfold Jet.strike
  zprice [h.sq, h.down l, price_sym h.normal m, h.fee]

theorem recover {H : Mat} (e : Price p (j.E c H)) (g : Price p (j.G c H)) :
    Price (p-9*f) H := by
  have l := h.strike e g
  rwa [Jet.recover h.metric h.low_vol.ne_zero h.sq.ne_zero] at l

theorem gauge (l : Price p F) : Price (p-5*f) (j.G c F) := by
  unfold G u gaugeSymbol
  zprice [l, h.inv, h.normal, Close.price_half, price_pair h.inv l]

/-- Given the proposed impulse `H`, check what the principal symbol produces.
Only a small remainder if the flux and impulse error are small. -/
theorem remainder {H : Mat} (hF : Price p (F *ᵥ c)) (hH : Price p (H - j.strike c F v)) :
    Price (p-12*f) (j.G c H - v) ∧ Price (p-31*f) (j.E c H - F) := by
  have hs : Price (p-6*f) (j.loss c H F v) := by
    rw [loss_strike h.sq.ne_zero]
    zprice [h.high_sq, hH]
  have g : Price (p-12*f) (j.G c H - v) := by
    have g : Price (p-11*f) (j.sq c • (j.G c H - v)) := by
      rw [G_sub h.metric _ _ F]
      zprice [h.gauge hs, h.low_vol, h.g, hF, h.fee]
    zprice [g, h.sq]
  refine ⟨g, ?_⟩
  rw [E_sub h.metric h.low_vol.ne_zero _ _ _ v]
  have l : Price (p-13*f) (j.loss c H F v - sym c (j.G c H - v)) := by
    zprice [hs, price_sym h.normal g, h.fee]
  exact (h.up l).mono (by price [])

end Safe

/-- Small perturbations do not affect the noncharacteristic condition. -/
theorem safe_of_close (h : Safe f j c) (hk : k.g.IsSymm)
    (hp : 20*f < p) (l : Price p (k.g - j.g)) : Safe f k c := by
  have hf := h.fee
  have kpay : Price (-f) k.g := by
    rw [← sub_add_cancel k.g j.g]
    exact (l.mono (by price [hf, hp])).add h.g
  have d : Close p (-f) k.g j.g := ⟨kpay, h.g, l.mono (by price [hf])⟩
  have dk : Low f k.g.det := by zprice [h.det, d.det.error, hf, hp]
  refine ⟨hf, kpay, hk, dk, h.normal, ?_⟩
  have e := (d.inv hf dk h.det).error
  have a : Price (p-11*f) (k.sq c - j.sq c) := by
    rw [sq, sq, Strip.sq, Strip.sq, ← dotProduct_sub, ← Matrix.sub_mulVec]
    zprice [h.normal, e]
  zprice [a, h.sq, hf, hp]

end Jet
end

section
namespace Strip
open ZoomCalc EE.Spot
open scoped Matrix

variable [Zoom] {s : Strip} {x : Point} {p q : ℝ}
  {f g k bg F : Point → Mat} {b : Point → Point}

/-! ## Using the symbol in the strip -/

theorem Sound.safe (h : s.Sound g) (hs : s.Short) (hx : x ∈ s.zone) :
    Jet.Safe s.fee (.ofField g x) (s.c x) :=
  ⟨hs.fee.le, h.pay x hx, h.symm x hx, h.det x hx, hs.pay_c x hx, h.normal x hx⟩

theorem Sound.mild (h : s.Sound g) : MildOn s.fee s.base s.zone g :=
  ⟨h.nice, h.pay, h.det, h.pay_d, h.pay_dd⟩

theorem tame (hs : s.Short) (h : MildOn s.fee s.base s.zone f) (hx : x ∈ s.zone) :
    Jet.Tame s.fee s.base (.ofField f x) :=
  ⟨hs.fee.le, hs.base, h.pay x hx, h.det x hx, h.pay_d x hx,
    (h.pay_dd x hx).mono (by price [])⟩

theorem Sound.pay_christ (h : s.Sound g) (hs : s.Short) :
    s.Pays (-s.base - 100*s.fee) (christ g) :=
  fun _ hx => (((tame hs h.mild hx).refl 0).gamma.left).mono (by price [hs.fee])

theorem Short.price_impulse (hs : s.Short) (hg : s.Sound g) (ht : s.Target p F b) :
    s.Pays (p-9*s.fee) (s.impulse g F b) :=
  fun x hx => (hg.safe hs hx).strike (ht.pay x hx) (ht.pay_b x hx)

variable [Cal.ZoomTheory]

theorem nice_w (hf : MildOn s.fee s.base s.zone f) (hb : MildOn s.fee s.base s.zone bg)
    (hx : x ∈ s.zone) : Cal.niceV (DeT.w f bg) x :=
  Jet.nice_w (hf.nice x hx) (hf.det x hx).ne_zero (hb.nice x hx) (hb.det x hx).ne_zero

theorem dv_w (hf : MildOn s.fee s.base s.zone f) (hb : MildOn s.fee s.base s.zone bg)
    (hx : x ∈ s.zone) :
    dv (DeT.w f bg) x = (Jet.ofField f x).dw (.ofField bg x) :=
  Jet.dv_w (hf.nice x hx) (hf.det x hx).ne_zero (hb.nice x hx) (hb.det x hx).ne_zero

omit [Cal.ZoomTheory] in
theorem Reg.nice (h : s.Reg k) (hs : s.Short) (hx : x ∈ s.zone) : Cal.niceM k x :=
  Cal.niceM_zoom.mpr (h.atZ hs hx)

/-- Data for comparing `f` and `f + k`. No target hypothesis needed:
we evaluate the resulting changes. -/
structure Step (s : Strip) (f k : Point → Mat) (p : ℝ) : Prop where
  short : s.Short
  base : s.Sound f
  new : s.Sound (f+k)
  floor : -2*s.base-100*s.fee ≤ p
  launch : s.Launch p k
  nn : s.Pays p (s.N (s.N k))

def head (s : Strip) (k : Point → Mat) := s.N (s.N k)

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

namespace Step

variable (h : s.Step f k p)
include h

omit [Cal.ZoomTheory] [IntegrationTheory] in
theorem symm_head : s.SymmOn (s.head k) := by
  have hy : s.SymmOn k := by
    intro y hy
    rw [← add_sub_cancel_left (f y) (k y)]
    exact (h.new.symm y hy).sub (h.base.symm y hy)
  exact hy.NN h.short h.launch.reg

/-- The new jet is close to the old jet with just its Hessian changed
by the rank-one model. This comparison includes zeroth and first
derivatives with the better prices needed in the lower-order terms. -/
theorem near (hx : x ∈ s.zone) :
    Jet.Near s.fee s.base (p + 2*s.base + 8000*s.fee) (.ofField (f+k) x)
      ((Jet.ofField f x).quad (s.c x) (s.head k x)) := by
  have hf := h.short.fee
  have hl := h.short.len
  have hr : 0 ≤ p + 2*s.base + 8000*s.fee := by price [hf, h.floor]
  have t := tame h.short h.new.mild hx
  have b := h.launch.band h.short h.nn
  refine ⟨t.fee, t.base, t.det, h.base.det x hx,
    .of_left hr t.g ?_, .of_left hr t.d ?_, .of_left hr t.dd ?_⟩
  · change Price _ (f x + k x - f x)
    rw [add_sub_cancel_left]
    exact (b.pay x hx).mono (by price [hf, hl])
  · change Price _ (dm (fun y => f y + k y) x - dm f x)
    rw [dm_add (h.base.nice x hx) (h.launch.reg.nice h.short hx), add_sub_cancel_left]
    exact (b.pay_d x hx).mono (by price [hf, hl])
  · have e : EE.plane (s.c x) (s.head k x) = -normalSq (s.c x) (s.head k x) := by
      funext i j
      rw [EE.plane, neg_smul, mul_smul]
      rfl
    change Price _ (ddm (fun y => f y + k y) x -
      (ddm f x - EE.plane (s.c x) (s.head k x)))
    rw [ddm_add (h.base.nice x hx) (h.launch.reg.nice h.short hx),
      e, sub_neg_eq_add, add_sub_add_left_eq_sub]
    exact (h.launch.shape h.short h.nn x hx).mono (by price [])

theorem density {Λ : K} (hΛ : Price (-s.fee) Λ) (hx : x ∈ s.zone) :
    Price (p+7000*s.fee)
      (ein Λ (f+k) x - ein Λ f x - (Jet.ofField f x).E (s.c x) (s.head k x)) := by
  have e := ((h.near hx).ein hΛ).error
  rw [Jet.quad_ein (h.base.safe h.short hx).metric (h.symm_head x hx), ← sub_sub] at e
  exact e.mono (by price [h.short.fee])

theorem gauge_d (hb : MildOn s.fee s.base s.zone bg) (hx : x ∈ s.zone) (i) :
    Price (p+7000*s.fee)
      (dv (DeT.w (f+k) bg - DeT.w f bg) x i -
        s.c x i • (Jet.ofField f x).G (s.c x) (s.head k x)) := by
  have e := ((h.near hx).dw ((tame h.short hb hx).refl _)).error.apply i
  rw [Pi.sub_apply, Jet.quad_dw _ (h.base.safe h.short hx).metric (h.symm_head x hx),
    ← sub_sub, ← dv_w h.new.mild hb hx, ← dv_w h.base.mild hb hx, ← Pi.sub_apply,
    ← dv_sub (nice_w h.new.mild hb hx) (nice_w h.base.mild hb hx)] at e
  exact e.mono (by price [h.short.fee])

theorem gauge (hb : MildOn s.fee s.base s.zone bg) (hx : x ∈ s.zone) :
    Price (p+6000*s.fee)
      (s.N (DeT.w (f+k) bg - DeT.w f bg) x - (Jet.ofField f x).G (s.c x) (s.head k x)) := by
  let gap := DeT.w (f+k) bg - DeT.w f bg
  have w : HolAt gap x := (Cal.niceV_zoom.mp (nice_w h.new.mild hb hx)).sub
    (Cal.niceV_zoom.mp (nice_w h.base.mild hb hx))
  let sym := (Jet.ofField f x).G (s.c x) (s.head k x)
  have e : s.N gap x - sym = ∑ i, s.n x i • (dv gap x i - s.c x i • sym) := by
    rw [dv_eq w, N, difZ_sum_D w]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    rw [← dotProduct, dotProduct_comm, h.short.normed x hx, one_smul]
  rw [e]
  exact .sum fun i _ => (((h.short.pay_n x hx).apply i).smul
    (h.gauge_d hb hx i)).mono (by price [h.short.fee])

end Step

/-! ## Correction -/

section

variable (hs : s.Short) (hg : s.Sound g) (ht : s.Target p F b)
  (hk : s.Primitive p (s.impulse g F b) k)

include hs hg ht hk

omit [Cal.ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] in
theorem Primitive.nn : s.Pays (p-9*s.fee) (s.head k) := by
  intro x hx
  rw [← sub_add_cancel (s.head k x) (s.impulse g F b x)]
  exact ((hk.residual x hx).mono (by price [hs.fee])).add (hs.price_impulse hg ht x hx)

omit [Cal.ZoomTheory] in
theorem Primitive.band : s.Band (p-1000*s.fee) k := by
  have hn := hk.nn hs hg ht
  exact (((hk.launch hs).mono (by price [hs.fee])).band hs hn).mono (by price [hs.fee])

variable (hp : 1000*s.fee ≤ p)
include hp

theorem Primitive.step : s.Step g k (p-9*s.fee) := by
  have hf := hs.fee
  have hl := hs.len
  have hb := hs.base
  have band := hk.band hs hg ht
  refine ⟨hs, hg, ?_, by price [hf, hb, hp], (hk.launch hs).mono (by price [hf]),
    hk.nn hs hg ht⟩
  have safe x (hx : x ∈ s.zone) : Jet.Safe s.fee (.ofField (g+k) x) (s.c x) := by
    have pp : 20*s.fee < p-1000*s.fee + 2*s.len := by price [hf, hl, hb, hp]
    refine Jet.safe_of_close (hg.safe hs hx) ((hg.symm x hx).add (hk.symm x hx)) pp ?_
    change Price _ (g x + k x - g x)
    rw [add_sub_cancel_left]
    exact band.pay x hx
  refine ⟨fun x hx => (hg.nice x hx).add (hk.reg.nice hs hx),
    fun x hx => (safe x hx).symm, fun x hx => (safe x hx).det,
    fun x hx => (safe x hx).sq, fun x hx => (safe x hx).g, ?_, ?_⟩
  · intro x hx
    rw [Pi.add_def, dm_add (hg.nice x hx) (hk.reg.nice hs hx)]
    exact (hg.pay_d x hx).add ((band.pay_d x hx).mono (by price [hf, hl, hb, hp]))
  · intro x hx
    rw [Pi.add_def, ddm_add (hg.nice x hx) (hk.reg.nice hs hx)]
    exact (hg.pay_dd x hx).add ((band.pay_dd x hx).mono (by price [hb, hp]))

theorem Primitive.success {Λ : K} (hΛ : Price (-s.fee) Λ) : s.Success Λ p g F k := by
  have step := hk.step hs hg ht hp
  refine ⟨hk.band hs hg ht, step.new, ?_⟩
  intro x hx
  change Price _ (ein Λ (g+k) x - ein Λ g x - F x)
  rw [← sub_add_sub_cancel (ein Λ (g+k) x - ein Λ g x)
    ((Jet.ofField g x).E (s.c x) (s.head k x)) (F x)]
  have e := (hg.safe hs hx).remainder (H := s.head k x) (F := F x) (v := b x)
    (ht.flux x hx) (hk.residual x hx)
  exact ((step.density hΛ hx).mono (by price [hs.fee])).add (e.2.mono (by price [hs.fee]))

theorem Primitive.gauge (hb : MildOn s.fee s.base s.zone bg) :
    s.Pays (p+5000*s.fee) (s.N (DeT.w (g+k) bg - DeT.w g bg) - b) := by
  intro x hx
  rw [Pi.sub_apply, ← sub_add_sub_cancel _ ((Jet.ofField g x).G (s.c x) (s.head k x))]
  have e := (hg.safe hs hx).remainder (H := s.head k x) (F := F x) (v := b x)
    (ht.flux x hx) (hk.residual x hx)
  exact (((hk.step hs hg ht hp).gauge hb hx).mono (by price [hs.fee])).add
    (e.1.mono (by price [hs.fee]))

end

/-! ## Comparison in a short chamber -/

section

variable (hs : s.Short) (hf : s.Sound f) (hg : s.Sound (f+k)) (hr : s.Reg k)
include hs hf hg hr

omit [TransferTheory] [FilterTheory] [IntegrationTheory] in
private theorem floor : s.Pays (-2*s.base - 2*s.fee) (s.head k) := by
  intro x hx
  have hk := hr.atZ hs hx
  have hn := hs.n.atZ hs hx
  have hd : ∀ i, Price (-s.base) (Cal.D i k x) := by
    have h := (hg.pay_d x hx).sub (hf.pay_d x hx)
    rw [Pi.add_def, dm_add (hf.nice x hx) (hr.nice hs hx), add_sub_cancel_left, dm_eq hk] at h
    exact h.apply
  have hdd : ∀ i j, Price (-(2*s.base)) (Cal.D i (Cal.D j k) x) := by
    have h := (hg.pay_dd x hx).sub (hf.pay_dd x hx)
    rw [Pi.add_def, ddm_add (hf.nice x hx) (hr.nice hs hx), add_sub_cancel_left,
      ddm_eq hk] at h
    exact fun i => (h.apply i).apply
  have hp := hs.pay_n x hx
  rw [head, N, difZ_N_sum hk hn]
  exact Price.add (.sum fun i _ =>
    ((hp.apply i).smul (price_difZ (holAt_D hk i) hp (fun j => hdd j i))).mono (by price []))
    ((price_difZ hk (price_difZ hn hp (hs.price_Dn hx)) hd).mono (by price [hs.fee]))

end

/-- Comparison estimate. -/
theorem compare (hs : s.Short) (hb : MildOn s.fee s.base s.zone bg)
    (hf : s.Sound f) (hg : s.Sound g) (hr : s.Reg (g-f))
    {Λ : K} (hΛ : Price (-s.fee) Λ)
    (he : s.Pays p (ein Λ g - ein Λ f))
    (hgauge : s.Pays p (dv (DeT.w g bg - DeT.w f bg)))
    (h0 : s.AtInlet (p + 3*s.len) (g-f))
    (h1 : s.AtInlet (p + 3*s.len) (dm (g-f)))
    (h2 : s.AtInlet (p + 3*s.len) (ddm (g-f))) :
    s.Pays p (g-f) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = f+k := ⟨g-f, (add_sub_cancel ..).symm⟩
  rw [add_sub_cancel_left] at hr h0 h1 h2 ⊢
  have hl := hs.len
  have hf' := hs.fee
  have hb' := hs.base
  have launch : s.Launch p k := by
    refine ⟨hr, h0.mono (by price [hl, hf', hb']), fun i x hx => ?_, fun i j x hx => ?_⟩
    · have h := h1 x hx
      rw [dm_eq (hr.atZ hs (hs.inlet hx))] at h
      exact (h.apply i).mono (by price [hl, hf', hb'])
    · have hk := hr.atZ hs (hs.inlet hx)
      have h := h2 x hx
      rw [ddm_eq hk] at h
      rw [T_eq _ _ (holAt_D hk j)]
      exact (price_difZ (holAt_D hk j) (hs.price_tangent (hs.inlet hx) i)
        (fun l => (h.apply l).apply j)).mono (by price [hl, hf', hb'])
  have low := floor hs hf hg hr
  -- Bootstrap on the double normal derivative. At each step evaluate
  -- the principal symbol and invert, using the target estimates.
  suffices hn : s.Pays (p - 20*s.fee) (s.head k) from
    ((launch.mono (by price [hf'])).band hs hn).pay.mono (by price [hl, hf', hb'])
  refine improve (P := fun r => s.Pays r (s.head k)) hf' ⟨_, low⟩ ?_
  intro r q hq hqr old
  rcases le_total q (-2*s.base - 2*s.fee) with lo|hi
  · exact low.mono lo
  have step : s.Step f k (q - s.fee) :=
    ⟨hs, hf, hg, by price [hi, hf'], launch.mono (by price [hq, hf']), old.mono (by price [hqr])⟩
  intro x hx
  apply Price.mono ((hf.safe hs hx).recover (p := q + 9*s.fee) ?_ ?_) (by price [])
  · rw [← sub_sub_cancel (ein Λ (f+k) x - ein Λ f x) ((Jet.ofField f x).E _ _)]
    exact ((he x hx).mono (by price [hq, hf'])).sub
      ((step.density hΛ hx).mono (by price [hf']))
  · have w : HolAt (DeT.w (f+k) bg - DeT.w f bg) x :=
      (Cal.niceV_zoom.mp (nice_w hg.mild hb hx)).sub
        (Cal.niceV_zoom.mp (nice_w hf.mild hb hx))
    have g := hgauge x hx
    rw [dv_eq w] at g
    rw [← sub_sub_cancel (s.N (DeT.w (f+k) bg - DeT.w f bg) x)
      ((Jet.ofField f x).G _ _)]
    exact ((price_difZ w (hs.pay_n x hx) g.apply).mono (by price [hq, hf'])).sub
      ((step.gauge hb hx).mono (by price [hf']))

/-! ## Ordinary comparison on a disc -/

omit [TransferTheory] [FilterTheory] [IntegrationTheory]
variable {w : ℝ}

omit [Cal.ZoomTheory] in
theorem cauchy (hf : Hol f (disc w x)) (hp : ∀ y ∈ disc w x, Price p (f y)) :
    Price (p-w) (dm f x) ∧ Price (p-2*w) (ddm f x) := by
  have hx : x ∈ disc w x := by simp
  have hd (i y) (hy : y ∈ disc w x) : Price (p-w) (Cal.D i f y) :=
    (hf.price_difZ_disc hp hy (price_unit i)).mono (by price [])
  have hx' : HolAt f x := ⟨_, hf⟩
  rw [dm_eq hx', ddm_eq hx']
  refine ⟨price_pi_iff.mpr fun i => hd i x hx,
    price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => ?_⟩
  have hd' : Hol (Cal.D j f) (disc w x) := hf.hol_difZ_const (.disc ..) _
  exact (hd'.price_difZ_disc (hd j) hx (price_unit i)).mono (by price [])

omit [Cal.ZoomTheory] in
theorem tame_disc (hw : 0 ≤ w)
    (h : Hol f (disc w x) ∧ ∀ y ∈ disc w x, Price 0 (f y) ∧ Low 0 (f y).det) :
    Jet.Tame 0 w (.ofField f x) := by
  have h' := cauchy h.1 (fun y hy => (h.2 y hy).1)
  have v := h.2 x (by simp)
  exact ⟨le_rfl, hw, v.1.mono (by price []), v.2,
    h'.1.mono (by price []), h'.2.mono (by price [])⟩

theorem disc_compare {bg f g : Point → Mat} {w : ℝ} (hw : 0 ≤ w) {x : Point}
    (hcost : ∀ m : Point → Mat, m = bg ∨ m = f ∨ m = g →
      Hol m (disc w x) ∧ ∀ y ∈ disc w x, Price 0 (m y) ∧ Low 0 (m y).det)
    {p : ℝ} (h : ∀ y ∈ disc w x, Price p ((g-f) y)) :
    Price (p-w) (dm (g-f) x) ∧
    Price (p-2*w) (ddm (g-f) x) ∧
    Price (p-w) ((DeT.w g bg - DeT.w f bg) x) ∧
    Price (p-2*w) (dv (DeT.w g bg - DeT.w f bg) x) ∧
    ∀ Λ, Price 0 Λ → Price (p-2*w) ((ein Λ g - ein Λ f) x) := by
  have f0 := hcost f (.inr (.inl rfl))
  have g0 := hcost g (.inr (.inr rfl))
  have b0 := hcost bg (.inl rfl)
  have ft := tame_disc hw f0
  have gt := tame_disc hw g0
  have bt := tame_disc hw b0
  have hf : Cal.niceM f x := Cal.niceM_zoom.mpr ⟨_, f0.1⟩
  have hg : Cal.niceM g x := Cal.niceM_zoom.mpr ⟨_, g0.1⟩
  have hb : Cal.niceM bg x := Cal.niceM_zoom.mpr ⟨_, b0.1⟩
  have hd := cauchy (g0.1.sub f0.1) h
  refine ⟨hd.1, hd.2, ?_⟩
  rw [dm_sub hg hf, ddm_sub hg hf] at hd
  have j : Jet.Near 0 w p (.ofField g x) (.ofField f x) :=
    ⟨le_rfl, hw, gt.det, ft.det,
      ⟨gt.g, ft.g, (h x (by simp)).mono (by price [])⟩,
      ⟨gt.d, ft.d, hd.1.mono (by price [])⟩,
      ⟨gt.dd, ft.dd, hd.2.mono (by price [])⟩⟩
  refine ⟨(j.w (bt.refl p)).error.mono (by price []), ?_,
    fun Λ hΛ => (j.ein (hΛ.mono (by price []))).error.mono (by price [])⟩
  rw [Pi.sub_def, dv_sub (Jet.nice_w hg gt.det.ne_zero hb bt.det.ne_zero)
    (Jet.nice_w hf ft.det.ne_zero hb bt.det.ne_zero),
    Jet.dv_w hg gt.det.ne_zero hb bt.det.ne_zero,
    Jet.dv_w hf ft.det.ne_zero hb bt.det.ne_zero]
  exact (j.dw (bt.refl p)).error.mono (by price [])

end Strip
end

section

open ZoomCalc

theorem correction [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [Cal.ZoomTheory] : Theory where
  flux_improves hs _ _ hg hy hf _ h hd he :=
    hs.flux_improves (hg.pay_christ hs) hy hf h hd he
  succeeds hs _ hΛ _ _ _ _ _ hp hg ht hk := hk.success hs hg ht hp hΛ

theorem correctionGauge [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [Cal.ZoomTheory] : Gauged where
  gauge hs _ _ _ _ _ hp hg ht hk _ hb :=
    (hk.gauge hs hg ht hp hb.mild).mono (by price [hs.fee])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Radial.correction
  SmoothBranching.ADS.Ext.Room.Radial.correctionGauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial
