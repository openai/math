module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Cylinder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# The spectral algebra for the reductions

Stable under nonlinear small shifts via Taylor expansion and convolution.
Mixed equation solver and Fourier homological step. See ADS `ttorus`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KRing

section
open ZoomCalc

-- We use the Zoom theories as a package throughout the solver.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

variable [Zoom] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]

abbrev Ang := Triple K
abbrev Act := Ang → E → E
abbrev Fn := E → K

def Scale (r : K) : Prop := 0 < r ∧ ExactPrice 0 r

structure Arena where
  s : Rig K
  U : Set E
  B : ℝ
  w : E → ℝ
  near : E → Set E
  allow : E → Set Ang
  ann : 0 < B
  wnn : ∀ ⦃z⦄, z ∈ U → 0 ≤ w z
  wide : ∀ ⦃z⦄, z ∈ U → disc B z ⊆ near z
  sub : ∀ ⦃z⦄, z ∈ U → near z ⊆ U
  trans : ∀ ⦃z y⦄, z ∈ U → y ∈ near z → near y = near z
  wn : ∀ ⦃z y⦄, z ∈ U → y ∈ near z → w y = w z
  allow_near : ∀ ⦃z y⦄, z ∈ U → y ∈ near z → allow y = allow z
  act : ∀ ⦃z⦄, z ∈ U → ∀ a, s.act a z ∈ U
  zoom : ∀ ⦃z r⦄, z ∈ U → Scale r → Plate.zoom r z ∈ U
  zero : ∀ ⦃z⦄, z ∈ U → 0 ∈ allow z
  plus : ∀ ⦃z n k⦄, z ∈ U → n ∈ allow z → k ∈ allow z → n+k ∈ allow z
  cheap : ∀ ⦃z n⦄, z ∈ U → n ∈ allow z → Price 0 n

structure Good (A : Arena) (f : Fn) : Prop where
  lifts : LiftsOn f A.U
  hol : ∀ ⦃z⦄, z ∈ A.U → Hol f (A.near z)
  bound : ∃ p, ∀ z ∈ A.U, Price p (f z)
  deck : ∀ ⦃z⦄, z ∈ A.U → ∀ ⦃a⦄, CartInt a → f (A.s.act a z) = f z
  quiet : ∀ ⦃z⦄, z ∈ A.U → ∀ ⦃n⦄, CartInt n → n ∉ A.allow z →
    mode A.s.act f n z = 0

section
variable (s : Rig K)

def hop : Ang →ₗ[K] E where
  toFun a := s.act a 0
  map_add' a b := by
    refine Prod.ext ?_ ?_
    · funext i; fin_cases i <;> simp [Rig.act, Rig.translate, move] <;> kring
    · exact (zero_add _).symm
  map_smul' r a := by
    refine Prod.ext ?_ ?_
    · funext i; fin_cases i <;> simp [Rig.act, Rig.translate, move] <;> kring
    · exact (smul_zero _).symm

theorem act_eq (a z) : s.act a z = z + hop s a := by
  simp [hop, Rig.act, Rig.translate, move, Prod.ext_iff]

theorem act_add (a b z) : s.act (a+b) z = s.act a (s.act b z) := by
  simp only [act_eq, map_add]; abel

theorem lifts_act (z) : Lifts (fun a => s.act a z) := by
  simp only [act_eq]
  exact .add (.const _) (.linear .id _)

end

variable {A : Arena} {f g : Fn} {z y : E} {p q : ℝ} {n : Ang}

theorem mode_sub (C : Act) (f g : Fn) (n z) :
    mode C (f - g) n z = mode C f n z - mode C g n z := by
  simp only [mode, Pi.sub_apply, KC.ofK_sub, fourierCoeffZ_sub]

variable (A) in
theorem Arena.around (hz : z ∈ A.U) : disc A.B z ⊆ A.U :=
  Set.Subset.trans (A.wide hz) (A.sub hz)

theorem lifts_orbit (h : LiftsOn f A.U) (hz : z ∈ A.U) :
    Lifts (fun a => KC.ofK (f (A.s.act a z))) :=
  (h.comp (lifts_act _ _) (fun _ _ => A.act hz _)).ofK

namespace Good

theorem disc (h : Good A f) (hz : z ∈ A.U) : Hol f (ZoomCalc.disc A.B z) :=
  (h.hol hz).mono (A.wide hz)

theorem holAt (h : Good A f) (hz : z ∈ A.U) : HolAt f z := ⟨_, h.disc hz⟩

theorem allow (h : Good A f) (hz : z ∈ A.U) (hn : CartInt n)
    (live : mode A.s.act f n z ≠ 0) : n ∈ A.allow z :=
  by_contra fun bad => live (h.quiet hz hn bad)

theorem periodic (h : Good A f) (hz : z ∈ A.U) :
    PeriodicZ (fun a => KC.ofK (f (A.s.act a z))) := by
  intro a n hn
  dsimp only
  rw [add_comm, act_add, h.deck (A.act hz _) hn]

theorem grid (h : Good A f) (hz : z ∈ A.U) :
    GridSupportZ (fourierCoeffZ (fun a => KC.ofK (f (A.s.act a z)))) :=
  ⟨0, fun _ hn live => A.cheap hz (h.allow hz hn live)⟩

theorem limit (h : ∀ p, ∃ g : Fn, Good A g ∧ ∀ z ∈ A.U, Price p (f z - g z)) :
    Good A f := by
  have l : LiftsOn f A.U := .limit fun p => by
    obtain ⟨g, hg, e⟩ := h p
    exact ⟨g, hg.lifts, fun _ hz => (e _ hz).sub_symm⟩
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · intro z hz a ha m
    refine arc_of_approx fun _ hr p => ?_
    obtain ⟨g, hg, e⟩ := h p
    exact ⟨_, hg.hol hz ha m, fun _ ht => e _ (A.sub hz (m (ht.high hr)))⟩
  · obtain ⟨g, hg, e⟩ := h 0
    obtain ⟨q,b⟩ := hg.bound
    refine ⟨min 0 q, fun z hz => ?_⟩
    rw [← sub_add_cancel (f z) (g z)]
    exact ((e z hz).mono (min_le_left ..)).add ((b z hz).mono (min_le_right ..))
  · intro z hz a ha
    refine eq_of_price fun p => ?_
    obtain ⟨g, hg, e⟩ := h p
    refine (e _ (A.act hz _)).sub_trans ?_
    rw [hg.deck hz ha]
    exact (e _ hz).sub_symm
  · intro z hz n hn bad
    refine zero_of_price fun p => ?_
    obtain ⟨g, hg, e⟩ := h p
    have lo := lifts_orbit (l.sub hg.lifts) hz
    rw [← sub_zero (mode _ f n z), ← hg.quiet hz hn bad, ← mode_sub]
    exact price_fourierCoeffZ (lo.restrict _) (fun _ _ => (e _ (A.act hz _)).ofK) _

theorem congr (h : Good A f) (e : Set.EqOn f g A.U) : Good A g :=
  limit fun p => ⟨_, h, fun z hz => by rw [e hz, sub_self]; exact .zero⟩

theorem const (v : K) : Good A (fun _ => v) := by
  classical
  obtain ⟨p,h⟩ := exists_price v
  refine ⟨.const _, fun _ _ => .const _, ⟨_, fun _ _ => h⟩, fun _ _ _ _ => rfl,
    fun z hz n hn bad => (fourierCoeffZ_const _ hn).trans (ite_eq_right ?_)⟩
  exact fun e => bad (e ▸ A.zero hz)

theorem zero : Good A (fun _ => 0) := const _

theorem sub (h : Good A f) (k : Good A g) : Good A (fun z => f z - g z) := by
  obtain ⟨p,b⟩ := h.bound
  obtain ⟨q,c⟩ := k.bound
  refine ⟨h.lifts.sub k.lifts, fun _ hz => (h.hol hz).sub (k.hol hz),
    ⟨min p q, fun _ hz => ((b _ hz).mono (min_le_left ..)).sub ((c _ hz).mono (min_le_right ..))⟩,
    fun _ hz _ hn => by rw [h.deck hz hn, k.deck hz hn], fun z hz n hn bad => ?_⟩
  exact (mode_sub _ f g _ _).trans (by rw [h.quiet hz hn bad, k.quiet hz hn bad, sub_self])

theorem add (h : Good A f) (k : Good A g) : Good A (fun z => f z + g z) :=
  (h.sub (zero.sub k)).congr fun _ _ => by simp

theorem mul (h : Good A f) (k : Good A g) : Good A (fun z => f z * g z) := by
  obtain ⟨p,b⟩ := h.bound
  obtain ⟨q,c⟩ := k.bound
  refine ⟨h.lifts.mul k.lifts, fun _ hz => (h.hol hz).mul (k.hol hz),
    ⟨_, fun _ hz => (b _ hz).mul (c _ hz)⟩,
    fun _ hz _ hn => by rw [h.deck hz hn, k.deck hz hn], fun z hz n hn bad => ?_⟩
  simp only [mode, KC.ofK_mul]
  rw [fourierCoeffZ_mul (lifts_orbit h.lifts hz) (h.periodic hz)
      (lifts_orbit k.lifts hz) (k.periodic hz) (h.grid hz) hn]
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro m hm
  have i := mem_gridZ_set.mp hm
  by_contra nz
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp nz
  apply bad
  rw [← add_sub_cancel m n]
  exact A.plus hz (h.allow hz i u) (k.allow hz (hn.sub i) v)

theorem sum {ι : Type} (s : Finset ι) {u : ι → Fn} (h : ∀ i, Good A (u i)) :
    Good A (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact zero
  | @insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type} (s : Finset ι) {u : ι → Fn} (h : ∀ i, Good A (u i)) :
    Good A (fun z => ∏ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact const _
  | @insert i _ hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem translate (h : Good A f) {d : E} (hd : High A.B d) :
    Good A (fun z => f (z+d)) := by
  have m {z} (hz : z ∈ A.U) := A.wide hz (add_mem_disc hd)
  have t : Set.MapsTo (· + d) A.U A.U := fun _ hz => A.sub hz (m hz)
  have e a z : A.s.act a z + d = A.s.act a (z+d) := by rw [act_eq, act_eq]; abel
  obtain ⟨p,b⟩ := h.bound
  refine ⟨h.lifts.comp (.add .id (.const _)) t,
    fun z hz => (h.hol hz).comp (.add .id (.const _)) ?_,
    ⟨p, fun _ hz => b _ (t hz)⟩,
    fun z hz a ha => by rw [e, h.deck (t hz) ha], fun z hz n hn bad => ?_⟩
  · intro y hy
    rw [← A.trans hz hy]
    exact m (A.sub hz hy)
  · simp only [mode, e]
    exact h.quiet (t hz) hn ((A.allow_near hz (m hz)) ▸ bad)

theorem dif (h : Good A f) (d : E) : Good A (fun z => difZ f z d) := by
  obtain ⟨p,b⟩ := h.bound
  obtain ⟨q,c⟩ := exists_price d
  refine limit fun r => ?_
  obtain ⟨t,ht,lt⟩ : ∃ t, A.B < t+q ∧ r ≤ -t + (p + 2 * (t+q - A.B)) :=
    ⟨max (A.B-q+1) (r-p-2*(q-A.B)),
      by linarith [le_max_left (A.B-q+1) (r-p-2*(q-A.B))],
      by linarith [le_max_right (A.B-q+1) (r-p-2*(q-A.B))]⟩
  have ε := ExactPrice.mon t
  have v := ε.price.smul c
  have j := v.high ht
  refine ⟨_, (const (mon t)⁻¹).mul ((h.translate j).sub h), fun z hz => .sub_symm ?_⟩
  have a := (h.disc hz).price_sub_difZ_disc (fun _ hy => b _ (A.around hz hy))
    (add_mem_disc j) (by simpa using v : Price (t+q) _)
  rw [add_sub_cancel_left, ← (h.holAt hz).difZLinear_apply, map_smul,
    HolAt.difZLinear_apply, smul_eq_mul] at a
  have e := (ε.inv.price.mul a).mono lt
  rw [mul_sub, inv_mul_cancel_left₀ ε.low.ne_zero] at e
  exact e

theorem iter (h : Good A f) (n : ℕ) (d : Fin n → E) :
    Good A (fun z => iterZ n f z d) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih _).dif _

/-- Spectral persistence through a small shift with variable argument. -/
theorem shift (h : Good A f) {v : E → E}
    (d : ∀ i, Good A (fun z => Cart.coord (v z) i))
    (c : ∀ z ∈ A.U, Price q (v z)) (l : A.B < q) :
    Good A (fun z => f (z + v z)) := by
  have it n : Good A (fun z => iterZ n f z (fun _ => v z)) := by
    classical
    let := Fintype.ofFinite (Cart.Index E)
    refine (sum Finset.univ (fun j : Fin n → Cart.Index E =>
      (prod Finset.univ (fun i => d (j i))).mul
      (h.iter n (fun i => Cart.unit (j i))))).congr ?_
    intro z hz
    exact ((h.holAt hz).iterZ_coord _).symm
  obtain ⟨p,b⟩ := h.bound
  refine limit fun r => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt ((r-p)/(q-A.B))
  refine ⟨_, sum (Finset.range n) (fun i => (const (i.factorial : K)⁻¹).mul (it i)),
    fun z hz => ?_⟩
  have a := (h.disc hz).price_taylor_disc (fun _ hy => b _ (A.around hz hy))
    (add_mem_disc ((c _ hz).high l)) (by simpa using c z hz : Price q _) n
  simp only [add_sub_cancel_left] at a
  exact a.mono (by linarith [(div_lt_iff₀ (sub_pos.mpr l)).mp hn])

end Good

/-- Increment from a mixed point to source or destination. -/
def leap (dst : Bool) (f : Fn) (z : E) : E :=
  if dst then (Fin.cons 0 (Plate.dp f z), 0)
  else (0, Plate.dx f z)

theorem leap_src (f z) : Plate.src f z = z + leap false f z := Prod.ext (add_zero _).symm rfl
theorem leap_dst (f z) : Plate.dst f z = z + leap true f z := Prod.ext rfl (add_zero _).symm

def ZL (r : K) : E →ₗ[K] E where
  toFun := Plate.zoom r
  map_add' _ _ := Prod.ext rfl (smul_add ..)
  map_smul' _ _ := Prod.ext rfl (smul_comm ..)

structure ZoomRate (f : Fn) (z : E) (r : K) : Prop where
  dt : Plate.dt f (Plate.zoom r z) = r * Plate.dt f z
  leap_zoom (d) : leap d f (Plate.zoom r z) = Plate.zoom r (leap d f z)

theorem zoomRate {r : K} (h : HolAt f z) (nz : r ≠ 0)
    (e : ∀ᶠ y in nhdsZ z, f (Plate.zoom r y) = r * f y) : ZoomRate f z r := by
  have rule v : difZ f (Plate.zoom r z) (ZL r v) = r * difZ f z v := by
    refine (((h.hasDifZ v).const_smul r).congr_line ?_).difZ
    filter_upwards [(limZ_line z v).tendsto.eventually e] with t ht
    change r * _ = f (ZL r z + _)
    rw [← map_smul, ← map_add]
    exact ht.symm
  have base v : difZ f (Plate.zoom r z) (v,0) = r * difZ f z (v,0) := by
    simpa [ZL, Plate.zoom] using rule (v,0)
  refine ⟨base _, ?_⟩
  rintro (_ | _)
  · exact Prod.ext rfl (funext fun _ => base _)
  · have dp : Plate.dp f (Plate.zoom r z) = Plate.dp f z := by
      funext i
      let v : E := (0, Pi.single i 1)
      have a : ZL r (r⁻¹ • v) = v :=
        Prod.ext (smul_zero _) (smul_inv_smul₀ nz _)
      have t := rule (r⁻¹ • v)
      rw [a, h.difZ_dir_smul, smul_eq_mul, mul_inv_cancel_left₀ nz] at t
      exact t
    simp [leap, dp]
    simp [Plate.zoom]

structure Gold (A : Arena) (f : Fn) : Prop extends Good A f where
  zoom : ∀ ⦃z r⦄, z ∈ A.U → Scale r → f (Plate.zoom r z) = r * f z

namespace Gold

theorem limit (h : ∀ p, ∃ g : Fn, Gold A g ∧ ∀ z ∈ A.U, Price p (f z - g z)) :
    Gold A f := by
  constructor
  · refine Good.limit fun p => ?_
    obtain ⟨g,hg,e⟩ := h p
    exact ⟨_,hg.toGood,e⟩
  intro z r hz hr
  apply eq_of_price
  intro p
  obtain ⟨g,hg,e⟩ := h p
  refine (e _ (A.zoom hz hr)).sub_trans ?_
  rw [hg.zoom hz hr, ← mul_sub]
  exact (hr.2.price.mul (e _ hz).sub_symm).mono (by simp)

theorem zero : Gold A (fun _ => 0) :=
  ⟨.zero, fun _ _ _ _ => (mul_zero _).symm⟩

theorem add (h : Gold A f) (k : Gold A g) : Gold A (fun z => f z + g z) :=
  ⟨h.toGood.add k.toGood, fun _ _ hz hr => by rw [h.zoom hz hr, k.zoom hz hr, mul_add]⟩

theorem sub (h : Gold A f) (k : Gold A g) : Gold A (fun z => f z - g z) :=
  ⟨h.toGood.sub k.toGood, fun _ _ hz hr => by rw [h.zoom hz hr, k.zoom hz hr, mul_sub]⟩

theorem rate (h : Gold A f) (hz : z ∈ A.U) {r} (hr : Scale r) : ZoomRate f z r :=
  zoomRate (h.holAt hz) hr.1.ne' ⟨_,fun _ hy => h.zoom (A.around hz hy) hr⟩

theorem dt (h : Gold A f) : Gold A (Plate.dt f) :=
  ⟨h.toGood.dif _, fun _ _ hz hr => (h.rate hz hr).dt⟩

theorem leapGood (h : Gold A f) (d : Bool) (i) :
    Good A (fun z => Cart.coord (leap d f z) i) := by
  cases d
  · rcases i with (⟨j,_⟩ | ⟨j,_⟩)
    · exact .zero
    · exact h.toGood.dif _
  · rcases i with (⟨j,_⟩ | ⟨j,_⟩)
    · cases j using Fin.cases
      · exact .zero
      · exact h.toGood.dif _
    · exact .zero

theorem shift (h : Gold A f) (k : Gold A g) (d)
    (c : ∀ z ∈ A.U, Price q (leap d g z)) (l : A.B < q) :
    Gold A (fun z => f (z + leap d g z)) := by
  refine ⟨h.toGood.shift (k.leapGood d) c l, fun z r hz hr => ?_⟩
  rw [(k.rate hz hr).leap_zoom]
  change f (ZL r z + ZL r _) = _
  rw [← map_add]
  exact h.zoom (A.around hz (add_mem_disc ((c _ hz).high l))) hr

end Gold

theorem differential (h : HolAt f z) (v : E) :
    difZ f z v =
      Plate.dt f z * v.1 0 +
      (Plate.dx f z 0 * v.1 1 + Plate.dx f z 1 * v.1 2 + Plate.dx f z 2 * v.1 3) +
      (Plate.dp f z 0 * v.2 0 + Plate.dp f z 1 * v.2 1 + Plate.dp f z 2 * v.2 2) := by
  have e : v = v.1 0 • (Pi.single 0 1, 0) +
      (v.1 1 • (Pi.single 1 1, 0) + v.1 2 • (Pi.single 2 1, 0) + v.1 3 • (Pi.single 3 1, 0)) +
      (v.2 0 • (0, Pi.single 0 1) + v.2 1 • (0, Pi.single 1 1) + v.2 2 • (0, Pi.single 2 1)) := by
    ext i <;> fin_cases i <;> simp
  rw [← h.difZLinear_apply]
  conv => lhs; rw [e]
  simp only [map_add, map_smul, HolAt.difZLinear_apply, smul_eq_mul]
  exact congrArg₂ _ (congrArg₂ _ (mul_comm ..)
    (congrArg₂ _ (congrArg₂ _ (mul_comm ..) (mul_comm ..)) (mul_comm ..)))
    (congrArg₂ _ (congrArg₂ _ (mul_comm ..) (mul_comm ..)) (mul_comm ..))

theorem drift_eq (h : HolAt f z) (k : HolAt g z) :
    Plate.drift f g z = Plate.dt g z + difZ f z (leap false g z) - difZ f z (leap true g z) := by
  rw [Plate.drift, differential k, differential h, differential h]
  simp [Plate.charVec, leap]
  ring!

theorem leap_sub (h : HolAt f z) (k : HolAt g z) (d) :
    leap d (f-g) z = leap d f z - leap d g z := by
  cases d
  · exact Prod.ext (sub_self _).symm (funext fun i => h.difZ_sub k _)
  · refine Prod.ext (funext fun i => ?_) (sub_self _).symm
    cases i using Fin.cases
    · exact (sub_self _).symm
    · exact h.difZ_sub k _

theorem price_single {ι : Type} [Finite ι] [DecidableEq ι] (i : ι) :
    Price 0 (Pi.single i (1 : K) : ι → K) := by
  rw [price_pi_iff]
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem price_leap (d) (h : Hol f (disc p z))
    (c : ∀ y ∈ disc p z, Price q (f y)) : Price (q-p) (leap d f z) := by
  have t {v} (vh : Price 0 v) : Price (q-p) (difZ f z v) :=
    (h.price_difZ_disc c mem_disc_self vh).mono (by simp)
  cases d
  · exact price_prod_iff.mpr ⟨Price.zero, price_pi_iff.mpr fun _ =>
      t (price_prod_iff.mpr ⟨price_single _, Price.zero⟩)⟩
  · refine price_prod_iff.mpr ⟨price_pi_iff.mpr fun i => ?_, Price.zero⟩
    cases i using Fin.cases
    · exact Price.zero
    · exact t (price_prod_iff.mpr ⟨Price.zero, price_single _⟩)

/-! ## Mixed generating function by homological contraction -/

def Paid (A : Arena) (p : ℝ) (f : Fn) : Prop :=
  ∀ z ∈ A.U, Price (A.w z + p) (f z)

structure Bill (A : Arena) (p : ℝ) (f : Fn) : Prop extends Gold A f where
  paid : Paid A p f

theorem Paid.mono (h : Paid A p f) (l : q ≤ p) : Paid A q f :=
  fun _ hz => (h _ hz).mono (by linarith)

theorem Paid.disc (h : Paid A p f) (hz : z ∈ A.U) (y : E) (hy : y ∈ disc A.B z) :
    Price (A.w z + p) (f y) := by
  rw [← A.wn hz (A.wide hz hy)]
  exact h _ (A.around hz hy)

theorem Bill.zero : Bill A p 0 := ⟨.zero, fun _ _ => Price.zero⟩

theorem fix {step : Fn → Fn} {G δ : ℝ} (d : 0 < δ) (base : Paid A G (step 0))
    (good : ∀ ⦃f⦄, Bill A G f → Gold A (step f))
    (sec : ∀ ⦃f g q⦄, Bill A G f → Bill A G g → G ≤ q →
      Paid A q (f-g) → Paid A (q + δ) (step f-step g)) :
    ∃ f, Bill A G f ∧ Set.EqOn (step f) f A.U := by
  let u := fun i : ℕ => step^[i] 0
  have r i : u (i+1) = step (u i) := Function.iterate_succ_apply' ..
  have b i : Bill A G (u i) := by
    induction i with
    | zero => exact .zero
    | succ i ih =>
      have a := sec ih .zero le_rfl ((sub_zero (u i)).symm ▸ ih.paid)
      rw [r]
      refine ⟨good ih, fun z hz => ?_⟩
      rw [← sub_add_cancel (step (u i) z) (step 0 z)]
      exact ((a _ hz).mono (by linarith)).add (base _ hz)
  let rate := fun n : ℕ => G + n * δ
  have l n : G ≤ rate n := le_add_of_nonneg_right (by positivity)
  have all n : ∀ i ≥ n, ∀ j ≥ n, Paid A (rate n) (u i-u j) := by
    induction n with
    | zero =>
      simp only [rate, Nat.cast_zero, zero_mul, add_zero]
      exact fun i _ j _ _ hz => ((b i).paid _ hz).sub ((b j).paid _ hz)
    | succ n ih =>
      rintro (_|i) hi (_|j) hj <;> try omega
      rw [r,r]
      exact (sec (b i) (b j) (l n) (ih i (by omega) j (by omega))).mono (by simp [rate]; linarith)
  have high p : ∃ n, p ≤ rate n := by
    obtain ⟨n,h⟩ := exists_nat_gt ((p-G)/δ)
    exact ⟨n, by unfold rate; linarith [(div_lt_iff₀ d).mp h]⟩
  have lim z (hz : z ∈ A.U) : ∃ a, Convs (fun i => u i z) a := by
    refine PriceCauchy.complete fun p => ?_
    obtain ⟨n,h⟩ := high p
    exact ⟨n, fun i hi j hj => (all n i hi j hj z hz).mono (by linarith [A.wnn hz])⟩
  choose! f hl using lim
  have near n i (hi : n ≤ i) : Paid A (rate n) (f-u i) := by
    intro z hz
    obtain ⟨j,hj,e⟩ := ((Filter.eventually_ge_atTop n).and (hl z hz (A.w z + rate n))).exists
    exact e.sub_symm.sub_trans (all n j hj i hi z hz)
  have ok : Bill A G f := by
    have c : Paid A G (f-0) := (near 0 0 le_rfl).mono (l 0)
    refine ⟨Gold.limit fun p => ?_, (sub_zero f) ▸ c⟩
    obtain ⟨n,h⟩ := high p
    exact ⟨_, (b n).toGold, fun z hz => (near n n le_rfl z hz).mono (by linarith [A.wnn hz])⟩
  refine ⟨f,ok,fun z hz => eq_of_price fun p => ?_⟩
  obtain ⟨n,h⟩ := high p
  have a := sec ok (b n) (l _) (near n n le_rfl)
  rw [← r] at a
  have wp : p ≤ A.w z + rate n := by linarith [A.wnn hz]
  exact ((a z hz).mono (by linarith)).sub_trans ((near n (n+1) (by omega) z hz).sub_symm.mono wp)

structure Works (A : Arena) (δ p : ℝ) (H₀ f S R : Fn) : Prop where
  gen : Gold A S
  bound : ∀ z ∈ A.U, Price (p - 10*A.B) (S z)
  rem : Bill A (p - 10*A.B) R
  gain : Paid A (p+δ) (fun z => f z + Plate.drift H₀ S z - R z)

variable {H₀ H S R : Fn} {δ G : ℝ}

theorem Works.leap_price (k : Works A δ p H₀ f S R) (d) (hz : z ∈ A.U) :
    Price (p - 11*A.B) (leap d S z) :=
  (price_leap d (k.gen.disc hz) (fun _ hy => k.bound _ (A.around hz hy))).mono (by linarith)

def step (H₀ H f S R : Fn) : Fn := fun z =>
  f z + (H (z + leap false S z) + Plate.dt S z - (H₀ + R) (z + leap true S z))

theorem step_gold (m : Gold A H₀) (h : Gold A H) (hf : Gold A f) (big : 100*A.B ≤ G)
    (k : Works A δ G H₀ f S R) : Gold A (step H₀ H f S R) :=
  have l : A.B < G - 11*A.B := by linarith [A.ann]
  have c d z hz := k.leap_price d (z:=z) hz
  hf.add (((h.shift k.gen false (c _) l).add k.gen.dt).sub
    ((m.add k.rem.toGold).shift k.gen true (c _) l))

theorem step_sec {T Q : Fn}
    (big : 100*A.B ≤ G) (small : δ ≤ A.B) (m : Bill A (-A.B) H₀)
    (e : Bill A G (H-H₀)) (s : G ≤ p)
    (k : Works A δ G H₀ f S R) (l : Works A δ G H₀ g T Q)
    (j : Works A δ p H₀ (f-g) (S-T) (R-Q)) :
    Paid A (p+δ) (step H₀ H f S R - step H₀ H g T Q) := by
  intro z hz
  have ks := k.gen.holAt hz
  have lt := l.gen.holAt hz
  let x d := z + leap d S z
  let y d := z + leap d T z
  have a := A.ann
  have tx d : Price (G - 11*A.B) (x d-z) := by simpa [x] using k.leap_price d hz
  have ty d : Price (G - 11*A.B) (y d-z) := by simpa [y] using l.leap_price d hz
  have hx d := mem_disc.mpr ((tx d).high (by linarith : A.B < _))
  have hy d := mem_disc.mpr ((ty d).high (by linarith : A.B < _))
  have sub d : leap d (S-T) z = x d-y d := by rw [leap_sub ks lt]; simp [x,y]
  have diff d : Price (p - 11*A.B) (x d-y d) := sub d ▸ j.leap_price d hz
  have mod d : Price (A.w z + (p+δ)) (H₀ (x d)-H₀ (y d)-difZ H₀ z (x d-y d)) :=
    ((m.disc hz).price_secant_disc (m.paid.disc hz) (hy d) (hx d)
      (by linarith) (ty d) (diff d)).mono (by linarith)
  have hx₀ := (e.disc hz).price_sub_disc (e.paid.disc hz) (hx false) (hy _) (diff _)
  have qx := (l.rem.disc hz).price_sub_disc (l.rem.paid.disc hz) (hx true) (hy _) (diff _)
  have rx := (j.rem.disc hz).price_sub_disc (j.rem.paid.disc hz) (hx true) mem_disc_self (tx _)
  have gain := j.gain z hz
  dsimp only at gain
  have dt : Plate.dt (S-T) z = Plate.dt S z - Plate.dt T z := ks.difZ_sub lt _
  rw [drift_eq (m.holAt hz) (j.gen.holAt hz), dt, sub, sub] at gain
  have c := ((gain.add ((mod false).sub (mod true))).add (hx₀.mono (by linarith))).sub
    ((qx.mono (by linarith)).add (rx.mono (by linarith)))
  refine Eq.mp (congrArg (Price _) ?_) c
  simp only [step, Pi.sub_apply, Pi.add_apply, x, y]
  abel

theorem leap_zero (hz : z ∈ A.U) (d) : leap d 0 z = 0 := by
  have h : HolAt (0 : Fn) z := Good.zero.holAt hz
  simpa only [sub_self] using leap_sub h h d

/-- Pass from an approximate homological solution to an exact mixed solution,
without narrowing the arena. -/
theorem mixed (big : 100*A.B ≤ G) (pos : 0 < δ) (small : δ ≤ A.B)
    (m : Bill A (-A.B) H₀) (h : Gold A H) (e : Paid A G (H-H₀))
    (gen rem : Fn →+ Fn)
    (k : ∀ ⦃p f⦄, Bill A p f → Works A δ p H₀ f (gen f) (rem f)) :
    ∃ f, Bill A G f ∧ ∀ z ∈ A.U,
      H (Plate.src (gen f) z) + Plate.dt (gen f) z =
        (H₀ + rem f) (Plate.dst (gen f) z) := by
  let t f := step H₀ H f (gen f) (rem f)
  have base : Paid A G (t 0) := by
    intro z hz
    have dt : Plate.dt 0 z = 0 := difZ_const _ _ _
    simp only [t, map_zero, step, leap_zero hz, dt, Pi.zero_apply, add_zero, zero_add]
    exact e z hz
  have good : ∀ ⦃f⦄, Bill A G f → Gold A (t f) :=
    fun _ b => step_gold m.toGold h b.toGold big (k b)
  have sec : ∀ ⦃f g q⦄, Bill A G f → Bill A G g → G ≤ q →
      Paid A q (f-g) → Paid A (q + δ) (t f-t g) := by
    intro f g q b c l d
    refine step_sec big small m ⟨h.sub m.toGold,e⟩ l (k b) (k c) ?_
    rw [← map_sub, ← map_sub]
    exact k ⟨b.toGold.sub c.toGold,d⟩
  obtain ⟨f,b,r⟩ := fix pos base good sec
  refine ⟨_, b, fun z hz => ?_⟩
  rw [leap_src, leap_dst]
  exact sub_eq_zero.mp (add_eq_left.mp (r hz))

end

/-! ## Fourier multipliers on commuting actions -/

open ZoomCalc

-- We use the Zoom theories as a package throughout the solver.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

variable [Zoom] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]
variable [GenericTheory]

open scoped ComplexConjugate

def orbit (C : Act) (f : Fn) (z : E) (a : Ang) : KC := f (C a z)

structure Rotation (A : Arena) (C : Act) (q : ℝ) : Prop where
  nn : 0 ≤ q
  small : q ≤ A.B
  mem : ∀ ⦃z⦄, z ∈ A.U → ∀ a, C a z ∈ A.U
  cost : ∀ ⦃z⦄, z ∈ A.U → ∀ a, A.w (C a z) = A.w z
  allow : ∀ ⦃z⦄, z ∈ A.U → ∀ a, A.allow (C a z) = A.allow z
  zero : ∀ ⦃z⦄, z ∈ A.U → C 0 z = z
  add : ∀ ⦃z⦄, z ∈ A.U → ∀ a b, C (a+b) z = C a (C b z)
  commute : ∀ ⦃z⦄, z ∈ A.U → ∀ a b, C a (A.s.act b z) = A.s.act b (C a z)
  zoom : ∀ ⦃z r⦄, z ∈ A.U → Scale r → ∀ a,
    C a (Plate.zoom r z) = Plate.zoom r (C a z)
  lifts : LiftsOn (Function.uncurry C) (Set.univ ×ˢ A.U)
  near : ∀ ⦃z⦄, z ∈ A.U → ∀ a, Set.MapsTo (C a) (A.near z) (A.near (C a z))
  hol : ∀ ⦃z⦄, z ∈ A.U → ∀ a, Hol (C a) (A.near z)
  periodic : ∀ ⦃f⦄, Good A f → ∀ ⦃z⦄, z ∈ A.U → PeriodicZ (orbit C f z)
  spec : ∀ ⦃f⦄, Good A f → ∀ ⦃z⦄, z ∈ A.U → ∀ ⦃n⦄, CartInt n →
    mode C f n z ≠ 0 → Price (-q) n

abbrev Symbol := E → Ang → KC

structure SymbolOk (A : Arena) (C : Act) (M : Symbol) : Prop where
  act : ∀ ⦃z⦄, z ∈ A.U → ∀ a, M (A.s.act a z) = M z
  spin : ∀ ⦃z⦄, z ∈ A.U → ∀ a, M (C a z) = M z
  zoom : ∀ ⦃z r⦄, z ∈ A.U → Scale r → M (Plate.zoom r z) = M z
  symm : ∀ ⦃z⦄, z ∈ A.U → ∀ n, conj (M z n) = M z (-n)
  lifts : LiftsOn (Function.uncurry M) (A.U ×ˢ gridZ.set)
  hol : ∀ ⦃f⦄, Good A f → ∀ ⦃z⦄, z ∈ A.U → ∀ ⦃n⦄, CartInt n →
    mode C f n z ≠ 0 → Hol (fun y => M y n) (A.near z)

def row (C : Act) (M : Symbol) (f : Fn) (z : E) (n : Ang) : KC := M z n * mode C f n z

def applyRow (C : Act) (M : Symbol) : Fn →+ Fn where
  toFun f z := (synthZ (row C M f z) 0).re
  map_zero' := by
    funext z
    have e : row C M 0 z = fun _ => 0 := by funext n; simp [row, mode, fourierCoeffZ_zero]
    simp [e, synthZ_zero]
  map_add' f g := by
    funext z
    have e : row C M (f+g) z = fun n => row C M f z n + row C M g z n := by
      funext n; simp [row, mode, fourierCoeffZ_add, mul_add]
    simp [e, synthZ_add]

variable {A : Arena} {C : Act} {q : ℝ} {f g : Fn} {z : E} {M : Symbol} {n : Ang}

namespace Rotation

variable (h : Rotation A C q)
include h

theorem lifted (l : LiftsOn f A.U) (hz : z ∈ A.U) : Lifts (orbit C f z) :=
  (l.comp (h.lifts.comp (.pair .id (.const z)) (fun _ _ => ⟨trivial,hz⟩))
    (fun _ _ => h.mem hz _)).ofK

theorem grid (l : Good A f) (hz : z ∈ A.U) :
    GridSupportZ (fourierCoeffZ (orbit C f z)) := ⟨_,fun _ hn => h.spec l hz hn⟩

theorem invert (l : Good A f) (hz : z ∈ A.U) :
    synthZ (fun n => mode C f n z) 0 = (f z : KC) := by
  change synthZ (fourierCoeffZ (orbit C f z)) 0 = _
  rw [synthZ_fourierCoeffZ (h.lifted l.lifts hz) (h.periodic l hz) (h.grid l hz), orbit, h.zero hz]

theorem translate (l : Good A f) (hz : z ∈ A.U) (a) (hn : CartInt n) :
    mode C f n (C a z) = waveZ n a * mode C f n z := by
  simp only [mode, ← h.add hz]
  exact fourierCoeffZ_translate (h.lifted l.lifts hz) (h.periodic l hz) a hn

theorem mode_lifts (l : LiftsOn f A.U) :
    LiftsOn (fun p => mode C f p.2 p.1) (A.U ×ˢ gridZ.set) := by
  refine liftsOn_fourierCoeffZ (f:=fun p => orbit C f p.1) ?_ (.snd .id)
  exact (l.comp (h.lifts.comp (.pair (.snd .id) (.fst (.fst .id))) (fun _ hp => ⟨trivial,hp.1.1⟩))
    (fun _ hp => h.mem hp.1.1 _)).ofK

theorem row_spec (l : Good A f) (hz : z ∈ A.U) (n) (hn : CartInt n)
    (k : row C M f z n ≠ 0) : Price (-q) n :=
  h.spec l hz hn (mul_ne_zero_iff.mp k).2

theorem row_grid (l : Good A f) (hz : z ∈ A.U) : GridSupportZ (row C M f z) :=
  ⟨_,h.row_spec l hz⟩

variable (k : SymbolOk A C M)
include k

theorem row_lifts (l : Good A f) :
    LiftsOn (Function.uncurry (row C M f)) (A.U ×ˢ gridZ.set) :=
  k.lifts.mul (h.mode_lifts l.lifts)

variable (l : Good A f)
include l

theorem row_lift (hz : z ∈ A.U) : LiftsOn (row C M f z) gridZ.set :=
  (h.row_lifts k l).comp (.pair (.const z) .id) (fun _ hn => ⟨hz,hn⟩)

theorem apply_lifts : LiftsOn (applyRow C M f) A.U :=
  (liftsOn_synthZ (h.row_lifts k l) ⟨_,fun _ hz => h.row_spec l hz⟩ (.const 0)).re

theorem value (hz : z ∈ A.U) : (applyRow C M f z : KC) = synthZ (row C M f z) 0 := by
  have r := synthZ_reflect (h.row_lift k l hz) (h.row_grid l hz)
  have c : (fun n => conj (row C M f z n)) = fun n => row C M f z (-n) := by
    funext n; simp [row, k.symm hz, mode, conj_fourierCoeffZ]
  have t := conj_synthZ (row C M f z) 0
  rw [c, r, neg_neg] at t
  apply KC.ext
  · exact KC.ofK_re _
  · rw [KC.ofK_im]
    have i := congrArg KC.im t
    rw [KC.conj_im] at i
    linarith

theorem apply_orbit (hz : z ∈ A.U) :
    orbit C (applyRow C M f) z = synthZ (row C M f z) := by
  funext a
  rw [orbit, h.value k l (h.mem hz a)]
  have e := synthZ_modulate (row C M f z) a 0
  rw [zero_add] at e
  rw [← e]
  refine congrFun (synthZ_congr fun n hn => ?_) 0
  rw [row, row, k.spin hz, h.translate l hz a hn, smul_eq_mul, mul_left_comm]

theorem apply_periodic (hz : z ∈ A.U) : PeriodicZ (orbit C (applyRow C M f) z) :=
  h.apply_orbit k l hz ▸ periodicZ_synthZ _

theorem apply_mode (hz : z ∈ A.U) (hn : CartInt n) :
    mode C (applyRow C M f) n z = M z n * mode C f n z := by
  change fourierCoeffZ (orbit _ _ _) _ = _
  rw [h.apply_orbit k l hz]
  exact fourierCoeffZ_synthZ (h.row_lift k l hz) (h.row_grid l hz) hn

theorem apply_deck (hz : z ∈ A.U) (hn : CartInt n) :
    applyRow C M f (A.s.act n z) = applyRow C M f z := by
  have e : row C M f (A.s.act n z) = row C M f z := by
    funext i
    simp only [row, mode, k.act hz, h.commute hz, l.deck (h.mem hz _) hn]
  apply KC.ofK_injective
  rw [h.value k l (A.act hz _), h.value k l hz, e]

omit k in
theorem mode_hol (hz : z ∈ A.U) (hn : CartInt n) : Hol (mode C f n) (A.near z) := by
  intro v hv m
  refine (arc_iff_fourierCoeffZ (f:=fun t => orbit C f (v t))
    (fun _ ht => h.lifted l.lifts (A.sub hz (m ht)))
    (fun _ ht => h.periodic l (A.sub hz (m ht)))).mp (fun a => ?_) n hn
  exact ((l.hol (h.mem hz a)).comp (h.hol hz a) (h.near hz a) hv m).ofK

theorem apply_mode_hol (hz : z ∈ A.U) (hn : CartInt n) :
    Hol (mode C (applyRow C M f) n) (A.near z) := by
  by_cases e : ∃ y ∈ A.near z, mode C f n y ≠ 0
  · obtain ⟨y,hy,t⟩ := e
    have j := k.hol l (A.sub hz hy) hn t
    rw [A.trans hz hy] at j
    exact (j.mul (h.mode_hol l hz hn)).congr fun _ hu =>
      (h.apply_mode k l (A.sub hz hu) hn).symm
  · push Not at e
    refine (Hol.const 0).congr fun u hu => ?_
    rw [h.apply_mode k l (A.sub hz hu) hn, e _ hu, mul_zero]

theorem apply_hol (hz : z ∈ A.U) :
    Hol (applyRow C M f) (A.near z) := by
  intro v hv m
  have r := (arc_iff_fourierCoeffZ
    (fun _ ht => h.lifted (h.apply_lifts k l) (A.sub hz (m ht)))
    (fun _ ht => h.apply_periodic k l (A.sub hz (m ht)))).mpr
    (fun _ hn => h.apply_mode_hol k l hz hn hv m) 0
  refine r.re.congr fun t ht => ?_
  dsimp only
  rw [orbit, h.zero (A.sub hz (m ht)), KC.ofK_re]

omit k l in
theorem swap (lf : LiftsOn g A.U) (hz : z ∈ A.U) (n i) :
    fourierCoeffZ (fun a => mode A.s.act g i (C a z)) n =
      fourierCoeffZ (fun b => mode C g n (A.s.act b z)) i := by
  rw [fourierCoeffZ_apply _ n, fourierCoeffZ_apply _ i]
  simp only [mode, ← fourierCoeffZ_smul, ← h.commute hz]
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  rw [integralZ_swap_finite]
  · exact integralZ_congr fun _ _ => integralZ_congr fun _ _ => mul_left_comm ..
  · exact .mul (.wave (.linear (.snd .id) (pairZLinear (-i))))
      (.mul (.wave (.linear (.fst .id) (pairZLinear (-n))))
        ((lf.comp (h.lifts.comp (.pair (.fst .id)
          ((lifts_act A.s z).comp (.snd .id) (fun _ _ => trivial)))
          (fun _ _ => ⟨trivial,A.act hz _⟩)) (fun _ _ => h.mem (A.act hz _) _)).ofK))

theorem apply_quiet (hz : z ∈ A.U) (hn : CartInt n) (bad : n ∉ A.allow z) :
    mode A.s.act (applyRow C M f) n z = 0 := by
  let g := applyRow C M f
  let v := fun a => mode A.s.act g n (C a z)
  have lift : LiftsOn g A.U := h.apply_lifts k l
  have eq a : v a = fourierCoeffZ (fun b => orbit C g (A.s.act b z) a) n := by
    simp only [orbit, h.commute hz]
    rfl
  have lv : Lifts v := by
    simp only [show v = _ from funext eq]
    refine liftsOn_fourierCoeffZ ?_ (.const n)
    exact ((lift.comp (h.lifts.comp (.pair (.fst .id)
          ((lifts_act A.s z).comp (.snd .id) (fun _ _ => trivial)))
          (fun _ _ => ⟨trivial,A.act hz _⟩)) (fun _ _ => h.mem (A.act hz _) _)).ofK)
  have pv : PeriodicZ v := by
    intro a i hi
    rw [eq, eq]
    congr 2
    funext b
    exact h.apply_periodic k l (A.act hz _) _ _ hi
  have van i : mode A.s.act f n (C i z) = 0 :=
    l.quiet (h.mem hz i) hn ((h.allow hz i) ▸ bad)
  suffices v = fun _ => 0 by simpa [v, h.zero hz] using congrFun this 0
  refine fourierCoeffZ_inj lv pv (.const _) (fun _ _ _ => rfl) fun i hi => ?_
  have m a : mode C g i (A.s.act a z) = M z i • mode C f i (A.s.act a z) := by
    rw [h.apply_mode k l (A.act hz _) hi, k.act hz, smul_eq_mul]
  unfold v
  rw [h.swap lift hz, funext m, fourierCoeffZ_smul, ← h.swap l.lifts hz, funext van]
  simp [fourierCoeffZ_zero]

omit l in
theorem apply_gold (b : Gold A f) (bound : ∃ p, ∀ z ∈ A.U, Price p (applyRow C M f z)) :
    Gold A (applyRow C M f) := by
  have g := b.toGood
  refine ⟨⟨h.apply_lifts k g, fun _ => h.apply_hol k g, bound,
    fun _ hz _ => h.apply_deck k g hz, fun _ hz _ => h.apply_quiet k g hz⟩,
    fun z r hz hr => ?_⟩
  have m (i) : row C M f (Plate.zoom r z) i = KC.ofK r • row C M f z i := by
    have e a : KC.ofK (f (C a (Plate.zoom r z))) = KC.ofK r • orbit C f z a := by
      rw [h.zoom hz hr, b.zoom (h.mem hz _) hr, KC.ofK_mul, orbit, smul_eq_mul]
    rw [row, row, k.zoom hz hr, mode, funext e, fourierCoeffZ_smul,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
    rfl
  apply KC.ofK_injective
  rw [h.value k g (A.zoom hz hr), KC.ofK_mul, h.value k g hz, funext m, synthZ_smul, smul_eq_mul]

theorem apply_price (hz : z ∈ A.U) {p u} (hf : Paid A p f)
    (price : ∀ n, CartInt n → mode C f n z ≠ 0 → Price u (M z n)) :
    Price (u + A.w z + p - 3*q) (applyRow C M f z) := by
  have mode_price n : Price (A.w z + p) (mode C f n z) :=
    price_fourierCoeffZ ((h.lifted l.lifts hz).restrict _)
      (fun a _ => by rw [← h.cost hz a]; exact (hf _ (h.mem hz _)).ofK) n
  have b n (hn : CartInt n) : Price (u + (A.w z + p)) (row C M f z n) := by
    by_cases e : mode C f n z = 0
    · rw [row,e,mul_zero]; exact Price.zero
    exact (price n hn e).mul (mode_price n)
  have e := price_synthZ (h.row_lift k l hz) (h.row_spec l hz) b 0
  have card : Nat.card (Cart.Index Ang) = 3 := by
    change Nat.card (Σ _ : Fin 3, Unit) = _
    simp [Nat.card_eq_fintype_card]
  rw [card,min_eq_left (neg_nonpos.mpr h.nn)] at e
  exact e.re.mono (by push_cast; linarith)

end Rotation

/-! ## Coercivity modulo a Fourier remainder -/

structure Weights where
  pull : E → Ang → K
  keep : E → Ang → K

namespace Weights

variable (W : Weights)

def sine : Symbol := fun z n => KC.I * W.pull z n
def cosine : Symbol := fun z n => W.keep z n
def both (z : E) (n : Ang) : D := (W.pull z n, W.keep z n)

structure Safe (A : Arena) (C : Act) (v : E → Ang) (q : ℝ) : Prop where
  act : ∀ ⦃z⦄, z ∈ A.U → ∀ a n, W.both (A.s.act a z) n = W.both z n
  spin : ∀ ⦃z⦄, z ∈ A.U → ∀ a n, W.both (C a z) n = W.both z n
  zoom : ∀ ⦃z r⦄, z ∈ A.U → Scale r → ∀ n, W.both (Plate.zoom r z) n = W.both z n
  symm : ∀ ⦃z⦄, z ∈ A.U → ∀ n,
    W.pull z (-n) = -W.pull z n ∧ W.keep z (-n) = W.keep z n
  lifts : LiftsOn (Function.uncurry W.both) (A.U ×ˢ gridZ.set)
  pass : ∀ ⦃f⦄, Good A f → ∀ ⦃z⦄, z ∈ A.U → ∀ ⦃n⦄, CartInt n → mode C f n z ≠ 0 →
    Hol (fun y => W.both y n) (A.near z) ∧
    Price (-A.w z - q) (W.pull z n) ∧ Price (-q) (W.keep z n) ∧
    W.keep z n = 1 - (n ⬝ᵥ v z) * W.pull z n

variable {W} {v : E → Ang}

theorem Safe.sine (h : W.Safe A C v q) : SymbolOk A C W.sine where
  act _ hz a := funext fun n => congrArg (fun x : D => KC.I * x.1) (h.act hz a n)
  spin _ hz a := funext fun n => congrArg (fun x : D => KC.I * x.1) (h.spin hz a n)
  zoom _ _ hz hr := funext fun n => congrArg (fun x : D => KC.I * x.1) (h.zoom hz hr n)
  symm _ hz n := by simp [Weights.sine, (h.symm hz n).1]
  lifts := .mul (.const _) h.lifts.fst.ofK
  hol _ g _ hz _ hn l := .mul (.const _) (fun _ i j => ((h.pass g hz hn l).1.fst i j).ofK)

theorem Safe.cosine (h : W.Safe A C v q) : SymbolOk A C W.cosine where
  act _ hz a := funext fun n => congrArg (fun x : D => KC.ofK x.2) (h.act hz a n)
  spin _ hz a := funext fun n => congrArg (fun x : D => KC.ofK x.2) (h.spin hz a n)
  zoom _ _ hz hr := funext fun n => congrArg (fun x : D => KC.ofK x.2) (h.zoom hz hr n)
  symm _ hz n := by simp [Weights.cosine, (h.symm hz n).2]
  lifts := h.lifts.snd.ofK
  hol _ g _ hz _ hn l := (fun _ i j => ((h.pass g hz hn l).1.snd i j).ofK)

def realPart : KC →ₗ[K] K where
  toFun := KC.re
  map_add' := KC.add_re
  map_smul' := by intros; simp

end Weights

theorem circle_pos : 0 < circle := mul_pos zero_lt_two K.pi_pos

def cycle (v : Ang) := circle⁻¹ • v

theorem cycle_pair (v n : Ang) : 2 * K.pi * pairZ n (cycle v) = n ⬝ᵥ v := by
  change circle * _ = _
  rw [cycle, pairZ_smul_right, mul_inv_cancel_left₀ circle_pos.ne', pairZ_pi]
  simp only [pairZ_k, dotProduct]

def Detunes (A : Arena) (C : Act) (q δ : ℝ) (H₀ : Fn) (v : E → Ang) : Prop :=
  ∀ ⦃S⦄, Gold A S → ∀ ⦃p⦄, (∀ z ∈ A.U, Price p (S z)) →
    ∀ ⦃z⦄, z ∈ A.U → Price (A.w z + p + 4*q + δ)
      (Plate.drift H₀ S z - difZ (fun a => S (C a z)) 0 (cycle (v z)))

variable {W : Weights} {v : E → Ang}

theorem solve_linear (h : Rotation A C q) (k : W.Safe A C v q) (l : Good A f) (hz : z ∈ A.U) :
    difZ (fun a => applyRow C W.sine f (C a z)) 0 (cycle (v z)) = applyRow C W.cosine f z - f z := by
  have d : HasDifZ (orbit C (applyRow C W.sine f) z) 0 (cycle (v z))
      (KC.ofK (applyRow C W.cosine f z - f z)) := by
    rw [h.apply_orbit k.sine l hz, KC.ofK_sub, h.value k.cosine l hz, ← h.invert l hz,
      ← synthZ_sub]
    refine (hasDifZ_synthZ (h.row_lift k.sine l hz) (h.row_grid l hz) _ _).congr_value ?_
    refine congrFun (synthZ_congr fun n hn => ?_) 0
    rw [row, row, cycle_pair, Weights.sine, Weights.cosine, smul_eq_mul]
    by_cases e : mode C f n z = 0
    · simp [e]
    rw [(k.pass l hz hn e).2.2.2]
    kring
  have j := (d.linear Weights.realPart).difZ
  simpa only [Weights.realPart, LinearMap.coe_mk, AddHom.coe_mk, orbit, KC.ofK_re] using j

variable {p δ : ℝ} {H₀ H : Fn}

theorem works (h : Rotation A C q) (k : W.Safe A C v q) (d : Detunes A C q δ H₀ v)
    (b : Bill A p f) :
    Works A δ p H₀ f (applyRow C W.sine f) (applyRow C W.cosine f) := by
  have l := b.toGood
  have i : Price 0 KC.I := Price.I
  have gen z (hz : z ∈ A.U) : Price (p-4*q) (applyRow C W.sine f z) :=
    (h.apply_price k.sine l hz b.paid (fun _ hn e =>
      i.mul (k.pass l hz hn e).2.1.ofK)).mono (by linarith)
  have rem : Paid A (p-4*q) (applyRow C W.cosine f) := fun z hz =>
    (h.apply_price k.cosine l hz b.paid (fun _ hn e =>
      (k.pass l hz hn e).2.2.1.ofK)).mono (by linarith)
  have s := h.apply_gold k.sine b.toGold ⟨_,gen⟩
  have r := h.apply_gold k.cosine b.toGold
    ⟨p-4*q,fun z hz => (rem z hz).mono (by linarith [A.wnn hz])⟩
  have m : p - 10*A.B ≤ p - 4*q := by linarith [h.nn, h.small]
  refine ⟨s, fun z hz => (gen z hz).mono m, ⟨r,rem.mono m⟩, fun z hz => ?_⟩
  have j := d s gen hz
  rw [solve_linear h k l hz, sub_sub_eq_add_sub, add_comm _ (f z)] at j
  exact j.mono (by linarith)

structure Result (A : Arena) (C : Act) (W : Weights) (p : ℝ) (H₀ H S T : Fn) : Prop where
  gen : Gold A S
  small : ∀ z ∈ A.U, Price p (S z)
  target : Gold A T
  error : Paid A p (T-H₀)
  matchesGraph : ∀ z ∈ A.U, H (Plate.src S z) + Plate.dt S z = T (Plate.dst S z)
  pull : ∀ ⦃z⦄, z ∈ A.U → ∀ ⦃n⦄, CartInt n → mode C S n z ≠ 0 → W.pull z n ≠ 0
  keep : ∀ ⦃z⦄, z ∈ A.U → ∀ ⦃n⦄, CartInt n → n ≠ 0 → mode C T n z ≠ 0 → W.keep z n ≠ 0

theorem constant_mode (hn : CartInt n) (nz : n ≠ 0) (i : ∀ a, f (C a z) = f z) :
    mode C f n z = 0 := by
  classical
  simp only [mode,i,fourierCoeffZ_const _ hn,ite_eq_right nz]

theorem reduce {G : ℝ} (big : 100*A.B ≤ G) (pos : 0 < δ) (small : δ ≤ A.B)
    (m : Bill A (-A.B) H₀) (i : ∀ z ∈ A.U, ∀ a, H₀ (C a z) = H₀ z)
    (l : Gold A H) (e : Paid A G (H-H₀))
    (h : Rotation A C q) (k : W.Safe A C v q) (d : Detunes A C q δ H₀ v) :
    ∃ S T, Result A C W (G-10*A.B) H₀ H S T := by
  obtain ⟨f,b,j⟩ := mixed big pos small m l e _ _ (fun _ _ => works h k d)
  let R := applyRow C W.cosine f
  have t := works h k d b
  refine ⟨_,H₀+R,t.gen,t.bound,m.toGold.add t.rem.toGold, ?_,j, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact t.rem.paid
  · intro z hz n hn a b₀
    apply a
    rw [h.apply_mode k.sine b.toGood hz hn]
    simp [Weights.sine,b₀]
  · intro z hz n hn nz a b₀
    apply a
    rw [← sub_zero (mode _ _ _ _), ← constant_mode hn nz (i _ hz), ← mode_sub,
      add_sub_cancel_left, constant_mode hn nz (i _ hz)]
    unfold R
    rw [h.apply_mode k.cosine b.toGood hz hn]
    simp [Weights.cosine,b₀]

theorem Rotation.find (h : Rotation A C q) (l : Good A f) (hz : z ∈ A.U) (nz : f z ≠ 0) :
    ∃ n, CartInt n ∧ mode C f n z ≠ 0 := by
  by_contra! e
  apply nz
  apply KC.ofK_injective
  rw [← h.invert l hz, KC.ofK_zero]
  exact (congrFun (synthZ_congr e) _).trans (synthZ_zero _)

/-! ## Symmetries of the primary spectrum -/

theorem pair_ang (a b : Ang) :
    pairZ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [pairZ_pi,pairZ_k,Fin.sum_univ_three]

theorem act_zero (s : Rig K) (z : E) : s.act 0 z = z := by simp [act_eq]

theorem Good.invariant (l : Good A f) (hz : z ∈ A.U) (a : Ang)
    (u : ∀ n, CartInt n → mode A.s.act f n z ≠ 0 → pairZ n a = 0) :
    f (A.s.act a z) = f z := by
  let m n := mode A.s.act f n z
  have e : synthZ m = orbit A.s.act f z :=
    synthZ_fourierCoeffZ (lifts_orbit l.lifts hz) (l.periodic hz) (l.grid hz)
  have t := synthZ_modulate m a 0
  have r : synthZ (fun n => waveZ n a • m n) = synthZ m := by
    refine synthZ_congr fun n hn => ?_
    by_cases nz : m n = 0
    · rw [nz,smul_zero]
    rw [waveZ, u n hn nz, KC.wave_zero,one_smul]
  rw [r, zero_add, e, orbit, orbit, act_zero] at t
  exact KC.ofK_injective t.symm

theorem orbit_frequency {v : Ang} {u : Ang → KC} (l : Lifts u) (per : PeriodicZ u)
    (inv : ∀ a (t : K), u (a+t • v) = u a)
    (hn : CartInt n) (nz : fourierCoeffZ u n ≠ 0) : pairZ n v = 0 := by
  have j a : HasDifZ u a v 0 :=
    (HasDifZ.const (x:=a) (v:=v) (u a)).congr_line (Filter.Eventually.of_forall fun t => (inv a t).symm)
  have e := fourierCoeffZ_of_hasDifZ l per (.const _) j hn
  rw [fourierCoeffZ_zero,smul_eq_mul] at e
  have w := (mul_eq_zero.mp e.symm).resolve_right nz
  have y := (mul_eq_zero.mp w).resolve_left ExactPrice.I.low.ne_zero
  rw [← KC.ofK_zero] at y
  exact (mul_eq_zero.mp (KC.ofK_injective y)).resolve_left circle_pos.ne'

variable (s : Rig K)

/-- Phase shift giving a move without change in ordinary polar angle. -/
def back (t ζ : K) : Ang :=
  cycle (triple ζ 0 (s.u*t + s.r*ζ))

theorem act_back (hu : s.u ≠ 0) (t ζ z) : s.act (back s t ζ) z = move t ζ 0 z := by
  simp [Rig.act, back, cycle, mul_inv_cancel_left₀ circle_pos.ne', Rig.translate, hu]

theorem Good.auto (l : Good A f) (hz : z ∈ A.U) (hu : A.s.u ≠ 0)
    (u : ∀ n, CartInt n → mode A.s.act f n z ≠ 0 → n 2 = 0)
    (t : K) : f (move t 0 0 z) = f z := by
  rw [← act_back A.s hu]
  refine l.invariant hz _ fun n hn live => ?_
  simp [pair_ang,back,cycle,u n hn live]

theorem Good.toric (l : Good A f) (hz : z ∈ A.U) (hu : A.s.u ≠ 0)
    (u : ∀ n, CartInt n → mode A.s.act f n z ≠ 0 → n 0 = 0 ∧ n 2 = 0) :
    ToricAt f z := by
  intro t ζ
  rw [← act_back A.s hu]
  refine l.invariant hz _ fun n hn live => ?_
  obtain ⟨x,y⟩ := u n hn live
  simp [pair_ang,back,cycle,x,y]

theorem toric_frequency (l : Lifts (orbit s.act f z)) (per : PeriodicZ (orbit s.act f z))
    (u : ∀ a, ToricAt f (s.act a z)) (hn : CartInt n) (live : mode s.act f n z ≠ 0) :
    n 0 = 0 ∧ n 2 = 0 := by
  have b (v : Ang) (h : v 1 = 0) : pairZ n v = 0 := by
    refine orbit_frequency l per (fun a t => ?_) hn live
    rw [orbit, orbit, add_comm, act_add]
    congr 1
    conv => lhs; arg 1; rw [Rig.act,Rig.translate]
    simp only [Pi.smul_apply,h,smul_zero,mul_zero]
    exact u a _ _
  exact ⟨by simpa [pair_ang] using b (triple 1 0 0) rfl,
    by simpa [pair_ang] using b (triple 0 0 1) rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver
