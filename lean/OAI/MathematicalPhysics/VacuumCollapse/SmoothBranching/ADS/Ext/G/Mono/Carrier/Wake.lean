module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier.Volterra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeBasic

/-!
# Transport on a pencil

Generic PDE part. The geometry supplies a ruling and a density conjugation
for the divergence term. The result is an ODE along each ruling, to which
we apply weighted Volterra. Finally return to fields, proving regularity at
the same conormal rates, even for a family with analytic parameters. We track
support windows; there is also uniqueness.

We apply this to the geometry in a mono inversion (`trM`, `trV`; see the
`Hold` payloads). The unknowns are two-tensors for the Einstein wave and
one-forms for the gauge wave. The velocity follows the null curves of a
pencil and we work away from the immediate wall collar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Set Waves Filter Function

variable [Zoom]

@[expose] def fee : ℝ := 0.00001

open EE.Spot Cal in
/-- Data from the geometry.

`U` are radial heights; `ray x t` the point at height t on the ruling through x.
`ok` is an active window, a union of rulings. Our data and solutions will have
even smaller support there.

The velocity v gives the derivative of motion along each active ruling;
it can be clipped arbitrarily on inactive rulings.
-/
structure Rig (N : Mesh X) (g : X → RM) (θ : X → X) where
  cozy : N.Cozy
  a : K
  c : K
  z : X → K
  U : Set K
  ray : X → K → X
  ok : Set X
  v : X → X
  height : Fringe N.pad 0 z
  maps : MapsTo z N.s U
  anchor : a ∈ U
  closed {d} : d ∈ U → Icc a d ⊆ U
  bigger {t} : t ∈ U → ∃ d ∈ U, t < d
  self {x} : x ∈ N.s → ray x (z x) = x
  ray_mem {x t} : x ∈ N.s → t ∈ U → ray x t ∈ N.s
  ray_z {x t} : x ∈ N.s → t ∈ U → z (ray x t) = t
  ray_ok {x t} : x ∈ N.s → t ∈ U → x ∈ ok → ray x t ∈ ok
  concat {x t s} : x ∈ N.s → t ∈ U → s ∈ U → ray (ray x t) s = ray x s
  lift : LiftsOn (uncurry ray) (N.s ×ˢ U)
  hol {x t} : x ∈ N.s → t ∈ U → HolAt (ray x) t
  ruling {x t} : x ∈ N.s → x ∈ ok → t ∈ U → difZ (ray x) t 1 = v (ray x t)
  sweep {u} : u ∈ Icc (0:K) 1 →
    N.pad.Map N.pad (fun x => ray x (a+u*(z x-a)))
  -- radial prices
  apos : 0 < a
  upper {t} : t ∈ U → t < c
  price_c : Price 0 c
  low {t} : t ∈ U → ExactPrice 0 (c-t)
  uniform {γ} : N.pad.Path γ → ∃ p, ∀ u ∈ delta, ExactPrice p (z (γ u))
  m : ℕ
  n : ℕ
  loss : ∃ q, Low q a ∧ m*q ≤ fee
  -- coefficients; arc statements need no price, except the scaling factors
  B : X → RM
  β : X → K
  liftB : LiftsOn B N.s
  liftβ : LiftsOn β N.s
  arcB {γ} : (N.pad.cut ok).Path γ → Arc (fun u => B (γ u))
  arcβ {γ} : (N.pad.cut ok).Path γ → Arc (fun u => β (γ u))
  limit {x} : x ∈ N.s → Limit (B x) (β x) (m/z x + n/(c-z x))
  S : X → K
  E : X → K
  push : Fringe (N.pad.cut ok) (-fee) S
  unpush : Fringe (N.pad.cut ok) (-fee) (fun x => (S x)⁻¹)
  pull : Fringe (N.pad.cut ok) (-fee) (fun x => (2 * E x * S x)⁻¹)
  regular {x} : x ∈ N.s → niceM g x ∧ (g x).IsSymm ∧ niceV θ x
  frame {x} : x ∈ N.s → x ∈ ok →
    Frame g θ x (v x) S (E x) (β x) ∧ B x = spin g x (v x)

namespace Rig

variable {I : Type} {N : Mesh X} {g : X → RM} {θ : X → X} {P : Pad I}

/-- Supporting condition, possibly family-specific. If a point isn't in
the support, neither is any earlier point of the ruling (up to the anchor). -/
structure Fits (r : Rig N g θ) (P : Pad I) (W : Set (I × X)) : Prop where
  lined : N.Lined P W
  sub {i x} : i ∈ P.s → x ∈ N.s → (i,x) ∈ W → x ∈ r.ok ∧ r.a < r.z x
  back {i x t} : i ∈ P.s → x ∈ N.s → (i,x) ∉ W → t ∈ Icc r.a (r.z x) → (i,r.ray x t) ∉ W

variable {J : Type} [Reps I J] {W : Set (I × X)} {r : Rig N g θ}
  {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  {p q : ℝ} {f h y : I → X → A} {i : I} {x : X}

def cff (r : Rig N g θ) (x : X) : K := (2*r.E x*r.S x)⁻¹

def rhs (r : Rig N g θ) (D : Hold A) (x : X) (f y : A) : A :=
  D.W (r.B x) (r.β x) 1 f y

lemma Fits.scale (k : r.Fits P W)
    {d : X → K} (hd : Fringe (N.pad.cut r.ok) p d)
    (hf : Hem (P.prod N.pad) W q (uncurry f)) :
    Hem (P.prod N.pad) W (p+q) (fun u => d u.2 • f u.1 u.2) := by
  have m := (Pad.Map.right (P := P) (Q := N.pad)).mono_left
    (Pad.cut_le (T := W))
  exact (hd.comp (m.cut (fun _ hu => (k.sub hu.1.1 hu.1.2 hu.2).1))).smul_cut hf k.lined.still

lemma near (r : Rig N g θ) (hx : x ∈ N.s) : ∀ᶠ x' in nhdsZ x, x' ∈ N.s :=
  Filter.mem_of_superset (disc_mem_nhdsZ _) ((r.cozy.disc hx).trans (r.cozy.sub hx))

omit [Module K A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
lemma Fits.vanish (k : r.Fits P W)
    (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hi : i ∈ P.s) (hx : x ∈ N.s) (hw : (i,x) ∉ W) :
    f i =ᶠ[nhdsZ x] fun _ => 0 := by
  filter_upwards [disc_mem_nhdsZ N.cost, r.near hx] with x' hd hx'
  exact hf.vanish (x := (i,x')) ⟨hi,hx'⟩ (mt (k.lined.hood hi hx (r.cozy.disc hx hd)).mp hw)

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
lemma Fits.outside (k : r.Fits P W) (D : Hold A)
    (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hy : Hem (P.prod N.pad) W q (uncurry y))
    (hi : i ∈ P.s) (hx : x ∈ N.s) (hw : (i,x) ∉ W) :
    difZ (y i) x (r.v x) = r.rhs D x (f i x) (y i x) := by
  have e := k.vanish hy hi hx hw
  rw [difZ_congr e, eq_of_eventuallyEq_nhdsZ e,
    eq_of_eventuallyEq_nhdsZ (k.vanish hf hi hx hw)]
  simp [rhs, Hold.W]

lemma Fits.eq_iff [ArcTheory] (k : r.Fits P W) (D : Hold A)
    (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hy : Hem (P.prod N.pad) W q (uncurry y))
    (hi : i ∈ P.s) (hx : x ∈ N.s)
    (eh : ∀ x ∈ N.s, h i x = r.S x • y i x) :
    D.tr g θ (h i) x = f i x ↔
      difZ (y i) x (r.v x) = r.rhs D x (r.cff x • f i x) (y i x) := by
  obtain ⟨rg, sg, rt⟩ := r.regular hx
  by_cases hw : (i,x) ∈ W
  · obtain ⟨fr,eb⟩ := r.frame hx (k.sub hi hx hw).1
    rw [D.transport rg sg rt fr ((hy.toFringe.fixLeft hi).holAt r.cozy hx) ((r.near hx).mono eh)]
    simp only [rhs, cff, eb, Hold.W, one_smul, uncurry_apply_pair]
  · refine iff_of_true ?_
      (k.outside D (f := fun i x => r.cff x • f i x) (k.scale r.pull hf) hy hi hx hw)
    rw [eq_of_eventuallyEq_nhdsZ (k.vanish hf hi hx hw)]
    apply D.zero rg sg rt
    filter_upwards [r.near hx, k.vanish hy hi hx hw] with x hx e
    rw [eh x hx,e,smul_zero]

/-! ## Ruling paths -/

def ode (r : Rig N g θ) (D : Hold A) (f : I → X → A) (i : I) (x : X)
    (t : K) : A → A :=
  r.rhs D (r.ray x t) (f i (r.ray x t))

variable (D : Hold A)

lemma ode_lift (r : Rig N g θ) (hf : Hem (P.prod N.pad) W p (uncurry f))
    {Z T : Type} [Reps Z T] {V : Set Z} {i : Z → I} {x : Z → X} {t : Z → K} {v : Z → A}
    (hi : LiftsOn i V) (hx : LiftsOn x V) (ht : LiftsOn t V) (hv : LiftsOn v V)
    (k : ∀ j ∈ V, i j ∈ P.s ∧ x j ∈ N.s ∧ t j ∈ r.U) :
    LiftsOn (fun j => r.ode D f (i j) (x j) (t j) (v j)) V := by
  let u j := r.ray (x j) (t j)
  have hu : LiftsOn u V := r.lift.comp (hx.pair ht) (fun _ hj => (k _ hj).2)
  have e : MapsTo u V N.s := fun _ hj => r.ray_mem (k _ hj).2.1 (k _ hj).2.2
  have hb := r.liftB.comp hu e
  refine LiftsOn.add (.sub ?_ ((r.liftβ.comp hu e).smul hv)) (.smul (.const _)
    (hf.lift.comp (hi.pair hu) fun _ hj => ⟨(k _ hj).1, e hj⟩))
  let := Fintype.ofFinite (Cart.Index A)
  have w : LiftsOn (fun j => ∑ k, Cart.coord (v j) k • D.rho (r.B (u j)) (Cart.unit k)) V :=
    .sum fun k _ => (hv.coord.apply k).smul (hb.linear (D.rho.flip (Cart.unit k)))
  simpa only [← map_smul, ← map_sum, Cart.sum_coord] using w

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
lemma ode_zero (r : Rig N g θ) (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hi : i ∈ P.s) (hx : x ∈ N.s) {t} (ht : t ∈ r.U) :
    Price p (r.ode D f i x t 0) := by
  simp [ode, rhs, Hold.W]
  exact hf.price (x := (i,r.ray x t)) ⟨hi, r.ray_mem hx ht⟩

def stop (r : Rig N g θ) (x : X) : K := max r.a (r.z x)

lemma stop_mem (r : Rig N g θ) (hx : x ∈ N.s) : r.stop x ∈ r.U := by
  rcases le_total r.a (r.z x) with h|h
  · rw [stop, max_eq_right h]; exact r.maps hx
  · rw [stop, max_eq_left h]; exact r.anchor

lemma weight_bound (r : Rig N g θ)
    {b} (hb : b ∈ r.U) (h : r.a ≤ b) :
    Price (-fee) (weight r.a r.c r.m r.n b) := by
  obtain ⟨q,hq,hf⟩ := r.loss
  have pb := r.price_c.of_le (r.apos.le.trans h) (r.upper hb).le
  exact (price_weight _ _ hq pb (r.low hb).low).mono (neg_le_neg hf)

open Whistle

def solution (r : Rig N g θ) (D : Hold A) (f : I → X → A) (i : I) (x : X) : A :=
  endpt (r.ode D f i x) r.a (r.stop x)

variable [GenericTheory]

lemma whistle (r : Rig N g θ) (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hi : i ∈ P.s) (hx : x ∈ N.s) {b} (hb : b ∈ r.U) (h : r.a ≤ b) :
    Whistle (r.ode D f i x) (weight r.a r.c r.m r.n) (cost r.c r.m r.n) r.a b := by
  refine whistle_power _ _ r.apos h (r.upper hb) r.price_c ?_ ?_
  · exact r.ode_lift D hf (.const i) (.const x) (.fst .id) (.snd .id)
      (fun _ ht => ⟨hi,hx,r.closed hb ht.1⟩)
  · intro t ht
    have ht' := r.closed hb ht
    have u := r.limit (r.ray_mem hx ht')
    rw [r.ray_z hx ht'] at u
    exact D.half u 1 _

variable [IntegrationTheory] [SolveTheory]

lemma price_sol (r : Rig N g θ) (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hi : i ∈ P.s) (hx : x ∈ N.s) :
    Price (p-fee) (r.solution D f i x) := by
  have hb := r.stop_mem hx
  have u := r.whistle D hf hi hx hb (le_max_left _ _)
  exact u.price_endpt (fun _ ht => r.ode_zero D hf hi hx (r.closed hb ht))
    (r.weight_bound hb u.le)

lemma lift_sol (r : Rig N g θ) (hf : Hem (P.prod N.pad) W p (uncurry f)) :
    LiftsOn (uncurry (r.solution D f)) (P.s ×ˢ N.s) :=
  lifts_endpt (F:=fun x => r.ode D f x.1 x.2) (.const r.a)
    (.max (.const _) (r.height.lift.comp (.snd .id) (fun _ hx => hx.2)))
    (fun _ hx => ⟨_,_,r.whistle D hf hx.1 hx.2 (r.stop_mem hx.2) (le_max_left _ _)⟩)
    (r.ode_lift D hf (.fst (.fst .id)) (.snd (.fst .id)) (.fst (.snd .id)) (.snd (.snd .id))
      (fun _ hx => ⟨hx.1.1,hx.1.2,r.closed (r.stop_mem hx.1.2) hx.2⟩))

lemma Fits.vanish_sol (k : r.Fits P W) (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hi : i ∈ P.s) (hx : x ∈ N.s) (hw : (i,x) ∉ W) :
    r.solution D f i x = 0 := by
  rw [solution, stop]
  rcases le_total (r.z x) r.a with e|e
  · rw [max_eq_left e, endpt_self]
  rw [max_eq_right e]
  have hb := r.maps hx
  apply zero_of_price
  intro q
  rw [show q = (q + fee) + (-fee) by ring]
  apply (r.whistle D hf hi hx hb e).price_endpt _ (r.weight_bound hb e)
  intro t ht
  have eq : f i (r.ray x t) = 0 :=
    hf.vanish (x := (i,r.ray x t)) ⟨hi,r.ray_mem hx (r.closed hb ht)⟩ (k.back hi hx hw ht)
  simp [ode, rhs, Hold.W, eq]

variable [ArcTheory]

lemma arc_sol (r : Rig N g θ) (hf : Hem (P.prod N.pad) W p (uncurry f))
    {γ : K → I} {X : K → Waves.X} (hi : P.Path γ) (hx : N.pad.Path X)
    (hw : ∀ t ∈ delta, X t ∈ r.ok ∧ r.a ≤ r.z (X t)) :
    Arc (fun t => r.solution D f (γ t) (X t)) := by
  let b t := r.z (X t)
  have ba := (r.height.arc hx).sub (.const r.a)
  have hb : MapsTo b delta r.U := r.maps.comp hx.maps
  have whistle t ht := r.whistle D hf (hi.maps ht) (hx.maps ht) (hb ht) (hw t ht).2
  let atU u t := r.a + u*(b t-r.a)
  have into u (hu : u ∈ Icc 0 1) : MapsTo (atU u) delta r.U :=
    fun t ht => r.closed (hb ht) ((whistle t ht).segment hu)
  suffices Arc (fun t => endpt (r.ode D f (γ t) (X t)) r.a (b t)) from
    this.congr fun t ht => by rw [solution, stop, max_eq_right (hw t ht).2]
  refine arc_endpt (p:=p) whistle ba
    (fun _ ht _ hz => r.ode_zero D hf (hi.maps ht) (hx.maps ht) (r.closed (hb ht) hz)) ?_ ?_
  · intro u hu
    obtain ⟨q,hq⟩ := r.uniform ((r.sweep hu).path hx)
    apply arc_weight (p:=q) _ _ ((Arc.const _).add ((Arc.const _).mul ba)) _
      (fun _ ht => r.low (into u hu ht))
    intro t ht
    have h := hq t ht
    rw [r.ray_z (hx.maps ht) (into u hu ht)] at h
    exact h
  · intro u hu v hv
    have hr := (r.sweep hu).path hx
    have hok := hr.cut (fun t ht => r.ray_ok (hx.maps ht) (into u hu ht) (hw t ht).1)
    exact (((r.arcB hok).bilinear hv D.rho).sub ((r.arcβ hok).smul hv)).add
      ((Arc.const _).smul (hf.arc (hi.pair hr)))

lemma Fits.hem_sol (k : r.Fits P W) (hf : Hem (P.prod N.pad) W p (uncurry f)) :
    Hem (P.prod N.pad) W (p-fee) (uncurry (r.solution D f)) where
  lift := r.lift_sol D hf
  price hx := r.price_sol D hf hx.1 hx.2
  vanish hx := k.vanish_sol D hf hx.1 hx.2
  arc {γ} h := by
    by_cases hw : γ 0 ∈ W
    · refine r.arc_sol D hf h.fst h.snd fun t ht => ?_
      have := k.sub (h.maps ht).1 (h.maps ht).2 ((k.lined.still h ht).mpr hw)
      exact ⟨this.1,this.2.le⟩
    · exact (Arc.const 0).congr fun t ht => (k.vanish_sol D hf
        (h.maps ht).1 (h.maps ht).2 (mt (k.lined.still h ht).mp hw)).symm

/-! ## Equation -/

omit [ArcTheory] in
lemma solves_sol (r : Rig N g θ) (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hi : i ∈ P.s) (hx : x ∈ N.s) {b} (hb : b ∈ r.U) (h : r.a ≤ b) :
    SolvesZ (r.ode D f i x) (fun t => r.solution D f i (r.ray x t)) (Icc r.a b) := by
  have s := (r.whistle D hf hi hx hb h).solves
  apply s.congr
  intro t ht
  have ht' := r.closed hb ht
  change _ = r.solution D f i (r.ray x t)
  rw [solution, stop, r.ray_z hx ht', max_eq_right ht.1]
  refine ((r.whistle D hf hi (r.ray_mem hx ht') hb h).endpt_eq
    (s.congr_field ?_) (endpt_self ..) ht).symm
  intro u hu
  rw [ode, ode, r.concat hx ht' (r.closed hb hu)]

lemma Fits.eq_sol (k : r.Fits P W) (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hi : i ∈ P.s) (hx : x ∈ N.s) :
    difZ (r.solution D f i) x (r.v x) = r.rhs D x (f i x) (r.solution D f i x) := by
  have hy := k.hem_sol D hf
  by_cases hw : (i,x) ∈ W
  · obtain ⟨ho,hx'⟩ := k.sub hi hx hw
    have hz := r.maps hx
    obtain ⟨b,hb,hb'⟩ := r.bigger hz
    have near : NearZ (r.z x) (Icc r.a b) := by
      obtain ⟨e,he⟩ := exists_mon_lt (lt_min (sub_pos.mpr hx') (sub_pos.mpr hb'))
      rw [lt_min_iff] at he
      refine ⟨e,fun t ht => ?_⟩
      have := abs_lt.mp (mem_disc.mp ht).abs_lt_mon
      constructor <;> linarith
    have d := ((r.solves_sol D hf hi hx hb (hx'.trans hb').le).hasDifZ near).difZ
    have hr : HolAt (r.solution D f i) (r.ray x (r.z x)) := by
      rw [r.self hx]; exact (hy.toFringe.fixLeft hi).holAt r.cozy hx
    rwa [hr.difZ_comp (r.hol hx hz), r.ruling hx ho hz, ode, r.self hx] at d
  · exact k.outside D hf hy hi hx hw

lemma Fits.unique_sol (k : r.Fits P W) (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hi : i ∈ P.s)
    (hy : Hem (P.prod N.pad) W q (uncurry y))
    (eq : ∀ x ∈ N.s, difZ (y i) x (r.v x) = r.rhs D x (f i x) (y i x))
    (hx : x ∈ N.s) :
    y i x = r.solution D f i x := by
  by_cases hw : (i,x) ∈ W
  swap
  · rw [k.vanish_sol D hf hi hx hw]; exact hy.vanish (x:=(i,x)) ⟨hi,hx⟩ hw
  obtain ⟨ho,hx'⟩ := k.sub hi hx hw
  have hz := r.maps hx
  have hu := r.closed hz
  have hr : Fringe N.pad q (y i) := hy.toFringe.fixLeft hi
  let Y t := y i (r.ray x t)
  have w := r.whistle D hf hi hx hz hx'.le
  have hY : LiftsOn Y (Icc r.a (r.z x)) :=
    hr.lift.comp (r.lift.comp (.pair (.const x) .id) fun _ ht => ⟨hx, hu ht⟩)
      (fun _ ht => r.ray_mem hx (hu ht))
  have s : SolvesZ (r.ode D f i x) Y (Icc r.a (r.z x)) := by
    refine .of_hasDifZ hY (w.lifts_rhs hY) (fun t ht => ?_)
    have hm := r.ray_mem hx (hu ht.mem)
    have a := hr.holAt r.cozy hm
    have b := r.hol hx (hu ht.mem)
    refine ((a.comp b).hasDifZ 1).congr_value ?_
    rw [a.difZ_comp b, r.ruling hx ho (hu ht.mem), eq _ hm]
    rfl
  have ha : Y r.a = 0 := by
    have hm := r.ray_mem hx r.anchor
    apply hy.vanish (x:=(i,_)) ⟨hi,hm⟩
    intro hw
    have := (k.sub hi hm hw).2
    rw [r.ray_z hx r.anchor] at this
    exact lt_irrefl _ this
  rw [solution, stop, max_eq_right hx'.le, w.endpt_eq s ha w.right]
  exact (congrArg (y i) (r.self hx)).symm

/-! ## Conclusion -/

def output (r : Rig N g θ) (D : Hold A) (f : I → X → A) (i : I) (x : X) : A :=
  r.S x • r.solution D (fun i x => r.cff x • f i x) i x

/-- Solve on the whole mesh with the required support. -/
theorem Fits.solve (k : r.Fits P W) (hf : Hem (P.prod N.pad) W p (uncurry f)) :
    Hem (P.prod N.pad) W (p - 0.0001) (uncurry (r.output D f)) ∧
    ∀ i ∈ P.s, ∀ x ∈ N.s, D.tr g θ (r.output D f i) x = f i x := by
  have h : Hem _ _ _ (uncurry fun i x => r.cff x • f i x) := k.scale r.pull hf
  have hy := k.hem_sol D h
  refine ⟨(k.scale r.push hy).mono ?_, fun i hi x hx => ?_⟩
  · unfold fee; linarith
  · exact (k.eq_iff D hf hy hi hx (fun _ _ => rfl)).mpr (k.eq_sol D h hi hx)

theorem Fits.unique (k : r.Fits P W) (hf : Hem (P.prod N.pad) W p (uncurry f))
    (hh : Hem (P.prod N.pad) W q (uncurry h))
    (hi : i ∈ P.s)
    (eq : ∀ x ∈ N.s, D.tr g θ (h i) x = f i x)
    (hx : x ∈ N.s) :
    h i x = r.output D f i x := by
  have hs : Hem _ _ _ (uncurry fun i x => r.cff x • f i x) := k.scale r.pull hf
  let y i x := (r.S x)⁻¹ • h i x
  have hy : Hem _ _ _ (uncurry y) := k.scale r.unpush hh
  have e (x) (hx : x ∈ N.s) : h i x = r.S x • y i x := by
    by_cases hw : (i,x) ∈ W
    · exact (smul_inv_smul₀ (r.frame hx (k.sub hi hx hw).1).1.fac _).symm
    · have hz : h i x = 0 := hh.vanish (x:=(i,x)) ⟨hi,hx⟩ hw
      simp [y,hz]
  have g := k.unique_sol D hs hi hy
    (fun x hx => (k.eq_iff D hf hy hi hx e).mp (eq x hx)) hx
  rw [output, e x hx,g]

theorem Fits.kernel (k : r.Fits P W) (hh : Hem (P.prod N.pad) W q (uncurry h))
    (hi : i ∈ P.s)
    (eq : ∀ x ∈ N.s, D.tr g θ (h i) x = 0)
    (hx : x ∈ N.s) :
    h i x = 0 := by
  apply zero_of_price
  intro p
  have hf : Hem (P.prod N.pad) W (p+0.0001) (uncurry fun _ _ => (0:A)) := .zero
  rw [k.unique D hf hh hi eq hx]
  have hs := (k.solve D hf).1
  rw [add_sub_cancel_right] at hs
  exact hs.price (x:=(i,x)) ⟨hi,hx⟩

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier
