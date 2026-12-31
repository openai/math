module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge.Cube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Displace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig

/-!
# Gauge homotopy in the palette

First get the crude primitive to commute with analytic motion, by
working in a comoving frame. Then use this only sandwiched between
two averagings, to preserve the palette. Output: sandwich_answer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Primitive in moving coordinates

For the phase-independent middle leg of the ADS qecho gauge construction.
Conjugate stationary homotopies by pullback under the strip step. To check
analytic dependence with comoving tests, take pullbacks by the test motion
as well. In reference coordinates this amounts to pullback under a walk
with only very small variation, which doesn't affect the test.
-/

section

open ZoomCalc Wave Wave.Lab Box
open Function (invFun)
open scoped ZoomCalc.Fast

variable [Request] [Design] {n : ℕ} {w r k : ℝ}

theorem jj : 1 ≤ Jj := by
  exact_mod_cast (show 1 ≤ c 80 from c_pos (by decide))

theorem pos_k (hk : 10 * Jj ≤ k) : 0 < k := by linarith only [jj, hk]
theorem pos_r (hk : 10 * Jj ≤ k) : 0 ≤ 2 * k := by linarith only [pos_k hk]

theorem cap_r (hk : 10 * Jj ≤ k) : 3 * Jj ≤ 2 * k := by linarith only [jj, hk]

variable [Block] {X R : Type} [Reps X R]

theorem tick_ktx (t : K) (x : KV 3) (j) :
    ktx t x + tick j = ktx (t + 2 * K.pi * j) x := by
  funext i
  cases i using Fin.cases <;> simp [tick, unit_eval, Ne.symm]

theorem clock [Loom] {A : Type} {f : TField A} {S} (hf : PerT f S) (θ) :
    Clocked S (f θ) := by
  intro x
  rw [← ktx_ksp x]
  intro hx j hj
  rw [tick_ktx]
  exact hf.time _ _ _ hx _ hj

theorem space_tick (x : W) (j) : space (x + tick j) = space x := by
  funext i
  simp [space, tick, unit_eval, Ne.symm]

theorem tick_tube (x : W) (j) : x + tick j ∈ kTube ↔ x ∈ kTube := by
  change space _ ⬝ᵥ space _ ≤ 1 ↔ _
  rw [space_tick]; rfl

theorem un_tick (x : W) (j) :
    KESU.unstereo (x + tick j) = KESU.shift (2 * K.pi * j) (KESU.unstereo x) := by
  rw [KESU.unstereo, space_tick]
  simp only [tick, Pi.add_apply, Pi.smul_apply, unit_eval, ite_true, smul_eq_mul, mul_one]
  rfl

section
variable [StepTheory] {f : K → K}

theorem turn_tick (h : Step f) {j} (hj : IntK j) (x : W) :
    turnT f (x + tick j) = turnT f x + tick j := by
  have hi : Function.Injective KESU.unstereo :=
    Function.LeftInverse.injective KESU.stereo_unstereo
  apply hi
  rw [h.un_turnT, un_tick, un_tick, h.un_turnT, h.shift_turn]
  rw [mul_comm _ j]
  exact K.sin_int_mul_two_pi hj

theorem stable_turn (hk : 10 * Jj ≤ k) (h : Step f) :
    Stable (2 * k) (turnT f) kTube kTube :=
  ⟨(h.regularZ_turnT.mono subset_kThick).weaken (cap_r hk),
   h.turnT_maps, fun _ hx => h.maps_turnT_ball (pos_r hk) hx⟩

theorem germ_turn (h : Step f) {x} (hx : x ∈ kTube) :
    HolAt (turnT f) x :=
  germ h.regularZ_turnT (subset_kThick hx)

theorem price_turn (h : Step f) {x} (hx : x ∈ kTube) :
    Price 0 (jac (turnT f) x) :=
  fun i j => (h.price_dif_turnT (subset_kThick hx) (price_unit j)).apply i

variable [ArcTheory]

theorem pb_turn_turn (h : Step f) {g} (hg : Step g) (a : Form n) {x} (hx : x ∈ kTube) :
    pb (turnT f) (pb (turnT g) a) x = pb (turnT (g ∘ f)) a x := by
  have e : turnT g ∘ turnT f = turnT (g ∘ f) := funext (hg.turnT_turnT h)
  rw [pb_comp (germ_turn h hx) (germ_turn hg (h.turnT_maps hx)), e]

theorem pb_cancel (h : Step f) (a : Form n) {x} (hx : x ∈ kTube) :
    pb (turnT f) (pb (turnT (invFun f)) a) x = a x := by
  rw [pb_turn_turn h h.inv a hx, h.inv_comp, show turnT id = id from funext turnT_id, pb_id]

end

section
variable [KCartDiff]

/-- Joint lifting of Jacobians; use a discrete auxiliary parameter set. -/
theorem joint_jac {g : X → W → W} {A : Set X}
    (hl : LiftsOn (Function.uncurry g) (A ×ˢ Set.univ))
    (hr : ∀ z ∈ A, RegularZ r (g z) kTube) :
    LiftsOn (fun p => jac (g p.1) p.2) (A ×ˢ kTube) := by
  let : KClose X := ⟨fun _ => Eq, fun _ _ => rfl, Eq.symm, Eq.trans, fun h _ => h⟩
  let : Arcs X := ⟨fun _ => True, fun _ _ => trivial, fun _ => trivial⟩
  have e {p q : X × W} (h : q ∈ kBall r p) : q.1 = p.1 :=
    let ⟨_, _, h⟩ := (mem_kBall_prod.mp h).1; h
  have h : RegularZ r (Function.uncurry g) (A ×ˢ kTube) := {
    lifts := hl.mono (fun _ ⟨_, hp, h⟩ => ⟨by rw [e h]; exact hp.1, Set.mem_univ _⟩)
    hol := by
      intro p hp y ha hm
      exact ((hr _ hp.1).hol p.2 hp.2 ha.snd (fun _ ht => (mem_kBall_prod.mp (hm ht)).2)).congr
        fun _ ht => (congrArg (fun z => g z _) (e (hm ht))).symm
  }
  exact (reg_jac_snd h).liftsOn

end

/-! ### Arc tests -/

def Test (a : K → Form n) : Prop := ∀ x ∈ kTube, Arc (fun t => a t x)

/-- A nearly fixed change of coordinates. -/
structure Quiet (k : ℝ) (f : K → K → K) : Prop extends Walk f where
  size : 10 * Jj ≤ k
  near {t} : t ∈ delta → ∀ x, Price (10 * k) (f t x - f 0 x)

section
variable [StepTheory] {f : K → K → K}

theorem jac_arc (h : Walk f) {x} (hx : x ∈ kTube) :
    Arc (fun t => jac (turnT (f t)) x) :=
  arc_pi_iff.mpr fun _ => arc_pi_iff.mpr fun _ =>
    (h.arc_dif_turnT (subset_kThick hx) _).apply _

theorem Quiet.inv (h : Quiet k f) : Quiet k (fun t => invFun (f t)) := by
  have h0 := h.ok zero_mem_delta
  have gap : 3 * Jj < 10 * k := by linarith only [h.size, jj]
  refine ⟨⟨fun ht => (h.ok ht).inv, fun x => h.toWalk.pop (x := invFun (f 0) x)
    ?_ (.const x)⟩, h.size, ?_⟩
  · intro t ht
    have hp := h.near ht (invFun (f 0) x)
    rw [h0.apply_inv] at hp
    exact (hp.high gap).sub_symm
  · intro t ht x
    have hp := h.near ht (invFun (f t) x)
    rw [(h.ok ht).apply_inv] at hp
    simpa only [h0.inv_apply] using h0.inv.price_sub hp.sub_symm

variable [ArcTheory]

theorem Quiet.transport (h : Quiet k f) {a : K → Form n}
    (hr : ∀ t ∈ delta, RegularZ (2 * k) (a t) kTube)
    (ha : Test a) : Test (fun t => pb (turnT (f t)) (a t)) := by
  intro x hx
  have h0 := h.ok zero_mem_delta
  have gap : 2 * k < 10 * k := by linarith only [h.size, jj]
  have hm : Set.MapsTo (fun t => turnT (f t) x) delta (kBall (2 * k) (turnT (f 0) x)) :=
    fun _ ht => ⟨_, gap, (h.ok ht).turnT_nearby h0 (h.near ht) (subset_kThick hx)⟩
  exact arc_pull (jac_arc h.toWalk hx) (ArcTheory.arc_diag (fun t u => a t (turnT (f u) x))
    (fun t ht => (hr t ht).hol _ (h0.turnT_maps hx)
      (h.toWalk.arc_turnT (subset_kThick hx)) hm)
    (fun _ hu => ha _ ((h.ok hu).turnT_maps hx)))

theorem test_motion (h : Walk f) {a : K → Form n} :
    Test (fun t => pb (turnT (f t)) (a t)) ↔
    ∀ x ∈ kTube, Arc (fun t => a t (turnT (f t) x)) := by
  constructor
  · intro ha x hx
    have l : Arc (fun t => jac (turnT (invFun (f t))) (turnT (f t) x)) :=
      arc_pi_iff.mpr fun _ => arc_pi_iff.mpr fun _ =>
        (h.arc_dif_turnT_inv (subset_kThick hx) _).apply _
    apply (arc_pull l (ha x hx)).congr
    intro t ht
    have s := h.ok ht
    have e := pb_cancel s.inv (a t) (s.turnT_maps hx)
    rw [s.inv_inv, pb, s.inv_turnT] at e
    exact e
  · exact fun ha _ hx => arc_pull (jac_arc h hx) (ha _ hx)

end

/-! ### Deck in reference coordinates -/

section
variable [KCartDiff] [ArcTheory] [StepTheory]

theorem Fiber.turn {D : Deck X} {a : X → Form n} (ha : Fiber D w a kTube)
    (hk : 10 * Jj ≤ k) (he : D.r = 2 * k)
    {f : X → K → K} (hf : ∀ z ∈ D.dom, Step (f z))
    (hl : LiftsOn (Function.uncurry f) (D.dom ×ˢ Set.univ)) :
    Fiber D w (fun z => pb (turnT (f z)) (a z)) kTube := by
  have st z (hz : z ∈ D.dom) : Stable D.r (turnT (f z)) kTube kTube :=
    he.symm ▸ stable_turn hk (hf z hz)
  have jt := joint_turnT hf hl
  have jj := joint_jac (g := fun z => turnT (f z)) jt (fun z hz => (st z hz).reg)
  have hq := lifts_pull jj (ha.joint.comp (LiftsOn.id.fst.pair (jt.mono
    (fun _ h => ⟨h.1, Set.mem_univ _⟩))) (fun _ h => ⟨h.1, (st _ h.1).maps h.2⟩))
  refine ⟨fun z hz => (st z hz).pb_reg (ha.reg z hz), ?_,
    fun z hz _ hx => price_pull (price_turn (hf z hz) hx)
      (ha.price z hz _ ((st z hz).maps hx)), hq⟩
  intro z hz x hx j hj
  have s := hf z hz
  rw [pb, jac_tick (turn_tick s hj) (germ_turn s hx), turn_tick s hj,
      ha.clock z hz _ (s.turnT_maps hx) j hj]
  rfl

end

def out (s : Strip) (a : Form n) := pb (turnT (invFun s.r)) a

def back (s : Strip) (a : Form n) := pb (turnT s.r) a

section
variable [Loom] {F : Family X}

abbrev bandOf (F : Family X) (z : X) : Strip := (F.plan z).s

theorem step (hv : F.Valid) (z) (hz : z ∈ F.dom) :
    Step (bandOf F z).r := (hv.plan z hz).strip.step

theorem joint_r (hv : F.Valid) :
    LiftsOn (Function.uncurry (fun z => (bandOf F z).r)) (F.dom ×ˢ Set.univ) :=
  hv.joint.r.mono fun _ h => h.1

def deck (hv : F.Valid) : Deck X where
  dom := F.dom
  tests := {p | ∃ f, F.paths p f}
  maps := fun ⟨_, hp⟩ => hv.mapsTo hp
  r := 2 * F.k
  nonneg := pos_r hv.lower

/-- Basic fields, moving with the strip. -/
structure FieldOK (hv : F.Valid) (w : ℝ) (a : X → Form n) : Prop extends
    Fiber (deck hv) w a kTube where
  motion {p f} : F.paths p f → Test (fun t => pb (turnT (f t)) (a (p t)))

variable [StepTheory]

theorem quiet (hv : F.Valid) {p f} (hp : F.paths p f) :
    Quiet F.k (fun t => (bandOf F (p t)).r ∘ f t) := by
  have h := hv.slide hp
  refine ⟨h.r_walk (fun _ ht => (hv.plan _ (hv.mapsTo hp ht)).strip), hv.lower, ?_⟩
  intro t ht x
  rw [h.step.init]
  exact h.gauge x ht

variable [KCartDiff] [ArcTheory] {hv : F.Valid}

theorem field_out {a : X → Form n} (ha : FieldOK hv w a) :
    Grain (deck hv) w (fun z => out (bandOf F z) (a z)) kTube := by
  refine ⟨ha.toFiber.turn hv.lower rfl (fun _ hz => (step hv _ hz).inv)
    (joint_inv (step hv) (joint_r hv)), ?_⟩
  rintro p ⟨f, hp⟩ x hx
  have h := quiet hv hp
  have m := (hv.slide hp).step
  apply (h.inv.transport (fun _ ht =>
    (stable_turn hv.lower (m.ok ht)).pb_reg (ha.reg _ (hv.mapsTo hp ht))) (ha.motion hp) x hx).congr
  intro t ht
  have s := step hv _ (hv.mapsTo hp ht)
  have e : f t ∘ invFun ((bandOf F (p t)).r ∘ f t) = invFun (bandOf F (p t)).r := by
    funext y
    apply s.bijective.injective
    rw [s.apply_inv]
    exact (h.ok ht).apply_inv y
  beta_reduce
  rw [pb_turn_turn (h.ok ht).inv (m.ok ht) _ hx, e]
  rfl

theorem field_back {a : X → Form n} (ha : Grain (deck hv) w a kTube) :
    FieldOK hv w (fun z => back (bandOf F z) (a z)) := by
  refine ⟨ha.toFiber.turn hv.lower rfl (step hv) (joint_r hv), ?_⟩
  intro p f hp x hx
  apply ((quiet hv hp).transport (fun _ ht => ha.reg _ (hv.mapsTo hp ht))
    (ha.arc p ⟨_, hp⟩) x hx).congr
  exact fun _ ht => (pb_turn_turn ((hv.slide hp).step.ok ht)
    (step hv _ (hv.mapsTo hp ht)) _ hx).symm

end

/-! ### Extension by zero -/

theorem cocycle_mono {S U} {a : Form n} (h : Cocycle a S) (hs : U ⊆ S) :
    Cocycle a U := ⟨fun _ hx => h.alt _ (hs hx), fun _ hx => h.shut _ (hs hx)⟩

section
open Filter
variable [KmanTheory] {b : Bias}

theorem tube_germ {a c : Form n} (hr : 0 ≤ r) (ha : RegularZ r a kTube)
    (hc : RegularZ r c kTube) (he : Set.EqOn a c kTube) {x} (hx : x ∈ kTube) :
    a =ᶠ[nhdsZ x] c := by
  filter_upwards [eventually_high_nhdsZ (x := x) r] with y hy
  exact ((throughSet_tube hr).through x hx).unique (ha.hol x hx) (hc.hol x hx)
    (fun _ h => he h.2) hy

theorem outside_tube {x : W} (hx : x ∉ kTube) :
    ∀ᶠ y in nhdsZ x, y ∉ kTube := by
  rw [kTube_iff, not_le] at hx
  obtain ⟨p, hp⟩ := exists_low hx.ne
  filter_upwards [eventually_high_nhdsZ (x := x) (max 0 p)] with y hy
  intro h
  have hz : High (max 0 p) (kZ x - kZ y) :=
    tightZ_kZ.mapsTo (le_max_left ..) _ h hy.sub_symm
  have e := (hz.mono (le_max_right ..)).abs_lt hp
  rw [abs_of_neg hx] at e
  exact (kTube_iff _ |>.mp h).not_gt (by linarith only [e, neg_le_abs (kZ x - kZ y)])

theorem d_prep (hr : 0 ≤ r) {a : Form n} (ha : RegularZ r a kTube)
    (ht : b.TinyZero r a) :
    Set.EqOn (d (b.prep a)) (b.prep (d a)) b.zone := by
  intro x hx
  by_cases hm : x ∈ kTube
  · rw [b.prep_eq _ hm]
    exact d_congr (tube_germ hr ((Bias.regular_prep hr ht ha).mono b.in_zone)
      ha (fun _ => b.prep_eq a) hm)
  · rw [b.prep_zero _ hx hm]
    cases b
    · exact (hm hx).elim
    have e : Bias.outward.prep a =ᶠ[nhdsZ x] (fun _ => 0) := by
      filter_upwards [outside_tube hm] with y hy
      exact Bias.prep_zero _ _ (Set.mem_univ _) hy
    rw [d_congr e, d_const]

end

theorem alt_prep {a : Form n} (h : ∀ x ∈ kTube, Alt (a x)) {b : Bias} :
    ∀ x ∈ b.zone, Alt (b.prep a x) := by
  intro x hx
  by_cases hm : x ∈ kTube
  · rw [b.prep_eq _ hm]; exact h _ hm
  · rw [b.prep_zero _ hx hm]; exact alt_zero

section
variable [KmanTheory] {b : Bias}

theorem cocycle_prep (hr : 0 ≤ r) {a : Form n} (ha : RegularZ r a kTube)
    (ht : b.TinyZero r a) (hc : Cocycle a kTube) :
    Cocycle (b.prep a) b.zone := by
  refine ⟨alt_prep hc.alt, ?_⟩
  intro x hx
  rw [d_prep hr ha ht hx]
  by_cases hm : x ∈ kTube
  · rw [b.prep_eq _ hm]; exact hc.shut _ hm
  · exact b.prep_zero _ hx hm

theorem finds_prep (hr : 0 ≤ r) {a : Form (n + 1)} {c : Form n}
    (hc : RegularZ r c kTube) (ht : b.TinyZero r c) (h : Finds a c kTube) :
    Finds (b.prep a) (b.prep c) b.zone :=
  ⟨alt_prep h.alt, fun _ hx => (d_prep hr hc ht hx).trans
    (b.prep_congr (fun _ hy => h.eqn _ hy) hx)⟩

open Box.Bias in
theorem room_prep {D : Deck X} {a : X → Form n} (ha : Grain D w a kTube)
    (ht : ∀ z ∈ D.dom, outward.TinyZero D.r (a z)) :
    Grain D w (fun z => outward.prep (a z)) room := by
  have e z x (hx : x ∉ kTube) : outward.prep (a z) x = 0 :=
    outward.prep_zero _ (Set.mem_univ _) hx
  refine {
    reg := fun z hz => (regular_prep D.nonneg (ht z hz) (ha.reg z hz)).mono (Set.subset_univ _)
    joint := (lifts_prep ht ha.joint).mono (fun _ h => ⟨h.1, Set.mem_univ _⟩)
    clock := ?_
    price := ?_
    arc := ?_
  }
  · intro z hz x _ j hj
    by_cases hx : x ∈ kTube
    · rw [prep_eq _ _ hx, prep_eq _ _ ((tick_tube x j).mpr hx)]
      exact ha.clock z hz x hx j hj
    · rw [e _ x hx, e _ _ (mt (tick_tube x j).mp hx)]
  · intro z hz x _
    by_cases hx : x ∈ kTube
    · rw [prep_eq _ _ hx]; exact ha.price z hz _ hx
    · rw [e _ x hx]; exact .zero
  · intro p hp x _
    by_cases hx : x ∈ kTube
    · exact (ha.arc p hp x hx).congr (fun _ _ => (prep_eq _ _ hx).symm)
    · exact (Arc.const _).congr (fun _ _ => (e _ x hx).symm)

end

/-! ### Edge geometry under dilation -/

theorem gap_bound (x : W) :
    1 - krad (space x) ≤ kZ x := by
  rw [kZ, KSph.factor, ← krad_sq, le_sub_iff_add_le,
      le_div_iff₀ (by positivity : 0 < 1 + krad (space x) ^ 2)]
  linarith only [mul_nonneg (krad_nonneg (space x)) (sq_nonneg (1 - krad (space x)))]

theorem no_cube {x : W} (hz : High 0 (kZ x)) : x ∉ cube := by
  intro hc
  have p : krad (space x) ^ 2 ≤ ∑ _i : Fin 3, ((1:K) / 4) ^ 2 := by
    rw [krad_sq]
    apply Finset.sum_le_sum
    intro i _
    rw [← sq, ← sq_abs (space x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc _ i.succ_ne_zero) _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at p
  have h : High 0 (2 * kZ x) := by simpa only [zero_add] using (Price.ofNat 2).mul_high hz
  have e := h.abs_lt ExactPrice.one.low
  rw [abs_one] at e
  linarith only [gap_bound x, p, e, le_abs_self (2 * kZ x), sq_nonneg (krad (space x) - 1 / 2)]

theorem dilate_close {x : W} (hz : High r (kZ x))
    {t} (ht : t ∈ interval) (hy : dilate t x ∈ kTube) :
    dilate t x ∈ kBall r x := by
  change High r (dilate t x - x)
  rw [← ktx_ksp (dilate t x - x), high_ktx, ksp_sub]
  constructor
  · simp only [Pi.sub_apply, dilate, slide, add_zero, Pi.add_apply, Pi.smul_apply, spatial_val,
      ite_true, smul_zero, sub_self]
    exact .zero
  · change High _ (space (dilate t x) - space x)
    rw [dilate, slide_space, add_smul, one_smul, add_sub_cancel_left, ← high_krad_iff]
    apply hz.of_abs_le
    have ht' : 0 ≤ (1 - t) * 7 := mul_nonneg (sub_nonneg.mpr ht.2) (by norm_num)
    rw [abs_of_nonneg (krad_nonneg _), krad_smul, abs_of_nonneg ht']
    have h := radius_bound hy
    rw [dilate, slide_space, krad_smul, abs_of_nonneg (add_nonneg zero_le_one ht')] at h
    linarith only [h, gap_bound x, le_abs_self (kZ x)]

section
variable [StepTheory]

theorem high_turn {f : K → K} (h : Step f) {x} (hz : High r (kZ x)) :
    High r (kZ (turnT f x)) := by
  rw [h.kZ_turnT]
  rw [← KESU.z_unstereo x] at hz
  simpa only [sub_add_cancel] using
    ((h.price_z_turn hz.price).high (by linarith only : r < r + 20)).add hz

theorem tiny_out {s : Strip} (hs : s.OK k) {a : Form n} {b : Bias}
    (ht : b.TinyZero r a) : b.TinyZero r (out s a) := by
  intro hb x hx hz
  have f := hs.step.inv
  rw [out, pb, ht hb _ (f.turnT_maps hx) (high_turn f hz), map_zero]

open Box.Bias in
theorem dilation_safe [KmanTheory] {s : Strip} (hs : s.OK k) {a : Form n}
    (h : outward.Ready s a) {x} (hx : x ∈ kTube) (he : atEdge s x) :
    turnT s.r x ∉ cube ∧ ∀ t ∈ interval,
      outward.prep (out s a) (dilate t (turnT s.r x)) = 0 := by
  obtain ⟨q, hq⟩ := hs.width.exactAt (x 0 - K.pi / 2)
  have qr : 0 ≤ 1.2 + q := by linarith only [(hs.price _).le hq.low, jj]
  have hz := hq.div_high_iff.mp he
  have hy := high_turn hs.step hz
  refine ⟨no_cube (hy.mono qr), fun t ht => ?_⟩
  let y := dilate t (turnT s.r x)
  by_cases hm : y ∈ kTube
  · let z := turnT (invFun s.r) y
    have hzm := hs.step.inv.turnT_maps hm
    have hc : z ∈ kBall (1.2 + q) x := by
      have c := hs.step.inv.maps_turnT_ball qr (hs.step.turnT_maps hx) (dilate_close hy ht hm)
      rw [hs.step.inv_turnT] at c
      exact c
    have l : ExactPrice q (s.L (z 0 - K.pi / 2)) := by
      apply hs.width.exact_of_sub hq
      rw [sub_sub_sub_cancel_right]
      exact ((show High _ (z - x) from hc).apply 0).mono (by linarith only)
    have hze : atEdge s z := by
      apply l.div_high_iff.mpr
      have hw : High _ (kZ z - kZ x) := tightZ_kZ.mapsTo qr _ hx hc
      simpa only [sub_add_cancel] using hw.add hz
    change outward.prep (out s a) y = 0
    rw [prep_eq _ _ hm, out, pb, h rfl _ hzm hze, map_zero]
  · exact outward.prep_zero _ (Set.mem_univ _) hm

end

/-! ### Primitive with bias -/

/-- Whether we will solve in the given degree and bias. -/
def Range (b : Bias) (n : ℕ) : Prop :=
  match b with
  | .inward => n ≠ 0
  | .outward => n < 2

/-- Stationary solver in reference coordinates. -/
def solve (b : Bias) (a : Form (n + 1)) : Form n :=
  match b with
  | .inward => centered a
  | .outward => rel (Bias.outward.prep a)

def middle (b : Bias) (s : Strip) (a : Form (n + 1)) :=
  back s (solve b (out s a))

theorem grain_mono {D : Deck X} {S U} {a : X → Form n} (ha : Grain D w a S)
    (hs : U ⊆ S) : Grain D w a U where
  reg _ hz := (ha.reg _ hz).mono hs
  clock _ hz _ hx := ha.clock _ hz _ (hs hx)
  price _ hz _ hx := ha.price _ hz _ (hs hx)
  joint := ha.joint.mono fun _ h => ⟨h.1, hs h.2⟩
  arc _ hp _ hx := ha.arc _ hp _ (hs hx)

theorem finds_back [StepTheory] [ArcTheory] {s : Strip} (hs : s.OK k)
    {a : Form (n + 1)} {c : Form n} (hc : RegularZ r c kTube)
    (h : Finds (out s a) c kTube) : Finds a (back s c) kTube := by
  refine ⟨fun _ hx => (h.alt _ (hs.step.turnT_maps hx)).pulled _, fun x hx => ?_⟩
  have hy := hs.step.turnT_maps hx
  rw [back, d_pb (germ_turn hs.step hx) (germ hc hy) (h.alt _ hy), pb, h.eqn _ hy]
  exact pb_cancel hs.step a hx

variable [Loom] {F : Family X} {hv : F.Valid}

section
variable [StepTheory] [ArcTheory] [KmanTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]

/-- Crude homotopy for fields in motion. -/
theorem middle_field {a : X → Form (n + 1)} {b : Bias}
    (hn : Range b n) (ha : FieldOK hv w a)
    (hc : ∀ z ∈ F.dom, Cocycle (a z) kTube)
    (ht : ∀ z ∈ F.dom, b.Ready (bandOf F z) (a z)) :
    FieldOK hv w (fun z => middle b (bandOf F z) (a z)) ∧
      ∀ z ∈ F.dom, Finds (a z) (middle b (bandOf F z) (a z)) kTube ∧
        b.Ready (bandOf F z) (middle b (bandOf F z) (a z)) := by
  have hs z (hz : z ∈ F.dom) : (bandOf F z).OK F.k := (hv.plan z hz).strip
  have ho := field_out ha
  have hcy z hz := (stable_turn hv.lower (hs z hz).step.inv).pb_cocycle
    (ha.reg z hz) (hc z hz)
  cases b
  · cases n
    · exact (hn rfl).elim
    have hg := centered_grain ho
    exact ⟨field_back hg, fun z hz => ⟨finds_back (hs z hz) (hg.reg z hz)
      (centered_finds (deck hv).nonneg (ho.reg z hz) (hcy z hz)), fun e => by cases e⟩⟩
  · have hti z hz := tiny_out (hs z hz) ((ht z hz).tiny_zero hv.lower (hs z hz))
    obtain ⟨hg, hf⟩ := rel_works hn (room_prep ho hti)
      (fun z hz => cocycle_mono
        (cocycle_prep (deck hv).nonneg (ho.reg z hz) (hti z hz) (hcy z hz))
        (Set.subset_univ _))
      (fun _ _ _ _ hm => Bias.outward.prep_zero _ (Set.mem_univ _) hm)
    have hk := grain_mono hg tube_room
    refine ⟨field_back hk, fun z hz => ⟨finds_back (hs z hz) (hk.reg z hz) ?_, ?_⟩⟩
    · have l := (hf z hz).1
      exact ⟨fun _ hx => l.alt _ (tube_room hx), fun _ hx =>
        (l.eqn _ (tube_room hx)).trans (Bias.outward.prep_eq _ hx)⟩
    · intro _ x hx he
      obtain ⟨ho, hsafe⟩ := dilation_safe (hs z hz) (ht z hz) hx he
      have h := (hf z hz).2 _ (tube_room ((hs z hz).step.turnT_maps hx)) ho hsafe
      rw [middle, back, pb, solve, h, map_zero]

end

/-! ### Using a palette slice -/

theorem reg_bulk {a : X → TField (T n)} (ha : F.Bulk w a)
    {z} (hz : z ∈ F.dom) (θ) :
    RegularZ (2 * F.k) (a z θ) kTube :=
  (ha.bulk z hz).regularZ.right fun _ hx => ⟨Set.mem_univ _, hx⟩

variable [StepTheory] [ArcTheory]

theorem field_bulk (hv : F.Valid) {a : X → TField (T n)} (ha : F.Bulk w a) (θ) :
    FieldOK hv w (fun z => a z θ) where
  reg _ hz := reg_bulk ha hz θ
  price z hz := ha.price z hz θ
  clock z hz := clock (ha.bulk z hz).perT θ
  joint :=
    have l : LiftsOn (fun p => (p.1, θ, p.2)) (F.dom ×ˢ kTube) :=
      .pair (.fst .id) (.pair (.const θ) (.snd .id))
    have h := LiftsOn.comp ha.joint l (fun _ h => ⟨h.1, Set.mem_univ _, h.2⟩)
    h
  motion hp := (test_motion (hv.slide hp).step.walk).mpr (ha.arc hp θ)

/-- Output suitable for recovery of the palette by smearing. -/
theorem FieldOK.raw {a : X → Form n} (ha : FieldOK hv w a) (i) :
    Displacement.Raw F w (fun z _ x => a z x i) where
  neutral _ _ _ _ _ := rfl
  perT z hz := {
    phase := fun _ _ _ _ _ => rfl
    time := by
      intro _ t x hx j hj
      rw [← tick_ktx, ha.clock z hz _ hx j hj]
  }
  regular z hz :=
    ((ha.reg z hz).apply i).pre_snd fun _ h => h.2
  price z hz _ _ hx := (ha.price z hz _ hx).apply i
  joint := (ha.joint.apply i).comp (.pair (.fst .id) (.snd (.snd .id)))
    (fun _ h => ⟨h.1, h.2.2⟩)
  arc hp _ _ hx := ((test_motion (hv.slide hp).step.walk).mp (ha.motion hp) _ hx).apply i

end

/-!
## The regularized gauge homotopy

As in ADS qecho: to recover palette control after a crude de Rham
primitive, sandwich the primitive between two displacement averages.
These are homotopic to the identity by a palette-preserving homotopy.
So the identity remains null-homotopic. Here we work only with closed
input, and only in the needed degrees. Input already prepared for
displacement (in particular vanishing in a collar in the relative
case; this vanishing is preserved).
-/

open ZoomCalc Wave Wave.Lab Box
open Box.Displacement (Ready Neutral Word)
open scoped ZoomCalc.Fast

variable [Request] [Design] [Block] {n : ℕ}

section
variable (D : Displacement) (b : Bias) (s : Strip)

def ride (v : Noise) : Track := fun t => D.go s t v

def sweep (a : Form n) (t : K) : Form n :=
  fun x => ∫ᶻ v, pb (ride D s v t) (b.prep a) x ∂D.μ b

def bend (a : Form (n + 1)) (t : K) : Form n :=
  fun x => ∫ᶻ v, tipForm (ride D s v) (b.prep a) t x ∂D.μ b

/-- The final smearing. -/
def smear (a : Form n) := sweep D b s a 1

/-- The homotopy term for smearing. -/
def bendRay (a : Form (n + 1)) := ray (bend D b s a)

end

/-! ### Coordinate expansion -/

def word : {n : ℕ} → Rid n → Rid n → Word
  | 0, _, _ => []
  | _ + 1, I, J => (J 0, some (I 0)) :: word (I ∘ Fin.succ) (J ∘ Fin.succ)

section
variable (D : Displacement) (b : Bias) (s : Strip)

theorem jac_word (t v x) (I J : Rid n) :
    D.jac s t v x (word I J) = ∏ k, jac (ride D s v t) x (J k) (I k) := by
  induction n with
  | zero => rw [word, D.jac_nil, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    rw [word, D.jac_cons, ih, Fin.prod_univ_succ]
    rfl

theorem prep_slot (a : Form n) (x) (I) :
    b.prep (fun y => a y I) x = b.prep a x I := by
  cases b
  · rfl
  · by_cases h : x ∈ kTube
    · rw [Bias.prep_eq _ _ h, Bias.prep_eq _ _ h]
    · rw [Bias.prep_zero _ _ (Set.mem_univ _) h, Bias.prep_zero _ _ (Set.mem_univ _) h]
      rfl

theorem sweep_slot (a : Form n) (t x I) :
    sweep D b s a t x I =
    ∑ J, D.avg b (word I J) s t (fun y => a y J) x := by
  simp only [sweep, pb, integralZ_apply, pull_apply, integralZ_sum, Displacement.avg,
             jac_word, prep_slot]
  rfl

theorem bend_slot (a : Form (n + 1)) (t x I) :
    bend D b s a t x I =
    ∑ i, ∑ J, D.avg b ((i, none) :: word I J) s t (fun y => a y (Fin.cons i J)) x := by
  simp only [bend, tipForm, tip, integralZ_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
             pull_apply, cut_apply, Finset.mul_sum, integralZ_sum, Displacement.avg, D.jac_cons,
             jac_word, prep_slot, mul_assoc]
  rfl

end

theorem one_in : (1 : K) ∈ interval := ⟨zero_le_one, le_rfl⟩

variable [Loom] {D : Displacement} {b : Bias}
variable {X R : Type} [Reps X R] {F : Family X} {w : ℝ}

omit [Loom] in
theorem ready_slot {s} {a : Form n} (ha : b.Ready s a) (I) :
    b.Ready s (fun x => a x I) :=
  fun hb _ hx he => congrFun (ha hb _ hx he) _

theorem ready_slots {a : X → TField (T n)} (ha : Ready b F a) (I) :
    Ready b F (fun z θ x => a z θ x I) :=
  fun z hz θ => ready_slot (ha z hz θ) I

/-! ### Microlocal output -/

section
variable (h : D.Works) (hv : F.Valid)
include h hv

theorem neutral_smear {a : X → TField (T n)}
    (ha : F.Bulk w a) (ht : Ready b F a) {z} (hz : z ∈ F.dom) :
    Neutral (fun θ => smear D b (bandOf F z) (a z θ)) := by
  intro θ x hx
  funext I
  simp only [smear, sweep_slot]
  exact Finset.sum_congr rfl fun J _ =>
    h.avg_neutral (hv.plan z hz) ((ha.apply J).bulk z hz) (ready_slots ht J z hz)
      (word I J) θ x hx

variable [PhasePaletteTheory]

theorem bulk_smear {a : X → TField (T n)}
    (ha : F.Bulk w a) (ht : Ready b F a) :
    F.Bulk w (fun z θ => smear D b (bandOf F z) (a z θ)) := by
  refine .pi fun I => ?_
  simp only [smear, sweep_slot]
  exact .sum fun J _ => h.avg_bulk hv (ha.apply J) (ready_slots ht J) _ one_in

theorem recover [StepTheory] [ArcTheory] {a : X → Form n}
    (ha : FieldOK hv w a) (ht : ∀ z ∈ F.dom, b.Ready (bandOf F z) (a z)) :
    F.Bulk w (fun z _ => smear D b (bandOf F z) (a z)) := by
  refine .pi fun I => ?_
  simp only [smear, sweep_slot]
  exact .sum fun J _ => h.avg_raw hv (ha.raw J)
    (fun z hz _ => ready_slot (ht z hz) J) _

theorem bulk_bendRay [IntegrationTheory] {a : X → TField (T (n + 1))}
    (ha : F.Bulk w a) (ht : Ready b F a) :
    F.Bulk w (fun z θ => bendRay D b (bandOf F z) (a z θ)) := by
  rw [← zero_add w]
  refine Family.Bulk.Completion.integralZ
    (u := fun z t θ => bend D b (bandOf F z) (a z θ) t) (μ := unitZ) hv
    ?_ ?_ (by rw [unitZ_mass]; exact .one)
  · rw [unit_set]
    intro t ht'
    refine .pi fun I => ?_
    simp only [bend_slot]
    exact .sum fun i _ => .sum fun J _ =>
      h.avg_bulk hv (ha.apply (Fin.cons i J)) (ready_slots ht _) _ ht'
  · rw [unit_set]
    unfold JointT
    refine LiftsOn.pi fun I => ?_
    simp only [Function.uncurry, bend_slot]
    exact .sum fun i _ => .sum fun J _ =>
      h.avg_joint hv (ha.apply (Fin.cons i J)).joint (ready_slots ht _) ((i, none) :: word I J)

end

/-! ### Homotopy identities -/

section
variable (h : D.Works) {k : ℝ} (hk : 10 * Jj ≤ k) {s : Strip} (hs : s.OK k)
include h hk hs

theorem ready_smear {a : Form n} (ht : b.Ready s a) :
    b.Ready s (smear D b s a) := by
  intro hb x hx he
  funext I
  rw [smear, sweep_slot]
  exact Finset.sum_eq_zero fun _ _ => h.ready_avg hk hs one_in (ready_slot ht _) _ hb x hx he

theorem ready_bendRay {a : Form (n + 1)} (ht : b.Ready s a) :
    b.Ready s (bendRay D b s a) := by
  intro hb x hx he
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  rw [unit_set]
  intro t ht'
  change bend D b s a t x = 0
  funext I
  rw [bend_slot]
  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    h.ready_avg hk hs ht' (ready_slot ht _) _ hb x hx he

theorem sweep_start (a : Form n) {x} (hx : x ∈ kTube) :
    sweep D b s a 0 x = a x := by
  have mass : ∫ᶻ _v, a x ∂D.μ b = a x := by rw [integralZ_const, h.mass, one_smul]
  refine (integralZ_congr fun v _ => ?_).trans mass
  have e : Filter.EventuallyEq (nhdsZ x) (ride D s v 0) id := by
    filter_upwards [eventually_high_nhdsZ (x := x) (2 * k)] with y hy
    exact h.start hk hs v ⟨_, hx, hy⟩
  have ex : ride D s v 0 x = x := h.start hk hs v (subset_kThick hx)
  have ej : jac (ride D s v 0) x = jac id x :=
    funext fun _ => funext fun _ => congrFun (difZ_congr e _) _
  change pb _ _ x = a x
  rw [pb, ex, ej, jac_id, pull_unit, b.prep_eq a hx]

theorem stable_ride :
    Stable (2 * k) (fun p => ride D s p.1 p.2.1 p.2.2)
      ((D.μ b).set ×ˢ interval ×ˢ kTube) b.zone := by
  have m : Set.MapsTo (fun p => (p.2.1, p.1, p.2.2)) ((D.μ b).set ×ˢ interval ×ˢ kTube)
      (tile K ×ˢ tile Noise ×ˢ kTube) :=
    fun _ hp => ⟨price_interval hp.2.1, h.noise_price _ hp.1, hp.2.2⟩
  have c (p : Noise × K × W) : Set.MapsTo (fun q => (q.2.1, q.1, q.2.2)) (kBall (2 * k) p)
      (kBall (2 * k) (p.2.1, p.1, p.2.2)) := by
    intro q hq
    simp only [mem_kBall_prod] at hq ⊢
    exact ⟨hq.2.1, hq.1, hq.2.2⟩
  have r := (h.regular hk hs).comp
    (.pair (.fst (.snd .id')) (.pair (.fst .id') (.snd (.snd .id')))) m (fun p _ => c p)
  refine ⟨r, fun _ hp => h.maps hk hs hp.2.1 hp.1 hp.2.2, fun p hp _ hq => ?_⟩
  obtain ⟨_, hr, he⟩ := c p hq
  exact ⟨_, hr, h.close hk hs (m hp) hr.le he⟩

theorem stable_end :
    Stable (2 * k) (fun p => ride D s p.1 1 p.2) ((D.μ b).set ×ˢ kTube) b.zone := by
  have m : Set.MapsTo (fun p => (1, p)) ((D.μ b).set ×ˢ kTube)
      (tile K ×ˢ tile Noise ×ˢ kTube) :=
    fun _ hp => ⟨price_interval one_in, h.noise_price _ hp.1, hp.2⟩
  have r := (h.regular hk hs).right m
  refine ⟨r, fun _ hp => h.maps hk hs one_in hp.1 hp.2, fun p hp q hq => ?_⟩
  have c : ((1 : K), q) ∈ kBall (2 * k) (1, p) := mem_kBall_prod.mpr ⟨mem_kBall, hq⟩
  obtain ⟨_, hr, he⟩ := c
  exact ⟨_, hr, h.close hk hs (m hp) hr.le he⟩

variable [KmanTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]

theorem ribbon_sweep {a : Form (n + 1)} (ha : RegularZ (2 * k) a kTube)
    (hc : Cocycle a kTube) (ht : b.Ready s a) :
    Ribbon (2 * k) (sweep D b s a) (bend D b s a) kTube := by
  have := h.finite b
  have hu := ht.tiny_zero hk hs
  have l := mean_track (g := ride D s) (stable_ride h hk hs)
    (Bias.regular_prep (pos_r hk) hu ha) (cocycle_prep (pos_r hk) ha hu hc)
  exact l

omit [GenericTheory] in
theorem finds_smear {a : Form (n + 1)} {c : Form n}
    (hc : RegularZ (2 * k) c kTube) (ht : b.Ready s c) (hf : Finds a c kTube) :
    Finds (smear D b s a) (smear D b s c) kTube := by
  have := h.finite b
  have l := stable_end h hk hs (b := b)
  have hu := ht.tiny_zero hk hs
  have r := Bias.regular_prep (pos_r hk) hu hc
  have f := finds_prep (pos_r hk) hc hu hf
  have rp : RegularZ (2 * k) (Function.uncurry (fun v => pb (ride D s v 1) (b.prep c)))
      ((D.μ b).set ×ˢ kTube) :=
    have rr := reg_pull (reg_jac_snd l.reg) (r.comp l.reg l.maps l.ball)
    rr
  constructor
  · intro x hx
    apply alt_integral
    intro v hv
    have g : Stable _ (ride D s v 1) _ _ := l.right hv
    exact (f.alt _ (g.maps hx)).pulled (jac (ride D s v 1) x)
  · intro x hx
    refine (d_integral rp hx).trans (integralZ_congr fun v hv => ?_)
    have g : Stable _ (ride D s v 1) _ _ := l.right hv
    change d _ x = pb (ride D s v 1) _ x
    rw [d_pb (germ g.reg hx) (germ r (g.maps hx)) (f.alt _ (g.maps hx)), pb,
      f.eqn _ (g.maps hx)]
    rfl

end

/-! ### Sandwich -/

/-- Choose representatives using only closed values. -/
def cover (a : Form n) : Form n := kExtend (kTube.indicator a)

omit [Loom] in
theorem cover_congr {a c : Form n} (e : Set.EqOn a c kTube) :
    cover a = cover c := by
  apply congrArg kExtend
  funext x
  by_cases hx : x ∈ kTube
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, e hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

omit [Loom] in
theorem cover_eq (a : Form n) {x} (hx : x ∈ kTube) : cover a x = a x := by
  rw [cover, kExtend_of_mem _ hx, Set.indicator_of_mem hx]

theorem bulk_cover [PhasePaletteTheory] (hv : F.Valid) {a : X → TField (T n)}
    (ha : F.Bulk w a) : F.Bulk w (fun z θ => cover (a z θ)) := by
  refine Family.Bulk.Completion.kExtend_limit hv fun p => ⟨a, ha, ?_⟩
  intro _ _ _ _ hx
  rw [Set.indicator_of_mem hx, sub_self]
  exact .zero

/-- Closed palette family. -/
structure Cycles (F : Family X) (w : ℝ) (a : X → TField (T n)) : Prop where
  bulk : F.Bulk w a
  cycle : ∀ z ∈ F.dom, ∀ θ, Cocycle (a z θ) kTube

structure Task (b : Bias) (F : Family X) (w : ℝ) (a : X → TField (T (n + 1))) : Prop
    extends Cycles F w a where
  ready : Ready b F a

/-- Palette solution. -/
structure Answer (b : Bias) (F : Family X) (w : ℝ) (a : X → TField (T (n + 1)))
    (c : X → TField (T n)) : Prop where
  bulk : F.Bulk w c
  ready : Ready b F c
  finds : ∀ z ∈ F.dom, ∀ θ, Finds (a z θ) (c z θ) kTube

section
variable (D : Displacement) (b : Bias) (s : Strip)

/-- When the input is neutral we can use the crude primitive,
smear to get a palette primitive of smeared input, and
subtract the homotopy term. -/
def inner (a : Form (n + 1)) : Form n :=
  smear D b s (middle b s (cover a)) - bendRay D b s a

/-- In general: smear, solve the neutral problem, subtract
the homotopy term. -/
def sandwich (a : Form (n + 1)) : Form n :=
  inner D b s (smear D b s a) - bendRay D b s a

end

theorem ok (hv : F.Valid) {z} (hz : z ∈ F.dom) :
    (bandOf F z).OK F.k := (hv.plan z hz).strip

variable [KmanTheory]

theorem Cycles.covered [PhasePaletteTheory] (hv : F.Valid) {a : X → TField (T n)}
    (ha : Cycles F w a) : Cycles F w (fun z θ => cover (a z θ)) := by
  have hc := bulk_cover hv ha.bulk
  refine ⟨hc, fun z hz θ => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [cover_eq _ hx]
    exact (ha.cycle z hz θ).alt _ hx
  · exact (d_congr (tube_germ (pos_r hv.lower) (reg_bulk hc hz θ) (reg_bulk ha.bulk hz θ)
      (fun _ => cover_eq _) hx)).trans ((ha.cycle z hz θ).shut x hx)

variable [IntegrationTheory] [GenericTheory] [ArcTheory]
variable (h : D.Works) (hv : F.Valid) {a : X → TField (T (n + 1))} (ha : Task b F w a)
include h hv ha

theorem Task.ribbon {z} (hz : z ∈ F.dom) (θ) :
    Ribbon (2 * F.k) (sweep D b (bandOf F z) (a z θ))
      (bend D b (bandOf F z) (a z θ)) kTube :=
  ribbon_sweep h hv.lower (ok hv hz) (reg_bulk ha.bulk hz θ)
    (ha.cycle z hz θ) (ha.ready z hz θ)

variable [PhasePaletteTheory]

theorem Task.smeared : Task b F w (fun z θ => smear D b (bandOf F z) (a z θ)) where
  bulk := bulk_smear h hv ha.bulk ha.ready
  ready z hz θ := ready_smear h hv.lower (ok hv hz) (ha.ready z hz θ)
  cycle _ hz θ := (ha.ribbon h hv hz θ).cycle _ one_in

theorem Task.unsmear {c} (hc : Answer b F w
    (fun z θ => smear D b (bandOf F z) (a z θ)) c) :
    Answer b F w a (fun z θ => c z θ - bendRay D b (bandOf F z) (a z θ)) := by
  have hb := bulk_bendRay h hv ha.bulk ha.ready
  refine ⟨hc.bulk.sub hb, ?_, ?_⟩
  · intro z hz θ he x hx hx'
    beta_reduce
    rw [Pi.sub_apply, hc.ready z hz θ he x hx hx',
      ready_bendRay h hv.lower (ok hv hz) (ha.ready z hz θ) he x hx hx', sub_self]
  · intro z hz θ
    have r := ha.ribbon h hv hz θ
    have f := hc.finds z hz θ
    refine ⟨fun x hx => (f.alt x hx).sub (r.alt_ray hx), fun x hx => ?_⟩
    rw [d_sub (germ (reg_bulk hc.bulk hz θ) hx) (germ (reg_bulk hb hz θ) hx), f.eqn x hx,
      bendRay, r.d_ray hx, sweep_start h hv.lower (ok hv hz) _ hx, smear, sub_sub_cancel]

variable [StepTheory] [ElemTheory]

theorem inner_answer (hn : Range b n) (hne : ∀ z ∈ F.dom, Neutral (a z)) :
    Answer b F w a (fun z θ => inner D b (bandOf F z) (a z θ)) := by
  have l := ha.toCycles.covered hv
  obtain ⟨hc, hf⟩ := middle_field hn (field_bulk hv l.bulk 0)
    (fun z hz => l.cycle z hz 0)
    (fun z hz he x hx he' => (cover_eq _ hx).trans (ha.ready z hz 0 he x hx he'))
  have e z (hz : z ∈ F.dom) θ : cover (a z θ) = cover (a z 0) :=
    cover_congr fun x => hne z hz θ x
  refine ha.unsmear h hv
    (c := fun z θ => smear D b (bandOf F z) (middle b (bandOf F z) (cover (a z θ))))
    ⟨?_, ?_, ?_⟩
  · refine (recover h hv hc (fun z hz => (hf z hz).2)).congr hv ?_
    intro z hz θ _ _
    rw [e z hz θ]
  · intro z hz θ
    beta_reduce
    rw [e z hz θ]
    exact ready_smear h hv.lower (ok hv hz) (hf z hz).2
  · intro z hz θ
    rw [e z hz θ]
    obtain ⟨f, r⟩ := hf z hz
    exact finds_smear h hv.lower (ok hv hz) (hc.reg z hz) r
      ⟨f.alt, fun x hx => (f.eqn x hx).trans
        ((cover_eq _ hx).trans (hne z hz θ x hx).symm)⟩

/-- The regularized homotopy solves either problem, preserving the
edge condition. -/
theorem sandwich_answer (hn : Range b n) :
    Answer b F w a (fun z θ => sandwich D b (bandOf F z) (a z θ)) :=
  ha.unsmear h hv (inner_answer h hv (ha.smeared h hv) hn
    (fun _ => neutral_smear h hv ha.bulk ha.ready))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge
