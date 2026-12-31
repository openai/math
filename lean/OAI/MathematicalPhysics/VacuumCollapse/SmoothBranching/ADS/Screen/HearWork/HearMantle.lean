module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Theory

/-!
# Algebra on the mantle

Part of the implementation of the matched profile calculus for ADS
qscreen.

We collect the arc tests near the center (joint holomorphy on the
annular patch, oblique yaw width, and motion with changing axes) in
`Trace`. The values need not have a uniform price to make sense of
these tests, nor of the regularity class `Center` based on them,
which will be convenient e.g. when working on the punctured domain.
A mantle is then a field with

* center regularity,
* price,
* neck expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear

/- Implementation lemmas use uniform sections with the full parameter set as needed
for the theory contracts. -/

set_option linter.unusedSectionVars false

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {R : Range} {X RX : Type} [Reps X RX] {S : Scope X}
variable {m : K} {j v : ℝ} {u : TField A} {f : X → TField A}

/-! ## Yaw -/

def yawM (Q : KMat 3 3) (φ : K) : KMat 3 3 :=
  Q * turntable φ * Qᵀ

def yawPt (Q : KMat 3 3) (φ : K) (x : KV 4) : KV 4 :=
  ktx (x 0) (yawM Q φ *ᵥ space x)

theorem orth_mul {Q P : KMat 3 3} (hQ : Qᵀ * Q = 1) (hP : Pᵀ * P = 1) :
    (Q * P)ᵀ * (Q * P) = 1 := by
  rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc Qᵀ, hQ, one_mul, hP]

theorem turn_orth (φ) : (turntable φ)ᵀ * turntable φ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turntable, Matrix.mul_apply, Fin.sum_univ_succ]
    <;> first | ring1 | linear_combination K.sin_sq_add_cos_sq φ

theorem yaw_orth {Q : KMat 3 3} (hQ : Qᵀ * Q = 1) (φ) :
    (yawM Q φ)ᵀ * yawM Q φ = 1 :=
  orth_mul (orth_mul hQ (turn_orth φ)) (orth_t hQ)

theorem yaw_radius {Q : KMat 3 3} (hQ : Qᵀ * Q = 1) (φ x) :
    rhoDisk (yawPt Q φ x) = rhoDisk x := by
  rw [rhoDisk, yawPt, spatial, krad_rot (yaw_orth hQ _)]
  rfl

theorem yaw_spot (hr : R.Valid j) {x} (hx : x ∈ R.spot m j) (φ) :
    yawPt R.Q φ x ∈ R.spot m j :=
  spot_radius hx (yaw_radius hr.axes.1 φ x) rfl

/-! ## Traces -/

inductive Trace (S : Scope X) (m : K) (j : ℝ) :
    (K → X) → (K → KV 4) → Prop
| box {a x r y} (ha : a ∈ S.F.dom) (hx : x ∈ (S.range a).spot m j)
    (hf : Focus (S.range a) m x r)
    (hy : Arc y) (hp : Set.MapsTo y delta (patch (S.F.plan a) x r)) :
    Trace S m j (fun _ => a) y
| yaw {a x φ} (ha : a ∈ S.F.dom) (hx : x ∈ (S.range a).spot m j)
    (hy : Arc φ) (hp : Set.MapsTo φ delta (disc (S.F.plan a).p 0)) :
    Trace S m j (fun _ => a) (fun z => yawPt (S.Q a) (φ z) x)
| trip {i g t y} (hp : S.F.paths i g)
    (hx : ktx t y ∈ (S.range (i 0)).spot m j) :
    Trace S m j i (fun z => ktx (g z t) (S.Q (i z) *ᵥ y))

section
variable {i : K → X} {x : K → KV 4} {z : K}

theorem Trace.maps (h : Trace S m j i x) (hs : S.Valid j) (hz : z ∈ delta) :
    i z ∈ S.F.dom ∧ x z ∈ (S.range (i z)).spot m j := by
  cases h with
  | box ha hx hf hy hp => exact ⟨ha, (patch_spot (hs.range _ ha) hx hf (hp hz)).1⟩
  | yaw ha hx => exact ⟨ha, yaw_spot (hs.range _ ha) hx _⟩
  | trip hp hx =>
    have g := Trip.mk hs hp
    exact ⟨g.mem hz, spot_rot (g.orth hz) (g.spot hz hx)⟩

end

def cdom (S : Scope X) (m : K) (j : ℝ) : Set (X × KV 4) :=
  {p | p.1 ∈ S.F.dom ∧ p.2 ∈ (S.range p.1).spot m j}

structure Center (S : Scope X) (m : K) (j : ℝ) (f : X → TField A) : Prop where
  neutral {a x} : a ∈ S.F.dom → x ∈ (S.range a).spot m j → ∀ θ, f a θ x = f a 0 x
  period {a t y n} : a ∈ S.F.dom → ktx t y ∈ (S.range a).spot m j → IntK n →
    f a 0 (ktx (t + K.pi * n) y) = f a 0 (ktx t y)
  joint : LiftsOn (fun p => f p.1 0 p.2) (cdom S m j)
  agree {a b r} : S.sync a b r → Set.EqOn (f a 0) (f b 0) ((S.range a).spot m j)
  arc {i x} : Trace S m j i x → Arc (fun z => f (i z) 0 (x z))

theorem center [ArcTheory] (hu : S.Mantle m j v f) (hs : S.Valid j) : Center S m j f where
  neutral ha hx := (hu.mantle _ ha).neutral _ hx
  period ha hx hn := (hu.mantle _ ha).period _ _ hx _ hn
  joint := hu.joint
  agree := hu.agree
  arc h := by
    cases h with
    | box ha hx hf hy hp => exact patch_hol (hu.mantle _ ha) (hs.range _ ha) hx hf hy hp
    | yaw ha hx hy hp => exact (hu.mantle _ ha).yaw _ hx hy hp
    | trip hp hx => exact hu.arc hp _ _ hx

theorem Center.mantle (hu : Center S m j f)
    (hp : ∀ a ∈ S.F.dom, ∀ x ∈ (S.range a).spot m j, Price v (f a 0 x))
    (hn : ∀ a ∈ S.F.dom, ∀ t n, Neck.Both (gapScale (S.F.plan a).s m S.T j t)
      (ray (S.F.plan a).s j (f a) 0 t n)) :
    S.Mantle m j v f where
  joint := hu.joint
  agree := hu.agree
  arc h _ _ hx := hu.arc (.trip h hx)
  mantle a ha := {
    neutral _ hx := hu.neutral ha hx
    price := hp _ ha
    lifts := hu.joint.comp ((LiftsOn.const a).pair LiftsOn.id) (fun _ hx => ⟨ha, hx⟩)
    period _ _ hx _ := hu.period ha hx
    time _ hx _ hf he := hu.arc (.box ha hx (.inl rfl) (arc_point hf (.const _))
      (fun _ hz => patch_point (R := S.range a) (he hz) (ear_self _ _)))
    annulus _ hx _ hf he := hu.arc (.box ha hx (.inl rfl) (arc_point (.const _) hf)
      (fun _ hz => patch_point (R := S.range a) (time_self _ _) (he hz)))
    wide _ hx hy _ hf he := hu.arc (.box ha hx (.inr ⟨rfl, hy⟩) (arc_point (.const _) hf)
      (fun _ hz => patch_point (R := S.range a) (time_self _ _) (he hz)))
    yaw _ hx _ hf he := hu.arc (.yaw ha hx hf he)
    neck := hn a ha }

theorem spot_period (hr : R.Valid j) {t y n} (hx : ktx t y ∈ R.spot m j) (hn : IntK n) :
    ktx (t + K.pi * n) y ∈ R.spot m j :=
  spot_radius hx (by simp only [rhoDisk, spatial]) (congrArg _ (b_period hr t hn))

/-! ## Algebra -/

theorem Center.add (hf : Center S m j f) {g} (hg : Center S m j g) :
    Center S m j (fun a θ x => f a θ x + g a θ x) where
  neutral ha hx θ := congrArg₂ _ (hf.neutral ha hx θ) (hg.neutral ha hx θ)
  period ha hx hn := congrArg₂ _ (hf.period ha hx hn) (hg.period ha hx hn)
  joint := hf.joint.add hg.joint
  agree h _ hx := congrArg₂ _ (hf.agree h hx) (hg.agree h hx)
  arc h := (hf.arc h).add (hg.arc h)

theorem Center.smul {g : X → TField K} (hg : Center S m j g) (hf : Center S m j f) :
    Center S m j (fun a θ x => g a θ x • f a θ x) where
  neutral ha hx θ := congrArg₂ _ (hg.neutral ha hx θ) (hf.neutral ha hx θ)
  period ha hx hn := congrArg₂ _ (hg.period ha hx hn) (hf.period ha hx hn)
  joint := hg.joint.smul hf.joint
  agree h _ hx := congrArg₂ _ (hg.agree h hx) (hf.agree h hx)
  arc h := (hg.arc h).smul (hf.arc h)

variable {C D : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C D] [AddCommGroup D] [Module ℝ D] [RepsCart C D]

theorem Center.linear (hf : Center S m j f) (L : A →ₗ[K] C) :
    Center S m j (fun a θ x => L (f a θ x)) where
  neutral ha hx θ := congrArg L (hf.neutral ha hx θ)
  period ha hx hn := congrArg L (hf.period ha hx hn)
  joint := hf.joint.linear L
  agree h _ hx := congrArg L (hf.agree h hx)
  arc h := (hf.arc h).linear L

theorem Center.limit (hs : S.Valid j)
    (h : ∀ p, ∃ g, Center S m j g ∧
      ∀ a ∈ S.F.dom, ∀ θ x, x ∈ (S.range a).spot m j → Price p (g a θ x - f a θ x)) :
    Center S m j f := by
  choose g hg hp using h
  have eq {a b x y θ φ} (ha : a ∈ S.F.dom) (hx : x ∈ (S.range a).spot m j)
      (hb : b ∈ S.F.dom) (hy : y ∈ (S.range b).spot m j)
      (h : ∀ p, g p a θ x = g p b φ y) : f a θ x = f b φ y := by
    refine sub_eq_zero.mp (zero_of_price fun p => (hp p _ ha θ _ hx).sub_symm.sub_trans ?_)
    rw [h]
    exact hp p _ hb _ _ hy
  exact {
    neutral := fun ha hx _ => eq ha hx ha hx fun p => (hg p).neutral ha hx _
    period := fun ha hx hn => eq ha (spot_period (hs.range _ ha) hx hn) ha hx
      fun p => (hg p).period ha hx hn
    agree := fun h _ hx =>
      let e := hs.sync h
      eq e.left hx e.right ((spot_sync e) ▸ hx) fun p => (hg p).agree h hx
    joint := .limit fun p => ⟨_, (hg p).joint, fun _ hx => hp p _ hx.1 _ _ hx.2⟩
    arc := fun h => arc_of_approx fun _ hr p => ⟨_, (hg p).arc h, fun _ hz =>
      let e := h.maps hs (hz.high hr)
      (hp p _ e.1 _ _ e.2).sub_symm⟩
  }
variable [ArcTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]

theorem mantle_limit (hs : S.Valid j)
    (h : ∀ p, ∃ g, S.Mantle m j v g ∧
      ∀ a ∈ S.F.dom, ∀ θ x, x ∈ (S.range a).spot m j → Price p (g a θ x - f a θ x)) :
    S.Mantle m j v f := by
  choose g hg hp using h
  refine (Center.limit hs (fun p => ⟨_, center (hg p) hs, hp p⟩)).mantle ?_ ?_
  · intro a ha x hx
    simpa only [sub_add_cancel] using
      (hp v _ ha 0 _ hx).sub_symm.add (((hg v).mantle a ha).price x hx)
  · intro a ha t n
    exact .of_uniform fun p => ⟨_, ((hg p).mantle a ha).neck t n, fun _ he =>
      (hp p _ ha 0 _ (ray_mem (hs.range a ha) n he).1).sub_symm⟩

theorem mantle_congr (hf : S.Mantle m j v f) (hs : S.Valid j) {g}
    (he : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ (S.range a).spot m j → f a θ x = g a θ x) :
    S.Mantle m j v g :=
  mantle_limit hs fun _ => ⟨_, hf, fun a ha θ x hx => by
    rw [he a ha θ x hx, sub_self]; exact .zero⟩

theorem mantle_add (hf : S.Mantle m j v f) {g} (hg : S.Mantle m j v g) (hs : S.Valid j) :
    S.Mantle m j v (fun a θ x => f a θ x + g a θ x) :=
  ((center hf hs).add (center hg hs)).mantle
    (fun a ha x hx => ((hf.mantle a ha).price x hx).add ((hg.mantle a ha).price x hx))
    (fun a ha t n => ((hf.mantle a ha).neck t n).add ((hg.mantle a ha).neck t n))

theorem mantle_smul {q} {g : X → TField K}
    (hg : S.Mantle m j q g) (hf : S.Mantle m j v f) (hs : S.Valid j) :
    S.Mantle m j (q + v) (fun a θ x => g a θ x • f a θ x) :=
  ((center hg hs).smul (center hf hs)).mantle
    (fun a ha x hx => ((hg.mantle a ha).price x hx).smul ((hf.mantle a ha).price x hx))
    (fun a ha t n => ((hg.mantle a ha).neck t n).smul ((hf.mantle a ha).neck t n))

def Cheap (L : A →ₗ[K] C) : Prop :=
  ∀ y, Price 0 y → Price 0 (L y)

theorem Cheap.applies {L : A →ₗ[K] C} (hL : Cheap L) {x} (hx : Price v x) :
    Price v (L x) := by
  have h := hL (mon (-v) • x) (by zprice [hx])
  rw [map_smul] at h
  zprice [h]

theorem mantle_linear (hf : S.Mantle m j v f) (hs : S.Valid j)
    (L : A →ₗ[K] C) (hL : Cheap L) :
    S.Mantle m j v (fun a θ x => L (f a θ x)) :=
  ((center hf hs).linear L).mantle
    (fun a ha x hx => hL.applies ((hf.mantle a ha).price x hx))
    (fun a ha t n => ((hf.mantle a ha).neck t n).linear L)

def readout (i : Cart.Index A) : A →ₗ[K] K :=
  (LinearMap.proj i).comp Cart.coord.toLinearMap

theorem cheap_readout (i : Cart.Index A) : Cheap (readout i) :=
  fun _ h => (Cart.price_coord.mpr h).apply i

theorem mantle_neg (hf : S.Mantle m j v f) (hs : S.Valid j) :
    S.Mantle m j v (fun a θ x => -f a θ x) :=
  mantle_linear hf hs (-LinearMap.id) fun _ h => h.neg

theorem center_bell {g : X → K → A} (hg : S.Bell v g) :
    Center S m j (fun a _ x => g a (x 0)) where
  neutral _ _ _ := rfl
  period ha _ hn := (hg.rings.bell _ ha).period _ _ hn
  joint := hg.rings.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.apply 0))
    fun _ h => ⟨h.1, trivial⟩
  agree h _ _ := congrFun (hg.agree h) _
  arc h := by
    cases h with
    | box ha _ _ hy hp =>
      exact (hg.rings.bell _ ha).hol _ (hy.apply 0) (fun _ hz => (hp hz).1)
    | @yaw a x => exact Arc.const (g a (x 0))
    | trip hp => exact hg.rings.arc hp _

theorem mantle_bell (hs : S.Valid j) (hm : Mass m) {g : X → K → A} (hg : S.Bell v g) :
    S.Mantle m j v (fun a _ x => g a (x 0)) :=
  (center_bell hg).mantle (fun a ha _ _ => hg.rings.price a ha _)
    fun a ha t _ => Neck.Both.const (gap (hs.range a ha) hm t) (g a t)

theorem mantle_const (hs : S.Valid j) (hm : Mass m) {c : A} (hc : Price v c) :
    S.Mantle m j v (fun _ _ _ => c) :=
  mantle_bell hs hm (g := fun _ _ => c) ⟨.const hc, fun _ => rfl⟩

/-- Reassemble a field from its coordinates. -/
theorem put_together {X Y Z : Type} {f : X → Y → Z → A}
    {P : (X → Y → Z → A) → Prop}
    (hz : P (fun _ _ _ => 0))
    (ha : ∀ {g h}, P g → P h → P (fun x y z => g x y z + h x y z))
    (hc : ∀ i (L : K →ₗ[K] A), Cheap L → P (fun x y z => L (Cart.coord (f x y z) i))) :
    P f := by
  have h (s : Finset (Cart.Index A)) : P (fun x y z => ∑ i ∈ s,
      Cart.coord (f x y z) i • Cart.unit i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hz
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ha (hc i (LinearMap.id.smulRight _) (fun _ hp => ?_)) ih
      exact (hp.smul (Cart.price_unit i)).mono (le_of_eq (zero_add _).symm)
  let := Fintype.ofFinite (Cart.Index A)
  simpa only [Cart.sum_coord] using h Finset.univ

theorem mantle_mono (hf : S.Mantle m j v f) {v'} (h : v' ≤ v) : S.Mantle m j v' f :=
  { hf with mantle := fun a ha => { hf.mantle a ha with
    price := fun x hx => ((hf.mantle a ha).price x hx).mono h } }

theorem makeCoreAlgebra : HearAPI.CoreAlgebra where
  mono hf := mantle_mono hf
  congr hf hs _ := mantle_congr hf hs
  const hs hm h := mantle_const hs hm h
  zero hs hm := mantle_const hs hm .zero
  add hf hg hs _ := mantle_add hf hg hs
  neg hf hs _ := mantle_neg hf hs
  sub hf hg hs _ := by simpa only [sub_eq_add_neg] using mantle_add hf (mantle_neg hg hs) hs
  smul hg hf hs _ := mantle_smul hg hf hs
  coord hf hs _ i := mantle_linear hf hs _ (cheap_readout i)
  of_coord hs hm h := put_together (mantle_const hs hm .zero)
    (fun hf hg => mantle_add hf hg hs) (fun i => mantle_linear (h i) hs)
  linear hf hs _ := mantle_linear hf hs
  of_item hs hm hf := mantle_bell hs hm ⟨.item hf.item, fun h => funext fun _ => hf.agree h⟩
  approx hs _ := mantle_limit hs
  of_bell hs hm h := mantle_bell hs hm h

/-! ## Scales along traces -/

structure Scale (f : K → K) : Prop where
  arc : Arc f
  pos : ∀ z ∈ delta, 0 < f z
  same {z} : z ∈ delta → valZ (f z) = valZ (f 0)

namespace Scale
variable {f g : K → K}

theorem exact_all (h : Scale f) : ∃ p, ∀ z ∈ delta, ExactPrice p (f z) := by
  obtain ⟨p, hp⟩ := exists_exact (h.pos _ zero_mem_delta).ne'
  exact ⟨p, fun _ hz => by zprice [hp, h.same hz]⟩

theorem arc_inv (h : Scale f) : Arc (fun z => (f z)⁻¹) :=
  let ⟨_, hp⟩ := h.exact_all
  h.arc.inv (fun z hz => (hp z hz).price) (hp _ zero_mem_delta).low

theorem div (hf : Scale f) (hg : Scale g) : Scale (fun z => f z / g z) where
  arc := by simp_rw [div_eq_mul_inv]; exact hf.arc.mul hg.arc_inv
  pos _ hz := div_pos (hf.pos _ hz) (hg.pos _ hz)
  same hz := by zprice [hf.same hz, hg.same hz]

theorem mul (hf : Scale f) (hg : Scale g) : Scale (fun z => f z * g z) where
  arc := hf.arc.mul hg.arc
  pos _ hz := mul_pos (hf.pos _ hz) (hg.pos _ hz)
  same hz := by zprice [hf.same hz, hg.same hz]

theorem const {c : K} (hc : 0 < c) : Scale (fun _ => c) :=
  ⟨.const _, fun _ _ => hc, fun _ => rfl⟩

end Scale

variable [ElemTheory]

theorem arc_turn {φ : K → K} (ha : Arc φ) (hp : ∀ z ∈ delta, Price 0 (φ z - φ 0)) :
    Arc (fun z => turntable (φ z)) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [turntable]
    <;> first | exact ha.cos hp | exact ha.sin hp | exact (ha.sin hp).neg | exact .const _

theorem arc_yawM {φ : K → K} (ha : Arc φ) (hp : ∀ z ∈ delta, Price 0 (φ z - φ 0)) (Q) :
    Arc (fun z => yawM Q (φ z)) :=
  ((Arc.const Q).mul (arc_turn ha hp)).mul (.const Qᵀ)

variable {i : K → X} {x : K → KV 4}

theorem Trace.point_arc (h : Trace S m j i x) (hs : S.Valid j) : Arc x := by
  cases h with
  | box _ _ _ ha => exact ha
  | @yaw a y φ ha _ har hp =>
    have h0 (z) (hz : z ∈ delta) : Price 0 (φ z) := by
      have h' := mem_disc.mp (hp hz)
      rw [sub_zero] at h'
      exact h'.price.mono (p_nonneg (hs.range a ha))
    have hw := arc_yawM har (fun z hz => (h0 z hz).sub (h0 0 zero_mem_delta)) (S.Q a)
    exact arc_point (.const _) (arc_rot hw (.const _))
  | trip hp _ =>
    exact arc_point ((Trip.mk hs hp).slide.step.arc _) (arc_rot (hs.axes.arc hp) (.const _))

theorem Trace.fixed_radius (h : Trace S m j i x) (hs : S.Valid j)
    {z} (hz : z ∈ delta) : valZ (rhoDisk (x z)) = valZ (rhoDisk (x 0)) := by
  cases h with
  | box ha hx hf _ hp =>
    have hr := focus_nonneg (hs.range _ ha) hf
    exact (radius_near hr hx.1.1 (radius_close (hp hz).2)).trans
      (radius_near hr hx.1.1 (radius_close (hp zero_mem_delta).2)).symm
  | yaw ha =>
    have hw := (hs.range _ ha).axes.1
    dsimp only [Scope.range] at hw
    dsimp only
    rw [yaw_radius hw, yaw_radius hw]
  | trip hp =>
    have p := Trip.mk hs hp
    dsimp only
    rw [radius_rot (p.orth hz) 0, radius_rot (p.orth zero_mem_delta) 0]

theorem arc_dot {f g : K → KV 3} (hf : Arc f) (hg : Arc g) :
    Arc (fun z => f z ⬝ᵥ g z) :=
  Arc.sum (s := Finset.univ) (f := fun z i => f z i * g z i) fun i _ => (hf i).mul (hg i)

theorem radius_scale (ha : Arc x)
    (hp : ∀ z ∈ delta, 0 < rhoDisk (x z))
    (he : ∀ z ∈ delta, valZ (rhoDisk (x z)) = valZ (rhoDisk (x 0))) :
    Scale (fun z => rhoDisk (x z)) where
  pos := hp
  same := he _
  arc := by
    obtain ⟨d, hd⟩ := exists_exact (hp _ zero_mem_delta).ne'
    have hw (z) (hz : z ∈ delta) :
        ExactPrice (2 * d) (space (x z) ⬝ᵥ space (x z)) := by
      rw [← krad_sq]
      unfold rhoDisk at hd he
      zprice [hd, he z hz]
    simp only [rhoDisk, krad_def]
    exact (Arc.const _).mul ((arc_dot (arc_space ha) (arc_space ha)).sqrt
      (hw _ zero_mem_delta).low (fun z hz =>
        (hw z hz).price.sub (hw _ zero_mem_delta).price))

theorem Trace.radius_scale (h : Trace S m j i x) (hs : S.Valid j) :
    Scale (fun z => rhoDisk (x z)) :=
  HearWork.radius_scale (h.point_arc hs)
    (fun _ hz => (h.maps hs hz).2.1.1) fun _ => h.fixed_radius hs

theorem strip_L_arc {s : Strip} {k} {t : K → K} {t₀} (hs : s.OK k)
    (ht : Arc t) (hm : ∀ z ∈ delta, High 0 ((t z - t₀) / s.L t₀)) :
    Arc (fun z => s.L (t z)) := by
  have ha : Arc (fun z => (t z - t₀) / s.L t₀) :=
    by simp_rw [div_eq_mul_inv]; exact (ht.sub (.const _)).mul (.const _)
  refine ((hs.regL t₀).comp ha hm).congr fun _ _ => ?_
  beta_reduce
  rw [mul_div_cancel₀ _ (hs.pos _).ne', add_sub_cancel]

theorem b_time_scale (hr : R.Valid j) {t : K → K} {t₀}
    (ha : Arc t) (hp : Set.MapsTo t delta (timeDisc R.P t₀)) :
    Scale (fun z => b R.P.s j (t z)) where
  arc := (Arc.const _).mul (strip_L_arc hr.plan.strip ha
    (fun _ hz => High.mono (hp hz) (p_nonneg hr)))
  pos _ _ := b_pos hr _
  same hz := (b_same hr (hp hz)).trans (b_same hr (hp zero_mem_delta)).symm

theorem Trip.b_scale {g} (p : Trip S j i g) (t) :
    Scale (fun z => b (S.F.plan (i z)).s j (g z t)) where
  arc := (Arc.const _).mul (p.slide.arcL t)
  pos _ hz := b_pos (p.good hz) _
  same hz := (p.b_same hz t).trans (p.b_same zero_mem_delta t).symm

theorem Trace.b_scale (h : Trace S m j i x) (hs : S.Valid j) :
    Scale (fun z => b (S.F.plan (i z)).s j ((x z) 0)) := by
  cases h with
  | box ha _ _ hy hp =>
    exact b_time_scale (hs.range _ ha) (hy.apply 0) (fun _ hz => (hp hz).1)
  | @yaw a y _ ha =>
    exact Scale.const (b_pos (hs.range a ha) (y 0))
  | trip hp => exact (Trip.mk hs hp).b_scale _

theorem Trace.x_scale (h : Trace S m j i x) (hs : S.Valid j) :
    Scale (fun z => xRat (S.F.plan (i z)).s j (x z)) :=
  (h.radius_scale hs).div (h.b_scale hs)

/-! ## Radial generators -/

theorem center_radius (hs : S.Valid j) :
    Center S m j (fun _ _ x => rhoDisk x) where
  neutral _ _ _ := rfl
  period _ _ _ := by simp only [rhoDisk, spatial]
  joint := lifts_radius LiftsOn.id.snd
  agree _ _ _ := rfl
  arc h := (h.radius_scale hs).arc

theorem center_inv_radius (hs : S.Valid j) :
    Center S m j (fun _ _ x => (rhoDisk x)⁻¹) where
  neutral _ _ _ := rfl
  period _ _ _ := by simp only [rhoDisk, spatial]
  joint := (lifts_radius LiftsOn.id.snd).inv fun _ h => h.2.1.1.ne'
  agree _ _ _ := rfl
  arc h := (h.radius_scale hs).arc_inv

theorem center_space (hs : S.Valid j) :
    Center S m j (fun _ _ x => space x) where
  neutral _ _ _ := rfl
  period _ _ _ := by simp only [spatial]
  joint := lifts_space LiftsOn.id.snd
  agree _ _ _ := rfl
  arc h := arc_space (h.point_arc hs)

theorem center_x (hs : S.Valid j) :
    Center S m j (fun a _ x => xRat (S.F.plan a).s j x) where
  neutral _ _ _ := rfl
  period ha _ hn := by
    simp only [xRat, rhoDisk, spatial, temporal]
    exact congrArg _ (b_period (hs.range _ ha) _ hn)
  joint := lifts_xRat hs LiftsOn.id.fst (fun _ h => h.1) LiftsOn.id.snd
  agree h _ _ := by rw [(hs.sync h).strip]
  arc h := (h.x_scale hs).arc

theorem center_mask (hs : S.Valid j) :
    Center S m j (fun a _ x => mask (S.F.plan a).s j x) where
  neutral _ _ _ := rfl
  period ha _ hn := mask_period (hs.range _ ha) _ _ hn
  joint := (((LiftsOn.const _).mul (center_x hs).joint).sub (.const _)).smoothTransition
  agree h _ _ := by rw [(hs.sync h).strip]
  arc {i x} h :=
    (((Arc.const _).mul (h.x_scale hs).arc).sub (.const _)).smoothTransition <| by
      have hp (z) (hz : z ∈ delta) : Price 0 (2 * xRat (S.F.plan (i z)).s j (x z) - 1) := by
        have hw : Price 0 (xRat (S.F.plan (i z)).s j (x z)) := (h.maps hs hz).2.2
        zprice [hw]
      exact fun z hz => (hp z hz).sub (hp _ zero_mem_delta)

theorem mantle_radius (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j 0 (fun _ _ x => rhoDisk x) :=
  (center_radius hs).mantle (fun a ha _ hx => (spot_high (hs.range a ha) hx.2).price)
    fun a ha t n =>
      let hr := hs.range a ha
      ((Neck.Both.id (gap hr hm t)).const_smul (b (S.F.plan a).s j t)).congr fun _ h =>
        (ray_radius hr t n h.1).symm

theorem mantle_x (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j 0 (fun a _ x => xRat (S.F.plan a).s j x) :=
  (center_x hs).mantle (fun _ _ _ hx => hx.2)
    fun a ha t n =>
      (Neck.Both.id (gap (hs.range a ha) hm t)).congr fun _ h =>
        (ray_rat (hs.range a ha) t n h.1).symm

theorem mantle_mask (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j 0 (fun a _ x => mask (S.F.plan a).s j x) :=
  (center_mask hs).mantle (fun _ _ _ _ => mask_price ..)
    fun a ha t n =>
      let hr := hs.range a ha
      (Neck.Both.const (gap hr hm t) (0 : K)).congr fun _ h =>
        (mask_zero ((ray_rat hr t n h.1).symm ▸ h.2.1)).symm

theorem dir_price (x : KV 4) : Price 0 ((rhoDisk x)⁻¹ • space x) := by
  zprice [radius_val x]

theorem mantle_dir (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j 0 (fun _ _ x => (rhoDisk x)⁻¹ • space x) := by
  refine ((center_inv_radius hs).smul (center_space hs)).mantle
    (fun _ _ _ _ => dir_price _) ?_
  intro a ha t n
  have hr := hs.range a ha
  refine (Neck.Both.const (gap hr hm t) ((2 : K)⁻¹ • n.1)).congr fun ξ h => ?_
  change _ = (rhoDisk (rayPt (S.range a).P.s j t n ξ))⁻¹ • space (rayPt (S.range a).P.s j t n ξ)
  rw [ray_radius hr t n h.1, rayPt, spatial, smul_smul]
  have hb := (mul_pos (b_pos hr t) h.1).ne'
  rw [div_eq_mul_inv, inv_mul_cancel_left₀ hb]

theorem past_ratio (hr : R.Valid j) (hm : Mass m)
    {x} (hx : x ∈ R.pastScreen m) : Price 0 (m / rhoDisk x) := by
  rcases hm with rfl | rfl
  · zprice [inv_past hr hx, mass_price (.inl rfl)]
  · rw [zero_div]; exact .zero

theorem mantle_ratio (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j 0 (fun _ _ x => m / rhoDisk x) := by
  have h : Center S m j (fun _ _ x => m / rhoDisk x) := by
    simp_rw [div_eq_mul_inv]
    exact (center_inv_radius hs).linear (m • LinearMap.id)
  refine h.mantle (fun a ha _ hx => past_ratio (hs.range a ha) hm hx.1) ?_
  intro a ha t n
  have hr := hs.range a ha
  refine ((Neck.Both.ratio (gap hr hm t)).const_smul (S.range a).T⁻¹).congr fun ξ h => ?_
  dsimp only [smul_eq_mul]
  rw [← ray_y hr t n h.1, yRat, mul_comm m, mul_div_assoc, inv_mul_cancel_left₀ (t_pos hr).ne']
  rfl

/-! ## Division on the outer face -/

theorem zero_gap (s j T t) : gapScale s 0 T j t = 0 := by
  rw [gapScale, zero_mul, zero_div]

theorem neck_end (hu : R.Mantle 0 j v u) (t n) :
    Neck.End (ray R.P.s j u 0 t n) :=
  by simpa only [zero_gap, Neck.End] using hu.neck t n

/-- Bounded division forces vanishing of the order-zero term.
This uses arbitrarily deep windows on this one-ended domain. -/
theorem window_vanish {f : K → A} (hf : Neck.End f) {q : ℝ}
    (hp : ∀ ξ ∈ Neck.belt 0, Price q (ξ⁻¹ • f ξ)) :
    Neck.coeff 0 f 0 = 0 := by
  funext z
  apply zero_of_price
  intro p
  obtain ⟨d, hd, hd'⟩ : ∃ d, 0 < d ∧ p - q ≤ d :=
    ⟨max 1 (p - q), lt_max_of_lt_left zero_lt_one, le_max_right ..⟩
  have hξ : mon d ∈ Neck.belt 0 := Neck.mem_belt_zero.mpr ⟨mon_pos _, (Price.mon d).high hd⟩
  have h (t) (ht : t ∈ delta) : Price p (f (mon d * (1 + t))) := by
    have hw := Neck.belt_window hξ ht
    zprice [hp _ hw, hw.1, mem_delta.mp ht, hd']
  simpa only [Neck.monom_zero, one_smul] using hf.window hξ h 0 z

theorem outer_mem (hr : R.Valid j) (t n) {ξ} (h : ξ ∈ Neck.belt 0) :
    rayPt R.P.s j t n ξ ∈ R.spot 0 j ∩ fieldSet 0 :=
  ray_mem hr n (by rw [zero_gap]; exact h)

theorem mantle_div_rho (hf : S.Mantle 0 j v f) (hs : S.Valid j) {q}
    (hp : ∀ a ∈ S.F.dom, ∀ x ∈ (S.range a).spot 0 j, Price q ((rhoDisk x)⁻¹ • f a 0 x)) :
    S.Mantle 0 j q (fun a θ x => (rhoDisk x)⁻¹ • f a θ x) := by
  refine ((center_inv_radius hs).smul (center hf hs)).mantle hp ?_
  intro a ha t n
  rw [zero_gap]
  have hr := hs.range a ha
  have hn := neck_end (hf.mantle a ha) t n
  let β := b (S.range a).P.s j t
  have hv : Neck.coeff 0 (ray (S.range a).P.s j (f a) 0 t n) 0 = 0 := by
    refine window_vanish hn (q := q) ?_
    intro ξ hξ
    have h := hp a ha _ (outer_mem hr t n hξ).1
    rw [ray_radius hr t n hξ.1, mul_inv, mul_smul] at h
    change Price q (ξ⁻¹ • f a 0 (rayPt (S.range a).P.s j t n ξ))
    zprice [h, high_b hr t, b_pos hr t]
  refine ((hn.inverse_shift_end hv).const_smul β⁻¹).congr fun ξ hξ => ?_
  change _ = (rhoDisk (rayPt (S.range a).P.s j t n ξ))⁻¹ • _
  rw [ray_radius hr t n hξ.1, mul_inv, mul_smul]
  rfl

/-! ## Narrowing -/

/-- Comparison of two ranges encountered in narrowing, old then new. -/
structure Tighten (R R' : Range) (m m' : K) (j j' : ℝ) : Prop where
  old : R.Valid j
  new : R'.Valid j'
  plan : R'.P.Refines R.P
  width : R.w ≤ R'.w
  axes : R'.Q = R.Q
  k : R.k ≤ R'.k
  heat : j ≤ j'
  mass : Mass m'
  scale : m = m' ∨ m = 0
  buffer : Price 0 (R.T / R'.T)

variable {R' : Range} {j' : ℝ} {m' : K}

namespace Tighten

variable (h : Tighten R R' m m' j j')
include h

theorem old_mass : Mass m :=
  h.scale.elim (fun hm => hm ▸ h.mass) Or.inr

theorem past : R'.pastScreen m' ⊆ R.pastScreen m := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rcases h.scale with rfl | rfl
  · exact hx.2.imp_right fun g => g.mono h.width
  · exact .inl (by simpa only [mul_zero] using hx.1.le)

theorem thru : R'.thru m' ⊆ R.thru m := by
  rintro x ⟨hx, y, hy, hd⟩
  exact ⟨h.past hx, y, hy, High.mono hd (by gcongr; exact h.k)⟩

theorem field : fieldSet m' ⊆ fieldSet m := by
  rcases h.scale with rfl|rfl
  · exact le_rfl
  · exact fun _ hx => ⟨hx.1, by rw [mul_zero]; exact hx.1.le, hx.2.2⟩

theorem ratio (t) : Price 0 (b R'.P.s j' t / b R.P.s j t) := by
  unfold b
  zprice [h.plan.strip t, h.heat]

theorem spot : R'.spot m' j' ⊆ R.spot m j := by
  intro x hx
  refine ⟨h.past hx.1, ?_⟩
  have hp := hx.2
  unfold xRat at hp ⊢
  zprice [hp, h.ratio (x 0), b_pos h.new (x 0)]

theorem far {x} (hx : High 0 (yRat m' R'.T x)) : High 0 (yRat m R.T x) := by
  unfold yRat at *
  rcases h.scale with rfl|rfl
  · zprice [hx, h.buffer, t_pos h.new]
  · rw [zero_mul, zero_div]
    exact .zero

theorem time (t) : timeDisc R'.P t ⊆ timeDisc R.P t := by
  intro y hy
  change High _ _ at hy ⊢
  zprice [hy, h.plan.strip t, h.plan.tier, h.new.plan.strip.pos t]

omit h in
theorem atom_hot {P : Plan} {x r ξ} :
    Rays.Atom (hot P j) x r ξ ↔ Rays.Atom P x r ξ := by
  constructor <;>
    rintro ⟨⟨ha, hb, hc⟩, hn, hs, φ, he, hi, hv⟩ <;>
    exact ⟨⟨ha, hb, hc⟩, hn, hs, φ, he, hi, hv⟩

theorem hot_refine : (hot R'.P j').Refines (hot R.P j) :=
  { tier := h.plan.tier
    strip := h.plan.strip
    heat := fun _ e => Option.some.inj e ▸ ⟨_, rfl, h.heat⟩
    atom := fun g => atom_hot.mpr (h.plan.atom (atom_hot.mp g)) }

theorem neck (hu : R.Mantle m j v u) (t n) :
    Neck.Both (gapScale R'.P.s m' R'.T j' t)
      (ray R'.P.s j' u 0 t n) := by
  have hb := b_pos h.old t
  have hb' := b_pos h.new t
  have ht := t_pos h.new
  have hr := h.ratio t
  have hp := div_pos hb' hb
  have hd := gap h.new h.mass t
  have hn : Neck.Both (gapScale R'.P.s m' R'.T j' t)
      (fun ξ => ray R.P.s j u 0 t n (b R'.P.s j' t / b R.P.s j t * ξ)) := by
    rcases h.scale with rfl | rfl
    · refine (hu.neck t n).scale hd ?_ hp hr h.buffer
      unfold gapScale
      field_simp
    · refine (hu.neck t n).scale hd ?_ hp hr Price.zero
      rw [zero_gap, mul_zero, zero_mul]
  refine hn.congr fun ξ _ => ?_
  dsimp only [ray]
  rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']

theorem mantle (hu : R.Mantle m j v u) : R'.Mantle m' j' v u where
  neutral _ hx := hu.neutral _ (h.spot hx)
  price _ hx := hu.price _ (h.spot hx)
  lifts := hu.lifts.mono h.spot
  period t y hx := hu.period t y (h.spot hx)
  time _ hx := (hu.time _ (h.spot hx)).mono (h.time _)
  annulus _ hx := (hu.annulus _ (h.spot hx)).mono fun _ hy => High.mono hy h.width
  wide _ hx hy := h.plan.tier.symm ▸ hu.wide _ (h.spot hx) (h.far hy)
  yaw _ hx := by
    rw [h.axes, h.plan.tier]
    exact hu.yaw _ (h.spot hx)
  neck := h.neck hu

end Tighten

variable {Y RY : Type} [Reps Y RY] {S' : Scope Y}

/-- Narrowing with a change of family. -/
structure Refocus (S : Scope X) (S' : Scope Y) (m m' : K) (j j' : ℝ) (g : Y → X) :
    Prop extends S.Adapt S' g where
  old : S.Valid j
  new : S'.Valid j'
  heat : j ≤ j'
  mass : Mass m'
  scale : m = m' ∨ m = 0

namespace Refocus

variable {g : Y → X} (h : Refocus S S' m m' j j' g)
include h

theorem point {a} (ha : a ∈ S'.F.dom) :
    Tighten (S.range (g a)) (S'.range a) m m' j j' :=
  ⟨h.old.range _ (h.mapsTo ha), h.new.range _ ha, h.plan ha, h.width, h.axes ha, h.k,
    h.heat, h.mass, h.scale, h.buffer⟩

theorem mantle (hu : S.Mantle m j v f) :
    S'.Mantle m' j' v (fun a => f (g a)) where
  mantle a ha := (h.point ha).mantle (hu.mantle _ (h.mapsTo ha))
  joint := hu.joint.comp
      ((h.lifts.comp LiftsOn.id.fst (fun _ hp => hp.1)).pair LiftsOn.id.snd)
      fun _ hp => ⟨h.mapsTo hp.1, (h.point hp.1).spot hp.2⟩
  arc hp t y hx :=
    let p := Trip.mk h.new hp
    (hu.arc (h.paths hp) t y ((h.point (p.mem zero_mem_delta)).spot hx)).congr fun _ hz => by
      dsimp only
      rw [h.axes (p.mem hz)]
  agree hp _ hx := hu.agree (h.sync hp) ((h.point (h.new.sync hp).left).spot hx)

end Refocus

theorem reflect (S : Scope X) : S.Adapt S id where
  mapsTo := Set.mapsTo_id _
  lifts := .id
  paths := fun h => h
  sync := fun h => h
  k := le_rfl
  width := le_rfl
  buffer := by zprice []
  axes := fun _ => rfl
  plan := fun _ => {
    tier := rfl
    strip := fun _ => by dsimp only [id]; zprice []
    heat := fun j hj => ⟨_, hj, le_rfl⟩
    atom := fun h => h }

theorem refocus_id (hs : S.Valid j) (hm : Mass m) :
    Refocus S S m m j j id :=
  ⟨reflect _, hs, hs, le_rfl, hm, .inl rfl⟩

theorem refocus_mass (hs : S.Valid j) :
    Refocus S S 0 ftn j j id :=
  ⟨reflect _, hs, hs, le_rfl, .inl rfl, .inr rfl⟩

/-! ## Radial germs -/

theorem radius_delta (hs : S.Valid j) {a y} (ha : a ∈ S.F.dom) (hy : y ∈ (S.range a).spot m j) :
    rhoDisk y ∈ delta :=
  spot_high (hs.range a ha) hy.2

theorem mantle_radial (hs : S.Valid j) (hm : Mass m) {g : K → A}
    (hl : LiftsOn g delta) (hp : ∀ x ∈ delta, Price v (g x)) (hg : Arc g) :
    S.Mantle m j v (fun _ _ x => g (rhoDisk x)) := by
  have hc : Center S m j (fun _ _ x => g (rhoDisk x)) := {
    neutral := fun _ _ _ => rfl
    period := fun _ _ _ => by simp only [rhoDisk, spatial]
    joint := hl.comp (center_radius hs).joint (fun _ hx => radius_delta hs hx.1 hx.2)
    agree := fun _ _ _ => rfl
    arc := fun h => hg.comp (h.radius_scale hs).arc fun _ hz =>
      radius_delta hs (h.maps hs hz).1 (h.maps hs hz).2
  }
  refine hc.mantle (fun _ ha _ hx => hp _ (radius_delta hs ha hx)) ?_
  intro a ha t n
  have hr := hs.range a ha
  have hb := (high_b hr t).price
  have hn := Neck.Both.of_arc hg ⟨_, hp⟩
  refine ((hn.scale_end (b_pos hr t) hb).restrict_end (gap hr hm t)).congr fun _ h =>
    congrArg g (ray_radius hr t n h.1).symm

def radiusInterval : Set K :=
  kThick 0 (Set.Icc 0 2)

theorem radiusInterval_price {x} (hx : x ∈ radiusInterval) : Price 0 x := by
  rcases hx with ⟨y, hy, hd⟩
  change High _ _ at hd
  zprice +sign [hy.1, hy.2, hd]

theorem disc_radiusInterval {x} (hx : x ∈ Set.Icc 0 2) : disc 0 x ⊆ radiusInterval :=
  fun _ hy => ⟨x, hx, hy⟩

theorem delta_interval : delta ⊆ radiusInterval :=
  fun _ hx => disc_radiusInterval ⟨le_refl 0, zero_le_two⟩
    (by simpa only [mem_disc, sub_zero] using mem_delta.mp hx)

structure Radial (v : ℝ) (g : K → A) : Prop where
  lifts : LiftsOn g radiusInterval
  price (x : K) : x ∈ radiusInterval → Price v (g x)
  hol (x : K) : x ∈ Set.Icc 0 2 → Hol g (disc 0 x)

theorem Radial.arc {g : K → A} (hg : Radial v g) : Arc g :=
  hg.hol 0 ⟨le_rfl, zero_le_two⟩ Arc.id fun _ hx =>
    by simpa only [mem_disc, sub_zero] using mem_delta.mp hx

theorem Radial.mantle {g : K → A} (hg : Radial v g) (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j v (fun _ _ x => g (rhoDisk x)) :=
  mantle_radial hs hm (hg.lifts.mono delta_interval)
    (fun _ hx => hg.price _ (delta_interval hx)) hg.arc

theorem radial_id : Radial 0 (fun x : K => x) :=
  ⟨.id, fun _ => radiusInterval_price, fun _ _ _ hf _ => hf⟩

def zOf (r : K) : K :=
  2 / (1 + (r * 2⁻¹)^2) - 1

theorem zOf_radius (x) : zOf (rhoDisk x) = kZ x := by
  rw [zOf, kZ, KSph.factor, rhoDisk, mul_right_comm 2, mul_inv_cancel₀ two_ne_zero,
    one_mul, krad_sq]

theorem radial_z : Radial 0 zOf where
  lifts := ((LiftsOn.const _).div
    ((LiftsOn.const _).add ((LiftsOn.id.mul (.const _)).pow _))
    (fun _ _ => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')).sub (.const _)
  price x _ := by unfold zOf; zprice +sign []
  hol r hr x ha h :=
    ((Arc.const _).div
      ((Arc.const _).add ((ha.mul (.const _)).pow _))
      (p := 0) (fun _ hz => by zprice [radiusInterval_price (disc_radiusInterval hr (h hz))])
      (by zprice +sign [])).sub (.const _)

theorem zOf_unit {x} (hx : x ∈ delta) : ExactPrice 0 (zOf x) := by
  have h : zOf x = (1 - (x * 2⁻¹)^2) / (1 + (x * 2⁻¹)^2) := by
    rw [zOf, div_sub_one]
    · congr 1; ring
    · positivity
  rw [h]
  zprice [mem_delta.mp hx]

theorem mantle_inv_z (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j 0 (fun _ _ x => (kZ x)⁻¹) := by
  simp_rw [← zOf_radius]
  exact mantle_radial hs hm (g := fun x => (zOf x)⁻¹)
    ((radial_z.lifts.mono delta_interval).inv (fun _ hx => (zOf_unit hx).low.ne_zero))
    (fun _ hx => by zprice [zOf_unit hx])
    (radial_z.arc.inv (fun _ hx => (zOf_unit hx).price) (zOf_unit zero_mem_delta).low)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork
