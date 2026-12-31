module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.TestRestTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseHits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Recovering the ray primitive

* Latin: The Latin constraint on a monad
* Multiplier: Collision multipliers
* Pitch: Polynomial tests from varying pitch
* Parity: Velocity parity and action polynomials on a patch
* Decode: A canonical momentum polynomial
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Contact

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
# Latin: The Latin constraint on a monad

Beginning of Contact (detection from collision measurements).
ADS, "Recovering the test from the measurements": We start from the
latin-square measurements. On a patch we have constraints with action
nuisances: see `Card.bill` and `Collision.tab`.

The `Patch` language borrows nonstandard-analysis terminology:
the monad of x is the set of points shadowing x. Our patches
are parameterized by distinguished ordinary events; the monad of
that event (and shape) contains the velocities, positions and
shapes of interest.

At a position in that monad we can restore collisions, using any
two principal leg velocities as dependents. See `Route.mend`.
-/

section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] [Stencil]

/-- A test subject to panel constraints. -/
structure Subject where
  s : Stage
  k : K
  L : MF
  R : Response
  valid : s.Valid
  ok : OkTag s k
  bud : Bud s (tag s k).ell L
  ray : Ray s (tag s k).ell L R
  model : s.toPlane.Matches s.model
  shop : Workshop s
  quiet : QuietPanels s R

variable {T : Subject}

abbrev Subject.w (T : Subject) := leafRate T.s

theorem Subject.wp (T : Subject) : 0 ≤ T.w := (leafRate_pos _).le

theorem Subject.pv (T : Subject) : T.s.toPlane.Valid (T.s.fy T.s.geom) :=
  T.valid.frame.plane

/-- The part of the test seen on one monad, together with
the target collision and a family continuing that collision. -/
structure Patch (T : Subject) where
  N : ℕ
  w : Shape ℝ N
  e : Event ℝ N
  base : Shape K N
  balanced : base.Balanced
  shadow : Shadows base w
  arr : Arranged T.s.model w
  hit : T.s.model.dome.Hit w e
  cont : Shape K N → Event K N
  law : Hits.Continues T.s.toPlane (T.s.fy T.s.geom) w e cont
  latin : ∀ (v : Shape K N) (I : Cell → K),
    v.Balanced → Shadows v w →
    (∀ i, v (.inr i) = base (.inr i)) →
    (∀ c : Cell, Shadows (I c) (w (.inl c.1)).I) →
    let u := fun l : Line => v.setI (I ∘ l.cell)
    ∀ a : Line → Event K N,
      (∀ l, T.s.dome.Hit (u l) (a l)) →
      (∀ l, Shadows (a l) e) →
      Price (T.s.ny 0.02) (alternating (fun l => strike T.R (u l) (a l)))

theorem Subject.cover [StencilLaw] [HitsTheory] (T : Subject) (t : ℝ) :
    ∃ P : Patch T, P.e.s = t := by
  obtain ⟨N,w,e,b,htar,ht,hb,hsh,h⟩ := T.quiet t
  have tpl : Template T.s.model w := ⟨e,htar⟩
  have kit := StencilLaw.kit T.pv.model_jcond
  have hit := kit.hit htar
  obtain ⟨a,ha⟩ := HitsTheory.continues T.pv tpl hit
  exact ⟨⟨N,w,e,b,hb,hsh,kit.arranged tpl,hit,a,ha,h⟩,ht⟩

variable {P : Patch T}

abbrev Patch.i (P : Patch T) := Quire P.N

abbrev lft {N : ℕ} (i : Fin 5) : Quire N := .inl i

structure Card (P : Patch T) where
  v : Shape K P.N
  bal : v.Balanced
  sh : Shadows v P.w
  tail (i) : v (.inr i) = P.base (.inr i)

def Patch.root (P : Patch T) : Card P :=
  ⟨P.base,P.balanced,P.shadow,fun _ => rfl⟩

namespace Card

variable (C : Card P)

abbrev q (i : P.i) := (C.v i).q
abbrev y (i : P.i) := (C.v i).y

lemma shq (i) : Shadows (C.q i) (P.w i).q := (C.sh.apply i).fst.fst

lemma shy (i) : Shadows (C.y i) (P.w i).y := (C.sh.apply i).fst.snd.fst

lemma unit (i) : ExactPrice 0 (C.q i) := (C.shq i).exactPrice (P.arr.charge i)

lemma push {I : Fin 5 → K} (h : ∀ i, Shadows (I i) (P.w (lft i)).I) :
    Shadows (C.v.setI I) P.w := by
  apply Shadows.pi
  rintro (i|i)
  · exact (C.sh.apply (lft i)).fst.pair (h i)
  · exact C.sh.apply (.inr _)

def raw (a : Event K P.N) : KC := strike T.R C.v a

lemma raw_push (I : Fin 5 → K) (a : Event K P.N) :
    strike T.R (C.v.setI I) a = C.raw a := by
  unfold raw strike
  exact Finset.sum_congr rfl (by rintro (_|_) _ <;> rfl)

def single (i : Fin 5) (x : K) : Shape K P.N :=
  C.v.setI fun j => if j = i then x else (C.v (lft j)).I

lemma sh_single {i} {x} (hx : Shadows x (P.w (lft i)).I) :
    Shadows (C.single i x) P.w := by
  apply C.push
  intro j
  split_ifs with e
  · exact e ▸ hx
  · exact (C.sh.apply (lft j)).snd

/-- Action nuisance on a principal leg. -/
def fee (i : Fin 5) (x : K) : KC :=
  (C.q (lft i))⁻¹ • C.raw (P.cont (C.single i x))

def anchor : KC :=
  4 • C.raw (P.cont C.v)

/-- Latitude in the choice of events means no need for uniqueness here. -/
lemma bill {I : Fin 5 → K} (hI : ∀ i, Shadows (I i) (P.w (lft i)).I)
    {a : Event K P.N} (ha : T.s.dome.Hit (C.v.setI I) a) (hs : Shadows a P.e) :
    Price (T.s.ny 0.02)
      (C.raw a + C.anchor - ∑ i, C.q (lft i) • C.fee i (I i)) := by
  let J : Cell → K := fun c => if c.2 = 0 then I c.1 else (C.v (lft c.1)).I
  have hJ (c : Cell) : Shadows (J c) (P.w (lft c.1)).I := by
    unfold J
    split
    · exact hI _
    · exact (C.sh.apply (lft c.1)).snd
  let u := fun l : Line => C.v.setI (J ∘ l.cell)
  have hu (l) : Shadows (u l) P.w := C.push (fun i => hJ (l.cell i))
  let b := fun l : Line => if l = (false,0) then a else P.cont (u l)
  have bh (l) : T.s.dome.Hit (u l) (b l) := by
    unfold b
    split
    · subst l
      exact ha
    · exact P.law.hit (hu l)
  have bs (l) : Shadows (b l) P.e := by
    unfold b
    split
    · exact hs
    · exact P.law.shadow (hu l)
  have h := P.latin C.v J C.bal C.sh C.tail hJ b bh bs
  simp only [alternating, C.raw_push] at h
  have row (i : Fin 4) : b (false,i.succ) = P.cont C.v := by
    have : u (false,i.succ) = C.v := by
      funext j
      cases j with
      | inr => rfl
      | inl => simp [u, Shape.setI, J, Line.cell, Leg.I, lft]
    simp [b,this]
  have col : ∑ i, C.q (lft i) • C.fee i (I i) = ∑ i, C.raw (b (true,i)) := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun i => ?_
    have : u (true,-i) = C.single i (I i) := by
      unfold u single
      congr 1
      funext j
      by_cases e : i = j
      · subst j; simp [J, Line.cell]
      · simp [J, Line.cell, neg_add_eq_zero, e, Ne.symm e]
    rw [fee, smul_smul, mul_inv_cancel₀ (C.unit _).low.ne_zero, one_smul]
    simp [b,this]
  rw [col]
  rw [Fin.sum_univ_succ] at h
  simp only [row, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

lemma raw_uniform : UniformZ T.w C.raw := by
  unfold raw strike
  refine UniformZ.sum' fun i _ => (UniformZ.const _).smul (T.ray.uniform.comp
    (UniformZ.id.fst.pair ((UniformZ.const _).pair (UniformZ.id.snd.apply i))) ?_)
  intro a b h
  exact mem_disc.mpr ((mem_disc.mp h).fst.pair ((mem_disc.mp (mem_disc_self (x := C.y i))).pair
    ((mem_disc.mp h).snd.apply i)))

lemma single_uniform (i) : UniformZ T.w (C.single i) := by
  apply UniformZ.pi
  rintro (j|j)
  · simp only [single, Shape.setI]
    split <;> exact (UniformZ.const _).pair (by first | exact .id | exact .const _)
  · exact UniformZ.const (C.v _)

lemma lifts (i) : LiftsOn (C.fee i) {x | Shadows x (P.w (lft i)).I} :=
  (LiftsOn.const _).smul (C.raw_uniform.lifts.comp
    (P.law.lifts.comp ((C.single_uniform i).lifts.mono (Set.subset_univ _))
      (fun _ hx => C.sh_single hx)) (Set.mapsTo_univ _ _))

end Card

omit [Request] [Design] [Forecast] [Stencil] in
lemma follow {x y : K} {r p} (h : Shadows x r) (hp : 0 ≤ p) (hy : y ∈ disc p x) :
    Shadows y r := by
  simpa using ((mem_disc.mp hy).mono hp).shadows.add h

lemma Card.hol (C : Card P) {i x} (h : Shadows x (P.w (lft i)).I) :
    Hol (C.fee i) (disc T.w x) := by
  have hs : Set.MapsTo (C.single i) (disc T.w x) (disc T.w (C.single i x)) := by
    intro y hy
    apply mem_disc.mpr
    apply high_pi_iff.mpr
    rintro (j|j) <;> simp only [Pi.sub_apply, single, Shape.setI, Prod.mk_sub_mk, sub_self]
    · split
      · exact High.zero.pair (mem_disc.mp hy)
      · rw [sub_self]; exact High.zero.pair High.zero
    · exact High.zero
  have sh := C.sh_single h
  have f := (P.law.hol sh).comp ((C.single_uniform i).hol x)
    (fun y hy => mem_disc.mpr ((mem_disc.mp (hs hy)).mono (plane_rate _)))
  refine (Hol.const _).smul ((C.raw_uniform.hol (P.cont (C.single i x))).comp f ?_)
  intro y hy
  obtain ⟨p,hp,hh⟩ := mem_disc.mp (hs hy)
  exact mem_disc.mpr ⟨_, hp, P.law.lips (C.sh_single (follow h T.wp hy)) sh hh⟩

/-! ## Position on a patch -/

structure Spot (T : Subject) where
  X : K
  t : K

namespace Spot

variable (p : Spot T)

abbrev d := T.s.d p.t
abbrev D := T.s.D p.t
abbrev E := T.s.E p.t

def off (y) := (p.X - p.d * y) ^ 2
def act (y v) := (v ^ 2 + p.off y) / 2

def vel (y v) := v + p.D * y
def ham (y v) := (p.vel y v ^ 2 + p.E * y ^ 2) / 2

def read (y v) := T.R ((p.X,p.t),y,v)

end Spot

structure Post (P : Patch T) extends Spot T where
  sx : Shadows X P.e.X
  st : Shadows t P.e.s

abbrev Patch.vel (P : Patch T) (i) := T.s.model.dome.vel P.e.s (P.w i).y (P.e.V i)

lemma Patch.ne (P : Patch T) (i) : P.e.V i ≠ 0 := P.arr.regular P.hit i

namespace Post

variable (p : Post P)

lemma sd : Shadows p.d (T.s.model.d P.e.s) := T.model.d.value p.st

lemma sD : Shadows p.D (T.s.model.D P.e.s) := T.model.D.value p.st

lemma sE : Shadows p.E (T.s.model.E P.e.s) := T.model.E.value p.st

variable {i : P.i} {v y : K}

lemma svel (hy : Shadows y (P.w i).y) (hv : Shadows v (P.e.V i)) :
    Shadows (p.vel y v) (P.vel i) :=
  hv.add (p.sD.mul hy)

lemma soff (hy : Shadows y (P.w i).y) :
    Shadows (p.off y) (2 * (P.w i).I - P.e.V i ^ 2) := by
  rw [P.hit.oval, Dome.rad, sub_sub_cancel]
  exact (p.sx.sub (p.sd.mul hy)).pow _

lemma sact (hy : Shadows y (P.w i).y) (hv : Shadows v (P.e.V i)) :
    Shadows (p.act y v) (P.w i).I := by
  simpa using! ((hv.pow 2).add (p.soff hy)).div (.ofNat 2) (by norm_num)

end Post

section Root

omit [Request] [Design] [Forecast] [Stencil]

def root (r : ℝ) (x : K) := if r < 0 then -x.sqrt else x.sqrt

lemma root_spec {r : ℝ} {x : K} (h : Shadows x (r ^ 2)) (hr : r ≠ 0) :
    Shadows (root r x) r ∧ root r x ^ 2 = x := by
  have hx := h.sqrt
  rw [Real.sqrt_sq_eq_abs] at hx
  have he := K.sq_sqrt (h.pos (sq_pos_of_ne_zero hr)).le
  unfold root
  split_ifs with e
  · rw [abs_of_neg e] at hx
    exact ⟨by simpa using hx.neg, by rw [neg_sq, he]⟩
  · rw [abs_of_nonneg (le_of_not_gt e)] at hx
    exact ⟨hx,he⟩

end Root

namespace Post
variable (p : Post P)

def branch (i : P.i) (y I : K) :=
  root (P.e.V i) (2 * I - p.off y)

lemma branch_ok {i : P.i} {y I : K} (hy : Shadows y (P.w i).y) (hI : Shadows I (P.w i).I) :
    Shadows (p.branch i y I) (P.e.V i) ∧ p.act y (p.branch i y I) = I := by
  have h := ((Shadows.ofNat 2).mul hI).sub (p.soff hy)
  rw [sub_sub_cancel] at h
  obtain ⟨a,b⟩ := root_spec h (P.ne i)
  refine ⟨a, ?_⟩
  rw [Spot.act, branch,b]
  ring

end Post

/-! ## Velocity constraints -/

section

omit [Request] [Design] [Forecast] [Zoom] [Stencil] in
private lemma correct {F : Type} [Field F] [CharZero F]
    (d D E X : F) {y v I : F} (ho : v ^ 2 = 2 * I - (X - d * y) ^ 2) :
    I + D * y * v + y ^ 2 / 2 * (D ^ 2 + E - d ^ 2) =
    ((v + D * y) ^ 2 + E * y ^ 2)/2 + X^2/2 - y * (X*d) := by
  linear_combination -ho/2

omit [Request] [Design] [Forecast] [Zoom] [Stencil] in
private lemma correction {F : Type} [Field F] [CharZero F]
    {N : ℕ} {d : Dome F} {w : Shape F N} {e : Event F N}
    (ho : ∀ i, e.V i ^ 2 = d.rad (w i) e.X e.s)
    (hc : ∑ i, (w i).q = 0) (hp : ∑ i, (w i).q * (w i).y = 0) :
    ∑ i, (w i).q * d.cost (w i) e.s (e.V i) =
    ∑ i, (w i).q * d.ham e.s (w i).y (e.V i) := by
  have h (i) : d.cost (w i) e.s (e.V i) =
      d.ham e.s (w i).y (e.V i) + e.X ^ 2 / 2 - (w i).y * (e.X * d.d e.s) :=
    correct _ _ _ _ (ho i)
  simp only [h, mul_sub, mul_add, ← mul_assoc, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hc, hp, zero_mul, add_zero, sub_zero]

variable (C : Card P) (p : Post P)

def Card.impulse (V : P.i → K) := ∑ i, C.q i * V i
def Card.energy (V : P.i → K) := ∑ i, C.q i * p.ham (C.y i) (V i)

/-- A default choice of velocities, at the branch determined by
the original action on the card. -/
def Card.rest (i : P.i) := p.branch i (C.y i) (C.v i).I

structure Near (V : P.i → K) : Prop where
  sh (i) : Shadows (V i) (P.e.V i)
  fixed (i) : V (.inr i) = C.rest p (.inr i)

structure Collision (V : P.i → K) : Prop extends Near C p V where
  imp : C.impulse V = 0
  eng : C.energy p V = 0

lemma Card.rest_action (i) : p.act (C.y i) (C.rest p i) = (C.v i).I :=
  (p.branch_ok (C.shy i) (C.sh.apply i).snd).2

lemma Card.rest_near : Near C p (C.rest p) :=
  ⟨fun i => (p.branch_ok (C.shy i) (C.sh.apply i).snd).1, fun _ => rfl⟩

/-- Action nuisance extended by zero. -/
def Card.tax : P.i → K → KC
  | .inl i => C.fee i
  | .inr _ => fun _ => 0

variable {C p} {V : P.i → K}

lemma Near.impulse (h : Near C p V) : Shadows (C.impulse V) 0 := by
  rw [← P.hit.radial]
  exact Shadows.sum fun i _ => (C.shq i).mul (h.sh i)

lemma Near.energy (h : Near C p V) : Shadows (C.energy p V) 0 := by
  rw [← P.hit.cost, correction P.hit.oval P.arr.balanced.charge P.arr.balanced.pitch]
  exact Shadows.sum fun i _ => (C.shq i).mul
    ((((p.svel (C.shy i) (h.sh i)).pow _).add (p.sE.mul ((C.shy i).pow _))).div
      (.ofNat 2) (by norm_num))

/-- Collision law. -/
lemma Collision.tab (h : Collision C p V) :
    Price (T.s.ny 0.02)
      ((∑ i, C.q i •
        (p.read (C.y i) (V i) - C.tax i (p.act (C.y i) (V i)))) + C.anchor) := by
  let a : Event K P.N := ((p.X,p.t),V)
  let I := fun i => p.act (C.y (lft i)) (V (lft i))
  let u := C.v.setI I
  have q (i) : (u i).q = C.q i := by cases i <;> rfl
  have y (i) : (u i).y = C.y i := by cases i <;> rfl
  have r (i) : (u i).I = p.act (C.y i) (V i) := by
    cases i with
    | inl => rfl
    | inr => rw [h.fixed, C.rest_action]; rfl
  have ho (i) : a.V i ^ 2 = T.s.dome.rad (u i) a.X a.s := by
    rw [Dome.rad, y, r, Spot.act]
    change V i ^ 2 = 2 * _ - p.off _
    ring
  have ht : T.s.dome.Hit u a := by
    refine ⟨ho, ?_, ?_⟩
    · simp only [q]; exact h.imp
    · rw [correction ho]
      · simp only [y,q]; exact h.eng
      · simp only [q]; exact C.bal.charge
      · simp only [q,y]; exact C.bal.pitch
  have eq : (∑ i, C.q i • C.tax i (p.act (C.y i) (V i))) =
      ∑ i, C.q (lft i) • C.fee i (I i) := by
    rw [Fintype.sum_sum_type]
    simp only [Card.tax, smul_zero, Finset.sum_const_zero, add_zero]
    rfl
  simp only [smul_sub, Finset.sum_sub_distrib, eq]
  rw [sub_add_eq_add_sub]
  exact C.bill (I := I) (a := a) (fun i => p.sact (C.shy _) (h.sh _)) ht
    ((p.sx.pair p.st).pair (.pi h.sh))

end

/-! ## Restoring a collision by moving two legs -/

namespace Card

variable (C : Card P) (p : Post P)

def shift (V : P.i → K) (i : Fin 5) (z : K) (k : P.i) :=
  V k + if k = lft i then z / C.q (lft i) else 0

lemma impulse_shift (V i z) :
    C.impulse (C.shift V i z) = C.impulse V + z := by
  simp only [impulse, shift, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
  simp
  field_simp [(C.unit _).low.ne_zero]

private lemma ham_move (y v z q : K) (hq : q ≠ 0) :
    q * p.ham y (v + z / q) - q * p.ham y v =
      z * p.vel y v + z ^ 2 / (2 * q) := by
  unfold Spot.ham Spot.vel
  field_simp
  ring

lemma energy_shift (V i z) :
    C.energy p (C.shift V i z) - C.energy p V =
      z * p.vel (C.y (lft i)) (V (lft i)) + z ^ 2 / (2 * C.q (lft i)) := by
  rw [energy, energy, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (lft i) (Finset.mem_univ _)]
  · rw [shift, ite_eq_left rfl]
    exact ham_move p _ _ _ _ (C.unit _).low.ne_zero
  · intro k _ hk
    rw [shift, ite_eq_right hk, add_zero, sub_self]

end Card

section Quad

omit [Request] [Design] [Forecast] [Stencil]

abbrev U : Set K := disc 0 0

lemma mapDisc [ArcTheory] {x : K} {r} {f : K → K} (hf : Hol f (disc 0 x))
    (hs : ∀ y ∈ disc 0 x, Shadows (f y) r) {w} (hw : 0 ≤ w) :
    Set.MapsTo f (disc w x) (disc w (f x)) := by
  intro y hy
  apply mem_disc.mpr
  simpa using hf.high_sub_disc (fun z hz => (hs z hz).price)
    (mem_disc.mpr ((mem_disc.mp hy).mono hw)) mem_disc_self (mem_disc.mp hy)

lemma quad [ArcTheory] [ElemTheory] {a : K} {b c : K → K} {r s}
    (ha : Shadows a r) (hb : Hol b U) (hc : Hol c U)
    (hs : ∀ x ∈ U, Shadows (b x) s) (h0 : ∀ x ∈ U, Shadows (c x) 0) (hne : s ≠ 0) :
    ∃ z, Hol z U ∧ ∀ x ∈ U, Shadows (z x) 0 ∧
      c x + (z x * b x + z x ^ 2 * a) = 0 ∧ (c x = 0 → z x = 0) := by
  let d x := b x ^ 2 - 4*a*c x
  have hd : Hol d U := (hb.pow _).sub ((Hol.const _).mul hc)
  have sh x (hx : x ∈ U) : Shadows (d x) (s ^ 2) := by
    simpa using! ((hs x hx).pow 2).sub (((Shadows.ofNat 4).mul ha).mul (h0 x hx))
  let e x := b x + root s (d x)
  have he : Hol e U := by
    have h := (hol_sqrt ((sh 0 mem_disc_self).low (pow_ne_zero _ hne))).comp hd
      (mapDisc hd sh le_rfl)
    unfold e root
    split
    · exact hb.add h.neg
    · exact hb.add h
  have se x (hx : x ∈ U) : Shadows (e x) (s+s) :=
    (hs x hx).add (root_spec (sh x hx) hne).1
  have hn : s + s ≠ 0 := by rwa [← two_mul, mul_ne_zero_iff, and_iff_right (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨fun x => -(2*c x)/e x, ((Hol.const _).mul hc).neg.div he
    (fun x hx => (se x hx).exactPrice hn), fun x hx => ⟨?_, ?_, ?_⟩⟩
  · simpa using (((Shadows.ofNat 2).mul (h0 x hx)).neg.div (se x hx) hn)
  · have g := (root_spec (sh x hx) hne).2
    field_simp [(se x hx).ne_zero hn]
    unfold e
    unfold d at *
    linear_combination c x * g
  · intro h; simp [h]

end Quad

variable {C : Card P} {p : Post P}

lemma Near.shift {V} (h : Near C p V) (i) {z} (hz : Shadows z 0) :
    Near C p (C.shift V i z) := by
  constructor
  · intro k
    unfold Card.shift
    split
    · simpa using (h.sh k).add (hz.div (C.shq (lft i)) (P.arr.charge _))
    · rw [add_zero]; exact h.sh k
  · intro k
    simp [Card.shift,lft,h.fixed]

/-- Monadic velocities varying holomorphically. -/
structure Route (C : Card P) (p : Post P) (V : K → P.i → K) : Prop where
  near (x) : x ∈ U → Near C p (V x)
  hol (i) : Hol (fun x => V x i) U

namespace Route

variable {V : K → P.i → K} (h : Route C p V)

lemma shift (h : Route C p V) (i) {z} (hz : Hol z U) (hs : ∀ x ∈ U, Shadows (z x) 0) :
    Route C p (fun x => C.shift (V x) i (z x)) := by
  refine ⟨fun x hx => (h.near x hx).shift _ (hs x hx), fun k => ?_⟩
  simp only [Card.shift, div_eq_mul_inv]
  apply (h.hol k).add
  split
  · exact hz.mul (Hol.const _)
  · exact Hol.const _

include h

lemma imp : Hol (fun x => C.impulse (V x)) U :=
  Hol.sum fun i _ => (Hol.const _).mul (h.hol i)

lemma vel (i) : Hol (fun x => p.vel (C.y i) (V x i)) U :=
  (h.hol _).add (Hol.const _)

lemma energy : Hol (fun x => C.energy p (V x)) U := by
  simp only [Card.energy, Spot.ham, div_eq_mul_inv]
  exact Hol.sum fun i _ => (Hol.const _).mul ((((h.vel i).pow _).add (Hol.const _)).mul (.const _))

/-- Restore any two principal legs. First restore the impulse
constraint by moving the first leg alone; then move the two legs
together conserving impulse. Since the velocities differ, energy
changes to first order on the latter line; there is a simple root,
given by a quadratic. -/
lemma mend [ArcTheory] [ElemTheory] {i j : Fin 5} (hne : i ≠ j) :
    ∃ W, Route C p W ∧
      (∀ x k, k ≠ lft i → k ≠ lft j → W x k = V x k) ∧
      (∀ x ∈ U, Collision C p (W x)) ∧
      ∀ x ∈ U, Collision C p (V x) → W x = V x := by
  let V' x := C.shift (V x) i (-C.impulse (V x))
  have g : Route C p V' :=
    h.shift _ h.imp.neg (fun x hx => by simpa using (h.near x hx).impulse.neg)
  let u := @lft P.N i
  let v := @lft P.N j
  have hvu : v ≠ u := Sum.inl_injective.ne (Ne.symm hne)
  let w x k := p.vel (C.y k) (V' x k)
  have sh x (hx : x ∈ U) k : Shadows (w x k) (P.vel k) :=
    p.svel (C.shy _) ((g.near x hx).sh _)
  have qt k := ((Shadows.ofNat 2).mul (C.shq k)).inv
    (mul_ne_zero (by norm_num) (P.arr.charge k))
  obtain ⟨z,hz,hzz⟩ := quad ((qt u).add (qt v)) ((g.vel u).sub (g.vel v)) g.energy
    (fun x hx => (sh x hx u).sub (sh x hx v))
    (fun x hx => (g.near x hx).energy)
    (sub_ne_zero.mpr ((P.arr.vel P.hit).ne hne))
  let W x := C.shift (C.shift (V' x) i (z x)) j (-z x)
  have hW : Route C p W :=
    (g.shift _ hz (fun x hx => (hzz x hx).1)).shift _ hz.neg
      (fun x hx => by simpa using (hzz x hx).1.neg)
  refine ⟨W,hW,?_,?_,?_⟩
  · intro x k hi hj
    simp [W,V',Card.shift,hi,hj]
  · intro x hx
    refine ⟨hW.near x hx, ?_, ?_⟩
    · simp [W,V',C.impulse_shift]
    · have h1 := C.energy_shift p (V' x) i (z x)
      have h2 := C.energy_shift p (C.shift (V' x) i (z x)) j (-z x)
      rw [show C.shift (V' x) i (z x) (lft j) = V' x (lft j)
            by rw [Card.shift, ite_eq_right hvu, add_zero]] at h2
      have h3 := (hzz x hx).2.1
      unfold W
      unfold u v at h3
      linear_combination h1 + h2 + h3
  · intro x hx hg
    have e : V' x = V x := by funext k; simp [V', Card.shift, hg.imp]
    have hz := (hzz x hx).2.2 (by rw [e]; exact hg.eng)
    funext k
    simp [W,hz,e,Card.shift]

end Route

lemma Near.mend [ArcTheory] [ElemTheory] {V} (h : Near C p V)
    {i j : Fin 5} (hne : i ≠ j) :
    ∃ W, Collision C p W ∧ ∀ k, k ≠ lft i → k ≠ lft j → W k = V k := by
  have r : Route C p (fun _ => V) := ⟨fun _ _ => h, fun _ => Hol.const _⟩
  obtain ⟨_,_,agree,col,-⟩ := r.mend hne
  exact ⟨_, col 0 mem_disc_self, agree 0⟩

lemma Near.set {V} (h : Near C p V) {i v} (hv : Shadows v (P.e.V (lft i))) :
    Near C p (Function.update V (lft i) v) := by
  constructor
  · intro k
    by_cases e : k = lft i
    · subst k; rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne e]; exact h.sh k
  · intro j
    simp [lft, h.fixed]

lemma Near.move {V} (h : Near C p V) (i) :
    Route C p (fun x => Function.update V (lft i) (V (lft i) + x)) := by
  constructor
  · intro x hx
    refine h.set ?_
    simpa using (h.sh (lft i)).add (follow Shadows.zero le_rfl hx)
  · intro k
    by_cases e : k = lft i
    · subst k; simp only [Function.update_self]; exact (Hol.const _).add Hol.id
    · simp only [Function.update_of_ne e]; exact Hol.const _

end

/-!
# Multiplier: Collision multipliers

ADS, "Recovering the test from the measurements", separating
variables and integrating the velocity constraints. See
`Card.full`.
-/

section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] [Stencil]
variable {T : Subject} {P : Patch T} {C : Card P} {p : Post P}

abbrev Subject.rate (T : Subject) := T.s.ny 0.02 - T.w

/-- Congruence at the working accuracy. -/
def Mod (T : Subject) (x y : KC) := Price T.rate (x - y)

namespace Mod
variable {x y u v : KC}

lemma price (h : Mod T x y) : Price T.rate (x-y) := h

lemma refl : Mod T x x := by rw [Mod, sub_self]; exact .zero
lemma symm (h : Mod T x y) : Mod T y x := h.price.sub_symm
lemma trans (h : Mod T x y) (g : Mod T y u) : Mod T x u := h.price.sub_trans g

lemma fold (h : Mod T x y) (he : u-v = x-y) : Mod T u v := by
  rw [Mod, he]
  exact h

lemma add (h : Mod T x y) (g : Mod T u v) : Mod T (x+u) (y+v) := by
  rw [Mod, add_sub_add_comm]
  exact h.price.add g

lemma sub (h : Mod T x y) (g : Mod T u v) : Mod T (x-u) (y-v) := by
  rw [Mod, sub_sub_sub_comm]
  exact h.price.sub g

lemma smul (h : Mod T x y) {a : K} (ha : Price 0 a) : Mod T (a • x) (a • y) := by
  rw [Mod, ← smul_sub]
  exact (ha.smul h.price).mono (zero_add _).ge

lemma cancel {a : K} (ha : Low 0 a) (h : Mod T (a • x) (a • y)) : Mod T x y := by
  have hi := ha.inv
  rw [neg_zero] at hi
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne_zero, one_smul] using h.smul hi

lemma zero : Mod T x 0 ↔ Price T.rate x := by rw [Mod, sub_zero]

lemma sum {ι : Type} {s : Finset ι} {f g : ι → KC}
    (h : ∀ i ∈ s, Mod T (f i) (g i)) :
    Mod T (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Mod, ← Finset.sum_sub_distrib]
  exact Price.sum h

end Mod

/-- Lagrange multipliers in velocity for the two conservation
constraints. -/
structure Fit where
  a : KC
  b : KC

def Fit.pay (m : Fit) (p : Spot T) (y v : K) : KC :=
  v • m.a + p.ham y v • m.b

/-- Velocity slice of the ray function after subtracting a
momentum term. -/
def Spot.less (p : Spot T) (m : Fit) (y v) :=
  p.read y v - m.pay p y v

lemma Collision.pay {V} (h : Collision C p V) (m : Fit) :
    ∑ i, C.q i • m.pay p.toSpot (C.y i) (V i) = 0 := by
  simp only [Fit.pay, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    show ∑ i, C.q i * V i = 0 from h.imp,
    show ∑ i, C.q i * p.ham (C.y i) (V i) = 0 from h.eng, zero_smul, add_zero]

/-- Remainder after also subtracting the action nuisance. -/
def Card.rem (C : Card P) (p : Post P) (m : Fit) (i : P.i) (v : K) :=
  p.less m (C.y i) v - C.tax i (p.act (C.y i) v)

lemma Collision.due {V} (h : Collision C p V) (m : Fit) :
    Price (T.s.ny 0.02)
      ((∑ i, C.q i • C.rem p m i (V i)) + C.anchor) := by
  simp only [Card.rem, Spot.less, smul_sub, Finset.sum_sub_distrib, h.pay, sub_zero]
  simpa only [smul_sub, Finset.sum_sub_distrib] using h.tab

namespace Spot
variable (p : Spot T)

lemma uact (y) (w) : UniformZ w (p.act y) := by
  unfold act; simp only [div_eq_mul_inv]
  exact ((UniformZ.id.pow _).add' (.const _)).mul' (.const _)

lemma uham (y) : UniformZ T.w (p.ham y) := by
  unfold ham; simp only [div_eq_mul_inv]
  exact (((UniformZ.id.add' (.const _)).pow _).add' (.const _)).mul' (.const _)

lemma upay (m : Fit) (y) : UniformZ T.w (m.pay p y) :=
  (UniformZ.id.smul (.const _)).add' ((p.uham _).smul (.const _))

lemma uless (m : Fit) (y) : UniformZ T.w (p.less m y) := by
  refine (T.ray.uniform.comp ((UniformZ.const _).pair
    ((UniformZ.const _).pair UniformZ.id)) ?_).sub' (p.upay m y)
  intro v v' h
  simp only [mem_disc, Prod.mk_sub_mk, sub_self]
  exact High.zero.pair (High.zero.pair (mem_disc.mp h))

end Spot

namespace Card
variable (C : Card P) (p : Post P)

lemma rem_lifts (m i) :
    LiftsOn (C.rem p m i) {v | Shadows v (P.e.V i)} := by
  refine ((p.uless m (C.y i)).lifts.mono (Set.subset_univ _)).sub ?_
  cases i with
  | inr => exact LiftsOn.const 0
  | inl i =>
    exact (C.lifts i).comp ((p.uact _ 0).lifts.mono (Set.subset_univ _))
      (fun _ hv => p.sact (C.shy _) hv)

lemma rem_hol [ArcTheory] (m) {i v} (hv : Shadows v (P.e.V i)) :
    Hol (C.rem p m i) (disc T.w v) := by
  refine ((p.uless m (C.y i)).hol _).sub ?_
  cases i with
  | inr => exact Hol.const 0
  | inl i =>
    exact (C.hol (p.sact (C.shy _) hv)).comp ((p.uact _ T.w).hol _)
      (mapDisc ((p.uact _ 0).hol _) (fun _ h => p.sact (C.shy _) (follow hv le_rfl h)) T.wp)

lemma rem_at [ArcTheory] (m) {i v} (hv : Shadows v (P.e.V i)) :
    HolAt (C.rem p m i) v :=
  ⟨_, C.rem_hol p m hv⟩

end Card

lemma Spot.pay' (p : Spot T) (m : Fit) (y v) :
    HasDifZ (m.pay p y) v 1 (m.a + p.vel y v • m.b) := by
  have h : HasDifZ (p.ham y) v 1 (p.vel y v) := by
    unfold ham vel
    simp only [div_eq_mul_inv, sq]
    have g := (HasDifZ.id (x := v) (v := 1)).add (.const (p.D*y))
    convert! ((g.mul g).add (.const (p.E*(y*y)))).mul (.const (2⁻¹ : K)) using 1
    ring
  simpa using! (HasDifZ.id.smul (.const m.a)).add (h.smul (.const m.b))

namespace Card
variable (C : Card P) (p : Post P)

def slope (m i v) := difZ (C.rem p m i) v 1

lemma change [ArcTheory] (m) {i v} (hv : Shadows v (P.e.V i)) :
    C.slope p m i v =
      C.slope p ⟨0,0⟩ i v - (m.a + p.vel (C.y i) v • m.b) := by
  have e : C.rem p m i = (fun v => C.rem p ⟨0,0⟩ i v - m.pay p.toSpot (C.y i) v) := by
    funext v
    simp only [rem, Spot.less, Fit.pay, smul_zero, add_zero, sub_zero]
    abel
  rw [slope, e]
  exact (((C.rem_at p _ hv).hasDifZ _).sub (p.pay' m _ v)).difZ

def gap (i) := p.vel (C.y (lft i)) (C.rest p (lft i))
def base (i) := C.slope p ⟨0,0⟩ (lft i) (C.rest p (lft i))

def fit : Fit :=
  let b := (C.gap p 4 - C.gap p 3)⁻¹ • (C.base p 4 - C.base p 3)
  ⟨C.base p 3 - C.gap p 3 • b,b⟩

lemma sharp [ArcTheory] {j} (h : j = 3 ∨ j = 4) :
    C.slope p (C.fit p) (lft j) (C.rest p (lft j)) = 0 := by
  rw [C.change p _ ((C.rest_near p).sh _), sub_eq_zero]
  let b := (C.fit p).b
  change C.base p j = C.base p 3 - C.gap p 3 • b + C.gap p j • b
  rcases h with rfl|rfl
  · rw [sub_add_cancel]
  have s i : Shadows (C.gap p i) (P.vel (lft i)) :=
    p.svel (C.shy _) ((C.rest_near p).sh _)
  have hn := ((s 4).sub (s 3)).ne_zero (sub_ne_zero.mpr ((P.arr.vel P.hit).ne (by decide)))
  have : (C.gap p 4 - C.gap p 3) • b = C.base p 4 - C.base p 3 := by
    dsimp only [b,fit]
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  rw [sub_smul] at this
  rw [sub_add, ← neg_sub (C.gap p 4 • b), this]
  abel

end Card

variable [ArcTheory]

abbrev speed (V : K → P.i → K) (i : P.i) := difZ (fun x => V x i) 0 1

lemma Route.measure {V} (r : Route C p V) (m)
    (h : ∀ x ∈ U, Collision C p (V x)) :
    Price T.rate (∑ i, C.q i • speed V i • C.slope p m i (V 0 i)) := by
  let f x := (∑ i, C.q i • C.rem p m i (V x i)) + C.anchor
  have sh i := (r.near 0 mem_disc_self).sh i
  have sub : disc T.w (0 : K) ⊆ U :=
    fun _ hx => mem_disc.mpr ((mem_disc.mp hx).mono T.wp)
  have hol : Hol f (disc T.w 0) :=
    (Hol.sum fun i _ => (Hol.const _).smul
      ((C.rem_hol p m (sh i)).comp ((r.hol i).mono sub)
       (mapDisc (r.hol i) (fun x hx => (r.near x hx).sh i) T.wp))).add (Hol.const _)
  have g i : HasDifZ (fun x => C.rem p m i (V x i)) 0 1
      (speed V i • C.slope p m i (V 0 i)) := by
    have d : HolAt (fun x => V x i) 0 := ⟨_, r.hol _⟩
    have a := C.rem_at p m (sh i)
    rw [Card.slope, ← a.difZ_eq_smul]
    exact (d.hasDifZ _).comp a
  have d : difZ f 0 1 = _ :=
    ((HasDifZ.sum fun i _ => (g i).const_smul (C.q i)).add (.const C.anchor)).difZ
  have pr := hol.price_difZ_disc (fun x hx => (h x (sub hx)).due m)
    mem_disc_self Price.one
  rw [d,add_zero,add_zero] at pr
  exact pr

/-- The first three legs. -/
def Key (i : Fin 5) := i = 0 ∨ i = 1 ∨ i = 2

variable [ElemTheory]

lemma Collision.level {V} (h : Collision C p V)
    (hr : ∀ j : Fin 5, j = 3 ∨ j = 4 → V (lft j) = C.rest p (lft j))
    {i} (hi : Key i) :
    Price T.rate (C.slope p (C.fit p) (lft i) (V (lft i))) := by
  obtain ⟨W,r,agree,col,stay⟩ := (h.move i).mend (by decide : (3:Fin 5) ≠ 4)
  have w0 : W 0 = V := by
    have s := stay 0 mem_disc_self
    simp only [add_zero, Function.update_eq_self] at s
    exact s h
  have m := r.measure (C.fit p) col
  simp only [w0] at m
  rw [Finset.sum_eq_single_of_mem (lft i) (Finset.mem_univ _)] at m
  · have si : speed W (lft i) = 1 := by
      have e : (fun x => W x (lft i)) = fun x => V (lft i) + x := by
        funext x
        rw [agree, Function.update_self] <;>
          apply Sum.inl_injective.ne <;> rcases hi with rfl|rfl|rfl <;> decide
      rw [speed,e, ((HasDifZ.const _).add .id).difZ, zero_add]
    rw [si,one_smul] at m
    refine Mod.zero.mp (Mod.cancel (C.unit (lft i)).low ?_)
    rw [smul_zero]
    exact Mod.zero.mpr m
  · intro k _ hki
    by_cases hk : k = lft 3 ∨ k = lft 4
    · obtain ⟨j,hj,rfl⟩ : ∃ j, (j = 3 ∨ j = 4) ∧ k = lft j :=
        hk.elim (fun e => ⟨_, .inl rfl,e⟩) (fun e => ⟨_, .inr rfl,e⟩)
      rw [hr _ hj,C.sharp _ hj,smul_zero,smul_zero]
    · have e : (fun x => W x k) = fun _ => V k := by
        have hk' := not_or.mp hk
        funext x
        rw [agree x _ hk'.1 hk'.2, Function.update_of_ne hki]
      rw [speed,e, (HasDifZ.const _).difZ, zero_smul, smul_zero]

lemma Card.pick (C : Card P) (p : Post P)
    {i} (hi : Key i) {v} (hv : Shadows v (P.e.V (lft i))) :
    ∃ V, Collision C p V ∧ V (lft i) = v ∧
      ∀ j : Fin 5, j = 3 ∨ j = 4 → V (lft j) = C.rest p (lft j) := by
  obtain ⟨j,k,hjk,hij,hik,hj,hk⟩ :
      ∃ j k, j ≠ k ∧ i ≠ j ∧ i ≠ k ∧ Key j ∧ Key k := by
    unfold Key
    rcases hi with rfl|rfl|rfl
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  obtain ⟨V,col,g⟩ := ((C.rest_near p).set hv).mend hjk
  refine ⟨V,col,?_, fun l hl => ?_⟩
  · rw [g _ (Sum.inl_injective.ne hij) (Sum.inl_injective.ne hik), Function.update_self]
  · have hne {i} (h : Key i) : (lft l : P.i) ≠ lft i :=
      Sum.inl_injective.ne (by rcases h with rfl|rfl|rfl <;> rcases hl with rfl|rfl <;> decide)
    rw [g _ (hne hj) (hne hk), Function.update_of_ne (hne hi)]

namespace Card
variable (C : Card P) (p : Post P)

def constant (i) := C.rem p (C.fit p) i (C.rest p i)

/-- Integrated multiplier constraint. The last term can depend
on position, but is independent of velocity; the action nuisance
is independent of position. -/
lemma full [IntegrationTheory] {i} (hi : Key i)
    {v} (hv : Shadows v (P.e.V (lft i))) :
    Mod T
      (p.less (C.fit p) (C.y (lft i)) v)
      (C.fee i (p.act (C.y (lft i)) v) + C.constant p (lft i)) := by
  let f := C.rem p (C.fit p) (lft i)
  let a := C.rest p (lft i)
  have ha := (C.rest_near p).sh (lft i)
  have hs {x} (hx : x ∈ Set.uIcc a v) : Shadows x (P.e.V (lft i)) := by
    rcases Set.mem_uIcc.mp hx with ⟨u,v⟩|⟨u,v⟩
    · exact ha.squeeze hv u v
    · exact hv.squeeze ha u v
  rw [Mod, ← sub_sub]
  change Price T.rate (f v - f a)
  refine chord ((C.rem_lifts p _ _).mono (fun _ hx => hs hx))
    (fun x hx => (C.rem_at p _ (hs hx)).hasDifZ _) ?_ (hv.price.sub ha.price)
  intro x hx
  obtain ⟨V,h,e,g⟩ := C.pick p hi (hs hx)
  have hp := h.level g hi
  rw [e] at hp
  exact hp

end Card

end

/-!
# Pitch: Polynomial tests from varying pitch

Use a family of cards in the patch obtained by varying one
pitch. The lemmas on affine functions will be used in recovering
momentum terms.
-/

section

open ZoomCalc

variable [Zoom]

/-- A strict infinitesimal which is a valuation unit. -/
def dot := K.logSize⁻¹

lemma dot_pos : 0 < dot := inv_pos.mpr K.logSize_pos

lemma dot_sh : Shadows dot 0 := by
  refine shadows_zero_iff.mpr fun ε h => ?_
  rw [abs_of_pos dot_pos, dot]
  have e := K.real_lt_logSize ε⁻¹
  rw [map_inv₀] at e
  exact (inv_lt_comm₀ K.logSize_pos ((Shadows.real _).pos h)).mpr e

lemma dot_unit : ExactPrice 0 dot := by simpa using! ExactPrice.logSize.inv

variable {E : Type}

def Poly [AddCommGroup E] [Module K E] (f : K → E) :=
  ∃ d, LowDegree d f

namespace Poly
variable [AddCommGroup E] [Module K E] {f g : K → E} {u v : K → K}

lemma extend [Prices E] [PriceGroup E] [PriceSMul K E] {w} (hf : Poly f)
    (r) (h : ∀ y : K, Shadows y r → Price w (f y)) :
    ∀ x, Price 0 x → Price w (f x) := by
  obtain ⟨d,hf⟩ := hf
  let t i := K.real r + dot * LowDegree.mesh d i
  have s i : Shadows (t i) r := by
    simpa using! (Shadows.real r).add (dot_sh.mul (Shadows.natCast i.val))
  refine hf.price_grid (v := t) ⟨fun i => (s i).price, ?_⟩ (fun i => h _ (s i))
  intro i j hij
  unfold t
  rw [add_sub_add_left_eq_sub, ← mul_sub]
  simpa only [add_zero] using dot_unit.low.mul (LowDegree.roomy_mesh.gap hij)

lemma id : Poly (fun x => x) := ⟨_, .X⟩

lemma const (a : E) : Poly (fun _ => a) := ⟨0, .const _⟩

lemma add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  exact ⟨_, (hf.mono (le_max_left ..)).add (hg.mono (le_max_right ..))⟩

lemma neg : Poly f → Poly (fun x => - f x)
  | ⟨_, hf⟩ => ⟨_, hf.neg⟩

lemma sub (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma comp : Poly f → Poly u → Poly (fun x => f (u x))
  | ⟨_, hf⟩, ⟨_, hu⟩ => ⟨_, hf.comp hu⟩

lemma smul : Poly u → Poly f → Poly (fun x => u x • f x)
  | ⟨_, hu⟩, ⟨_, hf⟩ => ⟨_, hu.smul hf⟩

lemma mul : Poly u → Poly v → Poly (fun x => u x * v x) := smul

lemma div (hu : Poly u) (a : K) : Poly (fun x => u x / a) := by
  simp only [div_eq_mul_inv]; exact hu.mul (.const _)

lemma pow : Poly u → ∀ n : ℕ, Poly (fun x => u x ^ n)
  | ⟨_, hu⟩, n => ⟨_, hu.pow n⟩

lemma sum {ι : Type} {s : Finset ι} {f : K → ι → E}
    (h : ∀ i ∈ s, Poly (fun x => f x i)) : Poly (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : E)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Poly

variable [Request] [Design] [Forecast] [Stencil]
variable {T : Subject} {P : Patch T} {C : Card P} {p : Post P}

lemma extend {f g : K → KC} (hf : Poly f) (hg : Poly g)
    (r) (h : ∀ y : K, Shadows y r → Mod T (f y) (g y)) :
    ∀ y, Price 0 y → Mod T (f y) (g y) :=
  (hf.sub hg).extend r h

lemma Mod.affine {a b c d : KC} {x y : K}
    (hx : Price 0 x) (h : Low 0 (y-x))
    (h₁ : Mod T (a + x • b) (c + x • d))
    (h₂ : Mod T (a + y • b) (c + y • d)) :
    Mod T a c ∧ Mod T b d := by
  have g : Mod T b d := Mod.cancel h ((h₂.sub h₁).fold (by simp only [sub_smul]; abel))
  exact ⟨(h₁.sub (g.smul hx)).fold (by abel), g⟩

namespace Card
variable (C : Card P)

lemma pitch {i j} (h : i ≠ j) : Low 0 (C.y i - C.y j) :=
  ((C.shy _).sub (C.shy _)).low (sub_ne_zero.mpr (P.arr.pitch.ne h))

lemma gap01 : Low 0 (C.y (lft 1) - C.y (lft 0)) :=
  C.pitch (Sum.inl_injective.ne (by decide))

end Card

section

omit [Request] [Design] [Forecast] [Zoom] [Stencil]

private lemma diff {N : ℕ} [AddCommGroup E] {f g : Quire N → E}
    (h : ∀ i, i ≠ lft 0 → i ≠ lft 1 → i ≠ lft 2 → f i = g i) :
    (∑ i, f i) - ∑ i, g i =
      (f (lft 0) - g (lft 0)) + (f (lft 1) - g (lft 1)) + (f (lft 2) - g (lft 2)) := by
  have t (i) := h (.inr i) (by simp [lft]) (by simp [lft]) (by simp [lft])
  have h3 := h (.inl 3) (by simp [lft]) (by simp [lft]) (by simp [lft])
  have h4 := h (.inl 4) (by simp [lft]) (by simp [lft]) (by simp [lft])
  simp only [Fintype.sum_sum_type, Fin.sum_univ_five, h3,h4,t,lft]
  abel

end

namespace Card
variable (C : Card P)

/-- Vary pitch two on the monad, restoring balance. -/
lemma slide {y} (hy : Shadows y (P.w (lft 2)).y) :
    ∃ D : Card P, D.y (lft 0) = C.y (lft 0) ∧ D.y (lft 1) = C.y (lft 1) ∧
      D.y (lft 2) = y ∧ D.q (lft 2) = C.q (lft 2) ∧
      ∀ i, i ≠ lft 0 → i ≠ lft 1 → i ≠ lft 2 → D.v i = C.v i := by
  let z := C.q (lft 2) * (y - C.y (lft 2)) / (C.y (lft 1) - C.y (lft 0))
  have sz : Shadows z 0 := by
    simpa using! ((C.shq (lft 2)).mul (hy.sub (C.shy (lft 2)))).div
      ((C.shy (lft 1)).sub (C.shy (lft 0)))
      (sub_ne_zero.mpr (P.arr.pitch.ne (Sum.inl_injective.ne (by decide))))
  let q i := if i = lft 0 then C.q i + z else if i = lft 1 then C.q i - z else C.q i
  let t i := if i = lft 2 then y else C.y i
  let v : Shape K P.N := fun i => ((q i, t i, (C.v i).spin), (C.v i).I)
  have agree i (a : i ≠ lft 0) (b : i ≠ lft 1) (c : i ≠ lft 2) : v i = C.v i := by
    simp only [v,q,t,ite_eq_right a,ite_eq_right b,ite_eq_right c]
  refine ⟨⟨v,⟨C.bal.spin,?_,?_⟩,?_,?_⟩,rfl,rfl,rfl,rfl,agree⟩
  · rw [← C.bal.charge, ← sub_eq_zero, diff]
    · change ((C.q (lft 0) + z - C.q _) + (C.q (lft 1) - z - C.q _)) +
        (C.q (lft 2) - C.q _) = 0
      abel
    · intro i a b c; rw [agree i a b c]
  · rw [← C.bal.pitch, ← sub_eq_zero, diff]
    · change ((C.q (lft 0) + z) * C.y (lft 0) - C.q _ * C.y _) +
        ((C.q (lft 1) - z) * C.y (lft 1) - C.q _ * C.y _) +
        (C.q (lft 2) * y - C.q _ * C.y _) = 0
      have he : z * (C.y (lft 1) - C.y (lft 0)) = _ := div_mul_cancel₀ _ C.gap01.ne_zero
      linear_combination -he
    · intro i a b c; rw [agree i a b c]
  · refine .pi fun i => ?_
    have sy : Shadows (t i) (P.w i).y := by
      unfold t; split
      · subst i; exact hy
      · exact C.shy _
    have sq : Shadows (q i) (P.w i).q := by
      unfold q; split_ifs
      · simpa using (C.shq i).add sz
      · simpa using (C.shq i).sub sz
      · exact C.shq _
    have s := C.sh.apply i
    exact (sq.pair (sy.pair s.fst.snd.snd)).pair s.snd
  · intro i; rw [agree,C.tail] <;> simp [lft]

/-- If a polynomial matches an affine function at the three key
pitches on each card, it matches everywhere (unit range), on
each card. -/
lemma spread {f : K → KC} (hf : Poly f)
    (a b : Card P → KC)
    (h : ∀ (D : Card P) i, Key i →
      Mod T (f (D.y (lft i))) (a D + D.y (lft i) • b D)) :
    ∀ y, Price 0 y → Mod T (f y) (a C + y • b C) := by
  refine extend hf ((Poly.const _).add (Poly.id.smul (.const _)))
    (P.w (lft 2)).y ?_
  intro y hy
  obtain ⟨D,e0,e1,e2,-⟩ := C.slide hy
  have g i hi (he : D.y (lft i) = C.y (lft i)) := by
    have m := h D i hi
    rw [he] at m
    exact m.symm.trans (h C i hi)
  obtain ⟨ha,hb⟩ := Mod.affine (C.shy _).price C.gap01
    (g _ (.inl rfl) e0) (g _ (.inr (.inl rfl)) e1)
  have m := h D 2 (.inr (.inr rfl))
  rw [e2] at m
  exact m.trans (ha.add (hb.smul hy.price))

lemma spreadConst {f : K → KC} (hf : Poly f)
    (a : Card P → KC)
    (h : ∀ (D : Card P) i, Key i → Mod T (f (D.y (lft i))) (a D)) :
    ∀ y, Price 0 y → Mod T (f y) (a C) := by
  simpa using C.spread hf a (fun _ => 0) (fun D i hi => by simpa using h D i hi)

private lemma vanishing {f : K → KC} (hf : Poly f)
    (h : ∀ D : Card P, Mod T (∑ i, D.q i • f (D.y i)) 0)
    (h0 : f (C.y (lft 0)) = 0) (h1 : f (C.y (lft 1)) = 0) :
    ∀ y, Price 0 y → Mod T (f y) 0 := by
  have g : ∀ y, Price 0 y → Mod T (f y) (f (C.y (lft 2))) := by
    refine extend hf (.const _) (P.w (lft 2)).y ?_
    intro y hy
    obtain ⟨D,e0,e1,e2,eq,s⟩ := C.slide hy
    refine Mod.cancel (C.unit (lft 2)).low (((h D).trans (h C).symm).fold ?_)
    rw [diff]
    · simp [e0,e1,e2,eq,h0,h1]
    · intro i a b c; unfold q Card.y; rw [s i a b c]
  have m := g _ (C.shy (lft 0)).price
  rw [h0] at m
  exact fun y hy => (g y hy).trans m.symm

end Card

/-- The sum constraint forces an affine polynomial. -/
lemma affine {f : K → KC} (hf : Poly f)
    (h : ∀ D : Card P, Mod T (∑ i, D.q i • f (D.y i)) 0)
    {y} (hy : Price 0 y) :
    Mod T (f y) (f 0 + y • (f 1 - f 0)) := by
  let x := P.root.y (lft 0)
  let z := P.root.y (lft 1)
  let b := (z-x)⁻¹ • (f z - f x)
  let a := f x - x • b
  have g : ∀ y, Price 0 y → Mod T (f y - (a + y • b)) 0 := by
    refine P.root.vanishing (hf.sub ((Poly.const _).add (Poly.id.smul (.const _)))) ?_ ?_ ?_
    · intro D
      simp only [smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_smul,
        show ∑ i, D.q i = 0 from D.bal.charge,
        show ∑ i, D.q i * D.y i = 0 from D.bal.pitch,
        zero_smul,add_zero,sub_zero]
      exact h D
    · rw [show a = _ from rfl, sub_add_cancel, sub_self]
    · have hb : (z-x) • b = f z - f x :=
        smul_inv_smul₀ P.root.gap01.ne_zero _
      change f z - ((f x - x • b) + z • b) = 0
      rw [sub_add_eq_add_sub, sub_eq_zero]
      rw [sub_smul] at hb
      rw [add_sub_assoc,hb]
      abel
  refine ((g _ hy).sub ((g _ Price.zero).add
    (((g _ Price.one).sub (g _ Price.zero)).smul hy))).fold ?_
  module

end

/-!
# Parity: Velocity parity and action polynomials on a patch

ADS "Recovering the test from the measurements", F.E5.

The velocity polynomials at two positions, compared at the same
action on a monad, are compared on a hyperbola. We propagate
estimates across this algebraic curve by parametrizing it with one
multiplicative variable and using polynomial extrapolation.
In particular this propagates to the opposite sheet, which implies
evenness.
-/

section

open ZoomCalc

variable [Zoom]

/-- Clear possible poles in a Laurent expression. -/
private lemma clearPole {n : ℕ} {f : K → KC} (hf : LowDegree n f)
    {g} (hg : Poly g) :
    ∃ F, Poly F ∧ ∀ x : K, x ≠ 0 → F x = x ^ n • f (g x / x) := by
  refine LowDegree.induction hf ?_ ?_
  · intro i hi a
    refine ⟨_, ((Poly.id.pow (n-i)).mul (hg.pow i)).smul (.const a), fun x hx => ?_⟩
    dsimp only
    rw [smul_smul,pow_sub₀ _ hx hi, div_pow]
    congr 1
    ring
  · rintro f g _ _ ⟨F,hF,hf⟩ ⟨G,hG,hg⟩
    exact ⟨_, hF.add hG, fun x hx => by rw [hf x hx, hg x hx, smul_add]⟩

variable [Request] [Design] [Forecast] [Stencil]
variable {T : Subject} {P : Patch T} {C : Card P} {p : Post P}

lemma laurent {f g : K → KC} (hf : Poly f) (hg : Poly g)
    {a b : K → K} (ha : Poly a) (hb : Poly b)
    {r : ℝ} (hr : r ≠ 0)
    (h : ∀ q, Shadows q r → Mod T (f (a q / q)) (g (b q / q))) :
    ∀ q, ExactPrice 0 q → Mod T (f (a q / q)) (g (b q / q)) := by
  obtain ⟨m,hf⟩ := hf
  obtain ⟨n,hg⟩ := hg
  obtain ⟨F,hF,eF⟩ := clearPole (hf.mono (le_max_left m n)) ha
  obtain ⟨G,hG,eG⟩ := clearPole (hg.mono (le_max_right m n)) hb
  have s y (hy : Shadows y r) : Mod T (F y) (G y) := by
    rw [eF y (hy.ne_zero hr), eG y (hy.ne_zero hr)]
    exact (h y hy).smul (by simpa using hy.price.pow _)
  intro q hq
  have v := extend hF hG _ s q hq.price
  rw [eF q hq.low.ne_zero, eG q hq.low.ne_zero] at v
  exact Mod.cancel (by simpa using hq.low.pow _) v

/-- If two polynomials agree for v,w near the target velocity
with v²-w² equal to an infinitesimal valuation unit, we can switch
sheets. -/
lemma switch {Δ : K} (hs : Shadows Δ 0) (hl : Low 0 Δ) {r : ℝ} (hr : r ≠ 0)
    {f g : K → KC} (hf : Poly f) (hg : Poly g)
    (h : ∀ v w, Shadows v r → Shadows w r → v^2 - w^2 = Δ → Mod T (f v) (g w)) :
    ∀ v, Price 0 v → Mod T (f v) (f (-v)) := by
  let a q := (q ^ 2 + Δ)/2
  let b q := (q ^ 2 - Δ)/2
  have hn : 2*r ≠ 0 := mul_ne_zero (by norm_num) hr
  have e : ∀ q, ExactPrice 0 q → Mod T (f (a q / q)) (g (b q / q)) := by
    refine laurent hf hg (((Poly.id.pow _).add (.const _)).div _)
      (((Poly.id.pow _).sub (.const _)).div _) hn ?_
    intro q hq
    refine h _ _ ?_ ?_ ?_
    · convert! (((hq.pow 2).add hs).div (.ofNat 2) (by norm_num)).div hq hn using 1
      field_simp
      ring
    · convert! (((hq.pow 2).sub hs).div (.ofNat 2) (by norm_num)).div hq hn using 1
      field_simp
      ring
    · field_simp [hq.ne_zero hn]
      ring
  refine extend hf (hf.comp Poly.id.neg) r ?_
  intro v hv
  obtain ⟨w,hw,he⟩ : ∃ w, Shadows w r ∧ w ^ 2 = v ^ 2 - Δ :=
    ⟨_,root_spec (by simpa using (hv.pow 2).sub hs) hr⟩
  have u : v ^ 2 - w ^ 2 = Δ := by rw [he,sub_sub_cancel]
  refine (h v w hv hw u).trans (Mod.symm ?_)
  have vwn := (hv.add hw).ne_zero (by rwa [← two_mul])
  have low : Low 0 (w-v) := by
    rw [show w-v = (-Δ)/(v+w) by rw [eq_div_iff vwn]; linear_combination -u]
    simpa using hl.neg.div (hv.add hw).price vwn
  have h₀ := e (w-v) ⟨(hw.sub hv).price, low⟩
  have A : a (w-v)/(w-v) = -v := by
    rw [div_eq_iff low.ne_zero]
    unfold a
    linear_combination -u/2
  have B : b (w-v)/(w-v) = w := by
    rw [div_eq_iff low.ne_zero]
    unfold b
    linear_combination u/2
  rwa [A,B] at h₀

lemma Post.jog (p : Post P) (y : K) :
    ∃ u : Post P, Low 0 (u.off y - p.off y) := by
  let u : Post P := { p with X := p.X + dot, sx := by simpa using p.sx.add dot_sh }
  let v : Post P := { p with X := p.X - dot, sx := by simpa using p.sx.sub dot_sh }
  by_contra! h
  have hi (u : Post P) : High 0 (u.off y - p.off y) := not_not.mp (h u)
  have g : High 0 (2 * dot ^ 2) := by
    convert (hi u).add (hi v) using 1
    dsimp [u,v,Spot.off,Spot.d]
    ring
  have : Low 0 (2 * dot ^ 2) := by
    simpa using ((Shadows.ofNat 2).low (by norm_num)).mul (dot_unit.low.pow 2)
  exact this g

abbrev Subject.deg (T : Subject) := T.ray.poly.choose

theorem Subject.perch (T : Subject) : Perch T.deg T.R := T.ray.poly.choose_spec

namespace Spot
variable (p : Spot T)

lemma readV (y) : Poly (p.read y) := ⟨_, T.perch.velocity ..⟩

lemma readY (v) : Poly (fun y => p.read y v) := ⟨_, T.perch.pitch ..⟩

lemma offY : Poly p.off :=
  ((Poly.const _).sub ((Poly.const _).mul Poly.id)).pow _

lemma lessV (m y) : Poly (p.less m y) :=
  (p.readV y).sub ((Poly.id.smul (.const _)).add
    (((((Poly.id.add (.const _)).pow _).add (.const _)).div _).smul (.const _)))

end Spot

/-- Parity after subtracting the first two momentum terms. -/
lemma Card.mirror [ArcTheory] [ElemTheory] [IntegrationTheory]
    (C : Card P) (p : Post P) {i} (hi : Key i) :
    ∀ v, Price 0 v →
    Mod T (p.less (C.fit p) (C.y (lft i)) v)
      (p.less (C.fit p) (C.y (lft i)) (-v)) := by
  let y := C.y (lft i)
  obtain ⟨u,hl⟩ := p.jog y
  have hs : Shadows (u.off y - p.off y) 0 := by
    simpa using (u.soff (C.shy (lft i))).sub (p.soff (C.shy (lft i)))
  let b := C.constant p (lft i) - C.constant u (lft i)
  refine switch hs hl (P.ne (lft i)) (p.lessV _ _) ((u.lessV (C.fit u) y).add (.const b)) ?_
  intro v w hv hw h
  have e : p.act y v = u.act y w := by
    unfold Spot.act; linear_combination h/2
  have a := C.full p hi hv
  rw [e] at a
  refine (a.sub (C.full u hi hw)).fold ?_
  dsimp only [b,y]
  abel

namespace Spot
variable (p : Spot T)

/-- Even part of a ray reading, as a polynomial in action. -/
def page (y I : K) :=
  ∑ i ∈ Finset.range (T.deg+1), if Even i then
    (2*I - p.off y)^(i/2) • LowDegree.cut T.deg i (p.read y)
  else 0

/-- Odd sample. -/
def test (y : K) :=
  (2:K)⁻¹ • (p.read y 1 - p.read y (-1))

/-- Shift from action to the even part of Hamiltonian. -/
def tilt (y : K) :=
  ((p.D * y) ^ 2 + p.E * y ^ 2 - p.off y) / 2

lemma ham_eq (y v) : p.ham y v = v * (y * p.D) + (p.act y v + p.tilt y) := by
  unfold ham vel act tilt
  ring

lemma page_act (y v) : p.page y (p.act y v) =
    (2:K)⁻¹ • (p.read y v + p.read y (-v)) := by
  have h : LowDegree T.deg (p.read y) := T.perch.velocity ..
  rw [h.expand v,h.expand (-v), ← Finset.sum_add_distrib, Finset.smul_sum, page]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with e
  · rw [show 2 * p.act y v - p.off y = v ^ 2 by unfold act; ring,
        ← pow_mul, Nat.mul_div_cancel' e.two_dvd, e.neg_pow]
    module
  · rw [(Nat.not_even_iff_odd.mp e).neg_pow, neg_smul, add_neg_cancel, smul_zero]

lemma page_poly {I} (h : Poly I) : Poly (fun y => p.page y (I y)) := by
  refine Poly.sum fun i _ => ?_
  split
  · refine ((((Poly.const _).mul h).sub p.offY).pow _).smul ?_
    simp only [LowDegree.cut_apply]
    exact Poly.sum fun _ _ => (Poly.const _).smul (p.readY _)
  · exact .const _

lemma pageI (y) : Poly (p.page y) := by
  refine Poly.sum fun i _ => ?_
  split
  · exact ((((Poly.const _).mul Poly.id).sub (.const _)).pow _).smul (.const _)
  · exact .const _

lemma testY : Poly p.test :=
  (Poly.const _).smul ((p.readY _).sub (p.readY _))

lemma actY (v) : Poly (fun y => p.act y v) :=
  ((Poly.const _).add p.offY).div _

lemma tiltY : Poly p.tilt :=
  (((((Poly.const _).mul Poly.id).pow _).add ((Poly.const _).mul (Poly.id.pow _))).sub p.offY).div _

end Spot

omit [Request] [Design] [Forecast] [Stencil] in
lemma halfPrice : Price 0 (2:K)⁻¹ :=
  ((Shadows.ofNat 2).inv (by norm_num)).price

namespace Card
variable [ArcTheory] [ElemTheory] [IntegrationTheory]
variable (C : Card P) (p : Post P)

/-- Odd part: propagated off all card pitches. -/
lemma halves {v y} (hy : Price 0 y) (hv : Price 0 v) :
    Mod T (p.read y v - p.page y (p.act y v))
      (v • (C.fit p).a + y • v • p.D • (C.fit p).b) := by
  refine C.spread ((p.readY v).sub (p.page_poly (p.actY _)))
    (fun D => v • (D.fit p).a) (fun D => v • p.D • (D.fit p).b) ?_ y hy
  intro D i hi
  refine ((D.mirror p hi v hv).smul halfPrice).fold ?_
  rw [p.page_act]
  simp only [Spot.less, Fit.pay, Spot.ham, Spot.vel]
  module

lemma tested {y} (hy : Price 0 y) :
    Mod T (p.test y) ((C.fit p).a + y • p.D • (C.fit p).b) := by
  refine (C.halves p hy Price.one).fold ?_
  rw [Spot.test, p.page_act]
  module

/-- Same formula after subtracting payments. -/
lemma less_page {y v} (hy : Price 0 y) (hv : Price 0 v) :
    Mod T (p.less (C.fit p) y v)
      (p.page y (p.act y v) - (p.act y v + p.tilt y) • (C.fit p).b) := by
  refine (C.halves p hy hv).fold ?_
  rw [Spot.less,Fit.pay,p.ham_eq]
  module

/-- The even part, minus even Hamiltonian payment. -/
def book (y I : K) :=
  p.page y I - (I + p.tilt y) • (C.fit p).b

lemma foot {i} (hi : Key i) {I} (hI : Shadows I (P.w (lft i)).I) :
    Mod T (C.book p (C.y (lft i)) I)
      (C.fee i I + C.constant p (lft i)) := by
  obtain ⟨hv,e⟩ := p.branch_ok (C.shy _) hI
  have h := (C.less_page p (C.shy _).price hv.price).symm.trans (C.full p hi hv)
  rw [e] at h
  exact h

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
lemma bookI (y) : Poly (C.book p y) :=
  (p.pageI _).sub ((Poly.id.add (.const _)).smul (.const _))

lemma flip (u : Post P) {i} (hi : Key i) :
    ∀ I, Price 0 I →
    Mod T (C.book p (C.y (lft i)) I - C.book u (C.y (lft i)) I)
      (C.constant p (lft i) - C.constant u (lft i)) := by
  refine extend ((C.bookI p _).sub (C.bookI u _)) (.const _) (P.w (lft i)).I ?_
  intro I hI
  exact ((C.foot p hi hI).sub (C.foot u hi hI)).fold (by abel)

/-- The action-dependent part of the change in even data is linear
in action, the same slope for every pitch. -/
lemma changePage (u : Post P) {y I} (hy : Price 0 y) (hI : Price 0 I) :
    Mod T ((p.page y I - p.page y 0) - (u.page y I - u.page y 0))
      (I • ((C.fit p).b - (C.fit u).b)) := by
  have g (p : Post P) :=
    (p.page_poly (.const I)).sub (p.page_poly (.const 0))
  refine C.spreadConst ((g p).sub (g u)) (fun D => I • ((D.fit p).b - (D.fit u).b))
    ?_ y hy
  intro D i hi
  refine ((D.flip p u hi I hI).sub (D.flip p u hi _ Price.zero)).fold ?_
  unfold book
  module

end Card

end

/-!
# Decode: A canonical momentum polynomial

Extractor for Contact. The argument in ADS recovers a polynomial
ambiguity patchwise and then passes through patch overlaps. Here,
as we localize the patches to monads, we arrange a global momentum
extractor using an infinitesimal angular shift. This uses the same
rigidity (variation of D) for normalization.

See `Post.separation`.
-/

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] [Stencil]
variable {T : Subject} {P : Patch T} {C : Card P} {p : Post P}

def Subject.weight (T : Subject) (t) :=
  T.s.D t ^ 2 + T.s.D (t + dot) ^ 2

lemma Subject.weight_wrap [PlaneTheory] (T : Subject) :
    Plane.Wraps T.weight := by
  intro t k hk
  rw [weight,T.pv.calculus.D_periodic t k hk,add_right_comm t _ dot,
    T.pv.calculus.D_periodic _ k hk]
  rfl

omit [Request] [Design] [Forecast] [Stencil] in
private lemma weight_low {x y : K} (h : Low 0 x ∨ Low 0 y) :
    Low 0 (x^2+y^2) := by
  rcases h with hx|hy
  · have l : Low 0 (x ^ 2) := by simpa using hx.pow 2
    exact l.of_abs_le (by simp [abs_of_nonneg, add_nonneg, sq_nonneg])
  · have l : Low 0 (y ^ 2) := by simpa using hy.pow 2
    exact l.of_abs_le (by simp [abs_of_nonneg, add_nonneg, sq_nonneg])

/-- A valuation-unit sum of squares. -/
lemma Subject.weight_unit [PlaneTheory] [ArcTheory] [IntegrationTheory]
    (T : Subject) (t) : ExactPrice 0 (T.weight t) := by
  refine T.weight_wrap.ind_limited (P := ExactPrice 0) ?_ t
  rintro x ⟨r,s⟩
  have s' : Shadows (x + dot) r := by simpa using s.add dot_sh
  have u := T.model.D.value s
  have v := T.model.D.value s'
  refine ⟨((u.pow 2).add (v.pow 2)).price, weight_low ?_⟩
  by_cases e : T.s.model.D r = 0
  · have hn : deriv T.s.model.D r ≠ 0 := fun he => T.pv.model_jcond.crit_ne r he e
    have a := T.pv.calculus.D_uniform
    obtain ⟨z,hz,h⟩ := mean_valueZ (lt_add_of_pos_right x dot_pos)
      (a.lifts.mono (Set.subset_univ _)) (fun z _ => (a.holAt z).hasDifZ _)
    have l : Low 0 (T.s.D (x + dot) - T.s.D x) := by
      rw [h,add_sub_cancel_left]
      have sz := s.squeeze s' hz.1.le hz.2.le
      simpa using ((T.model.D.dif sz).low hn).mul dot_unit.low
    by_contra! g
    exact l (High.sub (not_not.mp g.2) (not_not.mp g.1))
  · exact .inl (u.low e)

namespace Spot
variable (p : Spot T)

/-- Same X with a fixed angle shift. -/
def nextAt : Spot T := ⟨p.X,p.t + dot⟩

def α := p.test 0

def zeta := p.test 1 - p.test 0

def mu := p.page 0 1 - p.page 0 0

def β :=
  (T.weight p.t)⁻¹ • (p.D • p.zeta + p.nextAt.D • p.nextAt.zeta +
    p.nextAt.D ^ 2 • (p.mu - p.nextAt.mu))

def leaf (y I : K) :=
  p.page y I - (I + p.tilt y) • p.β

def γ := p.leaf 0 0

def η := p.leaf 1 0 - p.γ

/-- Normalized invariant term. -/
def invPart (y I) :=
  p.leaf y I - (p.γ + y • p.η)

/-- Global momentum term. -/
def mom (y v : K) :=
  v • p.α + p.ham y v • p.β + (p.γ + y • p.η)

end Spot

def Post.nextPost (p : Post P) : Post P where
  toSpot := p.nextAt
  sx := p.sx
  st := by simpa using! p.st.add dot_sh

section Plain
omit [Request] [Design] [Forecast] [Stencil]

lemma pm {x y : K} (hx : Price 0 x) (hy : Price 0 y) : Price 0 (x*y) :=
  (hx.mul hy).mono (zero_add _).ge

lemma pp {x : K} (hx : Price 0 x) (n : ℕ) : Price 0 (x^n) :=
  (hx.pow n).mono (mul_zero _).ge

lemma phalf {x : K} (hx : Price 0 x) : Price 0 (x/2) := by
  rw [div_eq_mul_inv]
  exact pm hx halfPrice

end Plain

namespace Post
variable (p : Post P) {y v : K}

lemma off_price (h : Price 0 y) : Price 0 (p.off y) :=
  pp (p.sx.price.sub (pm p.sd.price h)) _

lemma tilt_price (h : Price 0 y) : Price 0 (p.tilt y) :=
  phalf (((pp (pm p.sD.price h) _).add (pm p.sE.price (pp h _))).sub (p.off_price h))

lemma act_price (hy : Price 0 y) (hv : Price 0 v) : Price 0 (p.act y v) :=
  phalf ((pp hv _).add (p.off_price hy))

end Post

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

namespace Card
variable (C : Card P) (p : Post P)

lemma alpha : Mod T p.α (C.fit p).a := by
  simpa [Spot.α] using C.tested p Price.zero

lemma zeta : Mod T p.zeta (p.D • (C.fit p).b) := by
  simpa [Spot.zeta] using (C.tested p Price.one).sub (C.tested p Price.zero)

lemma beta [PlaneTheory] : Mod T p.β (C.fit p).b := by
  let u := p.nextPost
  have e : T.weight p.t = p.D ^ 2 + u.D ^ 2 := rfl
  refine Mod.cancel (T.weight_unit p.t).low ?_
  rw [Spot.β, smul_inv_smul₀ (T.weight_unit _).low.ne_zero, e]
  have v : Mod T (p.mu - u.mu) ((C.fit p).b - (C.fit u).b) := by
    simpa [Spot.mu] using C.changePage p u Price.zero Price.one
  have a := ((C.zeta p).smul p.sD.price).add ((C.zeta u).smul u.sD.price)
  have h : p.nextAt = u.toSpot := rfl
  rw [h]
  refine (a.add (v.smul (u.sD.pow 2).price)).fold ?_
  module

lemma at_key {i} (hi : Key i) {v} (hv : Shadows v (P.e.V (lft i))) :
    Mod T (C.rem p (C.fit p) (lft i) v) (C.constant p (lft i)) :=
  (C.full p hi hv).fold (by unfold rem; rw [show C.tax (lft i) = C.fee i from rfl]; abel)

/-- Can set all actions back to the defaults in the sum of
remainders: this requires only two legs to have passed from an
actual collision. -/
lemma all_rest :
    Mod T (∑ i, C.q i • C.rem p (C.fit p) i (C.rest p i)) (-C.anchor) := by
  obtain ⟨V,h,g⟩ := (C.rest_near p).mend (by decide : (0:Fin 5) ≠ 1)
  have d : Mod T (∑ i, C.q i • C.rem p (C.fit p) i (V i)) (-C.anchor) := by
    rw [Mod, sub_neg_eq_add]
    exact (h.due _).mono (sub_le_self _ T.wp)
  refine Mod.trans (Mod.sum fun i _ => Mod.smul ?_ (C.unit i).price) d
  have f {j} (hj : Key j) :=
    (C.at_key p hj ((C.rest_near p).sh _)).trans (C.at_key p hj (h.sh _)).symm
  by_cases e : i = lft 0
  · subst i; exact f (.inl rfl)
  by_cases e' : i = lft 1
  · subst i; exact f (.inr (.inl rfl))
  rw [g i e e']
  exact .refl

variable [PlaneTheory]

lemma leaf_book {y I} (hy : Price 0 y) (hI : Price 0 I) :
    Mod T (p.leaf y I) (C.book p y I) :=
  Mod.refl.sub ((C.beta p).smul (hI.add (p.tilt_price hy)))

lemma account :
    Mod T
      (∑ i, C.q i • (p.leaf (C.y i) (C.v i).I - C.tax i (C.v i).I))
      (-C.anchor) := by
  refine Mod.trans (Mod.sum fun i _ => Mod.smul ?_ (C.unit i).price) (C.all_rest p)
  have hy := (C.shy i).price
  have m := C.less_page p hy ((C.rest_near p).sh i).price
  rw [C.rest_action] at m
  rw [rem, C.rest_action]
  exact ((C.leaf_book p hy (C.sh.apply i).snd.price).trans m.symm).sub Mod.refl

end Card

variable [PlaneTheory]

namespace Post
variable (p u : Post P)

lemma leaf_move {y I} (hy : Price 0 y) (hI : Price 0 I) :
    Mod T (p.leaf y I - u.leaf y I) (p.leaf y 0 - u.leaf y 0) := by
  have g := (P.root.changePage p u hy hI).trans
    (((P.root.beta p).sub (P.root.beta u)).smul hI).symm
  refine g.fold ?_
  unfold Spot.leaf
  module

lemma leaf_sum (C : Card P) :
    Mod T (∑ i, C.q i • (p.leaf (C.y i) 0 - u.leaf (C.y i) 0)) 0 := by
  have g := (C.account p).sub (C.account u)
  simp only [sub_self, ← Finset.sum_sub_distrib, ← smul_sub, sub_sub_sub_cancel_right] at g
  exact Mod.trans (Mod.sum fun i _ => (p.leaf_move u (C.shy i).price
    (C.sh.apply i).snd.price).symm.smul (C.unit i).price) g

lemma inv_move {y I} (hy : Price 0 y) (hI : Price 0 I) :
    Mod T (p.invPart y I) (u.invPart y I) := by
  have f (p : Post P) : Poly (fun y => p.leaf y 0) :=
    (p.page_poly (.const _)).sub (((Poly.const _).add p.tiltY).smul (.const _))
  have g := (p.leaf_move u hy hI).trans
    (affine ((f p).sub (f u)) (p.leaf_sum u) hy)
  refine g.fold ?_
  unfold Spot.invPart Spot.η Spot.γ
  module

/-- At any two posts of a patch: ray reading equals momentum
plus invariant polynomial. -/
lemma separation {y v} (hy : Price 0 y) (hv : Price 0 v) :
    Mod T (p.read y v)
      (p.mom y v + u.invPart y (p.act y v)) := by
  apply Mod.trans _ (Mod.refl.add (p.inv_move u hy (p.act_price hy hv)))
  have g := (P.root.halves p hy hv).trans (((P.root.alpha p).smul hv).add
    ((((P.root.beta p).smul p.sD.price).smul hv).smul hy)).symm
  refine g.fold ?_
  unfold Spot.mom Spot.invPart Spot.leaf
  rw [p.ham_eq]
  module

end Post

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Contact
