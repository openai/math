module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.Stand

/-!
# Pullback equivariance and stencil of the TT builder
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section

open ZoomCalc Matrix Wall AxK Drums Filter

/-! ## Pullback by cylinder isometries respecting the drum

`Spin` is the pointwise action. `Path.Match` tracks fields related by pullback
on a disc, together with regularity there. Its closure properties show that
the builder is equivariant (`stress_pull`); for example the second soft input
is reflection-odd and its rotated gradient is a bona fide vector.

We reuse the `Stand` calculus for regularity (the right-hand fields only;
on the left we instead differentiate agreeing germs).
-/

variable [Zoom]

namespace Spin
variable (R : Rigid)

/-- Pullbacks on fiber. -/
def scalar (a : K) : K →ₗ[K] K := a • LinearMap.id

@[expose] def vector (a : K) : Vec K →ₗ[K] Vec K := a • R.orthoᵀ.mulVecLin

@[expose] def pull : Mat K →ₗ[K] Mat K where
  toFun m := R.orthoᵀ * m * R.ortho
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem pull_eq (m) : pull R m = R.orthoᵀ * m * R.ortho := rfl

theorem vector_eq (a v) : vector R a v = a • (R.orthoᵀ *ᵥ v) := rfl

theorem one (v) : vector R 1 v = R.orthoᵀ *ᵥ v := by rw [vector_eq, one_smul]

theorem mul (m n) : pull R (m*n) = pull R m * pull R n := by
  simp only [pull_eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.ortho, R.ortho_mul, Matrix.one_mul]

theorem transpose (m) : pull R mᵀ = (pull R m)ᵀ := by
  simp only [pull_eq]
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem trace (m) : (pull R m).trace = m.trace := by
  rw [show pull R m = _ * _ * _ from rfl, trace_mul_cycle, R.ortho_mul, Matrix.one_mul]

theorem mv (m v a) : pull R m *ᵥ vector R a v = vector R a (m *ᵥ v) := by
  simp only [pull_eq, vector_eq]
  rw [mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, R.ortho_mul, Matrix.mul_one, mulVec_mulVec]

theorem dir (x) : sdir x = R.orthoᵀ *ᵥ sdir (R.φ x) := by
  rw [R.sdir_φ, mulVec_mulVec, R.transpose_mul, one_mulVec]

set_option backward.isDefEq.respectTransparency.types false in
theorem star (x v) :
    crossProduct (sdir x) (vector R R.ortho.det v) =
      vector R 1 (crossProduct (sdir (R.φ x)) v) := by
  have h (w : Vec K) :
      w ⬝ᵥ crossProduct (sdir x) (vector R R.ortho.det v) =
        w ⬝ᵥ vector R 1 (crossProduct (sdir (R.φ x)) v) := by
    rw [vector_eq, map_smul, dotProduct_smul, one, dotProduct_mulVec, triple_product_eq_det,
      triple_product_eq_det, smul_eq_mul, mul_comm]
    rw [← det_transpose R.ortho, ← det_mul]
    congr 1
    ext i j
    fin_cases i
    · rfl
    · exact congrFun ((vecMul_transpose _ _).trans (R.sdir_φ x).symm) j
    · change ((R.orthoᵀ *ᵥ v) ᵥ* R.orthoᵀ) j = v j
      rw [vecMul_transpose, mulVec_mulVec, R.ortho_mul, one_mulVec]
  funext i
  simpa using h (Pi.single i 1)

theorem turn (d : Drum K) : d.turn = pull R d.turn := by
  rw [pull_eq, Matrix.mul_assoc, ← R.comm_turn, ← Matrix.mul_assoc, R.transpose_mul,
    Matrix.one_mul]

theorem q (x) : roundQ x = pull R (roundQ (R.φ x)) := by
  rw [roundQ, roundQ, map_sub, pull_eq, Matrix.mul_one, R.transpose_mul,
    pull_eq, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, ← dir]

theorem tracefree (x m) : tf x (pull R m) = pull R (tf (R.φ x) m) := by
  simp only [tf, evenM, q R x, ← mul, ← transpose, ← map_add, ← map_smul,
    trace, ← map_sub]

/-- Transforming the rows of an angular Jacobian. -/
theorem rows {m n : Mat K} {a : K}
    (h : ∀ i, m i = ∑ j, R.ortho j i • vector R a (n j)) :
    m = a • pull R n := by
  rw [pull_eq, Matrix.mul_assoc]
  ext i l
  rw [h, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, vector_eq, Pi.smul_apply, smul_comm, mulVec_transpose]
  rfl

theorem contract {m n : Fin 3 → Mat K}
    (h : ∀ i, m i = ∑ j, R.ortho j i • pull R (n j)) :
    ∑ i, m i i = vector R 1 (∑ i, n i i) := by
  funext l
  simp only [h, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (R.ortho * pull R (n j)) j l = _
  rw [pull_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.ortho_mul, Matrix.one_mul, one,
    mulVec_transpose]
  rfl

def facet : Facet K →ₗ[K] Facet K :=
  LinearMap.prodMap .id (LinearMap.prodMap (vector R 1) (pull R))

theorem dressed [FrameTheory] (d : Drum K) (x F) :
    dress d x (facet R F) = R.cloth (dress d (R.φ x) F) := by
  have h := FrameTheory.rigid d R x
  have t : R.mat4ᵀ *ᵥ d.dtime = d.dtime := by rw [← R.mat4_inv, (FrameTheory.rigid d R⁻¹ x).time]
  have m (A) :
      R.mat4ᵀ * ((d.dangle (R.φ x))ᵀ * A * d.dangle (R.φ x)) * R.mat4 =
        (d.dangle x)ᵀ * pull R A * d.dangle x := by
    simp only [pull_eq, Matrix.mul_assoc, h.angle]
    rw [← Matrix.mul_assoc, ← transpose_mul, h.angle, transpose_mul, Matrix.mul_assoc]
  change dress d x (F.1, vector R 1 F.2.1, pull R F.2.2) = _
  simp only [dress, Rigid.cloth_apply, q R x, one, Matrix.mul_add, Matrix.add_mul,
    mul_vecMulVec, vecMulVec_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← mulVec_transpose, t, mulVec_mulVec, ← transpose_mul, h.angle, m]

theorem core (d : Drum K) (x c) :
    central d (pullCharge d R c) x = facet R (central d c (R.φ x)) := by
  rw [central_unwind, central_unwind]
  refine Prod.ext rfl (Prod.ext ?_ (map_zero (pull R)).symm)
  calc
    _ = crossProduct (sdir x) (vector R R.ortho.det (unwind d (R.φ x) *ᵥ c.2)) := ?_
    _ = _ := star ..
  simp only [pullCharge, unwind, Rigid.φ_zeroCoord, mul_add, neg_add, yaw_add, vector_eq,
    mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc]
  have comm (t) : R.orthoᵀ * Rigid.yaw3 t = Rigid.yaw3 t * R.orthoᵀ :=
    congrArg Rigid.ortho (R⁻¹.comm_yaw t)
  rw [comm]

variable [FrameTheory]

theorem tangent_map (x i) :
    R.mat4 *ᵥ tangent x i = ∑ j, R.ortho j i • tangent (R.φ x) j := by
  have e : Drum.angularBasis x * R.mat4ᵀ = R.orthoᵀ * Drum.angularBasis (R.φ x) := by
    simpa using (FrameTheory.rigid ⟨1,0⟩ R⁻¹ (R.φ x)).tangent
  rw [← vecMul_transpose]
  change (Drum.angularBasis x * R.mat4ᵀ) i = _
  rw [e]
  funext k
  rw [Matrix.mul_apply, Finset.sum_apply]
  rfl

end Spin

/-- The pullback takes place on a disc. -/
structure Path where
  d : Drum K
  framed : d.Framed
  x : KV 4
  hx : x ∈ Around
  p : ℝ
  width : 0 ≤ p
  R : Rigid

namespace Path
open Spin

variable (t : Path) {A : Type} [AddCommGroup A] [Module K A] [Arcs A]

def target := disc t.p (t.R.φ t.x)
def source := disc t.p t.x

structure Match (L : A →ₗ[K] A) (f g : KV 4 → A) : Prop where
  hol : Hol g t.target
  eval {y} : y ∈ t.source → f y = L (g (t.R.φ y))

namespace Match
variable [Prices A] [Cart A] {t} {L : A →ₗ[K] A} {f g a b : KV 4 → A}

theorem add (h : t.Match L f g) (g' : t.Match L a b) :
    t.Match L (f + a) (g + b) :=
  ⟨h.hol.add g'.hol, fun hy => by rw [Pi.add_apply, h.eval hy, g'.eval hy, ← map_add]; rfl⟩

theorem sub (h : t.Match L f g) (g' : t.Match L a b) :
    t.Match L (f - a) (g - b) :=
  ⟨h.hol.sub g'.hol, fun hy => by rw [Pi.sub_apply, h.eval hy, g'.eval hy, ← map_sub]; rfl⟩

theorem neg (h : t.Match L f g) : t.Match L (-f) (-g) :=
  ⟨h.hol.neg, fun hy => by rw [Pi.neg_apply, h.eval hy, ← map_neg]; rfl⟩

theorem smul (h : t.Match L f g) (a : K) : t.Match L (a • f) (a • g) :=
  ⟨(Hol.const _).smul h.hol, fun hy => by rw [Pi.smul_apply, h.eval hy, ← map_smul]; rfl⟩

variable [ArcTheory] (h : t.Match L f g) {y} (hy : y ∈ t.source)
include h hy

theorem dif (v) : difZ f y v = L (difZ g (t.R.φ y) (t.R.mat4 *ᵥ v)) := by
  have hg := h.hol.at_disc (t.R.mapsTo_φ _ _ hy)
  rw [← t.R.difZ_φ y, ← hg.difZ_comp t.R.holAt_φ, ← (hg.comp t.R.holAt_φ).difZ_linear]
  exact difZ_congr (mem_nhdsZ.mpr ⟨_, fun _ hz => h.eval (disc_subset hy hz)⟩) _

variable [FrameTheory]

theorem angle (i) :
    difZ f y (tangent y i) =
      ∑ j, t.R.ortho j i • L (difZ g (t.R.φ y) (tangent (t.R.φ y) j)) := by
  rw [h.dif hy, tangent_map]
  let D := (h.hol.at_disc (t.R.mapsTo_φ _ _ hy)).difZLinear
  change L (D _) = _
  simp only [map_sum, map_smul]
  rfl

theorem time :
    difZ f y (tick t.d y) = L (difZ g (t.R.φ y) (tick t.d (t.R.φ y))) := by
  rw [h.dif hy, (FrameTheory.rigid t.d t.R y).tick_eq]

end Match

variable [FrameTheory]

def stand := lens t.framed (rigid_around t.hx t.R) t.width

theorem center : t.R.φ t.x ∈ t.stand.S := mem_disc_self

theorem Match.good {B : Type} [Reps A B] {t : Path} {L : A →ₗ[K] A} {f g : KV 4 → A}
    (h : t.Match L f g) : t.stand.Good g :=
  lens_good _ _ _ h.hol

namespace Match
variable [ArcTheory]
variable {t} {r : K} {f g : KV 4 → K} {v w : KV 4 → Vec K} {m n : KV 4 → Mat K}

def jac (v : KV 4 → Vec K) (y : KV 4) : Mat K :=
  of fun i => difZ v y (tangent y i)

theorem jacobian (h : t.Match (vector t.R r) v w) {y} (hy : y ∈ t.source) :
    jac v y = r • Spin.pull t.R (jac w (t.R.φ y)) :=
  rows t.R (h.angle hy)

variable [TransferTheory] [FilterTheory]

theorem grad (h : t.Match (scalar r) f g) :
    t.Match (vector t.R r) (Wall.grad f) (Wall.grad g) := by
  refine ⟨h.good.shows.grad.hol t.center, fun {y} hy => ?_⟩
  rw [vector_eq, ← mulVec_smul]
  exact funext (h.angle hy)

theorem dot (h : t.Match (scalar r) f g) :
    t.Match (scalar r) (Wall.dot t.d f) (Wall.dot t.d g) :=
  ⟨h.good.shows.dot.hol t.center, fun hy => h.time hy⟩

theorem div (h : t.Match (vector t.R r) v w) :
    t.Match (scalar r) (divV v) (divV w) := by
  refine ⟨h.good.showsV.div.hol t.center, fun {y} hy => ?_⟩
  change (jac v y).trace = r • (jac w _).trace
  rw [h.jacobian hy, trace_smul, Spin.trace]

theorem starGrad (h : t.Match (scalar t.R.ortho.det) f g) :
    t.Match (vector t.R 1) (Wall.starGrad f) (Wall.starGrad g) := by
  refine ⟨h.good.shows.grad.star.hol t.center, fun hy => ?_⟩
  rw [Wall.starGrad, Wall.starGrad, h.grad.eval hy, Spin.star]

theorem stretch (h : t.Match (vector t.R 1) v w) :
    t.Match (Spin.pull t.R) (Wall.stretch v) (Wall.stretch w) := by
  refine ⟨h.good.showsV.stretch.hol t.center, fun {y} hy => ?_⟩
  change tf y (jac v y) = _
  rw [h.jacobian hy, one_smul, tracefree]
  rfl

theorem lap (h : t.Match (scalar r) f g) :
    t.Match (scalar r) (Wall.lap f) (Wall.lap g) := h.grad.div.neg

theorem helm (h : t.Match (scalar r) f g) :
    t.Match (scalar r) (lapTwo f) (lapTwo g) := h.lap.sub (h.smul _)

variable (h : t.Match (Spin.pull t.R) m n)
include h

theorem tf : t.Match (Spin.pull t.R) (fun y => Wall.tf y (m y)) (fun y => Wall.tf y (n y)) :=
  ⟨h.good.showsM.tf.hol t.center, fun hy => by rw [h.eval hy, tracefree]⟩

theorem divM : t.Match (vector t.R 1) (Wall.divM m) (Wall.divM n) := by
  refine ⟨h.good.showsM.div.hol t.center, fun {y} hy => ?_⟩
  rw [Wall.divM, contract t.R (h.angle hy), q t.R y, mv]
  rfl

theorem dotM : t.Match (Spin.pull t.R) (Wall.dotM t.d m) (Wall.dotM t.d n) := by
  refine ⟨h.good.showsM.dot.hol t.center, fun hy => ?_⟩
  rw [Wall.dotM, h.time hy, h.eval hy, turn t.R t.d, ← Spin.mul, ← Spin.mul, ← map_sub,
    ← map_smul, ← map_add]
  rfl

omit h

omit [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem center (hf : t.Match (scalar 1) f g) (hv : t.Match (vector t.R 1) v w)
    (hm : t.Match (Spin.pull t.R) m n) :
    (f t.x, v t.x, m t.x) = facet t.R (g (t.R.φ t.x), w (t.R.φ t.x), n (t.R.φ t.x)) := by
  have hx : t.x ∈ t.source := mem_disc_self
  rw [hf.eval hx, hv.eval hx, hm.eval hx, Spin.scalar, one_smul]
  rfl

include h in
theorem hard : Wall.hard t.d m t.x = facet t.R (Wall.hard t.d n (t.R.φ t.x)) :=
  have j := h.tf.divM.div
  have Y := (h.tf.dotM.dotM.sub h.tf.divM.stretch).add h.tf
  j.dot.center (Y.divM.add (j.grad.smul _)) Y.dotM

theorem soft {a b} (hf : t.Match (scalar 1) f g) (ha : t.Match (scalar t.R.ortho.det) a b) :
    Wall.soft t.d f a t.x = facet t.R (Wall.soft t.d g b (t.R.φ t.x)) :=
  hf.helm.lap.center (hf.dot.helm.neg.grad.add ha.helm.starGrad)
    (((hf.dot.dot.smul 2).add hf.lap).grad.add (ha.dot.smul (-2)).starGrad).stretch

end Match

theorem make_pull [ArcTheory] [TransferTheory] [FilterTheory]
    {f : KV 4 → Potential K} (h : Hol f t.target) (c) :
    make t.d (pullCharge t.d t.R c) (fun y => pullPot t.R (f (t.R.φ y))) t.x =
      facet t.R (make t.d c f (t.R.φ t.x)) := by
  simp only [make, Pi.add_apply, map_add, Spin.core]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · exact Match.soft ⟨h.fst.fst, fun _ => (one_mul _).symm⟩ ⟨h.fst.snd, fun _ => rfl⟩
  · exact Match.hard ⟨h.snd, fun _ => rfl⟩

end Path

theorem stress_pull [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    {d : Drum K} (hd : d.Framed) {x} (hx : x ∈ Around)
    (R : Rigid) (c) {f} (hf : HolAt f (R.φ x)) :
    stress d (pullCharge d R c) (fun y => pullPot R (f (R.φ y))) x =
      R.cloth (stress d c f (R.φ x)) := by
  obtain ⟨p,h⟩ := hf
  let t : Path := ⟨d,hd,x,hx,_,le_max_right p 0,R⟩
  have e := t.make_pull (h.mono (disc_anti (le_max_left ..))) c
  exact (congrArg (dress d x) e).trans (Spin.dressed ..)

/-! ## Stencil calculus -/

variable {d : Drum K}

namespace Cheap

theorem entry {m n : Type} {f : KV 4 → Matrix m n K}
    (h : Cheap d f) (i j) : Cheap d (fun x => f x i j) :=
  ⟨h.toVelvet.entry i j, fun ht hx => by rw [h.period ht hx]⟩

theorem apply {ι A B : Type} [Prices A] [Arcs A] [Reps A B]
    {f : KV 4 → ι → A} (h : Cheap d f) (i) : Cheap d (fun x => f x i) :=
  ⟨h.toVelvet.apply i, fun ht hx => by rw [h.period ht hx]⟩

theorem pi {ι A B : Type} [Prices A] [Arcs A] [Reps A B] {f : KV 4 → ι → A}
    (h : ∀ i, Cheap d (fun x => f x i)) : Cheap d f :=
  ⟨.pi (fun i => (h i).toVelvet), fun ht hx => funext fun i => (h i).period ht hx⟩

theorem const {a : K} (h : Price 0 a) : Cheap d (fun _ => a) :=
  ⟨.const h, fun _ _ => rfl⟩

variable {f g : KV 4 → K}

theorem mul (h : Cheap d f) (g' : Cheap d g) : Cheap d (fun x => f x * g x) :=
  ⟨h.toVelvet.mul g'.toVelvet, fun ht hx => by rw [h.period ht hx, g'.period ht hx]⟩

theorem der [FrameTheory] {A I : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Reps A I]
    [Cart A] [AddCommGroup I] [Module ℝ I] [RepsCart A I]
    {f : KV 4 → A} (h : Cheap d f) (hd : d.Framed) (a : Letter) :
    Cheap d (a.D d f) := by
  refine ⟨h.toVelvet.dif (a.velvet hd), fun ht hx => ?_⟩
  rw [Letter.D, a.dir_shift, ← difZ_shift]
  exact difZ_congr ((eventually_around hx).mono fun _ hy => h.period ht hy) _

end Cheap

abbrev Op (A : Type) := Charges K → (KV 4 → Potential K) → KV 4 → A
abbrev Sym (A : Type) := KV 4 → KV 4 → Mat K → A

variable {A B I J : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Reps A I]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Reps B J]
  {n : ℕ}

/-- Stencil scheme with principal symbol in degree n. -/
def Scheme (d : Drum K) (n : ℕ) (f : Op A) (p : Sym A) : Prop :=
  ∃ s : Stencil A, (∀ i, (s.stroke i).order ≤ n) ∧ (∀ i, Cheap d (s.coeff i)) ∧
    (∀ x ∈ Around, ∀ c k, HolAt k x →
      f c k x = ∑ i, (s.stroke i).eval d c k x • s.coeff i x) ∧
    (∀ x ∈ Around, ∀ ξ M, p x ξ M = s.symbol d n x ξ M)

namespace Scheme
variable {f g : Op A} {p q : Sym A}

theorem zero : Scheme d n (0 : Op A) 0 := by
  refine ⟨⟨Empty, Empty.elim, Empty.elim⟩, nofun, nofun, ?_, ?_⟩ <;> simp [Stencil.symbol]

theorem congr (h : Scheme d n f p)
    (h₁ : ∀ x ∈ Around, ∀ c k, HolAt k x → f c k x = g c k x)
    (h₂ : ∀ x ∈ Around, ∀ ξ M, p x ξ M = q x ξ M) :
    Scheme d n g q :=
  let ⟨s,o,a,u,v⟩ := h
  ⟨s,o,a,fun x hx c k g => (h₁ x hx c k g).symm.trans (u x hx c k g),
    fun x hx ξ M => (h₂ x hx ξ M).symm.trans (v x hx ξ M)⟩

theorem sym (h : Scheme d n f p) (e : ∀ x ∈ Around, ∀ ξ M, p x ξ M = q x ξ M) :
    Scheme d n f q :=
  h.congr (fun _ _ _ _ _ => rfl) e

set_option backward.isDefEq.respectTransparency.types false in
theorem add (h : Scheme d n f p) (g' : Scheme d n g q) :
    Scheme d n (fun c k x => f c k x + g c k x) (fun x ξ M => p x ξ M + q x ξ M) := by
  obtain ⟨s,o,a,u,v⟩ := h
  obtain ⟨t,o',a',u',v'⟩ := g'
  refine ⟨⟨s.ι ⊕ t.ι, Sum.elim s.stroke t.stroke, Sum.elim s.coeff t.coeff⟩,
    Sum.rec o o', Sum.rec a a', ?_, ?_⟩
  · intro x hx c k g
    simp [u x hx c k g, u' x hx c k g, Fintype.sum_sum_type]
  · intro x hx ξ M
    simp [v x hx, v' x hx, Stencil.symbol, Fintype.sum_sum_type]

theorem sum {ι : Type} [Fintype ι] {f : ι → Op A} {p : ι → Sym A}
    (h : ∀ i, Scheme d n (f i) (p i)) :
    Scheme d n (fun c k x => ∑ i, f i c k x) (fun x ξ M => ∑ i, p i x ξ M) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem raise {m} (h : Scheme d m f p) (lt : m < n) : Scheme d n f 0 := by
  obtain ⟨s,o,a,u,_⟩ := h
  have low i := lt_of_le_of_lt (o i) lt
  exact ⟨s,fun i => (low i).le,a,u,fun _ _ _ _ => by simp [Stencil.symbol, (low _).ne]⟩

theorem map (h : Scheme d n f p) (L : KV 4 → A →ₗ[K] B)
    (hL : ∀ u, Cheap d u → Cheap d (fun x => L x (u x))) :
    Scheme d n (fun c k x => L x (f c k x)) (fun x ξ M => L x (p x ξ M)) := by
  obtain ⟨s,o,a,u,v⟩ := h
  exact ⟨⟨s.ι,s.stroke,fun i x => L x (s.coeff i x)⟩,o,fun i => hL _ (a i),
    fun _ hx c k g => by simp [u _ hx c k g],
    fun _ hx _ _ => by simp only [v _ hx, Stencil.symbol, map_sum, map_smul]⟩

theorem apply {ι : Type} {f : Op (ι → A)} {p}
    (h : Scheme d n f p) (i : ι) :
    Scheme d n (fun c k x => f c k x i) (fun x ξ M => p x ξ M i) :=
  h.map (fun _ => .proj i) (fun _ a => a.apply i)

variable [Cart A]

theorem pi {ι : Type} [Fintype ι] {f : Op (ι → A)} {p : Sym (ι → A)}
    (h : ∀ i, Scheme d n (fun c k x => f c k x i) (fun x ξ M => p x ξ M i)) :
    Scheme d n f p := by
  classical
  let L := LinearMap.single K (fun _ : ι => A)
  have g i := (h i).map (fun _ => L i) (fun u a => Cheap.pi (fun j => by
    change Cheap d (fun x => (Pi.single i (u x) : ι → A) j)
    by_cases h : j = i
    · simpa [h] using a
    simp only [Pi.single_eq_of_ne h]
    exact ⟨.zero, fun _ _ => rfl⟩))
  have e (F : ι → A) : ∑ i, L i (F i) = F := by ext j; simp [L, Pi.single_apply]
  exact (sum g).congr (fun _ _ _ _ _ => e _) (fun _ _ _ _ => e _)

section Matrix
variable {m k : Type} {f : Op (Matrix m k K)} {p : Sym (Matrix m k K)}

theorem row (h : Scheme d n f p) (i) :
    Scheme d n (fun c k x => f c k x i) (fun x ξ M => p x ξ M i) :=
  apply h i

theorem entry (h : Scheme d n f p) (i j) :
    Scheme d n (fun c k x => f c k x i j) (fun x ξ M => p x ξ M i j) :=
  (h.row i).apply j

theorem matrix [Fintype m] [Fintype k]
    (h : ∀ i j, Scheme d n (fun c k x => f c k x i j) (fun x ξ M => p x ξ M i j)) :
    Scheme d n f p :=
  pi (fun i => pi (h i))

end Matrix

variable [AddCommGroup I] [Module ℝ I] [RepsCart A I]

theorem scale (h : Scheme d n f p) {b : KV 4 → K} (hb : Cheap d b) :
    Scheme d n (fun c k x => (b x : K) • f c k x) (fun x ξ M => b x • p x ξ M) :=
  h.map (fun x => b x • LinearMap.id)
    (fun _ a => ⟨hb.toVelvet.smul a.toVelvet, fun ht hx => by rw [hb.period ht hx, a.period ht hx]⟩)

theorem smul (h : Scheme d n f p) {b : K} (hb : Price 0 b) :
    Scheme d n (fun c k x => b • f c k x) (fun x ξ M => b • p x ξ M) :=
  h.scale (.const hb)

theorem neg (h : Scheme d n f p) :
    Scheme d n (fun c k x => -f c k x) (fun x ξ M => -p x ξ M) := by
  simpa using h.smul (Price.one.neg)

theorem sub (h : Scheme d n f p) (g' : Scheme d n g q) :
    Scheme d n (fun c k x => f c k x - g c k x) (fun x ξ M => p x ξ M - q x ξ M) := by
  simp only [sub_eq_add_neg]
  exact h.add g'.neg

theorem smulRight {f : Op K} {p} (h : Scheme d n f p) {b : KV 4 → A} (hb : Cheap d b) :
    Scheme d n (fun c k x => f c k x • b x) (fun x ξ M => p x ξ M • b x) :=
  h.map (fun x => LinearMap.id.smulRight (b x))
    (fun _ a => ⟨a.toVelvet.smul hb.toVelvet, fun ht hx => by rw [hb.period ht hx, a.period ht hx]⟩)

end Scheme

namespace Scheme

def term (s : Stroke) (d : Drum K) (n : ℕ) (x ξ : KV 4) (M : Mat K) : K :=
  if s.order = n then s.symbol d x ξ M else 0

theorem stroke (s : Stroke) (hs : s.order ≤ n) {v : KV 4 → A} (h : Cheap d v) :
    Scheme d n (fun c k x => s.eval d c k x • v x) (fun x ξ M => term s d n x ξ M • v x) :=
  ⟨⟨Unit, fun _ => s, fun _ => v⟩, fun _ => hs, fun _ => h, by simp, by simp [Stencil.symbol, term]⟩

theorem leaf (l : Leaf) :
    Scheme d l.weight (fun c k x => l.read c (k x)) (fun _ _ M => l.read 0 (0,M)) := by
  have g := stroke (d:=d) (n:=l.weight) ⟨[],l⟩ (by simp [Stroke.order]) (.const Price.one)
  simpa [term, Stroke.order, Stroke.symbol, Stroke.eval, word_nil] using g

def prepend (s : Stroke) (a : Letter) : Stroke := ⟨a :: s.letters,s.leaf⟩

omit [Zoom] in
theorem order_prepend (s a) : (prepend s a).order = s.order + 1 := by
  simp only [prepend, Stroke.order, List.length_cons]
  omega

theorem term_prepend (s a x ξ M) :
    term (prepend s a) d (n+1) x ξ M = (a.dir d x ⬝ᵥ ξ) * term s d n x ξ M := by
  simp only [term, order_prepend, Nat.add_right_cancel_iff]
  split
  · simp [Stroke.symbol, prepend, mul_assoc]
  · rw [mul_zero]

variable [Cart A] [AddCommGroup I] [Module ℝ I] [RepsCart A I] [FrameTheory]

theorem step (s : Stroke) (hs : s.order ≤ n) {v : KV 4 → A} (h : Cheap d v)
    (hd : d.Framed) (a : Letter) :
    Scheme d (n+1) (fun c k x => s.eval d c k x • a.D d v x +
        a.D d (s.eval d c k) x • v x)
      (fun x ξ M => (a.dir d x ⬝ᵥ ξ) • term s d n x ξ M • v x) :=
  ((stroke s hs (h.der hd a)).raise (Nat.lt_succ_self n)).add
    (stroke (prepend s a) (by rwa [order_prepend, Nat.succ_le_succ_iff]) h)
  |>.sym (fun _ _ _ _ => by simp [term_prepend, mul_smul])

/-- Derivatives of variable coefficients automatically have dropped pseudodegree.
Thus repeated composition gives a stencil *and* identifies its symbol on the fly.
No uniqueness of stencil needed. -/
theorem der [ArcTheory] {f : Op A} {p} (h : Scheme d n f p) (hd : d.Framed) (a : Letter) :
    Scheme d (n+1) (fun c k => a.D d (f c k))
      (fun x ξ M => (a.dir d x ⬝ᵥ ξ) • p x ξ M) := by
  obtain ⟨s,o,v,e,g⟩ := h
  refine (sum (fun i => step _ (o i) (v i) hd a)).congr ?_ ?_
  · intro x hx c k hk
    have he : f c k =ᶠ[nhdsZ x] (fun y => ∑ i, (s.stroke i).eval d c k y • s.coeff i y) := by
      filter_upwards [eventually_around hx, hk.eventually] with y hy h using e y hy c k h
    dsimp only [Letter.D]
    rw [difZ_congr he]
    symm
    refine (HasDifZ.sum (fun i _ => ?_)).difZ
    have hg : HolAt ((s.stroke i).eval d c k) x :=
      word.holAt hd hx (Leaf.holAt hk c _) _
    rw [add_comm]
    exact (hg.hasDifZ _).smul ((((v i).hol hx).at_disc mem_disc_self).hasDifZ _)
  · intro x hx ξ M
    simp only [g x hx, Stencil.symbol, Finset.smul_sum, term]

end Scheme

namespace Scheme
variable {a b c : Type}

theorem mv [Fintype a] [Fintype b] {f : Op (b → K)} {p} (h : Scheme d n f p)
    {L : KV 4 → Matrix a b K} (g : Cheap d L) :
    Scheme d n (fun c k x => L x *ᵥ f c k x) (fun x ξ M => L x *ᵥ p x ξ M) :=
  pi (fun i => sum (fun j => (h.apply j).scale (g.entry i j)))

section Matrix
variable {f : Op (Matrix a b K)} {p : Sym (Matrix a b K)}
variable (h : Scheme d n f p) [Fintype a] [Fintype b]
include h

theorem transpose :
    Scheme d n (fun c k x => (f c k x)ᵀ) (fun x ξ M => (p x ξ M)ᵀ) :=
  matrix (fun i j => h.entry j i)

theorem mvRight {L} (g : Cheap d L) :
    Scheme d n (fun c k x => f c k x *ᵥ L x) (fun x ξ M => p x ξ M *ᵥ L x) :=
  pi (fun i => sum (fun j => (h.entry i j).smulRight (g.apply j)))

variable [Fintype c]

theorem left {L : KV 4 → Matrix c a K} (g : Cheap d L) :
    Scheme d n (fun c k x => L x * f c k x) (fun x ξ M => L x * p x ξ M) :=
  matrix (fun i j => sum (fun k => (h.entry k j).scale (g.entry i k)))

theorem right {L : KV 4 → Matrix b c K} (g : Cheap d L) :
    Scheme d n (fun c k x => f c k x * L x) (fun x ξ M => p x ξ M * L x) :=
  matrix (fun i j => sum (fun k => (h.entry i k).smulRight (g.entry k j)))

end Matrix

theorem outer [Fintype a] [Fintype b] {f : Op (b → K)} {p} (h : Scheme d n f p)
    {L : KV 4 → a → K} (g : Cheap d L) :
    Scheme d n (fun c k x => vecMulVec (L x) (f c k x))
      (fun x ξ M => vecMulVec (L x) (p x ξ M)) :=
  matrix (fun i j => (h.apply j).scale (g.apply i))

theorem outerRight [Fintype a] [Fintype b] {f : Op (a → K)} {p} (h : Scheme d n f p)
    {L : KV 4 → b → K} (g : Cheap d L) :
    Scheme d n (fun c k x => vecMulVec (f c k x) (L x))
      (fun x ξ M => vecMulVec (p x ξ M) (L x)) :=
  matrix (fun i j => (h.apply i).smulRight (g.apply j))

theorem two : Price 0 (2 : K) := .ofNat 2

theorem inv2 : Price 0 (2⁻¹ : K) := by
  exact Price.one.of_abs_le (by norm_num)

theorem half {f : Op K} {p} (h : Scheme d n f p) :
    Scheme d n (fun c k x => f c k x / 2) (fun x ξ M => p x ξ M / 2) := by
  simp only [div_eq_mul_inv]
  exact h.smulRight (.const inv2)

theorem even {f : Op (Mat K)} {p} (h : Scheme d n f p) :
    Scheme d n (fun c k x => evenM (f c k x)) (fun x ξ M => evenM (p x ξ M)) :=
  (h.add h.transpose).smul inv2

theorem trace {f : Op (Mat K)} {p} (h : Scheme d n f p) :
    Scheme d n (fun c k x => (f c k x).trace) (fun x ξ M => (p x ξ M).trace) :=
  sum (fun i => h.entry i i)

variable [FrameTheory]

theorem Q : Cheap d roundQ :=
  ⟨FrameTheory.velvet.roundQ, fun _ _ => by simp [roundQ, sdir, srad, shiftT]⟩

theorem tf {f : Op (Mat K)} {p} (h : Scheme d n f p) :
    Scheme d n (fun c k x => Wall.tf x (f c k x)) (fun x ξ M => Wall.tf x (p x ξ M)) :=
  have a := ((h.left Q).right Q).even
  a.sub (a.trace.half.smulRight Q)

theorem dir : Cheap d AxK.sdir :=
  ⟨FrameTheory.velvet.direction, fun _ _ => by simp [sdir, srad, shiftT]⟩

theorem star {f : Op (Vec K)} {p} (h : Scheme d n f p) :
    Scheme d n (fun c k x => crossProduct (sdir x) (f c k x))
      (fun x ξ M => crossProduct (sdir x) (p x ξ M)) := by
  have a i j := ((h.apply j).scale (dir.apply i)).sub ((h.apply i).scale (dir.apply j))
  apply pi; intro i
  fin_cases i
  · exact a 1 2
  · exact a 2 0
  · exact a 0 1

omit [FrameTheory] in
theorem cheapTurn (hd : d.Framed) : Cheap d (fun _ => d.turn) := by
  have gen : Price 0 (rotGen : Mat K) := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact .zero | exact .one | exact Price.one.neg
  have turn : Price 0 d.turn := (hd.spin.smul gen).mono (by norm_num)
  exact ⟨.const turn, fun _ _ => rfl⟩

variable [ArcTheory] (hd : d.Framed)
include hd

theorem grad {f : Op K} {p} (h : Scheme d n f p) :
    Scheme d (n+1) (fun c k => Wall.grad (f c k))
      (fun x ξ M => p x ξ M • freq x ξ) :=
  pi (fun i => (h.der hd (.angle i)).sym (fun _ _ _ _ => mul_comm ..))

theorem dot {f : Op K} {p} (h : Scheme d n f p) :
    Scheme d (n+1) (fun c k => Wall.dot d (f c k))
      (fun x ξ M => tau d x ξ * p x ξ M) :=
  h.der hd .time

theorem divV {f : Op (Vec K)} {p} (h : Scheme d n f p) :
    Scheme d (n+1) (fun c k => Wall.divV (f c k))
      (fun x ξ M => freq x ξ ⬝ᵥ p x ξ M) :=
  sum (fun i => (h.der hd (.angle i)).apply i)

theorem stretch {f : Op (Vec K)} {p} (h : Scheme d n f p) :
    Scheme d (n+1) (fun c k => Wall.stretch (f c k))
      (fun x ξ M => Wall.tf x (vecMulVec (freq x ξ) (p x ξ M))) :=
  tf (matrix (fun i j => (h.der hd (.angle i)).apply j))
variable {f : Op (Mat K)} {p : Sym (Mat K)}

theorem dotM (h : Scheme d n f p) :
    Scheme d (n+1) (fun c k => Wall.dotM d (f c k))
      (fun x ξ M => tau d x ξ • p x ξ M) :=
  have g := ((h.left (cheapTurn hd)).sub (h.right (cheapTurn hd))).smul hd.rate_inv
  ((h.der hd .time).add (g.raise (Nat.lt_succ_self n))).sym (fun _ _ _ _ => add_zero _)

theorem divM (h : Scheme d n f p)
    (hp : ∀ x ∈ Around, ∀ ξ M, roundQ x * (p x ξ M)ᵀ = p x ξ M) :
    Scheme d (n+1) (fun c k => Wall.divM (f c k))
      (fun x ξ M => p x ξ M *ᵥ freq x ξ) := by
  refine ((sum (fun i => (h.der hd (.angle i)).row i)).mv Q).sym ?_
  intro x hx ξ M
  have e : ∑ i, (freq x ξ i • p x ξ M) i = (p x ξ M)ᵀ *ᵥ freq x ξ := by
    rw [mulVec_transpose]
    ext j; rw [Finset.sum_apply]; rfl
  change roundQ x *ᵥ ∑ i, (freq x ξ i • p x ξ M) i = _
  rw [e, mulVec_mulVec, hp _ hx]

end Scheme

/-! ## The stencil of the TT builder

The core and soft parts need only degree counting: by construction the symbol is
read on the hard channel. The nontrivial computation for the hard part is the
intermediate strain-like `hardY`: two more derivatives of projected input,
with symbol the scalar `pitch` times that projection (`Y`; uses `Pole.tf_dy`).
-/

structure Loom (d : Drum K) (f : Op (Facet K)) (p : Sym (Facet K)) : Prop where
  time : Scheme d 4 (fun c k x => (f c k x).1) (fun x ξ M => (p x ξ M).1)
  mix : Scheme d 4 (fun c k x => (f c k x).2.1) (fun x ξ M => (p x ξ M).2.1)
  shear : Scheme d 4 (fun c k x => (f c k x).2.2) (fun x ξ M => (p x ξ M).2.2)

namespace Loom

theorem add {f g p} (h : Loom d f 0) (g' : Loom d g p) :
    Loom d (fun c k x => f c k x + g c k x) p :=
  ⟨(h.time.add g'.time).sym (fun _ _ _ _ => zero_add _),
    (h.mix.add g'.mix).sym (fun _ _ _ _ => zero_add _),
    (h.shear.add g'.shear).sym (fun _ _ _ _ => zero_add _)⟩

variable [FrameTheory] (hd : d.Framed)
include hd

theorem core [ElemTheory] : Loom d (fun c _ => central d c) 0 := by
  simp only [show central d = _ from funext fun c => funext fun x => central_unwind d c x]
  refine ⟨Scheme.leaf .energy, ?_, Scheme.zero⟩
  have h : Scheme d 4 (fun c _ _ => c.2) 0 :=
    .pi (fun i => Scheme.leaf (.spin i))
  exact (h.mv (cheap_unwind hd)).star.sym (by simp)

variable [ArcTheory]

private theorem lap0 {f : Op K} (h : Scheme d n f 0) :
    Scheme d (n+2) (fun c k => lap (f c k)) 0 :=
  ((h.grad hd).divV hd).neg.sym (by simp)

private theorem helm0 {f : Op K} (h : Scheme d n f 0) :
    Scheme d (n+2) (fun c k => lapTwo (f c k)) 0 :=
  ((lap0 hd h).sub ((h.smul Scheme.two).raise (by omega))).sym (by simp)

private theorem dot0 {f : Op K} (h : Scheme d n f 0) :
    Scheme d (n+1) (fun c k => dot d (f c k)) 0 :=
  (h.dot hd).sym (by simp)

theorem soft : Loom d (fun _ k => Wall.soft d (fun x => (k x).1.1) (fun x => (k x).1.2)) 0 := by
  have a : Scheme d 0 (fun _ k x => (k x).1.1) 0 := Scheme.leaf .softA
  have b : Scheme d 0 (fun _ k x => (k x).1.2) 0 := Scheme.leaf .softB
  refine ⟨lap0 hd (helm0 hd a), ?_, ?_⟩
  · exact (((helm0 hd (dot0 hd a)).neg.grad hd).add
      (((helm0 hd b).grad hd).star.raise (by decide))).sym (by simp)
  · have p := ((dot0 hd (dot0 hd a)).smul Scheme.two).add (lap0 hd a)
    have q := (dot0 hd b).smul Scheme.two.neg
    refine (((p.grad hd).add ((q.grad hd).star.raise (by decide))).stretch hd).sym ?_
    intro x hx ξ M
    simp [wall_tf hx]

omit hd [ArcTheory] in
theorem tf_proj {x} (hx : x ∈ Around) (M) :
    roundQ x * (tf x M)ᵀ = tf x M := by
  have hm := (pole hx).stf_tf M
  rw [wall_tf hx, hm.symm]
  exact hm.left

omit [ArcTheory] in
theorem pitch_eq {x} (hx : x ∈ Around) (ξ M) :
    tau d x ξ • tau d x ξ • tf x M -
      tf x (vecMulVec (freq x ξ) (tf x M *ᵥ freq x ξ)) = pitch d x ξ • tf x M := by
  have hf : (pole hx).Tan (freq x ξ) := by
    change sdir x ⬝ᵥ (Drum.angularBasis x *ᵥ ξ) = _
    rw [dotProduct_mulVec, ← mulVec_transpose, (hd.velvet.regularAt hx).frame.tangent_sdir,
      zero_dotProduct]
  rw [wall_tf hx, wall_tf hx, Pole.tf_dy ((pole hx).stf_tf M) hf, pitch]
  module

def hardP : Op (Mat K) := fun _ k x => tf x (k x).2

def hardY (d : Drum K) : Op (Mat K) := fun c k =>
  dotM d (dotM d (hardP c k)) - stretch (divM (hardP c k)) + hardP c k

omit hd [ArcTheory] in
theorem P : Scheme d 1 hardP (fun x _ M => tf x M) :=
  Scheme.tf (.matrix (fun i j => Scheme.leaf (.hard i j)))

theorem Y : Scheme d 3 (hardY d) (fun x ξ M => pitch d x ξ • tf x M) :=
  ((((P.dotM hd).dotM hd).sub ((P.divM hd (fun _ hx _ => tf_proj hx)).stretch hd)).add
    (P.raise (by decide))).sym (fun x hx ξ M => (add_zero _).trans (pitch_eq hd hx ξ M))

theorem hard : Loom d (fun _ k => Wall.hard d (fun x => (k x).2)) (facetSymbol d) := by
  have j := (P.divM hd (fun _ hx _ => tf_proj hx)).divV hd
  refine ⟨j.dot hd, ?_, ((Y hd).dotM hd).sym (fun _ _ _ _ => (mul_smul ..).symm)⟩
  have dy := (Y hd).divM hd (by
    intro x hx ξ M
    simp only [transpose_smul, Matrix.mul_smul, tf_proj hx])
  refine (dy.add ((j.grad hd).smul Scheme.inv2)).sym ?_
  simp only [facetSymbol, smul_mulVec]
  intros; module

theorem make [ElemTheory] : Loom d (Wall.make d) (facetSymbol d) :=
  ((core hd).add (soft hd)).add (hard hd)

end Loom

namespace Cheap

theorem transpose {m n : Type} {f : KV 4 → Matrix m n K}
    (h : Cheap d f) : Cheap d (fun x => (f x)ᵀ) :=
  pi (fun i => pi (fun j => h.entry j i))

theorem dy {m n : Type} {f : KV 4 → m → K} {g : KV 4 → n → K}
    (h : Cheap d f) (g' : Cheap d g) :
    Cheap d (fun x => vecMulVec (f x) (g x)) :=
  pi (fun i => pi (fun j => (h.apply i).mul (g'.apply j)))

theorem time (hd : d.Framed) : Cheap d (fun _ => d.dtime) := by
  refine ⟨.const (fun i => ?_), fun _ _ => rfl⟩
  fin_cases i
  exact hd.rate
  all_goals exact .zero

theorem angle [FrameTheory] (hd : d.Framed) : Cheap d d.dangle :=
  ⟨hd.velvet.dangle, fun _ _ => by simp [Drum.dangle, sdir, srad, shiftT]⟩

variable [FrameTheory]

omit [FrameTheory] in
theorem X_shift (x t) : Drum.X (shiftT t x) = Drum.X x := by
  simp [Drum.X, sdir, srad, shiftT]

theorem X : Cheap d Drum.X :=
  ⟨FrameTheory.velvet.X, fun _ _ => X_shift ..⟩

theorem blank (hd : d.Framed) : Cheap d (fun x => (d.blank x)⁻¹) :=
  ⟨hd.velvet.blank_inv, fun _ _ => by simp [Drum.blank, AxK.dr, sdir, srad, shiftT]⟩

theorem coframe (hd : d.Framed) : Cheap d (fun x => d.coframe x 0) := by
  refine ⟨hd.velvet.coframe, fun _ _ => funext fun i => ?_⟩
  rw [Drum.coframe, ← difZ_shift]
  simp only [X_shift]
  rfl

omit [FrameTheory] in
theorem form : Cheap d (fun _ => Drum.form (α:=K)) := by
  refine ⟨.const (fun i j => ?_), fun _ _ => rfl⟩
  by_cases h : i = j
  · rw [Drum.form, h, diagonal_apply_eq]
    split
    exact Price.one.neg
    exact .one
  · rw [Drum.form, diagonal_apply_ne _ h]
    exact .zero

end Cheap

variable [FrameTheory]

theorem Loom.dress (hd : d.Framed) {f p} (h : Loom d f p) :
    Scheme d 4 (fun c k x => Wall.dress d x (f c k x)) (fun x ξ M => Wall.dress d x (p x ξ M)) :=
  have t := Cheap.time hd
  have l := Cheap.angle hd
  have v := h.mix.mv l.transpose
  have w := h.shear.add (h.time.half.smulRight Scheme.Q)
  (((h.time.smulRight (t.dy t)).add (v.outer t)).add (v.outerRight t)).add
    ((w.left l.transpose).right l)

namespace Scheme

theorem slope (hd : d.Framed) {f : Op (Sq 4 K)} {p} (h : Scheme d n f p) :
    Scheme d n (fun c k x => d.slope x (f c k x)) (fun x ξ M => d.slope x (p x ξ M)) := by
  have r : Price 0 (3/2 : K) := two.of_abs_le (by norm_num)
  apply pi; intro i
  have g := sum (fun j => ((h.left (Cheap.blank hd)).entry j i).smulRight ((Cheap.coframe hd).apply j))
  exact (((g.outer Cheap.X).sub (g.outerRight Cheap.X)).right Cheap.form).smul r

theorem stress [ArcTheory] [ElemTheory] (hd : d.Framed) :
    Scheme d 4 (Wall.stress d) (symbol d) :=
  (Loom.make hd).dress hd

omit [FrameTheory] in
theorem stencil (hd : d.Framed) {f : Op A} {p} (h : Scheme d 4 f p) :
    ∃ s : Stencil A, s.Realizes d f ∧ ∀ x ∈ Around, ∀ ξ M, s.symbol d 4 x ξ M = p x ξ M :=
  let ⟨s,o,a,e,g⟩ := h
  ⟨s,⟨hd,o,a,fun hx c _ hk => e _ hx c _ hk⟩,fun _ hx ξ M => (g _ hx ξ M).symm⟩

end Scheme

end

open ZoomCalc Drums

theorem ward [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] : Ward where
  stress_tt hd _ hx c := stress_tt hd hx c
  make_tt hd _ hx c := make_tt hd hx c
  stress hd := (Scheme.stress hd).stencil hd
  initial hd := ((Scheme.stress hd).slope hd).stencil hd
  symbol_polar hd _ hx := (Seat.of_wall hd hx).symbol_polar
  symbol_onto hd _ hx := (Seat.of_wall hd hx).symbol_onto
  stress_pull hd _ hx := stress_pull hd hx

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Silk.ward

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk
