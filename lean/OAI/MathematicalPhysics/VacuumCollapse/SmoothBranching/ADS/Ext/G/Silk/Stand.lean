module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# The algebra of actual cylinder fields

Restrict ambient holomorphic functions to a portion of a wall cylinder.
These restrictions form a `Cyl`, the abstract differential algebra of
the preceding file. We'll use the same construction for local identities
and for estimates on global slabs. In the latter case we add a liftability
requirement to the definition of the algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Matrix
open Drums (FrameTheory)
open Wall AxK Filter

variable [Zoom]

structure Stand where
  d : Drum K
  framed : d.Framed
  S : Set (KV 4)
  around : S ⊆ Around
  p : ℝ
  width : 0 ≤ p
  thick {x y} : x ∈ S → y ∈ disc p x → z y = z x → y ∈ S
  lifting : Prop

namespace Stand
variable {s : Stand}

structure Good {A R : Type} [Arcs A] [Reps A R] (s : Stand) (f : KV 4 → A) : Prop where
  hol {x} : x ∈ s.S → Hol f (disc s.p x)
  lifts : s.lifting → LiftsOn f s.S

variable {f g : KV 4 → K}

theorem good_const (s : Stand) (t : K) : s.Good (fun _ => t) :=
  ⟨fun _ => .const _, fun _ => .const _⟩

theorem Good.add (h : s.Good f) (g' : s.Good g) : s.Good (fun x => f x + g x) :=
  ⟨fun hx => (h.hol hx).add (g'.hol hx), fun a => (h.lifts a).add (g'.lifts a)⟩

theorem Good.mul (h : s.Good f) (g' : s.Good g) : s.Good (fun x => f x * g x) :=
  ⟨fun hx => (h.hol hx).mul (g'.hol hx), fun a => (h.lifts a).mul (g'.lifts a)⟩

theorem Good.neg (h : s.Good f) : s.Good (fun x => -f x) :=
  ⟨fun hx => (h.hol hx).neg, fun a => (h.lifts a).neg⟩

def algebra (s : Stand) : Subalgebra K (s.S → K) where
  carrier := {f | ∃ g, s.Good g ∧ ∀ x, g x.val = f x}
  add_mem' := by
    rintro _ _ ⟨f,h,e⟩ ⟨g,h',e'⟩
    exact ⟨_,h.add h', fun x => congrArg₂ (· + ·) (e x) (e' x)⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,e⟩ ⟨g,h',e'⟩
    exact ⟨_,h.mul h', fun x => congrArg₂ (· * ·) (e x) (e' x)⟩
  algebraMap_mem' t := ⟨_, s.good_const t, fun _ => rfl⟩

def R (s : Stand) := ↥(s.algebra)

instance : CommRing s.R := inferInstanceAs (CommRing s.algebra)
instance : Algebra K s.R := inferInstanceAs (Algebra K s.algebra)

def ev (x : s.S) : s.R →ₐ[K] K where
  toFun f := f.1 x
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

theorem ext {a b : s.R} (e : ∀ x, ev x a = ev x b) : a = b :=
  Subtype.ext (funext e)

structure Shows (f : KV 4 → K) (a : s.R) : Prop where
  hol {x} : x ∈ s.S → Hol f (disc s.p x)
  eval (x : s.S) : f x = ev x a

def Good.pack (h : s.Good f) : s.R := ⟨fun x => f x, _, h, fun _ => rfl⟩

theorem Good.shows (h : s.Good f) : Shows f h.pack := ⟨h.hol, fun _ => rfl⟩

theorem exists_show (a : s.R) : ∃ f, Shows f a :=
  let ⟨_,h,e⟩ := a.property
  ⟨_, h.hol,e⟩

variable {a b : s.R}

theorem Shows.good (h : Shows f a) : s.Good f :=
  let ⟨_,g,e⟩ := a.property
  ⟨h.hol, fun v => (g.lifts v).congr (fun x hx => (e ⟨x,hx⟩).trans (h.eval _).symm)⟩

theorem Shows.at_x (h : Shows f a) (x : s.S) : HolAt f x.val :=
  ⟨_,h.hol x.property⟩

def C (s : Stand) : K →ₐ[K] s.R := Algebra.ofId ..

theorem shows_const (s : Stand) (t : K) : Shows (fun _ => t) (s.C t) :=
  (s.good_const t).shows

theorem Shows.zero : Shows (fun _ => 0) (0 : s.R) :=
  ⟨fun _ => .const _, fun _ => rfl⟩

theorem Shows.add (h : Shows f a) (g' : Shows g b) : Shows (fun x => f x + g x) (a+b) :=
  ⟨fun hx => (h.hol hx).add (g'.hol hx), fun x => congrArg₂ (·+·) (h.eval x) (g'.eval x)⟩

theorem Shows.neg (h : Shows f a) : Shows (fun x => -f x) (-a) :=
  ⟨fun hx => (h.hol hx).neg, fun x => congrArg (-·) (h.eval x)⟩

theorem Shows.sub (h : Shows f a) (g' : Shows g b) : Shows (fun x => f x - g x) (a-b) :=
  ⟨fun hx => (h.hol hx).sub (g'.hol hx), fun x => congrArg₂ (·-·) (h.eval x) (g'.eval x)⟩

theorem Shows.mul (h : Shows f a) (g' : Shows g b) : Shows (fun x => f x * g x) (a*b) :=
  ⟨fun hx => (h.hol hx).mul (g'.hol hx), fun x => congrArg₂ (·*·) (h.eval x) (g'.eval x)⟩

theorem Shows.smul (h : Shows f a) (t : K) : Shows (fun x => t * f x) (t • a) :=
  (s.shows_const t).mul h

theorem Shows.sum {ι : Type} [Fintype ι] {f : ι → KV 4 → K} {a : ι → s.R}
    (h : ∀ i, Shows (f i) (a i)) :
    Shows (fun x => ∑ i, f i x) (∑ i, a i) :=
  ⟨fun hx => .sum (fun i _ => (h i).hol hx),
    fun x => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (h i).eval x⟩

theorem good_velvet {A R' : Type} [Prices A] [Arcs A] [Reps A R'] (s : Stand)
    {f : KV 4 → A} (h : Velvet f) : s.Good f :=
  ⟨fun hx => (h.hol (s.around hx)).mono (disc_anti s.width), fun _ => h.lift.mono s.around⟩

variable [FrameTheory] [ArcTheory]

/-- Tangential derivative respects restrictions. -/
theorem dif_congr {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f g : KV 4 → A} (l : Letter) (x : s.S)
    (hf : HolAt f x.val) (hg : HolAt g x.val)
    (e : ∀ y : s.S, f y = g y) : l.D s.d f x = l.D s.d g x := by
  have ax := s.around x.property
  rw [Letter.D, Letter.D, ← difZ_retract ax (l.tangent s.framed ax) hf,
    ← difZ_retract ax (l.tangent s.framed ax) hg]
  apply difZ_congr
  refine mem_nhdsZ.mpr ⟨s.p, fun _ hy => ?_⟩
  have ⟨t,u⟩ := retract_mem ax s.width hy
  exact e ⟨_, s.thick x.property t u⟩

variable [TransferTheory] [FilterTheory]

theorem Good.der (hf : s.Good f) (l : Letter) : s.Good (l.D s.d f) := by
  refine ⟨fun hx => l.hol s.framed (s.around hx) s.width (hf.hol hx), fun hv => ?_⟩
  let U := {v : KV 4 × KV 4 | v.1 ∈ s.S ∧ v.2 ∈ disc s.p v.1}
  have vx {v} (h : v ∈ U) := s.around h.1
  have vy {v} (h : v ∈ U) := disc_around (vx h) s.width h.2
  have hr : LiftsOn (fun v => retract (srad v.1) v.2) U := by
    have V := FrameTheory.velvet
    exact LiftsOn.id.snd.add (((V.radius.lift.comp (.fst .id) @vx).sub
      (V.radius.lift.comp (.snd .id) @vy)).smul (V.dr.lift.comp (.snd .id) @vy))
  have hd : LiftsOn (fun x => difZ (fun y => f (retract (srad x) y)) x (l.dir s.d x)) s.S := by
    refine .difZ_family (r := s.p) ((hf.lifts hv).comp hr ?_) ?_ .id
      ((l.velvet s.framed).lift.mono s.around)
    swap
    · intro x hx
      have ax := s.around hx
      exact (hf.hol hx).comp (hol_retract ax s.width _) (fun _ hy => (retract_mem ax s.width hy).1)
    · intro v h
      have ⟨r,w⟩ := retract_mem (vx h) s.width h.2
      exact s.thick h.1 r w
  refine hd.congr (fun _ hx => difZ_retract (s.around hx) (l.tangent s.framed (s.around hx)) ?_)
  exact ⟨_, hf.hol hx⟩

def derivVal (l : Letter) (a : s.R) : s.R :=
  (((exists_show a).choose_spec.good).der l).pack

private theorem derivEval (h : Shows f a) (l : Letter) (x : s.S) :
    ev x (derivVal l a) = l.D s.d f x :=
  let g := (exists_show a).choose_spec
  dif_congr l x (g.at_x x) (h.at_x x) (fun y => (g.eval y).trans (h.eval y).symm)

def der (s : Stand) (l : Letter) : Der s.R where
  toFun := derivVal l
  map_add' a b := by
    obtain ⟨_,h⟩ := exists_show a; obtain ⟨_,g⟩ := exists_show b
    apply ext; intro x
    rw [map_add, derivEval (h.add g), derivEval h, derivEval g]
    exact (h.at_x x).difZ_add (g.at_x x) _
  map_smul' t a := by
    obtain ⟨_,h⟩ := exists_show a
    apply ext; intro x
    rw [map_smul, derivEval (h.smul t), derivEval h]
    exact (((HasDifZ.const t).mul ((h.at_x x).hasDifZ _)).congr_value (by simp [Letter.D])).difZ
  map_one_eq_zero' := by
    change derivVal _ (1 : s.R) = _
    apply ext; intro x
    have h : Shows (fun _ => 1) (1 : s.R) := s.shows_const 1
    rw [derivEval h]; exact difZ_const ..
  leibniz' a b := by
    change derivVal l _ = a * derivVal l b + b * derivVal l a
    obtain ⟨_,h⟩ := exists_show a; obtain ⟨_,g⟩ := exists_show b
    apply ext; intro x
    rw [derivEval (h.mul g), map_add, map_mul, map_mul, derivEval h, derivEval g, ← h.eval, ← g.eval]
    exact ((((h.at_x x).hasDifZ _).mul ((g.at_x x).hasDifZ _)).congr_value (by unfold Letter.D; ring)).difZ

theorem Shows.der (h : Shows f a) (l : Letter) :
    Shows (l.D s.d f) (s.der l a) :=
  ⟨(h.good.der _).hol, fun x => (derivEval h l x).symm⟩

end Stand

section Bracket
variable {x : KV 4}

theorem slot_dif [ArcTheory] {f : KV 4 → K} {u : KV 4 → KV 4} (hf : HolAt f x)
    (hu : HolAt u x) (v) :
    difZ (fun y => difZ f y (u y)) x v =
      difZ (fun y => difZ f y (u x)) x v + difZ f x (difZ u x v) := by
  let H := hf.holAt_difZ (u x)
  let j := difZ u x v
  have p := ((HasDifZ.id.pair (hu.hasDifZ v)).comp H).difZ
  have q := (((HasDifZ.id (x := x) (v := v)).pair (HasDifZ.const (u x))).comp H).difZ
  have r := (((HasDifZ.const x).pair (HasDifZ.id (x := u x) (v := j))).comp H).difZ
  simp only at p q r
  rw [p,q, show (v,j) = (v, (0 : KV 4)) + ((0 : KV 4), j) from by simp, H.difZ_dir_add, ← r]
  exact congrArg (_ + ·) (((HasDifZ.id (x := u x) (v := j)).linear hf.difZLinear).difZ)

def rateB (d : Drum K) : Mat K := d.rate⁻¹ • d.turn

omit [Zoom] in
theorem axial_hat {A : Type} [Field A] (t : A) : t • rotGen = hat (vec3 0 0 t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotGen, hat]

theorem rateB_hat (d : Drum K) :
    rateB d = hat (vec3 0 0 (d.rate⁻¹ * d.spin)) := by
  rw [rateB, Drum.turn, smul_smul, axial_hat]

theorem rateB_T (d : Drum K) : (rateB d)ᵀ = -rateB d := by rw [rateB_hat, hatT]

theorem tick_zero (d : Drum K) (x) : tick d x 0 = d.rate⁻¹ := by simp [tick, dt, axis]

theorem tan_zero (x : KV 4) (i) : tangent x i 0 = 0 := rfl

def boostSpace : KV 3 →ₗ[K] KV 4 where
  toFun := ktx 0
  map_add' u v := by rw [← ktx_add, add_zero]
  map_smul' a u := by rw [← ktx_smul, mul_zero, RingHom.id_apply]

theorem tick_decomp (d : Drum K) (x) :
    tick d x = d.rate⁻¹ • dt - boostSpace (rateB d *ᵥ ksp x) := by
  have h : axis x = boostSpace ((rotGen : Mat K) *ᵥ ksp x) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change _ = ktx 0 (rotGen *ᵥ ksp x) j.succ
      rw [ktx_succ]
      fin_cases j <;> simp [axis, mulVec, dotProduct, Fin.sum_univ_three, rotGen] <;> rfl
  rw [tick, rateB, Drum.turn, smul_mulVec, smul_mulVec, map_smul, map_smul, ← h, smul_sub]

theorem dif_tick (d : Drum K) (x) (i) :
    difZ (tick d) x (tangent x i) =
      -boostSpace (srad x • (rateB d *ᵥ roundQ x i)) := by
  have h : HasDifZ ksp x (tangent x i) (srad x • roundQ x i) := by
    rw [show _ = ksp (tangent x i) from (ksp_ktx ..).symm]
    let L : KV 4 →ₗ[K] KV 3 := LinearMap.pi fun i => LinearMap.proj i.succ
    exact HasDifZ.id.linear L
  rw [funext (tick_decomp d), ← mulVec_smul, ← zero_sub (boostSpace _)]
  exact ((HasDifZ.const _).sub ((h.linear (rateB d).mulVecLin).linear boostSpace)).difZ

theorem Qrow (x : KV 4) (i) :
    roundQ x i = (1 : Mat K) i - sdir x i • sdir x := rfl

variable [FrameTheory] {d : Drum K} (hd : d.Framed) (hx : x ∈ Around)
include hd hx

theorem dir_angle (i) :
    difZ sdir x (tangent x i) = roundQ x i := by
  have f := (hd.velvet.regularAt hx).frame
  rw [f.difZ_sdir, tan_zero, zero_smul, sub_zero, f.angle_tangent]

theorem dir_tick :
    difZ sdir x (tick d x) = -(rateB d *ᵥ sdir x) := by
  have f := (hd.velvet.regularAt hx).frame
  rw [f.difZ_sdir, tick_zero, f.angle_tick, zero_sub, rateB, smul_mulVec]

variable [ArcTheory]

omit hd in
theorem dif_tan {v} (hv : dr x ⬝ᵥ v = 0) (i) :
    difZ (fun y => tangent y i) x v =
      -boostSpace (srad x • ((difZ sdir x v i) • sdir x + sdir x i • difZ sdir x v)) := by
  have h := ((FrameTheory.velvet.direction.hol hx).at_disc mem_disc_self).hasDifZ v
  unfold tangent
  simp_rw [Qrow]
  refine ((((hasDifZ_srad hx v).smul ((HasDifZ.const ((1 : Mat K) i)).sub
    ((h.apply i).smul h))).linear boostSpace).congr_value ?_).difZ
  rw [hv, zero_smul, zero_add, zero_sub, smul_neg, map_neg]

theorem bracket {f : KV 4 → K} (hf : HolAt f x) (l m : Letter) :
    l.D d (m.D d f) x - m.D d (l.D d f) x =
      difZ f x (difZ (m.dir d) x (l.dir d x) - difZ (l.dir d) x (m.dir d x)) := by
  have h (k : Letter) : HolAt (k.dir d) x := ⟨_,(k.velvet hd).hol hx⟩
  unfold Letter.D
  rw [slot_dif hf (h m), slot_dif hf (h l), hf.difZ_dir_sub, hf.difZ_comm, add_sub_add_left_eq_sub]

theorem bracket_angle {f : KV 4 → K} (hf : HolAt f x) (i j) :
    let l := Letter.angle i
    let m := Letter.angle j
    l.D d (m.D d f) x - m.D d (l.D d f) x =
      sdir x i * m.D d f x - sdir x j * l.D d f x := by
  dsimp only
  rw [bracket hd hx hf]
  suffices e :
      difZ (fun y => tangent y j) x (tangent x i) - difZ (fun y => tangent y i) x (tangent x j) =
        sdir x i • tangent x j - sdir x j • tangent x i by
    refine (congrArg (difZ f x) e).trans ?_
    rw [hf.difZ_dir_sub, hf.difZ_dir_smul, hf.difZ_dir_smul]
    rfl
  have h := (hd.velvet.regularAt hx).frame.dr_tangent
  rw [dif_tan hx (h i), dif_tan hx (h j), dir_angle hd hx, dir_angle hd hx]
  have e : roundQ x i j = roundQ x j i :=
    congrArg (fun M => M j i) (pole hx).QT
  rw [e]
  rw [neg_sub_neg, ← map_sub, ← smul_sub, add_sub_add_left_eq_sub, smul_sub, map_sub,
    smul_comm (srad x) (sdir x i), smul_comm (srad x) (sdir x j), map_smul, map_smul _ (sdir x j)]
  rfl

omit [ArcTheory] [FrameTheory] hd hx in
theorem sum_tangent (x : KV 4) (v : KV 3) :
    ∑ j, v j • tangent x j =
      boostSpace (srad x • ((roundQ x)ᵀ *ᵥ v)) := by
  change (∑ j, v j • boostSpace (srad x • roundQ x j)) = _
  simp_rw [← map_smul, ← map_sum, smul_comm _ (srad x), ← Finset.smul_sum]
  rw [mulVec_transpose, vecMul_eq_sum]

theorem bracket_tick {f : KV 4 → K} (hf : HolAt f x) (i) :
    (Letter.angle i).D d (Letter.time.D d f) x =
      Letter.time.D d ((Letter.angle i).D d f) x +
        ∑ j, rateB d i j * (Letter.angle j).D d f x := by
  rw [add_comm, ← sub_eq_iff_eq_add, bracket hd hx hf]
  suffices e : difZ (tick d) x (tangent x i) - difZ (fun y => tangent y i) x (tick d x) =
      ∑ j, rateB d i j • tangent x j by
    refine (congrArg (difZ f x) e).trans ?_
    simp only [hf.difZ_dir_sum, hf.difZ_dir_smul]; rfl
  rw [dif_tick, dif_tan hx (hd.velvet.regularAt hx).frame.dr_tick, dir_tick hd hx, sum_tangent]
  rw [neg_sub_neg, ← map_sub, ← smul_sub]
  refine congrArg (fun v => boostSpace (srad x • v)) ?_
  have e : rateB d *ᵥ (1 : Mat K) i = -(rateB d i) := by
    rw [← vecMul_transpose, rateB_T]
    exact congrArg (fun M => M i) (Matrix.one_mul (-rateB d))
  rw [Qrow, mulVec_sub, e, mulVec_smul, Pi.neg_apply, neg_smul, smul_neg]
  have j : (roundQ x)ᵀ *ᵥ rateB d i =
      rateB d i - (rateB d *ᵥ sdir x) i • sdir x := by
    rw [roundQ, transpose_sub, transpose_vecMulVec, transpose_one, sub_mulVec, dy_app, one_mulVec,
      dotProduct_comm]
    rfl
  rw [j]
  abel

end Bracket

namespace Stand
variable [FrameTheory] (s : Stand)

def n : Vec s.R := fun i =>
  (s.good_velvet (FrameTheory.velvet.direction.apply i)).pack

theorem n_show (i) : Shows (fun x => sdir x i) (s.n i) :=
  (s.good_velvet (FrameTheory.velvet.direction.apply i)).shows

def pole : Pole s.R where
  n := s.n
  unit := by
    refine ext (fun x => ?_)
    simp only [dotProduct, map_sum, map_mul, map_one]
    exact sdir_unit (s.around x.property)

theorem shows_Q (i j) : Shows (fun x => roundQ x i j) (s.pole.Q i j) := by
  have h : Shows (fun _ => (1 : Mat K) i j) ((1 : Mat s.R) i j) := by
    simp only [one_apply]
    split
    · exact s.shows_const 1
    · exact .zero
  exact h.sub ((s.n_show i).mul (s.n_show j))

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Dn (i) : vD (s.der (.angle i)) s.n = s.pole.Q i := by
  funext j
  change s.der (.angle i) (s.n j) = _
  refine ext (fun x => ?_)
  rw [← ((s.n_show j).der _).eval, ← (s.shows_Q i j).eval, Letter.D]
  have h : HolAt sdir x.val := ⟨_,FrameTheory.velvet.direction.hol (s.around x.property)⟩
  rw [((h.hasDifZ _).apply j).difZ]
  exact congrFun (dir_angle s.framed (s.around x.property) i) j

theorem Tn (i) :
    s.der .time (s.n i) + ∑ j, s.C (rateB s.d i j) * s.n j = 0 := by
  refine ext (fun x => ?_)
  rw [map_add, ← ((s.n_show i).der _).eval, Letter.D]
  have h : HolAt sdir x.val := ⟨_,FrameTheory.velvet.direction.hol (s.around x.property)⟩
  rw [((h.hasDifZ _).apply i).difZ]
  simp only [map_sum, map_mul, map_zero]
  rw [Letter.dir, dir_tick s.framed (s.around x.property), Pi.neg_apply, neg_add_eq_zero]
  rfl

theorem der_tangent (a : s.R) : ∑ i, s.n i * s.der (.angle i) a = 0 := by
  refine ext (fun x => ?_)
  obtain ⟨f,h⟩ := exists_show a
  simp only [map_sum, map_mul, map_zero, ← (h.der _).eval]
  let p := Silk.pole (s.around x.property)
  change ∑ i, p.n i • difZ f x.val (tangent x i) = 0
  simp_rw [← (h.at_x x).difZ_dir_smul, ← (h.at_x x).difZ_dir_sum, sum_tangent]
  change difZ f _ (boostSpace (_ • (p.Qᵀ *ᵥ p.n))) = _
  rw [p.QT, p.Qn, smul_zero, map_zero]
  exact map_zero (h.at_x x).difZLinear

theorem DD (a : s.R) (i j) :
    s.der (.angle i) (s.der (.angle j) a) - s.der (.angle j) (s.der (.angle i) a) =
      s.n i * s.der (.angle j) a - s.n j * s.der (.angle i) a := by
  obtain ⟨_,h⟩ := exists_show a
  refine ext (fun x => ?_)
  simp only [map_sub, map_mul, ← (h.der _).eval, ← ((h.der _).der _).eval]
  exact bracket_angle s.framed (s.around x.property) (h.at_x x) i j

theorem DT (a : s.R) (i) : s.der (.angle i) (s.der .time a) =
    s.der .time (s.der (.angle i) a) + ∑ j, s.C (rateB s.d i j) * s.der (.angle j) a := by
  obtain ⟨_,h⟩ := exists_show a
  refine ext (fun x => ?_)
  simp only [map_add, map_sum, map_mul, ← (h.der _).eval, ← ((h.der _).der _).eval]
  exact bracket_tick s.framed (s.around x.property) (h.at_x x) i

theorem der_C (l) (t) : s.der l (s.C t) = 0 :=
  (s.der l).map_algebraMap _

/-- The concrete cylinder, using holomorphic functions restricted to the stand. -/
def cyl : Cyl s.R where
  toPole := s.pole
  D i := s.der (.angle i)
  T := s.der .time
  B := (rateB s.d).map s.C
  skew := by
    rw [rateB_hat]
    generalize vec3 _ _ _ = w
    refine ⟨fun i => s.C (w i), ?_⟩
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [hat]
  DB _ := Matrix.ext fun _ _ => s.der_C _ _
  Dn := s.Dn
  Tn := funext s.Tn
  tangent := s.der_tangent
  DD := s.DD
  DT := s.DT

end Stand

/-! ## Comparing cylinder quantities to ambient formulas -/

namespace Stand
variable {s : Stand}

def valV (x : s.S) (v : Vec s.R) : Vec K := fun i => ev x (v i)
def valM (x : s.S) (W : Mat s.R) : Mat K := W.map (ev x)

theorem val_dot (x : s.S) (v w) : ev x (v ⬝ᵥ w) = valV x v ⬝ᵥ valV x w := by
  simp [valV, dotProduct]

theorem val_mv (x : s.S) (W v) : valV x (W *ᵥ v) = valM x W *ᵥ valV x v :=
  funext fun _ => val_dot x _ _

theorem val_mul (x : s.S) (W N) : valM x (W * N) = valM x W * valM x N :=
  Matrix.ext fun i j => val_dot x (W i) (N.col j)

def ShowsV (F : KV 4 → Vec K) (u : Vec s.R) : Prop :=
  ∀ i, Shows (fun x => F x i) (u i)

def ShowsM (F : KV 4 → Mat K) (W : Mat s.R) : Prop :=
  ∀ i j, Shows (fun x => F x i j) (W i j)

section Vector
variable {F G : KV 4 → Vec K} {u v : Vec s.R}

theorem ShowsV.eval (h : ShowsV F u) (x : s.S) : F x = valV x u :=
  funext fun i => (h i).eval x

theorem ShowsV.hol (h : ShowsV F u) {x} (hx : x ∈ s.S) : Hol F (disc s.p x) :=
  fun _ h₁ h₂ i => (h i).hol hx h₁ h₂

theorem ShowsV.zero : ShowsV (fun _ => 0) (0 : Vec s.R) := fun _ => Shows.zero

theorem ShowsV.add (h : ShowsV F u) (g : ShowsV G v) :
    ShowsV (fun x => F x + G x) (u+v) := fun i => (h i).add (g i)

theorem ShowsV.sub (h : ShowsV F u) (g : ShowsV G v) :
    ShowsV (fun x => F x - G x) (u-v) := fun i => (h i).sub (g i)

theorem ShowsV.smul (h : ShowsV F u) (t : K) :
    ShowsV (fun x => t • F x) (t • u) := fun i => (h i).smul t

theorem ShowsV.dotProduct (h : ShowsV F u) (g : ShowsV G v) :
    Shows (fun x => F x ⬝ᵥ G x) (u ⬝ᵥ v) :=
  Shows.sum (fun i => (h i).mul (g i))

theorem Good.apply {A R' ι : Type} [Arcs A] [Reps A R'] {f : KV 4 → ι → A} (h : s.Good f)
    (i : ι) : s.Good (fun x => f x i) :=
  ⟨fun hx _ a b => h.hol hx a b i, fun t => (h.lifts t).apply i⟩

def Good.packV (h : s.Good F) : Vec s.R := fun i => (h.apply i).pack

theorem Good.showsV (h : s.Good F) : ShowsV F h.packV := fun i => (h.apply i).shows

end Vector

variable {M N : KV 4 → Mat K} {W U : Mat s.R}
variable {F : KV 4 → Vec K} {u : Vec s.R}

theorem ShowsM.eval (h : ShowsM M W) (x : s.S) : M x = valM x W :=
  Matrix.ext fun i j => (h i j).eval x

theorem ShowsM.hol (h : ShowsM M W) {x} (hx : x ∈ s.S) : Hol M (disc s.p x) :=
  fun _ a b i j => (h i j).hol hx a b

theorem ShowsM.zero : ShowsM (fun _ => 0) (0 : Mat s.R) := fun _ _ => Shows.zero

theorem ShowsM.add (h : ShowsM M W) (g : ShowsM N U) :
    ShowsM (fun x => M x + N x) (W+U) := fun i j => (h i j).add (g i j)

theorem ShowsM.sub (h : ShowsM M W) (g : ShowsM N U) :
    ShowsM (fun x => M x - N x) (W-U) := fun i j => (h i j).sub (g i j)

theorem ShowsM.smul (h : ShowsM M W) (t : K) :
    ShowsM (fun x => t • M x) (t • W) := fun i j => (h i j).smul t

theorem Shows.scale {f : KV 4 → K} {a : s.R} (h : Shows f a) (g : ShowsM M W) :
    ShowsM (fun x => f x • M x) (a • W) := fun i j => h.mul (g i j)

theorem ShowsM.mv (h : ShowsM M W) (g : ShowsV F u) :
    ShowsV (fun x => M x *ᵥ F x) (W *ᵥ u) :=
  fun i => Shows.sum (fun j => (h i j).mul (g j))

theorem ShowsM.mul (h : ShowsM M W) (g : ShowsM N U) :
    ShowsM (fun x => M x * N x) (W*U) :=
  fun i j => Shows.sum (fun k => (h i k).mul (g k j))

theorem ShowsM.tr (h : ShowsM M W) : Shows (fun x => (M x).trace) W.trace :=
  Shows.sum (fun i => h i i)

theorem ShowsM.transpose (h : ShowsM M W) :
    ShowsM (fun x => (M x)ᵀ) Wᵀ := fun i j => h j i

theorem Good.entry {A R' m n : Type} [Arcs A] [Reps A R'] {f : KV 4 → Matrix m n A}
    (h : s.Good f) (i j) : s.Good (fun x => f x i j) :=
  ⟨fun hx _ a b => h.hol hx a b i j, fun t => (h.lifts t).entry i j⟩

def Good.packM (h : s.Good M) : Mat s.R := of fun i j => (h.entry i j).pack

theorem Good.showsM (h : s.Good M) : ShowsM M h.packM := fun i j => (h.entry i j).shows

variable {f : KV 4 → K} {a : s.R}
variable [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem ShowsV.der (h : ShowsV F u) (l : Letter) :
    ShowsV (l.D s.d F) (vD (s.der l) u) := by
  intro i
  constructor
  · exact fun hx _ a b =>
      l.hol s.framed (s.around hx) s.width (h.hol hx) a b i
  · intro x
    have p : HolAt F x.val := ⟨_, h.hol x.property⟩
    exact ((p.hasDifZ _).apply i).difZ.symm.trans (((h i).der l).eval x)

theorem ShowsM.der (h : ShowsM M W) (l : Letter) :
    ShowsM (l.D s.d M) (mD (s.der l) W) := by
  intro i j
  constructor
  · exact fun hx _ a b =>
      l.hol s.framed (s.around hx) s.width (h.hol hx) a b i j
  · intro x
    have p : HolAt M x.val := ⟨_, h.hol x.property⟩
    let L : Mat K →ₗ[K] K := ⟨⟨fun A => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact ((p.hasDifZ _).linear L).difZ.symm.trans (((h i j).der l).eval x)

theorem showB (s : Stand) : ShowsM (fun _ => rateB s.d) s.cyl.B :=
  fun _ _ => s.shows_const _

theorem showQ (s : Stand) : ShowsM roundQ s.cyl.Q := s.shows_Q

theorem Shows.dot (h : Shows f a) : Shows (Wall.dot s.d f) (s.cyl.dot a) := h.der .time

theorem Shows.grad (h : Shows f a) : ShowsV (Wall.grad f) (s.cyl.grad a) :=
  fun i => h.der (.angle i)

theorem ShowsV.dot (h : ShowsV F u) :
    ShowsV (dotV s.d F) (s.cyl.dotV u) := by
  unfold dotV
  simp_rw [← smul_mulVec]
  exact (h.der .time).add (s.showB.mv h)

theorem ShowsM.dot (h : ShowsM M W) :
    ShowsM (dotM s.d M) (s.cyl.dotM W) := by
  unfold dotM
  simp_rw [smul_sub, ← Matrix.smul_mul _ s.d.turn, ← Matrix.mul_smul]
  exact (h.der .time).add ((s.showB.mul h).sub (h.mul s.showB))

theorem ShowsV.div (h : ShowsV F u) : Shows (divV F) (s.cyl.div u) :=
  Shows.sum (fun i => h.der (.angle i) i)

theorem ShowsM.div (h : ShowsM M W) : ShowsV (divM M) (s.cyl.divM W) := by
  have p : ShowsV (fun x => ∑ i, difZ M x (tangent x i) i) (s.cyl.delta W) := by
    intro j
    simp only [Finset.sum_apply]
    exact Shows.sum (fun i => h.der (.angle i) i j)
  exact s.showQ.mv p

theorem Shows.lap (h : Shows f a) : Shows (Wall.lap f) (- s.cyl.lap a) := h.grad.div.neg

theorem Shows.helm (h : Shows f a) : Shows (lapTwo f) (s.cyl.helm a) := h.lap.sub (h.smul _)

theorem showJ (s : Stand) : ShowsM (fun x => hat (sdir x)) s.cyl.J := by
  change ShowsM _ (hat s.n)
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [hat, of_apply] <;>
    first | exact Shows.zero | exact s.n_show _ | exact (s.n_show _).neg

theorem ShowsV.star (h : ShowsV F u) :
    ShowsV (fun x => crossProduct (sdir x) (F x)) (s.cyl.star u) := by
  simp_rw [← hat_cross]
  exact s.showJ.mv h

theorem ShowsM.tf (h : ShowsM M W) :
    ShowsM (fun x => Wall.tf x (M x)) (s.cyl.tf W) := by
  simp_rw [tf_formula]
  have h' := (s.showQ.mul h).mul s.showQ
  exact ((h'.add h'.transpose).sub (h'.tr.scale s.showQ)).smul _

theorem ShowsV.stretch (h : ShowsV F u) :
    ShowsM (Wall.stretch F) (s.cyl.stretch u) :=
  ShowsM.tf (M := fun x => of fun i => difZ F x (tangent x i)) (W := s.cyl.jac u)
    (fun i => h.der (.angle i))

structure ShowsFacet (t : KV 4 → Facet K) (w : Facet s.R) : Prop where
  scalar : Shows (fun x => (t x).1) w.1
  vec : ShowsV (fun x => (t x).2.1) w.2.1
  mat : ShowsM (fun x => (t x).2.2) w.2.2

variable {t r : KV 4 → Facet K} {w z : Facet s.R}

omit [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem ShowsFacet.add (h : ShowsFacet t w) (g : ShowsFacet r z) :
    ShowsFacet (t+r) (w+z) :=
  ⟨h.scalar.add g.scalar, h.vec.add g.vec, h.mat.add g.mat⟩

theorem Shows.soft {g} {b : s.R} (h : Shows f a) (h' : Shows g b) :
    ShowsFacet (Wall.soft s.d f g) (s.cyl.soft a b) :=
  ⟨h.helm.lap,
   h.dot.helm.neg.grad.add h'.helm.grad.star,
   (((h.dot.dot.smul 2).add h.lap).grad.add (h'.dot.smul (-2)).grad.star).stretch⟩

theorem ShowsM.hard (h : ShowsM M W) : ShowsFacet (Wall.hard s.d M) (s.cyl.hard W) :=
  have P := h.tf
  have j := P.div.div
  have Y := (P.dot.dot.sub P.div.stretch).add P
  ⟨j.dot, Y.div.add (j.grad.smul (2:K)⁻¹), Y.dot⟩

theorem ShowsFacet.tt (h : ShowsFacet t w) (g : s.cyl.TT w) (x : s.S) :
    Wall.TTAt s.d t x := by
  constructor
  · exact (s.showQ.mv h.vec |>.eval x).trans
      ((congrArg (valV x) g.tan.proj).trans (h.vec.eval x).symm)
  · exact (h.mat.tf.eval x).trans
      ((congrArg (valM x) g.stf.tf_fix).trans (h.mat.eval x).symm)
  · exact (h.scalar.dot.eval x).trans
      ((congrArg (ev x) g.energy).trans (h.vec.div.eval x).symm)
  · have e := h.mat.div.add (h.scalar.grad.smul (2:K)⁻¹)
    exact (h.vec.dot.eval x).trans
      ((congrArg (valV x) g.momentum).trans (e.eval x).symm)

end Stand

/-! Rotating constants -/

def unwind (d : Drum K) (x : KV 4) : Mat K := Rigid.yaw3 (-(d.spin * x 0))

theorem central_unwind (d : Drum K) (c : Charges K) (x) :
    Wall.central d c x =
      (c.1, crossProduct (sdir x) (unwind d x *ᵥ c.2), 0) := by
  rw [Wall.central]
  simp [← Rigid.φ_yaw, unwind]

section Yaw
open Rigid

theorem yaw_add (a b : K) : yaw3 (a+b) = yaw3 a * yaw3 b := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [yaw3, K.cos_add, K.sin_add] <;> ring

theorem yaw_zero : yaw3 0 = (1 : Mat K) := by
  rw [yaw3_poly]; simp

variable {d : Drum K}

theorem unwind_shift {t} (h : Beat d t) (x) : unwind d (shiftT t x) = unwind d x := by
  have h' := IntK.wave_eq_one h
  rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')] at h'
  have s : K.sin (d.spin*t) = 0 := by simpa using congrArg KC.im h'
  have c : K.cos (d.spin*t) = 1 := by simpa using congrArg KC.re h'
  conv_lhs =>
    rw [unwind, shiftT, ktx_zero, mul_add, neg_add, yaw_add]
    rhs
    rw [yaw3_poly, K.sin_neg, K.cos_neg, s, c]
  simp [unwind]

omit [Zoom] in
theorem rot_cube {A : Type} [Field A] : (rotGen : Mat A) * (rotGen ^ 2) = -rotGen := by
  let p : Pole A := ⟨vec3 0 0 1, by simp [dotProduct, Fin.sum_univ_three]⟩
  have h := axial_hat (1 : A)
  rw [one_smul] at h
  change rotGen = p.J at h
  rw [h, sq, p.JJ, Matrix.mul_neg, p.JQ]

variable [ElemTheory]

theorem unwind_dif (d : Drum K) (x v) :
    HasDifZ (unwind d) x v (- (v 0) • (d.turn * unwind d x)) := by
  let θ := fun x : KV 4 => -(d.spin * x 0)
  have h : HasDifZ θ x v (-(d.spin * v 0)) :=
    (((HasDifZ.const d.spin).mul (HasDifZ.id.apply 0)).neg).congr_value (by simp)
  have hs := ElemTheory.dif_sin h
  have hc := ElemTheory.dif_cos h
  change HasDifZ (fun y => yaw3 (θ y)) x v (-(v 0) • (d.turn * yaw3 (θ x)))
  simp_rw [yaw3_poly]
  refine (((HasDifZ.const (1 : Mat K)).add (hs.smul (.const rotGen))).add
    (((HasDifZ.const 1).sub hc).smul (.const (rotGen ^ 2)))).congr_value ?_
  rw [Drum.turn, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_smul, rot_cube, ← sq]
  module

theorem cheap_unwind (hd : d.Framed) : Cheap d (unwind d) where
  lift := by
    have h := ((LiftsOn.const d.spin).mul (LiftsOn.id (A := KV 4) (U := Around) |>.apply 0)).neg
    unfold unwind
    simp_rw [yaw3_poly]
    exact ((LiftsOn.const _).add (h.sin.smul (.const _))).add
      (((LiftsOn.const _).sub h.cos).smul (.const _))
  price _ := Rigid.price_of_orthogonal (yaw3_mul_transpose _)
  hol {x} _ := by
    let θ := fun x : KV 4 => -(d.spin * x 0)
    have h : Hol θ (disc 0 x) := ((Hol.const _).mul (Hol.id.apply 0)).neg
    have m : Set.MapsTo θ (disc 0 x) (disc 0 (θ x)) := by
      intro y hy
      rw [mem_disc]
      unfold θ
      rw [← neg_sub', ← mul_sub]
      simpa using (hd.spin.mul_high ((mem_disc.mp hy).apply 0)).neg
    unfold unwind
    simp_rw [yaw3_poly]
    exact ((Hol.const _).add (((hol_sin _).comp h m).smul (.const _))).add
      (((Hol.const _).sub ((hol_cos _).comp h m)).smul (.const _))
  period h _ := unwind_shift h _

end Yaw

namespace Stand
variable [ElemTheory] (s : Stand)

def spinField (j : Vec K) (x) := unwind s.d x *ᵥ j

def spin (j : Vec K) : Vec s.R :=
  (s.good_velvet (cheap_unwind s.framed).toVelvet).packM *ᵥ (fun i => s.C (j i))

theorem show_spin (j) : ShowsV (s.spinField j) (s.spin j) :=
  (s.good_velvet (cheap_unwind s.framed).toVelvet).showsM.mv (fun _ => s.shows_const _)

theorem dif_spin (j x v) :
    HasDifZ (s.spinField j) x v (- (v 0) • (s.d.turn *ᵥ s.spinField j x)) := by
  let L : Mat K →ₗ[K] Vec K :=
    ⟨⟨fun A => A *ᵥ j, fun _ _ => add_mulVec ..⟩, fun t m => smul_mulVec t m j⟩
  refine ((unwind_dif s.d x v).linear L).congr_value ?_
  change (_ • (_ * _)) *ᵥ j = _
  rw [smul_mulVec, ← mulVec_mulVec]; rfl

variable [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem anchor (e j) : s.cyl.Anchor (s.C e) (s.spin j) where
  grad_e := funext fun _ => s.der_C _ _
  dot_e := s.der_C _ _
  jac_j := Matrix.ext fun i k => by
    refine ext fun x => ?_
    change valV x (vD (s.der (.angle i)) (s.spin j)) k = 0
    rw [← ((s.show_spin j).der _).eval, Letter.D, (s.dif_spin j x _).difZ, Letter.dir,
      tan_zero, neg_zero, zero_smul]
    rfl
  dot_j := by
    funext i
    refine ext fun x => ?_
    change valV x (s.cyl.dotV _) i = 0
    rw [← (s.show_spin j).dot.eval, dotV, (s.dif_spin j x _).difZ, tick_zero,
      neg_smul, neg_add_cancel]; rfl

def core (c : Charges K) := s.cyl.central (s.C c.1) (s.spin c.2)

theorem central (c) : ShowsFacet (Wall.central s.d c) (s.core c) := by
  rw [funext (central_unwind s.d c)]
  exact ⟨s.shows_const _, (s.show_spin _).star, ShowsM.zero⟩

theorem core_tt (c) : s.cyl.TT (s.core c) := (s.anchor _ _).tt

/-- Representation of `Wall.make` with hard and soft potentials given. -/
theorem shows_make (c) {f : KV 4 → Potential K} {a b : s.R} {W : Mat s.R}
    (ha : Shows (fun x => (f x).1.1) a) (hb : Shows (fun x => (f x).1.2) b)
    (hw : ShowsM (fun x => (f x).2) W) :
    ShowsFacet (Wall.make s.d c f) (s.core c + s.cyl.soft a b + s.cyl.hard W) :=
  ((s.central c).add (ha.soft hb)).add hw.hard

end Stand

section
variable [FrameTheory] {d : Drum K} {x : KV 4}

/-- Local stands; we don't impose liftability here. -/
def lens (hd : d.Framed) (hx : x ∈ Around) {p : ℝ} (hp : 0 ≤ p) : Stand where
  d := d
  framed := hd
  S := disc p x
  around := disc_around hx hp
  p := p
  width := hp
  thick hy h _ := disc_subset hy h
  lifting := False

section Lens
variable (hd : d.Framed) (hx : x ∈ Around) {p : ℝ} (hp : 0 ≤ p)

theorem lens_good {A R : Type} [Arcs A] [Reps A R] {f : KV 4 → A}
    (hf : Hol f (disc p x)) : (lens hd hx hp).Good f :=
  ⟨fun hy => hf.center hy, fun h => False.elim h⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

theorem local_make (c) {f : KV 4 → Potential K} (hf : Hol f (disc p x)) :
    ∃ w, Stand.ShowsFacet (Wall.make d c f) w ∧ (lens hd hx hp).cyl.TT w := by
  let s := lens hd hx hp
  have m := s.shows_make c (f := f) (lens_good hd hx hp hf.fst.fst).shows
    (lens_good hd hx hp hf.fst.snd).shows (lens_good hd hx hp hf.snd).showsM
  exact ⟨_, m, ((s.core_tt c).add (s.cyl.soft_tt _ _)).add (s.cyl.hard_tt _)⟩

include hd hx in
theorem make_tt (c) {f} (hf : HolAt f x) : TTAt d (make d c f) x := by
  obtain ⟨q,h⟩ := hf
  obtain ⟨_,r,g⟩ := local_make hd hx (le_max_right q 0) c
    (h.mono (disc_anti (le_max_left ..)))
  exact r.tt g ⟨x,mem_disc_self⟩

end Lens

end

/-! ## The Cartesian divergence

We compare the cylindrical differential constraints with wall
divergence in body coordinates. For a tensor written using dtime and
dangle, differentiate that coframe: at the wall there is no second
fundamental form term; the dangle derivative contributes a correction
by the infinitesimal rotation.
-/

local notation "dy" => vecMulVec

def gammaBasis (d : Drum K) (x : KV 4) (i : Fin 4) : Sq 4 K :=
  of (fun j => Drum.gamma d.blank x j i)

def gammaDir (d : Drum K) (x : KV 4) (v : KV 4) : Sq 4 K :=
  ∑ i, v i • gammaBasis d x i

def nablaDir (d : Drum K) (σ : KV 4 → Sq 4 K) (x v : KV 4) : Sq 4 K :=
  difZ σ x v - ((gammaDir d x v)ᵀ * σ x + σ x * gammaDir d x v)

variable {d : Drum K} {x : KV 4}

theorem dif_sum_coords [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] {f : KV 4 → A} (h : HolAt f x) (v) :
    difZ f x v = ∑ i, v i • difZ f x (Pi.single i 1) := by
  simp_rw [← h.difZ_dir_smul, ← h.difZ_dir_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

section Cartesian
variable {σ : KV 4 → Sq 4 K}

theorem nablaDir_eq [ArcTheory] (h : HolAt σ x) (v i j) :
    nablaDir d σ x v i j = ∑ k, v k * d.nabla σ x k i j := by
  rw [nablaDir, dif_sum_coords h, gammaDir, transpose_sum, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← smul_sub]
  simp only [Matrix.smul_apply, smul_eq_mul, Drum.nabla, Finset.sum_add_distrib,
    Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, gammaBasis, of_apply,
    transpose_apply]
  simp_rw [mul_comm (σ x i _)]

namespace Seat
variable (s : Seat d x)
include s

theorem wall_div [ArcTheory] (h : HolAt σ x) :
    d.wallDiv σ x = - ((nablaDir d σ x (tick d x))ᵀ *ᵥ tick d x) +
      ∑ i, (nablaDir d σ x (tangent x i))ᵀ *ᵥ tangent x i := by
  let L : Sq 4 K →ₗ[K] KV 4 :=
    { toFun := fun G k => ∑ i, ∑ j, G i j * d.nabla σ x i j k
      map_add' := by intros; funext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; funext k; simp [mul_assoc, Finset.mul_sum] }
  have l (v) : L (dy v v) = (nablaDir d σ x v)ᵀ *ᵥ v := by
    funext k
    change (∑ i, ∑ j, v i * v j * d.nabla σ x i j k) = ∑ j, nablaDir d σ x v j k * v j
    rw [Finset.sum_comm]
    simp only [nablaDir_eq h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_right_comm ..
  have e : (Drum.angularBasis x)ᵀ * Drum.angularBasis x =
      ∑ i, dy (tangent x i) (tangent x i) := by ext; rw [Matrix.sum_apply]; rfl
  change L (d.tangential x) = _
  rw [Drum.tangential, s.inv, e, map_sub, map_add, map_sub, l (tick d x), map_sum]
  simp_rw [l]; abel

theorem gamma_time_dir (v) : (gammaDir d x v)ᵀ *ᵥ d.dtime = 0 := by
  have e (i) : (gammaBasis d x i)ᵀ *ᵥ d.dtime = 0 := funext (s.gamma_time i)
  simp [gammaDir, transpose_sum, sum_mulVec, smul_mulVec, e]

theorem gamma_angle_basis (i) :
    difZ d.dangle x (Pi.single i 1) =
      d.dangle x * gammaBasis d x i - dt i • (d.turn * d.dangle x) -
        dy (sdir x) (((d.dangle x)ᵀ * d.dangle x) i) := by
  ext l j
  have eq := s.gamma_angle i j l
  have c : K.cos (srad x) = 0 := by rw [s.rad, K.cos_pi_div_two]
  rw [c, zero_div, zero_mul, sub_zero] at eq
  have e : (d.dangle x * gammaBasis d x i) l j =
      ∑ k, Drum.gamma d.blank x k i j * d.dangle x l k :=
    dotProduct_comm (d.dangle x l) (fun k => Drum.gamma d.blank x k i j)
  rw [Matrix.sub_apply, Matrix.sub_apply, e, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rw [neg_mul] at eq
  exact (eq_sub_of_add_eq (sub_eq_iff_eq_add.mp eq)).trans (by abel)

theorem gamma_angle_dir [ArcTheory] (v) :
    ∃ w, difZ d.dangle x v =
      d.dangle x * gammaDir d x v - ((v 0) • d.turn) * d.dangle x - dy (sdir x) w := by
  have t : v ⬝ᵥ dt = v 0 := by simp [dotProduct, Fin.sum_univ_four, dt]
  rw [dif_sum_coords s.dangleHol]
  simp only [s.gamma_angle_basis, smul_sub, Finset.sum_sub_distrib, ← Matrix.mul_smul,
    ← Matrix.mul_sum]
  refine ⟨∑ i, v i • (((d.dangle x)ᵀ * d.dangle x) i), ?_⟩
  simp only [smul_smul, ← Finset.sum_smul]
  unfold dotProduct at t
  rw [t, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext j k
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Seat
end Cartesian

/-! Product rule for packing; the residual normal row in the coframe
derivative drops out. -/

section Product
variable {y : KV 4}
variable (t : KV 4) (G : Sq 4 K) (B : Mat K) (n : Vec K)
variable {L : KV 4 → KMat 3 4} {w : KV 4}

theorem dif_covector {v : KV 4 → Vec K} {v'}
    (hL : HasDifZ L x y (L x * G - B * L x - dy n w))
    (hB : Bᵀ = -B) (hv : HasDifZ v x y v') (ht : n ⬝ᵥ v x = 0) :
    HasDifZ (fun z => (L z)ᵀ *ᵥ v z) x y
      ((L x)ᵀ *ᵥ (v' + B *ᵥ v x) + Gᵀ *ᵥ ((L x)ᵀ *ᵥ v x)) := by
  refine (hL.transposeZ.mulVecZ hv).congr_value ?_
  simp only [transpose_sub, transpose_mul, transpose_vecMulVec, hB, sub_mulVec, dy_app, ht,
    zero_smul, sub_zero, Matrix.mul_neg, add_mulVec, sub_neg_eq_add, mulVec_add, mulVec_mulVec]
  abel

theorem dif_sphere {H : KV 4 → Mat K} {H'}
    (hL : HasDifZ L x y (L x * G - B * L x - dy n w))
    (hB : Bᵀ = -B) (hH : HasDifZ H x y H')
    (hr : H x *ᵥ n = 0) (hl : (H x)ᵀ *ᵥ n = 0) :
    HasDifZ (fun z => (L z)ᵀ * H z * L z) x y
      ((L x)ᵀ * (H' + (B * H x - H x * B)) * L x +
        (Gᵀ * ((L x)ᵀ * H x * L x) + ((L x)ᵀ * H x * L x) * G)) := by
  refine ((hL.transposeZ.matMulZ hH).matMulZ hL).congr_value ?_
  have e₁ : dy w n * H x = 0 := by rw [dy_mul, hl]; ext; exact mul_zero _
  have e₂ : H x * dy n w = 0 := by rw [mul_vecMulVec, hr]; ext; exact zero_mul _
  rw [transpose_sub, transpose_vecMulVec, Matrix.sub_mul, e₁, Matrix.mul_assoc (L x)ᵀ,
    Matrix.mul_sub (H x), e₂]
  simp only [sub_zero, transpose_sub, transpose_mul, hB, Matrix.mul_neg, sub_neg_eq_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem dif_pack {a : KV 4 → K} {v : KV 4 → Vec K} {H : KV 4 → Mat K} {a' v' H'}
    (ht : Gᵀ *ᵥ t = 0) (hB : Bᵀ = -B)
    (hL : HasDifZ L x y (L x * G - B * L x - dy n w))
    (ha : HasDifZ a x y a') (hv : HasDifZ v x y v') (hH : HasDifZ H x y H')
    (htan : n ⬝ᵥ v x = 0) (hr : H x *ᵥ n = 0) (hl : (H x)ᵀ *ᵥ n = 0) :
    let σ z := insertTensor t (L z) (a z) (v z) (H z)
    HasDifZ σ x y
      (insertTensor t (L x) a' (v' + B *ᵥ v x) (H' + (B * H x - H x * B)) +
        (Gᵀ * σ x + σ x * G)) := by
  have hc := dif_covector G B n hL hB hv htan
  have hm := dif_sphere G B n hL hB hH hr hl
  refine ((((ha.smul (.const _)).add ((HasDifZ.const t).vecMulVecM hc)).add
    (hc.vecMulVecM (.const t))).add hm).congr_value ?_
  simp only [insertTensor, smul_zero, add_zero, zero_vecMulVec, vecMulVec_zero, zero_add,
    add_vecMulVec, vecMulVec_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, mul_vecMulVec, dy_mul, ht]
  abel

end Product

namespace Stand
variable {s : Stand}

theorem exists_showV (v : Vec s.R) : ∃ f, ShowsV f v := by
  choose f hf using fun i => exists_show (v i)
  exact ⟨fun y i => f i y, hf⟩

theorem exists_showM (W : Mat s.R) : ∃ f, ShowsM f W := by
  choose f hf using fun i j => exists_show (W i j)
  exact ⟨fun y => of fun i j => f i j y, hf⟩

theorem val_tr (x : s.S) (W) : ev x W.trace = (valM x W).trace := by
  rw [trace, map_sum]; rfl

variable [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem valQ (x : s.S) : valM x s.cyl.Q = roundQ x := (s.showQ.eval x).symm

theorem val_plane (x : s.S) {W} (h : s.cyl.Plane W) :
    (Silk.pole (s.around x.property)).Plane (valM x W) := by
  constructor
  · change roundQ x * _ = _
    rw [← valQ x, ← val_mul, h.left]
  · change _ * roundQ x = _
    rw [← valQ x, ← val_mul, h.right]

structure Packed (σ : KV 4 → Sq 4 K) (a : s.R) (v : Vec s.R) (H : Mat s.R) : Prop where
  eval (x : s.S) :
    σ x = insertTensor s.d.dtime (s.d.dangle x) (ev x a) (valV x v) (valM x H)
  tan : s.cyl.Tan v
  plane : s.cyl.Plane H

omit [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem hol_insert {S : Set (KV 4)} {L : KV 4 → KMat 3 4} {a v H}
    (hl : Hol L S) (t) (ha : Hol a S) (hv : Hol v S) (hh : Hol H S) :
    Hol (fun y => insertTensor t (L y) (a y) (v y) (H y)) S :=
  have m := hl.transposeZ.mulVecZ hv
  (((ha.smul (.const _)).add ((Hol.const t).vecMulVecM m)).add
    (m.vecMulVecM (.const t))).add ((hl.transposeZ.matMulZ hh).matMulZ hl)

namespace Packed
variable {σ : KV 4 → Sq 4 K} {a : s.R} {v : Vec s.R} {H : Mat s.R}
variable (h : Packed σ a v H) {x : s.S} (hx : z x = 0)
include h hx

theorem trace :
    s.d.wallTrace σ x = ev x (-a + H.trace) := by
  rw [Drum.wallTrace, h.eval, (Seat.of_wall s.framed hx).packed_trace (val_plane _ h.plane),
    map_add, map_neg, val_tr]

variable (hf : HolAt σ x.val)
include hf

local notation "L" => s.d.dangle x
local notation "t" => s.d.dtime
local notation "pack" => insertTensor t L
local notation "c" => s.cyl

theorem direction (l : Letter) (B : Mat K) (hb : (l.dir s.d x 0) • s.d.turn = B)
    (hB : Bᵀ = -B) :
    nablaDir s.d σ x (l.dir s.d x) =
      pack (ev x (s.der l a))
        (valV x (vD (s.der l) v) + B *ᵥ valV x v)
        (valM x (mD (s.der l) H) + (B * valM x H - valM x H * B)) := by
  obtain ⟨α,ha⟩ := exists_show a
  obtain ⟨u,hu⟩ := exists_showV v
  obtain ⟨M,hm⟩ := exists_showM H
  let g y := insertTensor t (s.d.dangle y) (α y) (u y) (M y)
  have seat := Seat.of_wall s.framed hx
  have e (y : s.S) : σ y = g y := by
    unfold g
    rw [h.eval, ha.eval, hu.eval, hm.eval]
  have hg : HolAt g x.val :=
    ⟨_, hol_insert ((s.framed.velvet.dangle.hol seat.around).mono (disc_anti s.width)) _
      (ha.hol x.property) (hu.hol x.property) (hm.hol x.property)⟩
  obtain ⟨w,hw⟩ := seat.gamma_angle_dir (l.dir s.d x)
  rw [hb] at hw
  have hu' : HolAt u x.val := ⟨_,hu.hol x.property⟩
  have hm' : HolAt M x.val := ⟨_,hm.hol x.property⟩
  have hvec : sdir x ⬝ᵥ u x = 0 :=
    (congrArg (sdir x ⬝ᵥ ·) (hu.eval x)).trans
      ((val_dot x (c).n _).symm.trans ((congrArg (ev x) h.tan).trans (map_zero _)))
  have hp := val_plane x h.plane
  rw [← hm.eval] at hp
  rw [nablaDir, sub_eq_iff_eq_add, e x, ← (ha.der l).eval, ← (hu.der l).eval,
    ← (hm.der l).eval, ← hu.eval, ← hm.eval]
  exact (dif_congr l x hf hg e).trans
    (dif_pack _ _ _ _ (seat.gamma_time_dir _) hB
      ((seat.dangleHol.hasDifZ _).congr_value hw) ((ha.at_x x).hasDifZ _)
      (hu'.hasDifZ _) (hm'.hasDifZ _) hvec hp.kill hp.transpose.kill).difZ

theorem tick_term :
    (nablaDir s.d σ x (tick s.d x))ᵀ *ᵥ tick s.d x =
      insertCov t L (ev x ((c).dot a)) (valV x ((c).dotV v)) := by
  rw [show tick s.d x = _ from (rfl : _ = Letter.time.dir s.d x),
    h.direction hx hf .time _ (by rw [Letter.dir, tick_zero, ← rateB]) (rateB_T _),
    Letter.dir, insert_transpose, (Seat.of_wall s.framed hx).pack_tick]
  rw [s.showB.eval x, ← val_mv, Cyl.dotV_eq]; rfl

theorem angle_term (i) :
    let D := (c).D i
    (nablaDir s.d σ x (tangent x i))ᵀ *ᵥ tangent x i =
      insertCov t L (ev x (vD D v ⬝ᵥ ((c).Q i)))
        (valV x ((mD D H)ᵀ *ᵥ ((c).Q i))) := by
  dsimp only
  have e := h.direction hx hf (.angle i) 0 (by rw [Letter.dir, tan_zero, zero_smul]) (by simp)
  simp only [Letter.dir, zero_mulVec, add_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero] at e
  rw [e, insert_transpose, (Seat.of_wall s.framed hx).pack_tangent,
    val_dot, val_mv, ← valQ x]
  rfl

/-- Raw divergence uses ambient angular divergence, which may have a
normal component; the insertion kills it. -/
theorem divergence_raw :
    s.d.wallDiv σ x =
      insertCov t L (ev x ((c).div v - (c).dot a))
        (valV x ((c).delta H - (c).dotV v)) := by
  have div_eq (u) : ∑ i, vD ((c).D i) u ⬝ᵥ ((c).Q i) = (c).div u := by
    change ((c).jac u * (c).Qᵀ).trace = _
    rw [(c).QT, trace_mul_comm, (c).jac_left]; rfl
  have delta_eq : ∑ i, (mD ((c).D i) H)ᵀ *ᵥ ((c).Q i) = (c).delta H := by
    funext j; rw [Finset.sum_apply]
    exact div_eq (H.col j)
  let vmap : Vec s.R →ₗ[K] Vec K :=
    ⟨⟨valV x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have sum : ∑ i, valV x ((mD ((c).D i) H)ᵀ *ᵥ ((c).Q i)) = valV x ((c).delta H) :=
    (map_sum vmap _ _).symm.trans (congrArg vmap delta_eq)
  have sub (u w) : valV x (u-w) = valV x u - valV x w := rfl
  rw [(Seat.of_wall s.framed hx).wall_div hf, h.tick_term hx hf]
  simp_rw [h.angle_term hx hf]
  simp only [insertCov, Finset.sum_add_distrib, ← Finset.sum_smul, ← mulVec_sum,
    ← map_sum, div_eq, sum, map_sub, sub, sub_smul, mulVec_sub]
  abel

theorem divergence :
    s.d.wallDiv σ x =
      insertCov t L (ev x ((c).div v - (c).dot a))
        (valV x ((c).divM H - (c).dotV v)) := by
  have q : (c).Q *ᵥ ((c).delta H - (c).dotV v) = (c).divM H - (c).dotV v := by
    rw [mulVec_sub, ((c).dotV_tan h.tan).proj]; rfl
  have seat := Seat.of_wall s.framed hx
  have m : Lᵀ * roundQ x = Lᵀ :=
    (Silk.pole seat.around).mul_Q seat.angle_sdir
  rw [h.divergence_raw hx hf, ← q, val_mv, valQ, insertCov, insertCov, mulVec_mulVec, m]

theorem energy :
    tick s.d x ⬝ᵥ s.d.wallDiv σ x = ev x ((c).div v - (c).dot a) := by
  rw [h.divergence hx hf, (Seat.of_wall s.framed hx).cov_tick]

theorem momentum :
    Drum.angularBasis x *ᵥ s.d.wallDiv σ x = valV x ((c).divM H - (c).dotV v) := by
  rw [h.divergence hx hf, (Seat.of_wall s.framed hx).cov_angular,
    ← valQ x, ← val_mv, mulVec_sub, ((c).divM_tan _).proj, ((c).dotV_tan h.tan).proj]

end Packed

end Stand

/-! Reinserting the trace term -/

namespace Cyl
variable {A : Type} [CommRing A] [Algebra K A] (c : Cyl A)
local notation "half" => (2 : K)⁻¹

def fill (f : A) (W : Mat A) : Mat A := W + half • (f • c.Q)

theorem fill_trace {W} (h : c.STF W) (f) : (c.fill f W).trace = f := by
  simp [fill, h.tr, c.trQ]
  rw [mul_two, ← two_smul K, inv_smul_smul₀ two_ne_zero]

theorem fill_of_plane {W} (h : c.Plane W) (hs : Wᵀ = W) :
    c.fill W.trace (c.tf W) = W := by
  rw [fill, h.tf_eq, hs, ← smul_add, sub_add_cancel, ← two_smul K, inv_smul_smul₀ two_ne_zero]

theorem fill_plane {W} (h : c.Plane W) (f) : c.Plane (c.fill f W) := by
  unfold fill
  constructor
  · rw [Matrix.mul_add, h.left, Matrix.mul_smul, Matrix.mul_smul, c.QQ]
  · rw [Matrix.add_mul, h.right, Matrix.smul_mul, Matrix.smul_mul, c.QQ]

theorem fill_symm {W} (h : c.STF W) (f) : (c.fill f W)ᵀ = c.fill f W := by
  simp [fill, h.symm, c.QT]

theorem div_fill (f W) :
    c.divM (c.fill f W) = c.divM W + half • c.grad f := by
  rw [fill, map_add, map_smul]
  suffices c.Q *ᵥ c.delta (f • c.Q) = c.grad f by
    change c.divM _ = _ at this
    rw [this]
  rw [c.delta_mul, c.delta_Q, c.QT, (c.grad_tan _).proj, mulVec_add, mulVec_smul,
    mulVec_neg, mulVec_add, c.Qn, add_zero, neg_zero, smul_zero, zero_add,
    (c.grad_tan _).proj]

end Cyl

namespace Stand
variable {s : Stand} [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]

def encode (s : Stand) (y : Facet s.R) (x : s.S) : Sq 4 K :=
  insertTensor s.d.dtime (s.d.dangle x) (ev x y.1) (valV x y.2.1) (valM x (s.cyl.fill y.1 y.2.2))

namespace ShowsFacet
variable {t : KV 4 → Facet K} {w : Facet s.R} (h : ShowsFacet t w)
include h

theorem fill :
    ShowsM (fun x => (t x).2.2 + ((t x).1/2) • roundQ x)
      (s.cyl.fill w.1 w.2.2) := by
  simp_rw [div_eq_mul_inv, mul_comm _ (2 : K)⁻¹, mul_smul]
  exact h.mat.add ((h.scalar.scale s.showQ).smul _)

theorem encode_eq (x : s.S) :
    dress s.d x (t x) = s.encode w x := by
  unfold encode
  rw [← h.scalar.eval, ← h.vec.eval, ← h.fill.eval]; rfl

theorem stress (g : s.cyl.TT w) {x : s.S} (hx : z x = 0) :
    s.d.StressAt (fun y => dress s.d y (t y)) x := by
  let seat := Seat.of_wall s.framed hx
  have hd : HolAt (fun y => dress s.d y (t y)) x.val :=
    ⟨_, hol_insert ((s.framed.velvet.dangle.hol seat.around).mono (disc_anti s.width)) _
      (h.scalar.hol x.property) (h.vec.hol x.property) (h.fill.hol x.property)⟩
  have p : Packed (fun y => dress s.d y (t y)) w.1 w.2.1 (s.cyl.fill w.1 w.2.2) :=
    ⟨h.encode_eq, g.tan, s.cyl.fill_plane g.stf.toPlane _⟩
  have hm := s.cyl.fill_symm g.stf w.1
  constructor
  · rw [h.encode_eq, encode, Matrix.IsSymm, insert_transpose,
      show (valM x (s.cyl.fill w.1 w.2.2))ᵀ = _ from congrArg (valM x) hm]
  · rw [h.encode_eq, encode, seat.pack_dr]
  · rw [p.trace hx, s.cyl.fill_trace g.stf, neg_add_cancel, map_zero]
  · rw [p.divergence hx hd, s.cyl.div_fill, g.energy, g.momentum, sub_self, sub_self, map_zero,
      insertCov, show valV x 0 = 0 from rfl, zero_smul, mulVec_zero, add_zero]

end ShowsFacet
end Stand

theorem stress_tt [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    (hd : d.Framed) (hx : z x = 0)
    (c) {f} (hf : HolAt f x) : d.StressAt (Wall.stress d c f) x := by
  obtain ⟨q,h⟩ := hf
  obtain ⟨_,r,g⟩ := local_make hd (around_of_wall hx) (le_max_right q 0) c
    (h.mono (disc_anti (le_max_left ..)))
  exact r.stress g (x := ⟨x,mem_disc_self⟩) hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk
