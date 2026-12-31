module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorTRayRotor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The radial action

Smooth even through the center. Here we derive the fundamental
derivative calculation and show that the cyclic shifts don't drift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
namespace Ext.T.Ray
open ZoomCalc Set Ultra

section
open scoped ZoomCalc.ZRead RealArith
variable [Zoom]

set_option linter.unusedSectionVars false

omit [Zoom] in
theorem any_price {A : Type} [Prices A] [PriceFinite A] (x : A) :
    ∃ p, 0 ≤ p ∧ Price (-p) x := by
  obtain ⟨p,h⟩ := exists_price x
  exact ⟨|p|, abs_nonneg _, h.mono (neg_abs_le _)⟩

theorem spin_dot (a : K) (v u : D) :
    (spin a v).1 * (spin a u).1 + (spin a v).2 * (spin a u).2 =
      v.1*u.1 + v.2*u.2 := by
  dsimp [spin]
  linear_combination (v.1*u.1+v.2*u.2)*K.sin_sq_add_cos_sq a

theorem sq_spin (a : K) (v : D) : sqSize (spin a v) = sqSize v := by
  simpa only [sqSize,pow_two] using spin_dot a v v

section
variable {A : Type} [Add A] [SMul K A] {x d : A}

theorem spin_tan [ElemTheory] {t : A → K} {c} (h : HasDifZ t x d c) (v : D) :
    HasDifZ (fun x => spin (t x) v) x d
      (c*(spin (t x) v).2, -(c*(spin (t x) v).1)) := by
  have k := ((h.cos.mul (.const v.1)).add (h.sin.mul (.const v.2))).pair
    ((h.sin.mul (.const v.1)).neg.add (h.cos.mul (.const v.2)))
  convert k using 2 <;> dsimp [spin] <;> ring

theorem spin_delta (a : K) {v : A → D} {u} (h : HasDifZ v x d u) :
    HasDifZ (fun x => spin a (v x)) x d (spin a u) := by
  have k := (((HasDifZ.const a.cos).mul h.fst).add
    ((HasDifZ.const a.sin).mul h.snd)).pair
    (((HasDifZ.const a.sin).mul h.fst).neg.add
      ((HasDifZ.const a.cos).mul h.snd))
  simp only [zero_mul, zero_add] at k
  exact k

end

namespace Tape
variable (r : Tape)

def moment (j : ℝ) (v) := avg v (fun u => u.1 * r.X j u.1)
def momentJ (j : ℝ) (v) := avg v (fun u => u.1 * r.Xj j u.1)
end Tape

section
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
variable [RenderIntegrationTheory] [TransferTheory] [FilterTheory]

namespace Machine
variable {g : Rotor} {e : K} {w : ℝ} {r : Hy Tape}
variable (h : Machine g e w r)
include h

theorem momentRead ⦃j : K⦄ ⦃v : D⦄ ⦃i : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) :
    Reads (g.moment j v) (r.moment i z) :=
  meanRead b (by zread [a,h.readX])

theorem momentSpin (j a v) : g.moment j (spin a v) = g.moment j v :=
  mean_spin (by zread [h.readX]) a v

private theorem momentInside {p} {z : K × D} (hp : 0 ≤ p) (hz : Price (-p) z)
    (a : K) (ha : a ∈ unitZ.set) :
    FairZ (50*(p+w)) z
      (fun z => let y := (spin (circle*a) z.2).1; y * g.X z.1 y) := by
  have v := orbitFair hp hz ha
  exact (v.snd.fst.mul ((v.fst.pair v.snd.fst).postZ h.XFair)).mono (by rarith [hp,h.w0])

theorem momentFair {p} {z} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (50*(p+w)) z (Function.uncurry g.moment) :=
  unit_fair (fun _ => by zread [h.readX,@spinRead]) (h.momentInside hp hz)

theorem momentJRead ⦃j : K⦄ ⦃v : D⦄ ⦃i : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) :
    Reads (g.momentJ j v) (r.momentJ i z) :=
  meanRead b (by zread [a,h.readXj])

theorem momentJSpin (j a v) : g.momentJ j (spin a v) = g.momentJ j v :=
  mean_spin (by zread [h.readXj]) a v

private theorem momentJInside {p} {z : K × D} (hp : 0 ≤ p) (hz : Price (-p) z)
    (a : K) (ha : a ∈ unitZ.set) :
    FairZ (50*(p+w)) z
      (fun z => let y := (spin (circle*a) z.2).1; y * g.Xj z.1 y) := by
  have v := orbitFair hp hz ha
  exact (v.snd.fst.mul ((v.fst.pair v.snd.fst).postZ h.XjFair)).mono (by rarith [hp,h.w0])

theorem momentJFair {p} {z} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (50*(p+w)) z (Function.uncurry g.momentJ) :=
  unit_fair (fun _ => by zread [h.readXj,@spinRead]) (h.momentJInside hp hz)

theorem holAtX (j y) : HolAt (Function.uncurry g.X) (j,y) :=
  ⟨_,h.holX _⟩

theorem dX (j y i u) :
    difZ (Function.uncurry g.X) (j,y) (i,u) =
      i * g.Xj j y + u * g.density (j,y) := by
  have k := h.holAtX j y
  have l : g.Xj j y = difZ (Function.uncurry g.X) (j,y) (1,0) :=
    (((HasDifZ.id (x := j) (v := (1 : K))).pair (.const y)).comp k).difZ
  have r : difZ (g.X j) y 1 = difZ (Function.uncurry g.X) (j,y) (0,1) :=
    (((HasDifZ.const j).pair (HasDifZ.id (x := y) (v := (1 : K)))).comp k).difZ
  rw [l, ← (h.X_y j y).difZ, r,
    show (i,u) = i • ((1,0) : D) + u • ((0,1) : D) by simp,
    k.difZ_dir_add,k.difZ_dir_smul,k.difZ_dir_smul]
  rfl

theorem hasX {A : Type} [Add A] [SMul K A] {x d : A} {j y : A → K} {i u}
    (l : HasDifZ j x d i) (r : HasDifZ y x d u) :
    HasDifZ (fun x => g.X (j x) (y x)) x d
      (i * g.Xj (j x) (y x) + u * g.density (j x,y x)) := by
  rw [← h.dX]
  exact (l.pair r).comp (h.holAtX ..)

private theorem parts (j : K) (v u : D) :
    (∫ᶻ a, (spin (circle*a) u).1 * g.X j (spin (circle*a) v).1 ∂unitZ) =
      ∫ᶻ a, (spin (circle*a) u).2 * (spin (circle*a) v).2 *
        g.density (j,(spin (circle*a) v).1) ∂unitZ := by
  rw [eq_comm, ← sub_eq_zero, ← integralZ_sub]
  refine unitZ_dif (v := circle⁻¹)
    (f := fun a => (spin (circle*a) u).2 * g.X j (spin (circle*a) v).1)
    ?_ (by zread [h.readX,@spinRead]) (by zread [h.readX,h.density,@spinRead]) ?_
  · intro a b p
    have p' := cartInt_k.mp p
    dsimp only
    rw [mul_add,spin_add,spin_add,spin_circle p',spin_circle p']
  · intro a
    have f := (HasDifZ.const circle).mul (HasDifZ.id (x := a) (v := circle⁻¹))
    rw [zero_mul,zero_add,mul_inv_cancel₀ circle_ne] at f
    have k := (spin_tan f u).snd.mul (h.hasX (.const j) (spin_tan f v).fst)
    convert k using 1
    dsimp
    ring

theorem moment_eq (j v) :
    g.moment j v = mean v (fun u => u.2^2 * g.density (j,u.1)) := by
  unfold Rotor.moment mean
  simp only [pow_two]
  exact h.parts j v v

theorem moment_deriv (j v i u) :
    HasDifZ (Function.uncurry g.moment) (j,v) (i,u)
      (i*g.momentJ j v + (v.1*u.1+v.2*u.2)*g.densityMean j v) := by
  let f (z : K × D) a := (spin (circle*a) z.2).1 * g.X z.1 (spin (circle*a) z.2).1
  obtain ⟨p,hp,hz⟩ := any_price (j,v)
  have d := hasDifZ_integralZ_finite_hol (f := f) (x := (j,v))
    (fun a ha => (h.momentInside hp hz a ha).hol)
    (fun _ _ => by unfold f; zread [h.readX,@spinRead]) ⟨_,subset_rfl⟩ (i,u)
  have k a : difZ (fun z => f z a) (j,v) (i,u) =
      (spin (circle*a) u).1 * g.X j (spin (circle*a) v).1 +
      (spin (circle*a) v).1 *
        (i*g.Xj j (spin (circle*a) v).1 +
         (spin (circle*a) u).1 * g.density (j,(spin (circle*a) v).1)) := by
    have s := HasDifZ.id (x := (j,v)) (v := (i,u))
    have y := (spin_delta (circle*a) s.snd).fst
    exact (y.mul (h.hasX s.fst y)).difZ
  suffices i*g.momentJ j v + (v.1*u.1+v.2*u.2)*g.densityMean j v =
      ∫ᶻ a, difZ (fun z => f z a) (j,v) (i,u) ∂unitZ from (this.symm ▸ d)
  simp only [k, Rotor.momentJ, Rotor.densityMean,mean]
  rw [integralZ_add,h.parts,← integralZ_const_mul,← integralZ_const_mul,
      ← integralZ_add,← integralZ_add]
  apply congrArg (integralZ unitZ)
  funext a
  rw [← spin_dot (circle*a) v u]
  ring

end Machine

/-! ## Cyclic corrections -/

namespace Tape
variable (r : Tape) (q : ℝ)

def speedJ (j : ℝ) (v) :=
  q * (r.momentJ j v - v.1 * r.Xj j v.1 / r.lag j v)

def speedP (j : ℝ) (v) :=
  q * (r.moment j v - v.2^2 * r.densityMean j v) - j * r.speedJ q j v

def shiftP (j : ℝ) (v) := prim v (fun u => r.lag j u * r.speedP q j u)
def shiftJ (j : ℝ) (v) := prim v (fun u => r.lag j u * r.speedJ q j u)
end Tape

/-- Additional data for rendering and pricing using q. -/
structure Engine (g : Rotor) (e : K) (w : ℝ) (r : Hy Tape)
    (s : Rig K) (q : Hy ℝ) : Prop extends Machine g e w r where
  q_pos : 0 < s.q
  price_q : Price (-w) s.q
  low_q : Low w s.q
  read_q : Reads s.q q

namespace Engine
variable {g : Rotor} {e : K} {w : ℝ} {r : Hy Tape} {s : Rig K} {q : Hy ℝ}
variable (h : Engine g e w r s q)
include h

theorem speedJRead ⦃j : K⦄ ⦃v : D⦄ ⦃i : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) :
    Reads (g.speedJ s j v) (r.speedJ q i z) := by
  unfold Rotor.speedJ Tape.speedJ
  zread [a,b,h.read_q,h.momentJRead,h.readXj,h.lagRead]
  exact (h.lag_pos ..).ne'

theorem speedPRead ⦃j : K⦄ ⦃v : D⦄ ⦃i : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) :
    Reads (g.speedP s j v) (r.speedP q i z) := by
  unfold Rotor.speedP Tape.speedP
  zread [a,b,h.read_q,h.momentRead,h.denAvgRead,h.speedJRead]

theorem speedJFair {p} {z} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (200*(p+w)) z (Function.uncurry (g.speedJ s)) := by
  have x := FairZ.id hp hz
  have y := x.snd.fst.mul ((x.fst.pair x.snd.fst).postZ h.XjFair)
  have d := (h.momentJFair hp hz).minus (y.div (h.lagFair hp hz) (h.lagLow z.1 z.2))
  exact ((FairZ.const h.w0 h.price_q).mul d).mono (by rarith [hp,h.w0])

theorem speedPFair {p} {z} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (300*(p+w)) z (Function.uncurry (g.speedP s)) := by
  have x := FairZ.id hp hz
  have y := (h.momentFair hp hz).minus ((x.snd.snd.pow 2).mul (h.denAvgFair hp hz))
  exact (((FairZ.const h.w0 h.price_q).mul y).minus
    (x.fst.mul (h.speedJFair hp hz))).mono (by push_cast; rarith [hp,h.w0])

theorem shiftJRead ⦃j : K⦄ ⦃v : D⦄ ⦃i : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) :
    Reads (g.shiftJ s j v) (r.shiftJ q i z) :=
  primRead b (by zread [a,h.lagRead,h.speedJRead])

theorem shiftJFair {p} {z} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (4000*(p+w)) z (Function.uncurry (g.shiftJ s)) := by
  unfold Function.uncurry Rotor.shiftJ primitive
  rw [← zero_add (4000*_)]
  apply (FairZ.const₀ circle_price).mul
  apply unit_fair (fun _ => by zread [h.lagRead,h.speedJRead,@spinRead])
  intro a ha
  have x := orbitFair hp hz ha
  exact ((FairZ.const₀ (price_unit ha)).mul
    ((x.postZ h.lagFair).mul (x.postZ h.speedJFair))).mono (by rarith [hp,h.w0])

theorem shiftPRead ⦃j : K⦄ ⦃v : D⦄ ⦃i : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) :
    Reads (g.shiftP s j v) (r.shiftP q i z) :=
  primRead b (by zread [a,h.lagRead,h.speedPRead])

theorem shiftPFair {p} {z} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (4000*(p+w)) z (Function.uncurry (g.shiftP s)) := by
  unfold Function.uncurry Rotor.shiftP primitive
  rw [← zero_add (4000*_)]
  apply (FairZ.const₀ circle_price).mul
  apply unit_fair (fun _ => by zread [h.lagRead,h.speedPRead,@spinRead])
  intro a ha
  have x := orbitFair hp hz ha
  exact ((FairZ.const₀ (price_unit ha)).mul
    ((x.postZ h.lagFair).mul (x.postZ h.speedPFair))).mono (by rarith [hp,h.w0])

/-- No cumulative angle drift per period. -/
theorem noDriftJ (j v) :
    mean v (fun u => g.lag j u * g.speedJ s j u) = 0 := by
  have k a :
      g.lag j (spin a v) * g.speedJ s j (spin a v) =
        s.q * (g.momentJ j v * g.lag j (spin a v) -
          (spin a v).1 * g.Xj j (spin a v).1) := by
    rw [Rotor.speedJ,h.momentJSpin]
    field_simp [(h.lag_pos j (spin a v)).ne']
  unfold mean
  simp only [k]
  rw [integralZ_const_mul,integralZ_sub,integralZ_const_mul]
  change s.q * (g.momentJ j v * mean v (g.lag j) - g.momentJ j v) = 0
  rw [h.mean_lag,mul_one,sub_self,mul_zero]

theorem noDriftP (j v) :
    mean v (fun u => g.lag j u * g.speedP s j u) = 0 := by
  have k a :
      g.lag j (spin a v) * g.speedP s j (spin a v) =
        s.q * (g.moment j v * g.lag j (spin a v) -
          (spin a v).2^2 * g.density (j,(spin a v).1)) -
        j * (g.lag j (spin a v) * g.speedJ s j (spin a v)) := by
    rw [Rotor.speedP,h.momentSpin,Rotor.lag]
    field_simp [(h.denAvgPos j (spin a v)).ne']
  unfold mean
  simp only [k]
  rw [integralZ_sub,integralZ_const_mul,integralZ_sub,integralZ_const_mul,
      integralZ_const_mul]
  change s.q * (g.moment j v * mean v (g.lag j) -
    mean v (fun u => u.2^2*g.density (j,u.1))) -
    j * mean v (fun u => g.lag j u * g.speedJ s j u) = 0
  rw [h.mean_lag,mul_one,← h.moment_eq,h.noDriftJ]
  ring

theorem angleHol (j v t) : HolAt (g.angle j v) t := by
  obtain ⟨_,p,m⟩ := any_price ((j,v),t)
  exact (h.angleFair p m).holAt.comp ((HolAt.const (j,v)).pair HolAt.id)

theorem angle_tan (j v) :
    HasDifZ (g.angle j v) 0 1 (g.lag j v)⁻¹ := by
  let f a := a + g.delay j (spin a v) - g.delay j v
  have z : f 0 = 0 := by simp [f,spin_zero]
  have d : HasDifZ f 0 1 (g.lag j v) := by
    have k := (HasDifZ.id.add (h.delay_spin j 0 v)).sub (.const (g.delay j v))
    rw [spin_zero,sub_zero,add_sub_cancel] at k
    exact k
  have eq : (fun a => g.angle j v (f a)) = id := by
    funext a; exact h.angle_unique _ _ _ _ (by simp [f])
  have d' := d.dir_smul (g.lag j v)⁻¹
  rw [smul_eq_mul,mul_one,smul_eq_mul,inv_mul_cancel₀ (h.lag_pos ..).ne'] at d'
  have k := d'.comp (h.angleHol j v (f 0))
  rw [eq,z] at k
  have l : difZ (g.angle j v) 0 1 = (g.lag j v)⁻¹ := k.difZ.symm.trans HasDifZ.id.difZ
  rw [← l]
  exact (h.angleHol ..).hasDifZ 1

theorem shiftP_tan (j v) :
    HasDifZ (fun t => g.shiftP s j (spin (g.angle j v t) v)) 0 1 (g.speedP s j v) := by
  let f a := g.shiftP s j (spin a v)
  have d : HasDifZ f 0 1 (g.lag j v * g.speedP s j v) := by
    have r := primitive_spin (f := fun u => g.lag j u * g.speedP s j u)
      (by zread [h.lagRead,h.speedPRead]) 0 v
    rw [spin_zero,h.noDriftP,sub_zero] at r
    exact r
  have hfa (a) : HolAt f a := by
    obtain ⟨_,p,m⟩ := any_price (a,v)
    obtain ⟨_,q,n⟩ := any_price (j,spin a v)
    have u : HolAt (fun t => spin t v) a :=
      (spinFair p m).holAt.comp (x := a) (f := fun t => (t,v)) (HolAt.id.pair (.const v))
    exact (h.shiftPFair q n).holAt.comp (x := a) (f := fun t => (j,spin t v))
      ((HolAt.const j).pair u)
  have D := d.dir_smul (g.lag j v)⁻¹
  rw [smul_eq_mul,mul_one,smul_eq_mul,inv_mul_cancel_left₀ (h.lag_pos ..).ne'] at D
  have k := (h.angle_tan j v).comp (hfa _)
  rw [h.angle_zero,D.difZ] at k
  exact k

theorem shiftJ_tan (j v) :
    HasDifZ (fun t => g.shiftJ s j (spin (g.angle j v t) v)) 0 1 (g.speedJ s j v) := by
  let f a := g.shiftJ s j (spin a v)
  have d : HasDifZ f 0 1 (g.lag j v * g.speedJ s j v) := by
    have r := primitive_spin (f := fun u => g.lag j u * g.speedJ s j u)
      (by zread [h.lagRead,h.speedJRead]) 0 v
    rw [spin_zero,h.noDriftJ,sub_zero] at r
    exact r
  have hfa (a) : HolAt f a := by
    obtain ⟨_,p,m⟩ := any_price (a,v)
    obtain ⟨_,q,n⟩ := any_price (j,spin a v)
    have u : HolAt (fun t => spin t v) a :=
      (spinFair p m).holAt.comp (x := a) (f := fun t => (t,v)) (HolAt.id.pair (.const v))
    exact (h.shiftJFair q n).holAt.comp (x := a) (f := fun t => (j,spin t v))
      ((HolAt.const j).pair u)
  have D := d.dir_smul (g.lag j v)⁻¹
  rw [smul_eq_mul,mul_one,smul_eq_mul,inv_mul_cancel_left₀ (h.lag_pos ..).ne'] at D
  have k := (h.angle_tan j v).comp (hfa _)
  rw [h.angle_zero,D.difZ] at k
  exact k

end Engine
end

/-! ## Moving points

When a coordinate might be arbitrary in size (like a time),
we often estimate only differences.
-/

section
variable {A B C : Type}
variable [Sub A] [Prices A] [Arcs A]
variable [Prices B] [Arcs B] [AddCommGroup B] [Module K B] [Cart B]
variable [Prices C] [Arcs C]
variable {x : A} {f g : A → B} {p q : ℝ}

def Moves (p : ℝ) (x : A) (f : A → B) :=
  FairZ p x (fun y => f y - f x)

namespace Moves
omit [Module K B] [Cart B] in
theorem fairDelta (h : Moves p x f) : FairZ p x (fun y => f y - f x) := h
theorem mono (h : Moves p x f) (l : p ≤ q) : Moves q x f := h.fairDelta.mono l
theorem nonneg (h : Moves p x f) : 0 ≤ p := h.fairDelta.nonneg

theorem hol (h : Moves p x f) : Hol f (disc p x) :=
  (h.fairDelta.hol.add (.const (f x))).congr (fun _ _ => sub_add_cancel ..)

theorem fair (h : Moves p x f) (b : Price (-p) (f x)) : FairZ p x f :=
  (h.fairDelta.add (.const h.nonneg b)).congr (fun _ _ => sub_add_cancel ..)

theorem add (h : Moves p x f) (k : Moves p x g) : Moves p x (fun y => f y + g y) :=
  (h.fairDelta.add k.fairDelta).congr (fun _ _ => by dsimp only; abel)

theorem sub (h : Moves p x f) (k : Moves p x g) : Moves p x (fun y => f y - g y) :=
  (h.fairDelta.sub k.fairDelta).congr (fun _ _ => by dsimp only; abel)

theorem const (a : B) (hp : 0 ≤ p) : Moves p x (fun _ => a) :=
  FairZ.const hp (by rw [sub_self]; exact .zero)

theorem fst [AddCommGroup C] {f : A → B × C} (h : Moves p x f) :
    Moves p x (fun y => (f y).1) := h.fairDelta.fst

theorem snd [AddCommGroup C] {f : A → B × C} (h : Moves p x f) :
    Moves p x (fun y => (f y).2) := h.fairDelta.snd

theorem pair [AddCommGroup C] {g : A → C} (h : Moves p x f) (k : Moves p x g) :
    Moves p x (fun y => (f y,g y)) := h.fairDelta.pair k.fairDelta

theorem eval {ι : Type} {f : A → ι → B} (h : Moves p x f) (i) :
    Moves p x (fun y => f y i) := h.fairDelta.apply i

end Moves
end

section
variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Prices C] [Arcs C] {x : A} {f : A → B} {g : B → C} {p q : ℝ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FairZ.moves (h : FairZ p x f) : Moves p x f :=
  h.sub (.const h.nonneg h.price)

namespace Moves

theorem id (hp : 0 ≤ p) : Moves p x (fun y => y) :=
  ⟨hp, Hol.id.sub (.const x), fun _ hy => (mem_disc.mp hy).price.mono (by rarith [hp])⟩

variable [ArcTheory]

theorem mapsTo (h : Moves p x f) (l : -p ≤ q) :
    MapsTo f (disc (2*p+q) x) (disc q (f x)) := by
  intro y hy
  have z := mem_disc.mp (h.fairDelta.mapsTo l hy)
  rw [sub_self,sub_zero] at z
  exact mem_disc.mpr z

theorem thenFair (h : Moves p x f) (k : FairZ q (f x) g) :
    FairZ (2*p+q) x (fun y => g (f y)) := by
  have m := h.mapsTo (q := q) (by rarith [h.nonneg,k.nonneg])
  exact ⟨by rarith [h.nonneg,k.nonneg],
    k.hol.comp ((h.mono (by rarith [h.nonneg,k.nonneg])).hol) m,
    fun _ hy => (k.bound _ (m hy)).mono (by rarith [h.nonneg])⟩

theorem thenZ [AddCommGroup C] (h : Moves p x f) (k : Moves q (f x) g) :
    Moves (2*p+q) x (fun y => g (f y)) :=
  h.thenFair k.fairDelta

end Moves
end

/-! ## Back to cylinder coordinates -/

theorem tripleRead {a b c} {x y z : Hy ℝ} (l : Reads (a : K) x)
    (m : Reads (b : K) y) (n : Reads (c : K) z) :
    Reads (triple a b c) (triple x y z) := by
  apply reads_pi_iff.mpr
  intro i; fin_cases i
  exact l
  exact m
  exact n

theorem baseptRead {a b c d} {x y z u : Hy ℝ} (l : Reads (a : K) x)
    (m : Reads (b : K) y) (n : Reads (c : K) z) (o : Reads (d : K) u) :
    Reads (basept a b c d) (basept x y z u) := by
  apply reads_pi_iff.mpr
  intro i; fin_cases i
  exact l
  exact m
  exact n
  exact o

namespace Tape
variable (r : Tape) (q : ℝ)

def point (z : DeckPt ℝ) : ℝ × ℝ :=
  (r.Y (j z) (pos z), b z / (q*P z))

def I (z : DeckPt ℝ) :=
  P z * q * r.moment (j z) (r.point q z)

def turn (t : ℝ) (z : DeckPt ℝ) : DeckPt ℝ :=
  let j := j z
  let v := r.point q z
  let u := rot (r.angle j v t) v
  (basept (z.1 0)
    (z.1 1 + (r.shiftP q j u - r.shiftP q j v))
    (z.1 2 + (r.shiftJ q j u - r.shiftJ q j v))
    (r.X j u.1),
   triple (P z) (J z) (q * P z * u.2))

end Tape

/-- Modest noncyclic arguments; both P and its reciprocal are controlled. -/
structure Zone (p : ℝ) (z : E) : Prop where
  nonneg : 0 ≤ p
  radial : Price (-p) (pos z)
  mom : Price (-p) z.2
  low : Low p (P z)

namespace Zone
variable {p : ℝ} {z : E}

theorem of_tray (hp : 0 ≤ p) (hz : z ∈ tray p) : Zone p z :=
  ⟨hp,hz.2.1,hz.2.2,hz.1.2.low.mono hp⟩

theorem some (hz : P z ≠ 0) : ∃ p, Zone p z := by
  obtain ⟨p,a⟩ := exists_price z
  obtain ⟨q,b⟩ := exists_low hz
  let w := max 0 (max (-p) q)
  have l := (le_max_left (-p) q).trans (le_max_right 0 _)
  have c : Price (-w) z := a.mono (neg_le.mp l)
  exact ⟨_, le_max_left _ _, c.fst.apply _, c.snd,
    b.mono ((le_max_right _ _).trans (le_max_right _ _))⟩

variable (h : Zone p z)
include h

theorem posFair : FairZ p z pos :=
  ((Moves.id h.nonneg).fst.eval 3).fair h.radial

theorem momFair : FairZ p z (fun z => z.2) :=
  (Moves.id h.nonneg).snd.fair h.mom

theorem PFair : FairZ p z P := h.momFair.apply 0

theorem jFair [ArcTheory] : FairZ (4*p) z j :=
  ((h.momFair.apply 1).div h.PFair h.low).mono (by rarith)

end Zone

theorem jRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (k : Reads z y) (n : P z ≠ 0) :
    Reads (j z) (j y) := (k.snd.apply 1).div (k.snd.apply 0) n

namespace Rotor

/-- Rotor point after the turn (even before requiring P nonzero). -/
def post (g : Rotor) (s : Rig K) (t : K) (z : E) : D :=
  spin (g.angle (j z) (g.point s z) t) (g.point s z)

theorem turn_repr (g : Rotor) (s : Rig K) (t z) :
    g.turn s t z =
    (basept (z.1 0)
     (z.1 1 + (g.shiftP s (j z) (g.post s t z) - g.shiftP s (j z) (g.point s z)))
     (z.1 2 + (g.shiftJ s (j z) (g.post s t z) - g.shiftJ s (j z) (g.point s z)))
     (g.X (j z) (g.post s t z).1),
      triple (P z) (J z) (s.q * P z * (g.post s t z).2)) := rfl

theorem j_turn (g : Rotor) (s : Rig K) (t z) : j (g.turn s t z) = j z := rfl

end Rotor

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
variable [RenderIntegrationTheory] [TransferTheory] [FilterTheory]
namespace Engine
variable {g : Rotor} {e : K} {w : ℝ} {r : Hy Tape} {s : Rig K} {q : Hy ℝ}
variable (h : Engine g e w r s q) {p : ℝ} {z : E}
include h

theorem pointRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (k : Reads z y) (n : P z ≠ 0) :
    Reads (g.point s z) (r.point q y) := by
  apply (h.readY (jRead k n) (k.fst.apply 3)).pair
  exact (k.snd.apply 2).div (h.read_q.mul (k.snd.apply 0)) (mul_ne_zero h.q_pos.ne' n)

theorem IRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (k : Reads z y) (n : P z ≠ 0) :
    Reads (g.I s z) (r.I q y) :=
  ((k.snd.apply 0).mul h.read_q).mul (h.momentRead (jRead k n) (h.pointRead k n))

theorem turnRead ⦃t : K⦄ ⦃a : Hy ℝ⦄ ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄
    (l : Reads t a) (k : Reads z y) (n : P z ≠ 0) :
    Reads (g.turn s t z) (r.turn q a y) := by
  unfold Rotor.turn Tape.turn P J
  zread [l,k,jRead k n,h.pointRead k n,@baseptRead,@tripleRead,@spinRead,h.angleRead,
    h.shiftPRead,h.shiftJRead,h.readX,h.read_q]

theorem pointFair (hz : Zone p z) : FairZ (1000*(p+w)) z (g.point s) := by
  have y := (hz.jFair.zipZ hz.posFair).postZ h.YFair
  have k := (hz.momFair.apply 2).div ((FairZ.const h.w0 h.price_q).mul hz.PFair)
    (h.low_q.mul hz.low)
  exact (y.zipZ k).mono (by rarith [hz.nonneg,h.w0])

theorem IFair (hz : Zone p z) : FairZ (100000*(p+w)) z (g.I s) :=
  ((hz.PFair.mul (.const h.w0 h.price_q)).mul
    ((hz.jFair.zipZ (h.pointFair hz)).postZ h.momentFair)).mono (by rarith [hz.nonneg,h.w0])

end Engine

namespace Engine
variable {g : Rotor} {e : K} {w : ℝ} {r : Hy Tape} {s : Rig K} {q : Hy ℝ}
variable (h : Engine g e w r s q) {p : ℝ} {z : E}
include h

theorem post_period (t z) {a} (k : IntK a) :
    g.post s (t+circle*a) z = g.post s t z := by
  unfold Rotor.post
  rw [h.angle_add,h.angle_circle _ _ k,spin_add,spin_circle k]

theorem postFair (hz : Zone p z) (t) :
    FairZ (10^10*(p+w)) (t,z) (Function.uncurry (g.post s)) := by
  obtain ⟨a,k,l,r⟩ := IntK.exists_floor (t/circle)
  have y : Price (-(0:ℝ)) (t-circle*a) := by
    have c := circle_price.mul
      (Price.one.of_le (sub_nonneg.mpr l) (by linarith only [r]))
    rw [mul_sub,mul_div_cancel₀ _ circle_ne] at c
    exact c.mono (by rarith)
  have x := Moves.id (x := (t,z)) le_rfl
  have b := (x.fst.sub (.const _ le_rfl)).fair y
  have v := x.snd.thenFair (h.pointFair hz)
  have j := x.snd.thenFair hz.jFair
  have φ := ((j.zipZ v).zipZ b).postZ h.angleFair
  refine (((φ.zipZ v).postZ spinFair).mono (by rarith [hz.nonneg,h.w0])).congr ?_
  intro u _
  change g.post s (u.1-circle*a) u.2 = g.post s u.1 u.2
  rw [← h.post_period (u.1-circle*a) u.2 k,sub_add_cancel]

theorem turnFair (hz : Zone p z) (t) :
    FairZ (10^15*(p+w)) (t,z) (fun u => g.turn s u.1 u.2 - u.2) := by
  have s0 : 0 ≤ 10^15*(p+w) := by rarith [hz.nonneg,h.w0]
  have x := (Moves.id (x := (t,z)) le_rfl).snd
  have u := h.postFair hz t
  have i := x.thenFair hz.jFair
  have iu := i.zipZ u
  have iv := i.zipZ (x.thenFair (h.pointFair hz))
  simp only [Rotor.turn_repr]
  refine FairZ.pair (FairZ.pi' ?_) (FairZ.pi' ?_)
  · intro c
    fin_cases c <;> simp
    · exact FairZ.zero.mono s0
    · exact ((iu.postZ h.shiftPFair).minus (iv.postZ h.shiftPFair)).mono
        (by rarith [hz.nonneg,h.w0])
    · exact ((iu.postZ h.shiftJFair).minus (iv.postZ h.shiftJFair)).mono
        (by rarith [hz.nonneg,h.w0])
    · exact (((i.zipZ u.fst).postZ h.XFair).minus (x.thenFair hz.posFair)).mono
        (by rarith [hz.nonneg,h.w0])
  · intro c
    have v := x.thenFair hz.momFair
    fin_cases c
    · exact ((v.apply 0).minus (v.apply 0)).mono (by rarith [hz.nonneg,h.w0])
    · exact ((v.apply 1).minus (v.apply 1)).mono (by rarith [hz.nonneg,h.w0])
    · exact ((((FairZ.const h.w0 h.price_q).mul (v.apply 0)).mul u.snd).minus
        (v.apply 2)).mono (by rarith [hz.nonneg,h.w0])

theorem point_turn (t) (n : P z ≠ 0) :
    g.point s (g.turn s t z) = g.post s t z := by
  change (g.Y (j z) (g.X (j z) (g.post s t z).1),
      s.q*P z*(g.post s t z).2 / (s.q*P z)) = _
  rw [h.YX,mul_div_cancel_left₀ _ (mul_ne_zero h.q_pos.ne' n)]

theorem post_zero (z) : g.post s 0 z = g.point s z := by
  rw [Rotor.post,h.angle_zero,spin_zero]

theorem turn_zero (n : P z ≠ 0) : g.turn s 0 z = z := by
  rw [Rotor.turn_repr,h.post_zero,sub_self,sub_self,add_zero,add_zero]
  simp only [Rotor.point,h.XY,Rig.k,mul_div_cancel₀ _ (mul_ne_zero h.q_pos.ne' n)]
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem turn_period (t z) {a} (k : IntK a) :
    g.turn s (t+circle*a) z = g.turn s t z := by
  rw [Rotor.turn_repr,Rotor.turn_repr,h.post_period _ _ k]

theorem post_add (a b) (n : P z ≠ 0) :
    g.post s (a+b) z = g.post s a (g.turn s b z) := by
  rw [Rotor.post,Rotor.post,Rotor.j_turn,h.point_turn b n,h.angle_add,spin_add]
  rfl

theorem turn_add (a b) (n : P z ≠ 0) :
    g.turn s (a+b) z = g.turn s a (g.turn s b z) := by
  rw [Rotor.turn_repr,Rotor.turn_repr,Rotor.j_turn,h.point_turn b n,← h.post_add _ _ n]
  have f (x y z w : K) : x + (z-w) + (y-z) = x + (y-w) := by abel
  simp only [Rotor.turn_repr,basept_1,basept_2,f]
  rfl

/-! ## The vector field -/

theorem invLag_density (j v) :
    (g.lag j v)⁻¹ * g.density (j,v.1) = g.densityMean j v := by
  have d := div_mul_cancel₀ (g.density (j,v.1)) (h.denAvgPos j v).ne'
  change g.lag j v * _ = _ at d
  rw [← d,inv_mul_cancel_left₀ (h.lag_pos ..).ne']

theorem dI (n : P z ≠ 0) (d : E) :
    let v := g.point s z
    let a := j z
    difZ (g.I s) z d =
      P d * g.speedP s a v + J d * g.speedJ s a v +
      b d * (v.2 * g.densityMean a v) +
      pos d * (s.q * P z * (g.lag a v)⁻¹ * v.1) := by
  intro v a
  let i := difZ j z d
  let u := difZ (g.point s) z d
  obtain ⟨p,hz⟩ := Zone.some n
  have x := HasDifZ.id (x := z) (v := d)
  have pd : HasDifZ P z d (P d) := x.snd.apply 0
  have iv : HasDifZ j z d i := hz.jFair.holAt.hasDifZ d
  have du : HasDifZ (g.point s) z d u := (h.pointFair hz).holAt.hasDifZ d
  have near {y} (m : y ∈ disc (2*p+p) z) := (hz.PFair.low hz.low m).ne_zero
  have c1 : J d = i*P z + a*P d :=
    (x.snd.apply 1).uniq ((iv.mul pd).congr (mem_nhdsZ.mpr
      ⟨_, fun y m => div_mul_cancel₀ (J y) (near m)⟩))
  have c2 : b d = u.2*(s.q*P z) + v.2*(0*P z+s.q*P d) :=
    (x.snd.apply 2).uniq ((du.snd.mul ((HasDifZ.const s.q).mul pd)).congr
      (mem_nhdsZ.mpr ⟨_, fun y m =>
        div_mul_cancel₀ (b y) (mul_ne_zero h.q_pos.ne' (near m))⟩))
  have c3 : pos d = i*g.Xj a v.1 + u.1*g.density (a,v.1) :=
    (x.fst.apply 3).uniq ((h.hasX iv du.fst).congr
      (Filter.Eventually.of_forall (fun y => h.XY (j y) (pos y))))
  obtain ⟨_,vp,pv⟩ := any_price (j z,g.point s z)
  have L := (iv.pair du).comp (h.momentFair vp pv).holAt
  rw [(h.moment_deriv _ _ _ _).difZ] at L
  have k : difZ (g.I s) z d =
      (P d*s.q + P z*0)*g.moment a v +
      P z*s.q*(i*g.momentJ a v + (v.1*u.1+v.2*u.2)*g.densityMean a v) :=
    ((pd.mul (.const s.q)).mul L).difZ
  rw [k,c1,c2,c3,Rotor.speedP,Rotor.speedJ, div_eq_mul_inv]
  rw [← h.invLag_density a v]
  ring

omit h in
private theorem field_formula {z : E} (f : E → K) (a c k l : K)
    (h : ∀ d, difZ f z d = P d*a + J d*c + b d*k + pos d*l) :
    field f z = (basept 0 a c k,triple 0 0 (-l)) := by
  have p : Plate.dp f z = triple a c k := by
    funext i; rw [Plate.dp,h]; fin_cases i <;> simp [P,J,b,pos]
  unfold field
  rw [p]
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · funext i
    simp only [Pi.neg_apply,Plate.dx,h]
    fin_cases i <;> simp [P,J,b,pos]

theorem turn_deriv (n : P z ≠ 0) :
    HasDifZ (fun t => g.turn s t z) 0 1 (field (g.I s) z) := by
  let a := j z
  let v := g.point s z
  have d := spin_tan (h.angle_tan a v) v
  rw [h.angle_zero,spin_zero] at d
  change HasDifZ (fun t => g.post s t z) 0 1 _ at d
  have dx := h.hasX (.const a) d.fst
  rw [h.post_zero] at dx
  have ex : 0*g.Xj a v.1 + (g.lag a v)⁻¹*v.2 * g.density (a,v.1) =
      v.2 * g.densityMean a v := by rw [← h.invLag_density]; ring
  have cyclic (b c : K) {f : K → K} {d} (r : HasDifZ f 0 1 d) :
      HasDifZ (fun t => b+(f t-c)) 0 1 d :=
    ((HasDifZ.const b).add (r.sub (.const c))).congr_value (by simp)
  rw [field_formula _ _ _ _ _ (h.dI n)]
  simp only [Rotor.turn_repr]
  apply HasDifZ.pair
  · apply hasDifZ_pi_iff.mpr
    intro i; fin_cases i
    · exact HasDifZ.const (z.1 0)
    · exact cyclic (z.1 1) (g.shiftP s a v) (h.shiftP_tan a v)
    · exact cyclic (z.1 2) (g.shiftJ s a v) (h.shiftJ_tan a v)
    · exact dx.congr_value ex
  · apply hasDifZ_pi_iff.mpr
    intro i; fin_cases i
    · exact HasDifZ.const (P z)
    · exact HasDifZ.const (J z)
    · have e : 0*(g.post s 0 z).2 + s.q * P z * (-((g.lag a v)⁻¹*v.1)) =
          -(s.q*P z*(g.lag a v)⁻¹*v.1) := by ring
      exact ((HasDifZ.const (s.q * P z)).mul d.snd).congr_value e

omit h in
private theorem written {A B R S : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [Prices B] [Arcs B] [Reps A R] [Reps B S]
    {f : A → B} {U : Set A} {w : ℝ}
    (l : LiftsOn f U) (b : ∀ x ∈ U, FairZ w x f) : Written f U w :=
  ⟨l,fun x m => (b x m).hol,fun x m => (b x m).price⟩

theorem prices {v} (le : w ≤ v) : g.PricesAt s v := by
  have v0 := h.w0.trans le
  constructor
  · exact written (by unfold Function.uncurry; zread [h.readX])
      (fun _ m => (h.XFair v0 m).mono (by unfold loose; rarith [le,v0]))
  · exact written (by unfold Function.uncurry; zread [h.readXj])
      (fun _ m => (h.XjFair v0 m).mono (by unfold loose; rarith [le,v0]))
  · exact written (by unfold Function.uncurry; zread [h.readY])
      (fun _ m => (h.YFair v0 m).mono (by unfold loose; rarith [le,v0]))
  · exact written (by unfold Function.uncurry; zread [h.denAvgRead])
      (fun _ m => (h.denAvgFair v0 m).mono (by unfold loose; rarith [le,v0]))
  · exact written (by unfold Function.uncurry; zread [h.momentRead])
      (fun _ m => (h.momentFair v0 m).mono (by unfold loose; rarith [le,v0]))
  · exact written (by unfold Function.uncurry; zread [h.momentJRead])
      (fun _ m => (h.momentJFair v0 m).mono (by unfold loose; rarith [le,v0]))
  · apply written
    · zread [h.pointRead]
      exact fun _ m => m.1.1.ne'
    · exact fun _ m => (h.pointFair (Zone.of_tray v0 m)).mono (by unfold loose; rarith [le,v0])
  · apply written
    · zread [h.IRead]
      exact fun _ m => m.1.1.ne'
    · exact fun _ m => (h.IFair (Zone.of_tray v0 m)).mono (by unfold loose; rarith [le,v0])
  · apply written
    · zread [h.turnRead]
      exact fun _ m => m.1.1.ne'
    · rintro ⟨_,_⟩ m
      exact (h.turnFair (Zone.of_tray v0 m) _).mono (by unfold loose; rarith [le,v0])

theorem action : g.Action s e w where
  prices := h.prices
  X_y := h.X_y
  XY := h.XY
  YX := h.YX
  X_le := h.X_le
  densityMean_bounds := h.denAvgLim
  X := ⟨h.liftsX, fun _ _ => h.holAtX ..⟩
  Y := by
    refine ⟨by unfold Function.uncurry; zread [h.readY], ?_⟩
    intro z _; obtain ⟨_,hp,m⟩ := any_price z; exact (h.YFair hp m).holAt
  moment := by
    refine ⟨by unfold Function.uncurry; zread [h.momentRead], ?_⟩
    intro z _; obtain ⟨_,hp,m⟩ := any_price z; exact (h.momentFair hp m).holAt
  point := by
    refine ⟨by zread [h.pointRead]; exact fun _ m => ne_of_gt m, ?_⟩
    intro _ m; obtain ⟨_,k⟩ := Zone.some (ne_of_gt m); exact (h.pointFair k).holAt
  I := by
    refine ⟨by zread [h.IRead]; exact fun _ m => ne_of_gt m, ?_⟩
    intro _ m; obtain ⟨_,k⟩ := Zone.some (ne_of_gt m); exact (h.IFair k).holAt
  turn := by
    constructor
    · unfold Function.uncurry
      zread [h.turnRead]
      exact fun _ m => ne_of_gt m
    · rintro ⟨t,z⟩ m
      obtain ⟨_,k⟩ := Zone.some (ne_of_gt m)
      exact ⟨_, ((h.turnFair k t).hol.add Hol.id.snd).congr (fun _ _ => sub_add_cancel ..)⟩
  densityMean_spin := h.denAvgSpin
  moment_spin := h.momentSpin
  momentJ_spin := h.momentJSpin
  moment_eq := h.moment_eq
  moment_deriv := h.moment_deriv
  point_turn t _ m := ⟨_,h.point_turn t m.ne'⟩
  turn_zero _ m := h.turn_zero m.ne'
  turn_add a b _ m := h.turn_add a b m.ne'
  turn_circle a k z m := by simpa only [zero_add,h.turn_zero m.ne'] using h.turn_period 0 z k
  turn_deriv _ m := h.turn_deriv m.ne'

end Engine

theorem engine_of_data {g : Rotor} {s : Rig K} {e : K} {w : ℝ}
    (b : s.Bounds) (ok : g.Ok e w) (ge : 1 ≤ e) (w0 : 0 ≤ w)
    (tl : Low w s.t) (paid : Price (-w) e) :
    ∃ (r : Hy Tape) (q : Hy ℝ), Engine g e w r s q := by
  obtain ⟨C,c⟩ := ok.center.lifts
  obtain ⟨D,d⟩ := ok.density.lifts
  have p := b.t_pos.trans_le b.q.1
  refine ⟨⟨C,D,rep e,rep (mon (w+1))⟩,rep s.q,
    ⟨ok,ge,w0,paid,c,d,.rep e,
      ⟨mon (w+1),_,.rep _,.mon _,by rarith [w0],by rarith⟩⟩,
    p, tl.inv.of_le p.le b.q.2, ?_,.rep s.q⟩
  have u := one_div_le_one_div_of_le b.t_pos b.q.1
  rw [one_div,one_div] at u
  have y := inv_pos.mpr p
  have z := (tl.inv.of_le y.le u).inv y.ne'
  rwa [inv_inv,neg_neg] at z

end

theorem actionTheory
    [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
    [RenderIntegrationTheory] [TransferTheory] [FilterTheory] : ActionTheory where
  action b ok ge w0 tl paid := by
    obtain ⟨_,_,h⟩ := engine_of_data b ok ge w0 tl paid
    exact h.action

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Ray.actionTheory

end Ext.T.Ray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
