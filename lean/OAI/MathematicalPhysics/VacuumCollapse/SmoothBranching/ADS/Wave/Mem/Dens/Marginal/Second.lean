module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Lyre
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Second-order occupation expansion

Reflecting proof, ADS hcell (horizontal and bridge). In the mass
profile, first-order opposite ruling contributions nearly cancel.
Combining the next terms gives the ruling-difference Hessian,
an imbalance/rotation scalar and an explicit quadratic in the
field. We work in the same finite-jet bounds as for the rates,
using an exact algebraic stationarity relation to streamline
second order.

We also record the first-order expansion for signed occupation;
here there is no cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KGrow KArith
open ZoomCalc Ultra Hart Reel Pack Finset Hessian
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]

section
variable [Selection]

/-- Imbalance/rotation scalar. -/
def gain (p : Reel) := (p.Λ*p.j^2 + p.w*p.c*p.j)/2

variable [Limit] [Hart.Theory]

section
variable (p : Reel) (V : Wire)

/-- Linear part, applied here to the (mean-free) argument itself. -/
def partL (χ : Wire) (φ) :=
  4*(chime (anchor p) χ φ + (gain p-1/4)*χ φ)

def partQ (χ : Wire) (φ : K) :=
  3*nc (fun t => χ t^2) φ

/-- Expected leading term after multiplying by k². -/
def lead : Wire := partL p (nc V) + partQ (nc V)

def rest (φ : K) := p.k^2 * singing p V φ - lead p V φ

def X (i φ) := (p.roll V i φ).1

/-- Signed occupation variation. -/
def side (φ) := ∑ i ∈ active false, i.σ * p.piece i * X p V i φ

def slipSide (φ) := p.k * side p V φ - 2*nc V φ

def Xplus (i φ) := 1 + X p V i φ

def F (i φ) := p.finite (p.roll V) i φ
def D (i φ) := p.d (p.roll V) i φ
def off := p.offset V (p.roll V)

/-- Local rate after removing −σk. -/
def C (i φ) := V φ + F p V i φ - off p V

def center (i) := avg (fun φ => Xplus p V i φ * C p V i φ)

def normer (i) := avg (fun φ =>
  let x := -i.σ * p.k + C p V i φ
  x⁻¹ / (x+D p V i φ))

/-- Baseline finite rates follow the actual reel. -/
def F0 (i) := p.finite 0 i 0
def D0 (i) := p.d 0 i 0

/-- Here use reference. -/
def Db (i) := D0 (anchor p) i
def F1 (i φ) := finiteV (anchor p) (nc V) i φ
def D1 (i φ) := widthV (anchor p) (nc V) i φ

def baseC (i) := avg V + F0 p i - off p V

/-- Nonlinear part of the algebraic expansion. -/
def pair (u z c d : K) := z*(2*c+d)-u*c*(c+d)

def scaled (i φ) := i.σ * (p.k * X p V i φ)

def terms (i φ) :=
  pair (Xplus p V i φ) (scaled p V i φ) (C p V i φ) (D p V i φ)

def trial (i φ) :=
  pair 1 (2*nc V φ) (center p V i+nc V φ) (Db p i)

def linear (i φ) :=
  i.σ * (4*F1 p V i φ + 2*D1 p V i φ) + Db p i * nc V φ

def fTail (i φ) := p.k*(F p V i φ-F0 p i) - 2*F1 p V i φ
def dTail (i φ) := p.k*(D p V i φ-D0 p i) - 2*D1 p V i φ

def err (i φ) :=
  i.σ * (2*fTail p V i φ + dTail p V i φ) + (terms p V i φ-trial p V i φ)

def pedestal (i) :=
  (normer p V i)⁻¹ - p.k^2 + i.σ*p.k*(2*baseC p V i+D0 p i) -
    center p V i * (center p V i + Db p i)

def coeff (i) := 2*(i.σ*p.k+center p V i)

def toll (φ) := ∑ i ∈ active false,
    (p.piece i * err p V i φ +
    (p.piece i - (anchor p).piece i)*linear p V i φ)

end

theorem mean_lead (p : Reel) (V) : avg (lead p V) = 0 := by
  change integralZ circleZ (fun φ => partL p (nc V) φ+partQ (nc V) φ) = _
  simp only [partL, partQ, integralZ_add, integralZ_const_mul]
  change 4*(avg _+_*avg _)+3*avg _ = 0
  rw [chime_zero, nc_avg, nc_avg]
  karith

namespace Solo
variable {p : Reel} {V : Wire}
  (r : RollOK p V)
include r

theorem mean_X (i) : avg (X p V i) = 0 :=
  (fst_integralZ ..).symm.trans (congrArg Prod.fst (r.valid.mean i))

theorem mean_singing : avg (singing p V) = 0 := by
  change integralZ circleZ (fun φ => ∑ i ∈ active false, p.piece i * X p V i φ) = 0
  simp only [integralZ_sum, integralZ_const_mul]
  exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (mean_X r i)

theorem mean_rest : avg (rest p V) = 0 := by
  unfold avg rest
  rw [integralZ_sub, integralZ_const_mul, ← avg, mean_singing r, ← avg, mean_lead]; karith

variable [GenericTheory] [ArcTheory]

theorem lock (i φ) :
    let h := -i.σ * p.k + C p V i φ
    Xplus p V i φ * h * (h + D p V i φ) = (normer p V i)⁻¹ := by
  intro h
  set g := h + D p V i φ
  have e : Xplus p V i φ = h⁻¹ / g / normer p V i := by
    have v := congrArg Prod.fst (congrFun (congrFun r.update i) φ)
    change h⁻¹ / g / normer p V i - 1 = X p V i φ at v
    rw [Xplus, ← v]; karith
  have l : X p V i φ ≺ₖ 1 := by
    have w : Fog Budget.base 0 (tol^2) (fun _ => p.roll V i φ) :=
      .const (.of_le (Cart.size_nonneg _) (r.valid.size i φ))
    unfold X
    kgrow [(fog_prod_iff.mp w).1.zero_val, tol_pow]
  have u : Xplus p V i φ ≠ 0 := by unfold Xplus; kgrow [l]
  rw [e, div_eq_mul_inv, div_eq_mul_inv] at u ⊢
  have a := left_ne_zero_of_mul u
  have H : h ≠ 0 := by simpa using left_ne_zero_of_mul a
  have G : g ≠ 0 := by simpa using right_ne_zero_of_mul a
  rw [mul_right_comm _ _ h, mul_right_comm _ _ h, inv_mul_cancel₀ H, one_mul,
    mul_right_comm, inv_mul_cancel₀ G, one_mul]

theorem split (i φ) :
    p.k^2 * X p V i φ =
      coeff p V i * nc V φ + 3*nc V φ^2 +
      linear p V i φ + err p V i φ + pedestal p V i := by
  rw [coeff, linear, err, pedestal, terms, trial, pair, pair, scaled, ← lock r i φ, fTail, dTail, baseC, Xplus]
  unfold C nc
  karith [congrArg (fun s => s*p.k^2*(1+X p V i φ)) (sign_sq i)]

variable [Loom] [Stages]

omit [GenericTheory] [ArcTheory] in
theorem center_id :
    ∑ i ∈ active false, p.piece i * center p V i =
      -(1/2 - p.j^2*p.Λ/2) := by
  have e (i) :
      p.piece i * center p V i =
        (∫ᶻ φ, p.strip (p.roll V) i φ * (V φ + p.finite (p.roll V) i φ) ∂circleZ) -
        p.piece i * off p V := by
    unfold center avg C
    simp only [show ∀ a b, a*(b-off p V) = a*b-a*off p V from fun _ _ => mul_sub ..,
      integralZ_sub, integralZ_mul_const, Xplus, integralZ_add, circleZ_const]
    rw [show integralZ circleZ (X p V i) = 0 from mean_X r _, add_zero, one_mul, mul_sub,
      ← integralZ_const_mul]
    simp only [← mul_assoc]
    rfl
  simp only [e, sum_sub_distrib, ← sum_mul, Stages.piece, off, offset]
  karith

omit [GenericTheory] [ArcTheory] in
theorem gain_id :
    ∑ i ∈ active false, p.piece i * coeff p V i = 4*(gain p-1/4) := by
  have e (i) : p.piece i * coeff p V i =
      2*((i.σ*p.piece i)*p.k + p.piece i*center p V i) := by
    unfold coeff; karith
  simp only [e, ← mul_sum, sum_add_distrib, ← sum_mul, Stages.piece_signed, center_id r, k, gain]
  karith

omit r [ArcTheory] in
theorem shape (h : Stock (anchor p)) (φ) :
    ∑ i ∈ active false, (anchor p).piece i * linear p V i φ =
    4 * Hessian.raw (anchor p) (nc V) φ := by
  rw [Hessian.raw, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Hessian.pin, Hessian.mass, linear, Db, D0, F1, D1, A, piece, part, show (anchor p).j = 0 from rfl]
  rw [h.d_flat i φ]
  karith [congrArg (fun s => Selection.frac (anchor p).z i * (anchor p).d 0 i 0 *
    nc V φ * s) (sign_sq i)]

theorem bill (h : Stock (anchor p)) :
    ∃ c, ∀ φ, rest p V φ = toll p V φ + c := by
  refine ⟨(∑ i ∈ active false, p.piece i * pedestal p V i) +
    4*avg (Hessian.raw (anchor p) (nc V)) + 3*avg (fun t => nc V t^2), fun φ => ?_⟩
  have e (i) : p.k^2 * (p.piece i * X p V i φ) =
      p.piece i * coeff p V i * nc V φ + p.piece i * (3*nc V φ^2) +
      p.piece i*linear p V i φ + p.piece i*err p V i φ + p.piece i*pedestal p V i := by
    rw [mul_left_comm, split r]
    karith
  rw [rest, show singing p V φ = ∑ i ∈ active false, p.piece i * X p V i φ from rfl, mul_sum, toll]
  simp only [e, sub_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul, gain_id r, Stages.piece, shape h]
  simp only [lead, partL, partQ, chime, nc, Pi.add_apply]
  karith

end Solo

end

/-! ## Finite jet estimates -/

variable {n : ℕ}

structure Instead (n : ℕ) (f g : K → K) : Prop where
  right : Fog haze n 1 g
  sub : Fog haze n nu (fun t => f t - g t)

namespace Instead
variable {f g u v : K → K}

theorem congr (h : Instead n f g) (e : Set.EqOn f u delta) (k : Set.EqOn g v delta) :
    Instead n u v := ⟨h.right.congr k, h.sub.congr (fun _ c => congrArg₂ _ (e c) (k c))⟩

theorem down {k} (h : Instead (n+k) f g) : Instead n f g :=
  ⟨h.right.down (by omega), h.sub.down (by omega)⟩

variable [GenericTheory]

theorem two : Fog haze n 1 (fun _ => (2:K)) := .constK (by kgrow [])
theorem four : Fog haze n 1 (fun _ => (4:K)) := .constK (by kgrow [])

variable [ArcTheory]

omit [ArcTheory] in
theorem refl (h : Fog haze n 1 f) : Instead n f f :=
  ⟨h, Fog.zero.congr (fun _ _ => (sub_self _).symm)⟩

theorem left (h : Instead n f g) : Fog haze n 1 f :=
  ((h.sub.mono tiny.bound).add h.right).congr (fun _ _ => sub_add_cancel ..)

theorem add (h : Instead n f g) (j : Instead n u v) :
    Instead n (fun t => f t+u t) (fun t => g t+v t) :=
  ⟨h.right.add j.right, (h.sub.add j.sub).congr (fun _ _ => by dsimp; karith)⟩

theorem minus (h : Instead n f g) (j : Instead n u v) :
    Instead n (fun t => f t-u t) (fun t => g t-v t) :=
  ⟨h.right.sub j.right, (h.sub.sub j.sub).congr (fun _ _ => by dsimp; karith)⟩

theorem mul (h : Instead n f g) (j : Instead n u v) :
    Instead n (fun t => f t*u t) (fun t => g t*v t) :=
  ⟨h.right.mul_left j.right,
    ((h.sub.mul_right j.left).add (h.right.mul_left j.sub)).congr
      (fun _ _ => by dsimp; karith)⟩

theorem trans (h : Instead n f g) (j : Instead n g u) : Instead n f u :=
  ⟨j.right, (h.sub.add j.sub).congr (fun _ _ => by dsimp; karith)⟩

theorem symm (h : Instead n f g) : Instead n g f :=
  ⟨h.left, h.sub.neg.congr (fun _ _ => neg_sub ..)⟩

end Instead

variable [Selection] [Limit] [Hart.Theory]
variable [Loom] [Stages] {i : Species}
  {p : K → Reel} {V : K → Wire}

namespace StageSet
variable (h : StageSet n p V)
include h

theorem frac_anchor (a : i ∈ active false) [GenericTheory] :
    Fog haze n 1 (fun t => Selection.frac (anchor (p t)).z i) :=
  (Fog.constK ((h.ref zero_mem_delta).frac_ok a).1).congr
    (fun _ c => by rw [h.anchor_eq c])

variable [GenericTheory] [ArcTheory]

theorem piece (a : i ∈ active false) :
    Instead n (fun t => (p t).piece i) (fun t => (anchor (p t)).piece i) := by
  apply Instead.mul
  · have v : i.σ/2 ≲ₖ[haze] 1 := by kgrow [sign_abs i]
    constructor
    · exact Fog.constK (show (1+i.σ*0)/2 ≲ₖ[haze] 1 by rw [mul_zero]; kgrow [])
    · exact ((Fog.constK v).mul_left h.j).congr
        (fun t _ => by change _ = (1+i.σ*_)/2 - (1+i.σ*0)/2; karith)
  · exact ⟨h.frac_anchor a,
      ((Fog.constK (fgrad_bound i).up).mul_left h.z_gap).congr (fun _ _ => (frac_eq ..).symm)⟩

theorem x (i φ) : Fog haze n nu (fun t => X (p t) (V t) i φ) :=
  (fog_prod_iff.mp (h.roll.roll i φ)).1.mono h.kinv

theorem xplus (i φ) :
    Instead n (fun t => Xplus (p t) (V t) i φ) (fun _ => 1) :=
  ⟨.one, (h.x i φ).congr (fun _ _ => by dsimp [Xplus]; karith)⟩

theorem z_sub (i φ) :
    Fog haze n nu (fun t => scaled (p t) (V t) i φ - 2*nc (V t) φ) :=
  ((Fog.constK (show i.σ ≲ₖ[haze] 1 by kgrow [sign_abs i])).mul_left
    ((fog_prod_iff.mp (h.roll.sub i φ)).1.mono h.kinv)).congr (fun _ _ => by
      change i.σ * (_ * X _ _ _ _ - 2 * (i.σ * nc _ _)) = _
      unfold scaled; rw [mul_sub, mul_left_comm _ (2:K), ← mul_assoc i.σ i.σ,
        ← sq, sign_sq, one_mul])

theorem side_err (φ) :
    Fog haze n nu (fun t => slipSide (p t) (V t) φ) := by
  refine (Fog.sum (fun i a => (h.piece a).left.mul_left (h.z_sub i φ))).congr ?_
  intro t _
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, Stages.piece, one_mul, slipSide, side, mul_sum]
  exact congrArg (· - _) (sum_congr rfl fun _ _ => by unfold scaled; karith)

omit [ArcTheory] in
theorem uniform :
    RatesFog n p (fun _ => 0) :=
  Stages.rates_fog h.sweep.reach (fun _ _ => valid0) h.sweep.ts
    (h.j.mono tiny.bound) h.sweep.z (fun _ _ => .zero)

omit [GenericTheory] [ArcTheory] in
theorem rates {t} (c : t ∈ delta) : Rates (p t) ((p t).roll (V t)) :=
  Stages.rates (h.good c) (h.ok c).valid

omit [ArcTheory] in
theorem actualF (i φ) :
    Instead n (fun t => F (p t) (V t) i φ) (fun t => F0 (p t) i) :=
  ⟨h.uniform.finite i 0, ((h.roll.finite i φ).mono h.kinv).congr
    (fun _ c => congrArg (_ - ·) ((h.good c).finite_flat ..))⟩

omit [ArcTheory] in
theorem actualD (i φ) :
    Instead n (fun t => D (p t) (V t) i φ) (fun t => D0 (p t) i) :=
  ⟨h.uniform.d i 0, ((h.roll.d i φ).mono h.kinv).congr
    (fun _ c => congrArg (_ - ·) ((h.good c).d_flat ..))⟩

theorem coarse (i φ) :
    Instead n (fun t => C (p t) (V t) i φ) (fun t => baseC (p t) (V t) i+nc (V t) φ) :=
  ((((Instead.refl (h.stream.fog φ)).add (h.actualF i φ)).minus
    (.refl h.roll.offset))).congr (fun _ _ => rfl)
      (fun _ _ => by dsimp only [baseC, nc, off]; karith)

variable [IntegrationTheory]

theorem center_fee (i) :
    Instead n (fun t => center (p t) (V t) i) (fun t => baseC (p t) (V t) i) := by
  refine ⟨((stream_avg h.stream).add (h.uniform.finite i 0)).sub h.roll.offset, ?_⟩
  refine (fog_avg (T := fun t φ =>
      Xplus (p t) (V t) i φ * C (p t) (V t) i φ - 1*(baseC (p t) (V t) i+nc (V t) φ))
    ?_ (fun φ => ((h.xplus i φ).mul (h.coarse i φ)).sub)).congr ?_
  · intro t c
    have l := (h.canvas c).ribbon.lifts
    exact (((LiftsOn.const 1).add ((h.ok c).valid.mass i).lifts).mul
      ((l.add ((h.rates c).finite i).lifts).sub (.const _))).sub
        ((LiftsOn.const 1).mul ((LiftsOn.const _).add (l.sub (.const _))))
  · intro t _
    simp only [avg, integralZ_sub, one_mul, integralZ_add, circleZ_const]
    rw [show integralZ circleZ (nc (V t)) = 0 from nc_avg _, add_zero]; rfl

theorem finalC (i φ) :
    Instead n (fun t => C (p t) (V t) i φ) (fun t => center (p t) (V t) i+nc (V t) φ) :=
  (h.coarse i φ).trans ((h.center_fee i).symm.add (.refl (stream_nc h.stream φ)))

theorem scale_fee (i φ) :
    Instead n (fun t => scaled (p t) (V t) i φ) (fun t => 2*nc (V t) φ) :=
  ⟨Instead.two.mul_left (stream_nc h.stream φ), h.z_sub i φ⟩

end StageSet

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
  [RibbonTheory]

namespace StageSet
variable (h : StageSet (n+2) p V)
include h

theorem finalD (i φ) :
    Instead n (fun t => D (p t) (V t) i φ) (fun t => Db (p t) i) :=
  (h.actualD i φ).down.trans ⟨(h.high i 0).start, (h.high i 0).drift⟩

theorem group (i φ) :
    Instead n (fun t => terms (p t) (V t) i φ) (fun t => trial (p t) (V t) i φ) := by
  have c := (h.finalC i φ).down
  have d := h.finalD i φ
  exact ((h.scale_fee i φ).down.mul (((Instead.refl Instead.two).mul c).add d)).minus
    (((h.xplus i φ).down.mul c).mul (c.add d))

theorem linear_fee (i φ) :
    Fog haze n 1 (fun t => linear (p t) (V t) i φ) :=
  ((Fog.constK (show i.σ ≲ₖ[haze] 1 by kgrow [sign_abs i])).mul_left
    ((Instead.four.mul_left (h.low i φ).slope).add
      (Instead.two.mul_left (h.high i φ).slope))).add
        ((h.high i 0).start.mul_left ((stream_nc h.stream φ).down (by omega)))

theorem error (i φ) :
    Fog haze n nu (fun t => err (p t) (V t) i φ) := by
  have f : Fog haze n nu (fun t => fTail (p t) (V t) i φ) :=
    (h.low i φ).error.congr (fun t c => by dsimp; rw [(h.good c).finite_flat i φ]; rfl)
  have d : Fog haze n nu (fun t => dTail (p t) (V t) i φ) :=
    (h.high i φ).error.congr (fun t c => by dsimp; rw [(h.good c).d_flat i φ]; rfl)
  exact ((Fog.constK (show i.σ ≲ₖ[haze] 1 by kgrow [sign_abs i])).mul_left
    ((Instead.two.mul_left f).add d)).add (h.group i φ).sub

theorem tally (φ) :
    Fog haze n nu (fun t => toll (p t) (V t) φ) :=
  .sum fun i a => ((h.piece a).down.left.mul_left (h.error i φ)).add
    ((h.piece a).down.sub.mul_right (h.linear_fee i φ))

theorem osc (φ ψ) :
    Fog haze n nu (fun t => rest (p t) (V t) φ - rest (p t) (V t) ψ) :=
  ((h.tally φ).sub (h.tally ψ)).congr (fun t c => by
    obtain ⟨_, e⟩ := Solo.bill (h.ok c) (h.ref c)
    rw [e, e]; dsimp; karith)

theorem remainder (φ) :
    Fog haze n nu (fun t => rest (p t) (V t) φ) := by
  refine (fog_avg (T := fun t ψ => rest (p t) (V t) φ-rest (p t) (V t) ψ) ?_
    (h.osc φ)).congr ?_
  · intro t c
    unfold rest singing voice
    refine (LiftsOn.const _).sub (((LiftsOn.const _).mul (LiftsOn.sum (fun i _ =>
      (LiftsOn.const _).mul ((h.ok c).valid.mass i).lifts))).sub ?_)
    have k := cv_pitch (h.canvas c)
    exact ((LiftsOn.const _).mul (((h.ref c).chime_lifts k).add
      ((LiftsOn.const _).mul k.lifts))).add ((LiftsOn.const _).mul
        ((k.lifts.pow _).sub (.const _)))
  · intro t c
    dsimp only [avg]
    rw [integralZ_sub, circleZ_const,
      show integralZ circleZ (rest (p t) (V t)) = 0 from Solo.mean_rest (h.ok c), sub_zero]

end StageSet

end

/-! ## Longitude response to a canvas -/

open ZoomCalc Ultra Hart Reel Pack Finset Hessian

variable [Request] [Design] [Block] [IntegrationTheory]

omit [IntegrationTheory] in
private theorem specialize_arg {X R : Type} [Reps X R] {S : Set X} {F : X → Wire}
    (l : LiftsOn (Function.uncurry F) (S ×ˢ Set.univ)) (φ) :
    LiftsOn (fun x => F x φ) S :=
  l.comp (LiftsOn.id.pair (.const φ)) (fun _ c => ⟨c, trivial⟩)

theorem nc_slide {f} (l : Lifts f) (p : PeriodicAngle f) (t) :
    nc (slide f t) = slide (nc f) t := by
  funext x
  exact congrArg (f (x+t) - ·) (circleZ_translate t p l)

theorem q_slide {χ} (k : Pitch χ) (t) :
    partQ (slide χ t) = slide (partQ χ) t := by
  have a := nc_slide (k.lifts.pow 2) (k.periodic.post (·^2)) t
  funext x
  exact congrArg (3 * ·) (congrFun a x)

variable [GenericTheory]

theorem nc_joint {X R : Type} [Reps X R] {S : Set X} {V : X → Wire}
    (l : LiftsOn (Function.uncurry V) (S ×ˢ Set.univ)) :
    LiftsOn (Function.uncurry (fun x => nc (V x))) (S ×ˢ Set.univ) :=
  l.sub ((LiftsOn.integralZ_finite (μ := circleZ)
    (l.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))).comp
      LiftsOn.id.fst (fun _ c => c.1))

theorem q_joint {X R : Type} [Reps X R] {S : Set X} {f : X → Wire}
    (l : LiftsOn (Function.uncurry f) (S ×ˢ Set.univ)) :
    LiftsOn (Function.uncurry (fun x => partQ (f x))) (S ×ˢ Set.univ) :=
  (LiftsOn.const 3).mul (nc_joint (V := fun x φ => f x φ^2) (l.pow 2))

variable [Selection] [Limit] [Hart.Theory] [Loom] [Stages]
  {p : Reel} {V : Wire}

omit [IntegrationTheory] [GenericTheory] in
theorem anchor_stock (h : Good p) : Stock (anchor p) :=
  h.road ⟨by norm_num, by norm_num⟩

omit [IntegrationTheory] [GenericTheory] in
theorem singing_slide (h : Good p) (v : CV V) (t) :
    singing p (slide V t) = slide (singing p V) t := by
  unfold slide singing
  rw [(Stages.roll h v).shift]; rfl

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem partL_slide (h : Good p) {χ} (k : Pitch χ) (t) :
    partL p (slide χ t) = slide (partL p χ) t := by
  unfold partL
  rw [(anchor_stock h).chime_shift k]; rfl

variable [RibbonTheory]

theorem lead_slide (h : Good p) (v : CV V) (t) :
    lead p (slide V t) = slide (lead p V) t := by
  unfold lead
  rw [nc_slide v.ribbon.lifts v.ribbon.periodic, partL_slide h (cv_pitch v),
    q_slide (cv_pitch v)]
  rfl

theorem lead_joint (h : Good p)
    {X R : Type} [Reps X R] {S : Set X} {V : X → Wire}
    (v : ∀ x ∈ S, CV (V x)) (l : LiftsOn (Function.uncurry V) (S ×ˢ Set.univ)) :
    LiftsOn (Function.uncurry (fun x => lead p (V x))) (S ×ˢ Set.univ) := by
  have k : Strain S (fun x => nc (V x)) := ⟨fun _ c => cv_pitch (v _ c), nc_joint l⟩
  exact ((LiftsOn.const _).mul (((anchor_stock h).chime_joint k).add
    ((LiftsOn.const _).mul k.joint))).add (q_joint k.joint)

theorem scent (h : Good p) (z : p.ζ ≲ₖ[haze] 1) (n) : Scent (n+2) n nu (rest p) where
  slide v t φ := by rw [rest, singing_slide h v, lead_slide h v]; rfl
  joint v l φ := by
    unfold rest singing voice
    exact ((LiftsOn.const _).mul (LiftsOn.sum (fun i _ =>
      (LiftsOn.const _).mul (((Stages.roll_joint (.const _) l (fun _ _ => h) v i).comp
        (LiftsOn.id.pair (.const φ)) (fun _ c => ⟨c, trivial⟩)).fst)))).sub
      (specialize_arg (lead_joint h v l) φ)
  fog v φ := StageSet.remainder ⟨h.const_sweep _, .constK z, v⟩ φ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal
