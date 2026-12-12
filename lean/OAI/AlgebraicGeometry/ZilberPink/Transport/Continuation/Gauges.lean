module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.GaugeSpeed

/-!
Gauge-annotated cp transport.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {p : Pool} {N : ℕ}

/-- Parameters for a grid challenge. -/
structure Trial (V : TensorPresentation O L.n) (p : Pool) (N : ℕ) where
  k : ℝ
  a : ThermalData k
  t : Therm
  W : GridW a t
  C : ℝ
  D : ℝ
  e : ℝ
  good : GridTimeBounds V W p.tax C D e N
  pos : 0 ≤ k
  large : 1 ≤ D

def Trial.Won (t : Trial V p N) (n : ℕ) (x y : O.Mark) (z : MatrixFamily L) : Prop :=
  GridPath t.W t.D t.e n (neon V t.W x) (neon V t.W y) z

/-- Slice at the cp independently of vertical parameter. -/
structure Row (V : TensorPresentation O L.n) (p : Pool) (N : ℕ) (φ : Move) (s : ℂ)
    (x y : O.Mark) (σ : Token L) (n : ℕ) (b : TransportMatrices p L) (r : MatrixFamily L) : Prop where
  fast : Rapid r σ
  win (t : Trial V p N) : t.Won n x y r
  lock (t : Signal p) : t.φ = φ → t.s = s →
    ∀ (u : O.Along φ x x) (v : O.Along φ y y),
    b t = coat (switch V u) (switch V v) r

def Fixed (Φ : Set Move) (x : O.Mark) : Prop := ∀ {φ}, φ ∈ Φ → O.Along φ x x

structure GaugeComparison (V : TensorPresentation O L.n) (p : Pool) (N : ℕ) (Φ : Set Move)
    (x y : O.Mark) (σ : Token L) (n : ℕ) : Prop where
  left : Fixed Φ x
  right : Fixed Φ y
  reel : ∃ b, PuiseuxRealizable n b ∧ ∀ φ ∈ Φ, ∀ s, ∃ r, Row V p N φ s x y σ n b r

variable {x y z : O.Mark} {σ τ : Token L} {n n' : ℕ}

namespace GaugeComparison

lemma mul (h : GaugeComparison V p N Φ y z σ n) (g : GaugeComparison V p N Φ x y τ n') :
    GaugeComparison V p N Φ x z (σ*τ) (n+n') where
  left := g.left
  right := h.right
  reel := by
    obtain ⟨a,u,e⟩ := h.reel
    obtain ⟨b,v,f⟩ := g.reel
    refine ⟨_,u.mul v,fun φ w s => ?_⟩
    obtain ⟨r,e⟩ := e φ w s
    obtain ⟨i,f⟩ := f φ w s
    refine ⟨_,e.fast.mul f.fast,fun t => GridPath.mul (e.win t) (f.win t),fun t l k u v => ?_⟩
    rw [Pi.mul_apply,e.lock t l k (h.left w) v,f.lock t l k u (h.left w),coat_mul]

lemma mono (h : GaugeComparison V p N Φ x y σ n) (l : n ≤ n') : GaugeComparison V p N Φ x y σ n' := by
  obtain ⟨a,u,e⟩ := h.reel
  refine ⟨h.left,h.right,a,u.mono l,fun φ w s => ?_⟩
  obtain ⟨r,e⟩ := e φ w s
  exact ⟨r,e.fast,fun t => GridPath.mono (e.win t) le_rfl le_rfl l,e.lock⟩

lemma cold (hx : Fixed Φ x) (hy : Fixed Φ y)
    (win : ∀ t : Trial V p N, t.Won 1 x y (token L σ))
    (comm : ∀ {φ} (u : O.Along φ x x) (v : O.Along φ y y),
      stripe L (switch V v) * σ = σ * stripe L (switch V u)) :
    GaugeComparison V p N Φ x y σ 1 :=
  ⟨hx,hy,_,liquid_token σ,fun _ _ _ =>
    ⟨_,rapid_token σ,win,fun _ _ _ u v => (coat_warm _ _ (comm u v)).symm⟩⟩

lemma refl (h : Fixed Φ x) : GaugeComparison V p N Φ x x 1 1 :=
  cold h h (fun t => by rw [token_one]; exact GridPath.refl)
    (fun _ _ => by rw [mul_one,one_mul])

end GaugeComparison

def Both (V : TensorPresentation O L.n) (p : Pool) (N : ℕ) (Φ : Set Move)
    (x y : O.Mark) (σ : Token L) (n : ℕ) :=
  GaugeComparison V p N Φ x y σ n ∧ GaugeComparison V p N Φ y x σ⁻¹ n

lemma Both.mono (h : Both V p N Φ x y σ n) (l : n ≤ n') :
    Both V p N Φ x y σ n' := ⟨h.1.mono l,h.2.mono l⟩

lemma Both.mul (h : Both V p N Φ y z σ n) (g : Both V p N Φ x y τ n') :
    Both V p N Φ x z (σ*τ) (n+n') :=
  ⟨h.1.mul g.1,by rw [_root_.mul_inv_rev,add_comm]; exact g.2.mul h.2⟩

lemma GaugeComparison.shift (hx : Fixed Φ x) (hy : Fixed Φ y) (i : O.Same x y) :
    GaugeComparison V p N Φ x y (stripe L (imprint L (V.shift i))) 1 := by
  refine cold hx hy (fun t => t.good.trip caps_neon _ (t.good.neon i)) ?_
  intro φ u v
  rw [← map_mul, ← map_mul]
  apply congrArg
  rw [switch,switch,inv_mul_eq_iff_eq_mul,← mul_assoc,eq_mul_inv_iff_mul_eq,
    imprint,MonoidHom.comp_apply, ← V.tr_shift, ← map_mul, ← map_mul,
    ← V.tr_then, ← V.tr_then]
  refine congrArg _ (congrArg _ (funext fun j => ?_))
  exact (via_comp _ _ (u j) (i j)).symm.trans (via_comp _ _ (i j) (v j))

lemma Both.shift (hx : Fixed Φ x) (hy : Fixed Φ y) (i : O.Same x y) :
    Both V p N Φ x y (leftLabels L (V.shift i)) 1 := by
  rw [leftLabels,MonoidHom.comp_apply,← paint_imprint]
  have j : O.Same y x := fun k => (i k).symm
  have e : (V.shift i)⁻¹ = V.shift j :=
    inv_eq_of_mul_eq_one_left (by rw [← shift_trans V i j (O.same x),V.shift_same])
  refine ⟨GaugeComparison.shift hx hy i,?_⟩
  rw [← map_inv, ← map_inv, ← map_inv,e]
  exact GaugeComparison.shift hy hx j

lemma GaugeComparison.flick (hx : Fixed Φ O.cp) {v} (h : V.InvariantVector v) (rev : Bool) (j : L.n) :
    GaugeComparison V p N Φ O.cp O.cp (flick L rev j v) 1 := by
  refine cold hx hx (fun t => GridPath.plink t.good.light h.clef t.good.radius rev j) ?_
  intro φ u _
  rw [switch,map_inv,stripe,MonoidHom.comp_apply,paint_spool]
  exact (bypass_dyadic _ rev j v _ (h.fixed u)).inv_left

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
