module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Parity and rotation of pixels

This file provides an algebraic ingredient of axial covariance in the solver: rotations of
the unboosted frame coupled with possible complex conjugation. The boosted frame remains
fixed, while the momentum and gauge pick up a possible sign `ε` (related for instance to
frequency reversal). We get exact covariance of all three inverse response plans.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open Axis SW ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Matching point responses, emissions and sources (without lane phase shift). -/
structure PulsePair (φ : Map) (p p' : Pulse KC) : Prop where
  point (o y) : p'.point o (φ.mat y) = φ.mat (p.point o y)
  send (o y) : p'.send o (φ.mat y) = φ.scalar ∘ p.send o y
  emit (t) : p'.emit (φ.scalar ∘ t) = φ.mat (p.emit t)

/-- Matching pixel data in boosted and unboosted frames. -/
structure PixelPair (φ : Map) (ε : KC) (a a' : Pixel KC) : Prop where
  sign : ε * ε = 1
  jac : a'.jac = φ.iso.mc * (a.jac.map φ.scalar)
  ijac : a'.ijac = a.ijac.map φ.scalar * φ.iso.mcᵀ
  scale : a'.scale = φ.scalar a.scale
  iscale : a'.iscale = φ.scalar a.iscale
  m : a'.m = a.m.map φ.scalar
  u : a'.u = a.u.map φ.scalar
  p : a'.p = ε • (φ.scalar ∘ a.p)
  v : a'.v = ε • (φ.scalar ∘ a.v)
  iq : a'.iq = φ.scalar a.iq
  h (j) : a'.h j = (a.h j).map φ.scalar
  amp : a'.amp = φ.scalar a.amp
  iamp : a'.iamp = φ.scalar a.iamp
  b : a'.b = ε * φ.scalar a.b
  factor : a'.factor = φ.scalar a.factor
  n1 : a'.n1 = ε * φ.scalar a.n1
  n2 : a'.n2 = φ.scalar a.n2

namespace PixelPair

section Map

variable (φ : Map) {ε : KC} (hs : ε * ε = 1)
  (A B : KM) (x y : Vec KC) (c : KC)

local notation "s" => φ.scalar
local notation "M" A:max => Matrix.map A φ.scalar
local notation "V" x:max => ε • (φ.scalar ∘ x)

theorem map_smul_mat : s c • M A = M (c • A) := by
  ext : 1
  simp

theorem map_half : s EE.half = EE.half := by simp [EE.half, map_ofNat]

theorem map_pair : EE.pair (M A) (M B) = s (EE.pair A B) := by
  simp [EE.pair]

theorem map_raise : EE.raise (M A) (M B) = M (EE.raise A B) := by
  simp [EE.raise, Matrix.map_mul]

theorem map_mulVec : (M A) *ᵥ (V x) = V (A *ᵥ x) := by
  rw [Matrix.mulVec_smul]
  congr 1
  exact (funext (φ.scalar.toRingHom.map_mulVec A x)).symm

theorem map_symm : SW.symm (M A) = M (SW.symm A) := by
  rw [SW.symm, SW.symm, ← Matrix.transpose_map, ← Matrix.map_add _ (map_add _),
    ← map_smul_mat, map_half]

include hs

theorem map_dot : (V x) ⬝ᵥ (V y) = s (x ⬝ᵥ y) := by
  rw [smul_dotProduct, dotProduct_smul, smul_smul, hs, one_smul]
  simp [dotProduct]

theorem map_vecMulVec : Matrix.vecMulVec (V x) (V y) = M (Matrix.vecMulVec x y) := by
  rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, hs, one_smul]
  ext : 1
  simp [Matrix.vecMulVec_apply]

theorem map_sym : EE.sym (V x) (V y) = M (EE.sym x y) := by
  have h (x y : Vec KC) : EE.sym x y =
      Matrix.vecMulVec x y + Matrix.vecMulVec y x := rfl
  rw [h, h, map_vecMulVec _ hs, map_vecMulVec _ hs, Matrix.map_add _ (map_add _)]

theorem map_proj : proj (V x) (V y) = M (proj x y) := by
  rw [proj, proj, map_vecMulVec _ hs, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem map_sq : SW.sq (M A) (V x) = s (SW.sq A x) := by
  rw [SW.sq, SW.sq, map_mulVec, map_dot _ hs]

theorem map_partner : partner (M A) (V x) (V y) = V (partner A x y) := by
  rw [partner, partner, map_mulVec, map_sq _ hs, smul_comm _ ε, ← smul_sub]
  congr 1
  funext i
  simp [map_half]

theorem map_screen : screen (M A) (V x) (V y) = M (screen A x y) := by
  rw [screen, screen, map_partner _ hs, map_sym _ hs, Matrix.map_sub _ (map_sub _)]

theorem map_test : test (V x) (V y) (M A) = M (test x y A) := by
  rw [test, test, map_proj _ hs, map_symm, Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map]

theorem map_cut : cut (V x) (V y) (M A) = M (cut x y A) := by
  rw [cut, cut, map_proj _ hs, map_symm, Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map]

omit hs in
private theorem map_half_smul :
    (EE.half * s c) • M A = M ((EE.half * c) • A) := by
  rw [← map_smul_mat, map_mul, map_half]

theorem map_virtual : SW.virtual (M A) (V x) (V y) (s c) (M B) =
    M (SW.virtual A x y c B) := by
  simp only [SW.virtual, virtualTop, map_test _ hs]
  rw [map_pair, map_raise, map_half_smul, ← Matrix.map_sub _ (map_sub _),
    map_cut _ hs, map_smul_mat]

theorem map_complement : complement (M A) (V x) (V y) (M B) =
    M (complement A x y B) := by
  simp only [complement, map_partner _ hs, map_screen _ hs, map_test _ hs]
  rw [map_pair, map_vecMulVec _ hs, map_half_smul, map_mulVec, map_mulVec, map_sym _ hs,
    map_sq _ hs, map_half_smul, ← Matrix.map_sub _ (map_sub _),
    ← Matrix.map_add _ (map_add _), map_cut _ hs]

end Map

variable {φ : Map} {ε : KC} {a a' : Pixel KC} (P : PixelPair φ ε a a')
  (y : KM) (t : Lane KC)
include P

theorem Y : a'.Y (φ.mat y) = (a.Y y).map φ.scalar := by
  rw [Pixel.Y, Pixel.Y, P.jac, P.scale, Map.mat_apply, Iso.mat, Matrix.transpose_mul,
    ← map_smul_mat, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  simp only [mul_assoc, ← mul_assoc φ.iso.mcᵀ φ.iso.mc, Iso.orth_mc, one_mul]

theorem load : a'.load (φ.mat y) = (a.load y).map φ.scalar := by
  rw [Pixel.load, Pixel.load, P.ijac, P.factor, Map.mat_apply, Iso.mat, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← map_smul_mat, Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map]
  simp only [mul_assoc, ← mul_assoc φ.iso.mcᵀ φ.iso.mc, Iso.orth_mc, one_mul]

theorem back : a'.back (y.map φ.scalar) = φ.mat (a.back y) := by
  rw [Pixel.back, Pixel.back, P.ijac, P.iscale, Map.mat_smul, Map.mat_apply, Iso.mat,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map]
  simp only [mul_assoc]

theorem slice : a'.slice (φ.mat y) = φ.mat (a.slice y) := by
  rw [Pixel.slice, Pixel.slice, P.p, P.v, P.Y, map_cut _ P.sign, P.back]

theorem invert : a'.invert (φ.mat y) = φ.mat (a.invert y) := by
  rw [Pixel.invert, Pixel.invert, P.m, P.p, P.v, P.iq, P.load, P.n2, map_virtual _ P.sign,
    P.back, Map.mat_smul]

theorem comp : a'.comp (φ.mat y) = φ.mat (a.comp y) := by
  rw [Pixel.comp, Pixel.comp, P.m, P.p, P.v, P.load, P.n2, map_complement _ P.sign,
    P.back, Map.mat_smul]

theorem label : a'.label (φ.mat y) = φ.scalar ∘ a.label y := by
  rw [Pixel.label, Pixel.label, P.iamp, P.Y, P.u]
  funext j
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, readTT, P.h, map_raise,
    map_pair, map_mul, map_half]

theorem emit : a'.emit (φ.scalar ∘ t) = φ.mat (a.emit t) := by
  have w : writeTT a'.h (φ.scalar ∘ t) = (writeTT a.h t).map φ.scalar := by
    simp only [writeTT, Fin.sum_univ_two, P.h, Function.comp_apply, map_smul_mat,
      Matrix.map_add _ (map_add _)]
  rw [Pixel.emit, Pixel.emit, P.amp, w, map_smul_mat, P.back]

theorem make : a'.make (φ.mat y) = φ.scalar ∘ a.make y := by
  funext j
  rw [Function.comp_apply, Pixel.make, Pixel.make, P.load, P.h, P.n1, P.iamp, P.b, map_pair]
  simp only [map_mul, map_half]
  rw [mul_assoc ε, mul_assoc ε, mul_assoc ε, mul_mul_mul_comm ε _ ε, P.sign, one_mul]

theorem along : PulsePair φ a.along a'.along where
  point
    | .C => P.slice
    | .T => P.comp
  send
    | .C => P.label
    | .T => P.make
  emit := P.emit

theorem virtual : PulsePair φ a.virtual a'.virtual where
  point
    | .C => P.slice
    | .T => P.invert
  send _ _ := funext fun _ => (map_zero _).symm
  emit _ := (map_zero _).symm

theorem plugged (c) : PulsePair φ (a.plugged c) (a'.plugged (φ.scalar c)) where
  point
    | .C, y => P.slice y
    | .T, y => by
      simp only [Pixel.plugged, P.comp, map_add, P.make, ← P.emit]
      congr 2
      funext j
      simp
  send _ _ := funext fun _ => (map_zero _).symm
  emit _ := (map_zero _).symm

end PixelPair

namespace PulsePair

variable {φ : Map} {p p' q q' : Pulse KC}

theorem zero (φ) : PulsePair φ 0 0 where
  point _ _ := (map_zero _).symm
  send _ _ := funext fun _ => (map_zero _).symm
  emit _ := (map_zero _).symm

theorem tone (h : PulsePair φ p p') (r ir : KC) :
    PulsePair φ (p.tone r ir) (p'.tone (φ.scalar r) (φ.scalar ir)) where
  point := h.point
  send o y := by
    funext j
    simp [Pulse.tone, h.send]
  emit t := by simp [Pulse.tone, h.emit, Map.mat_smul]

theorem scale (h : PulsePair φ p p') (c : KC) :
    PulsePair φ (p.scale c) (p'.scale (φ.scalar c)) where
  point o y := by simp [Pulse.scale, h.point, Map.mat_smul]
  send := h.send
  emit t := by simp [Pulse.scale, h.emit, Map.mat_smul]

theorem gate (h : PulsePair φ p p') (c : KC) :
    PulsePair φ (p.gate c) (p'.gate (φ.scalar c)) where
  point := (h.scale c).point
  send := (h.tone c c).send
  emit := (h.scale c).emit

theorem add (hp : PulsePair φ p p') (hq : PulsePair φ q q') :
    PulsePair φ (p.add q) (p'.add q') where
  point o y := by simp [Pulse.add, hp.point, hq.point]
  send o y := by funext j; simp [Pulse.add, hp.send, hq.send]
  emit t := by simp [Pulse.add, hp.emit, hq.emit]

end PulsePair

/-! ## Propagating along rulings -/

namespace PulsePair

open DSL

variable {φ : Map} {f g : Wing K} {l l' : Launch K} {s : K}

theorem eval [RingTheory] (hf : f.Channel l) (hg : g.Channel l')
    {o : Use} {p p' : K → Pulse KC} {v v' : K → KM}
    (hs : Lifts (fun t => (p t).send o (v t)))
    (hs' : Lifts (fun t => (p' t).send o (v' t)))
    (h : ∀ t, f.Pass l s t ∨ g.Pass l' s t →
      f.latch l t = g.latch l' t ∧ f.tick l t = g.tick l' t ∧
      v' t = φ.mat (v t) ∧ PulsePair φ (p t) (p' t)) :
    Pulse.eval p' g l' o v' s = φ.mat (Pulse.eval p f l o v s) := by
  let y t := (p t).send o (v t)
  let y' t := (p' t).send o (v' t)
  have carry : g.carry l' o y' s = φ.scalar ∘ f.carry l o y s := by
    funext j
    change g.ring l' o _ s = φ.scalar.toLinearMap (f.ring l o _ s)
    rw [f.map_ring]
    symm
    apply hf.ring_pair hg
    · exact hs.linear (φ.scalar.toLinearMap.comp (LinearMap.proj j))
    · exact hs'.linear (LinearMap.proj j)
    · intro t ht
      obtain ⟨a, b, hv, hp⟩ := h t ht
      refine ⟨a, b, ?_⟩
      unfold y'
      rw [hv, hp.send]
      rfl
  obtain ⟨_, _, hv, hp⟩ := h s (.inl (.inl rfl))
  cases o
  · dsimp only [Pulse.eval]
    rw [carry, hv, hp.point, hp.emit, map_sub]
  · dsimp only [Pulse.eval]
    rw [carry, hv, hp.point, hp.emit, map_add]

theorem tone_cancel {c ic : KC} {p : K → Pulse KC}
    (h : c * ic = 1) (lin : (p s).Linear) (o : Use) (v) :
    Pulse.eval (fun t => (p t).tone c ic) f l o v s = Pulse.eval p f l o v s := by
  let y t := (p t).send o (v t)
  have e : c • (p s).emit (f.carry l o (ic • y) s) =
      (p s).emit (f.carry l o y s) := by
    rw [(f.carry_linear l o).map_smul, Pi.smul_apply, lin.emit.map_smul,
      smul_smul, h, one_smul]
  cases o
  · exact congrArg (_ - ·) e
  · exact congrArg (_ + ·) e

theorem eval_tone [RingTheory] (hf : f.Channel l) (hg : g.Channel l')
    {o : Use} {p p' : K → Pulse KC} {v v' : K → KM}
    (hs : Lifts (fun t => (p t).send o (v t)))
    (hs' : Lifts (fun t => (p' t).send o (v' t)))
    (lin : (p' s).Linear) {c ic : KC} (hc : c * ic = 1)
    (h : ∀ t, f.Pass l s t ∨ g.Pass l' s t →
      f.latch l t = g.latch l' t ∧ f.tick l t = g.tick l' t ∧
      v' t = φ.mat (v t) ∧ PulsePair φ (p t) ((p' t).tone c ic)) :
    Pulse.eval p' g l' o v' s = φ.mat (Pulse.eval p f l o v s) := by
  rw [← tone_cancel hc lin]
  exact eval hf hg hs ((LiftsOn.const ic).smul hs') h

end PulsePair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
