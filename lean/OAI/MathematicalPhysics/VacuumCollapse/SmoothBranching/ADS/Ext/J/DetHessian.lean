module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Invoice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Duo

/-!
# The second variation and the quadratic action responses

Here is the algebra for using the second variation of the Euler density
in the glider probes (ADS jfabric, jbelt; F E).

* `Rest.D2`: second variation of the Euler density (bilinear, no
  factorial). Defined using formal coefficients. We have component
  expansions for both `L` and `D2`, with polynomial recipes of the
  right weights for the coefficients.
* `Keyboard.direct`: direct insertion of a test in the quadratic
  action. `Keyboard.P`: discrepancy response at the isolated zero.
* `Keyboard.a`: normalization counterterm. This lets us **freeze**
  the amplitude convention at the isolated zero, paying an additive
  adjustment per external leg when varying an action coefficient.
  Indeed, the slot residual `d` comes from a quadratic action, so we
  want to use
  `dVar := direct + 2*a*d`
  in the test variation. We take `a` so this has vanishing derivative
  at the isolated zero, i.e. we respect slope normalization.
* `Keyboard.XVar`: wave response (stationary test).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped DualNumber Matrix

namespace Invoice

variable {σ R : Type} [CommRing R] [Finite σ]

/-- Take degree zero and a basis coefficient. -/
def tip (i : σ) : Series σ R →+* R[ε] where
  toFun u := EE.duo (u 0) (u (MI.basis i))
  map_zero' := rfl
  map_one' := by rw [Series.one_apply_zero, Series.one_apply_ne (MI.basis_ne_zero i)]; rfl
  map_add' _ _ := rfl
  map_mul' u v := by
    rw [EE.duo_mul, Series.mul_apply_zero]
    apply congrArg
    have := congrArg (Series.head) (Series.lower_mul i u v)
    rw [add_comm]
    simpa [Series.lower_apply] using this

theorem tip_apply (i : σ) (u : Series σ R) :
    tip i u = EE.duo (u 0) (u (MI.basis i)) := rfl

variable [Algebra ℚ R]

section

variable {i : σ} {f : File σ R} {lam di vol : R} {g h : Jet R}

theorem density_basis (h0 : ∀ a, f a 0 = base lam di vol g a)
    (h1 : ∀ a, f a (MI.basis i) = base 0 0 0 h a)
    (hd : di * g.v.det = 1)
    (hs : g.v.IsSymm)
    (k l : Fin 4) :
    f.density k l (MI.basis i) =
      EE.linDensity lam vol g.v g.v⁻¹ g.d g.dd h.v h.d h.dd k l := by
  have head : Series.head.mapMatrix f.g.v = g.v :=
    Matrix.ext fun x y => h0 (.metric (.v x y))
  have ready : f.Ready := by
    unfold File.Ready
    rw [h0]
    change di * Series.head f.g.v.det = 1
    rw [RingHom.map_det, head, hd]
  have hg : EE.IsMetric g.v := {
    isSymm := hs
    isUnit_det := isUnit_iff_exists_inv.mpr ⟨di, (mul_comm ..).trans hd⟩ }
  have atip a : tip i (f a) = EE.duo (base lam di vol g a) (base 0 0 0 h a) := by
    rw [tip_apply, h0, h1]
  have ltip : tip i (f .lam) = EE.duo lam 0 := atip .lam
  have vtip : tip i (f .vol) = EE.duo vol 0 := atip .vol
  have dtip : tip i (f .di) = EE.duo di 0 := atip .di
  have gtip : f.g.v.map (tip i) = EE.duoM g.v h.v :=
    Matrix.ext fun x y => atip (.metric (.v x y))
  have dgtip a : (f.g.d a).map (tip i) = EE.duoM (g.d a) (h.d a) :=
    Matrix.ext fun x y => atip (.metric (.d a x y))
  have ddgtip a b : (f.g.dd a b).map (tip i) = EE.duoM (g.dd a b) (h.dd a b) :=
    Matrix.ext fun x y => atip (.metric (.dd a b x y))
  have itip : f.inv.map (tip i) = EE.duoM g.v⁻¹ (EE.linInv g.v⁻¹ h.v) := by
    rw [← EE.inv_duoM hg.isUnit_det, ← gtip]
    symm
    apply Matrix.inv_eq_right_inv
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ready.inv_eq,
      Series.mul_invM ready, map_one]
  have mtip : tip i f.mu = EE.duo vol (EE.linVol vol g.v⁻¹ h.v) := by
    let v := Series.volM EE.half (f .di) 1 f.g.v
    have mf : f.mu = f .vol * v := by
      simp only [ready.mu_eq, Series.volM, v, one_mul]
    have vz : v 0 = 1 := by simp [v]
    have ti : tip i v = EE.duo 1 (EE.linVol 1 g.v⁻¹ h.v) := by
      rw [tip_apply, vz]
      apply congrArg
      apply EE.eq_linVol_of_duo_sq (c := di) hg isUnit_one
      have eq : EE.duo 1 (v (MI.basis i)) = tip i v := by rw [tip_apply, vz]
      rw [eq, sq, ← map_mul,
        Series.volM_sq ready EE.half_add_half, one_mul, one_mul, map_mul, RingHom.map_det,
        RingHom.mapMatrix_apply, gtip, dtip]
    rw [mf, map_mul, ti, vtip, EE.duo_mul, mul_one, zero_mul, add_zero]
    unfold EE.linVol
    rw [mul_one, ← mul_assoc, mul_comm vol]
  have eq := EE.map_density (tip i) (f .lam) f.mu f.g.v f.inv f.g.d f.g.dd
  simp only [ltip, mtip, itip, gtip, dgtip, ddgtip] at eq
  rw [EE.density_duo] at eq
  exact congrArg (fun M => (M k l).snd) eq

theorem L_eq (hd : di * g.v.det = 1)
    (hs : g.v.IsSymm) :
    L (base lam di vol g) h =
      EE.linDensity lam vol g.v g.v⁻¹ g.d g.dd h.v h.d h.dd :=
  Matrix.ext (density_basis (cube_zero _ _) (cube_basis _ _ ()) hd hs)

end

end Invoice

variable [Zoom]

/-- Two-jet in our chart. -/
def jet4 (u : MF) (X : K4) : Invoice.Jet KC
  | .v i j => u X i j
  | .d k i j => EE.Spot.dm u X k i j
  | .dd k l i j => EE.Spot.ddm u X k l i j

namespace Rest

variable (G : Rest)

/-- Degree-zero background data. -/
def base (X : K4) : Invoice.Base KC :=
  Invoice.base (G.lam : KC) (G.gc X).det⁻¹ (G.mu X) (jet4 G.gc X)

/-- Second variation of Euler density. -/
def D2 (u v : MF) : MF :=
  fun X => Invoice.B (G.base X) (jet4 u X) (jet4 v X)

/-- Cubic action (on a balanced triple). -/
def trio (u v w : MF) : KC :=
  couple w (G.D2 u v)

theorem expand_D2 (u v : MF) (X : K4) (i j) :
    G.D2 u v X i j = ∑ a, ∑ b,
      Invoice.Bc a b (G.base X) i j * jet4 u X a * jet4 v X b :=
  Invoice.expand_B ..

variable {G}

theorem Valid.L_eq (hG : G.Valid) (u : MF) (X : K4) :
    G.L u X = Invoice.L (G.base X) (jet4 u X) := by
  have hn := hG.neg X
  have hd : (G.gc X).det ≠ 0 := by
    unfold gc
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).mpr hn.ne
  have hs : (G.gc X).IsSymm := (hG.sym X).map _
  symm
  exact Invoice.L_eq (g := jet4 G.gc X) (h := jet4 u X) (lam := (G.lam : KC)) (vol := G.mu X)
    (inv_mul_cancel₀ hd) hs

theorem Valid.expand_L (hG : G.Valid) (u : MF) (X : K4) (i j) :
    G.L u X i j = ∑ a, Invoice.Lc a (G.base X) i j * jet4 u X a := by
  rw [hG.L_eq]
  exact Invoice.expand_L ..

end Rest

namespace Keyboard

variable (t : Keyboard)

/-- Direct test insertion. -/
def direct (H : MF) (n : Note) : KC :=
  t.G.trio (t.X n) (bar (t.X n)) H

/-- Response at isolated root. -/
def P (H : MF) (r : Reed) : KC :=
  t.direct H (t.center r)

/-- Counterterm per leg, for a stationary test. -/
def a (H : MF) (r : Reed) : KC :=
  -difZ (fun δ => t.direct H (t.slide δ (t.center r))) 0 1 /
    ((2 * (t.slope r / |t.slope r|) : K) : KC)

/-- Normalized denominator variation. -/
def dVar (H : MF) (n : Note) : KC :=
  t.direct H n + 2 * t.a H (t.reed n) * t.d n

/-- Corresponding wave variation, stationary test. -/
def XVar (H : MF) (n : Note) : MF :=
  (t.G.answer (t.pin n) (t.G.D2 H (t.X n)) (t.a H (t.reed n))).1

/-- Replacement for `XVar` at a moving test when the output
label has no slot. -/
def XBeat (H : MF) (n : Note) : MF :=
  (t.G.answer 0 (t.G.D2 H (t.X n)) 0).1

end Keyboard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
