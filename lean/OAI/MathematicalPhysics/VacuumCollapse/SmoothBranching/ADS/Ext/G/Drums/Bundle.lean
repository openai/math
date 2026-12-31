module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Bundle geometry and constraint propagation

Use the ambient space of rank **six** and the connection P+A stabilizing
a unit section I (sixth axis). The split is null line X, orthogonal
spacetime complement with frame e, null dual Y. In this split:

* the contorsion is linear in tor;
* the Gauss equation implies that tone detects the compact Einstein equation;
* in the Bianchi calculation for the torsion we get a special identity
  in dimension four, used in the propagation system.

After proving the first two and collecting some specializations to the
empty frame, we turn to the third. See “The two subsidiary systems”.

Finally, see “Linearization”. This completes the wave coefficients
(`Systems`) in Drums. We work under the regularity of the radial
functions (`HasRound`), proved separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped TensorLinear

section

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

variable [Zoom] {S : Site}

/-! ## Splitting

Convention: when speaking of ambient vectors X, Y, eᵢ,
augment them with sixth component Ω, y6, qᵢ respectively.
Write Y as a null rotation of the old U vector in order to
complete the moving frame.
-/

namespace Studio

variable (s : Studio S)

def offset (i) := ip[s; s.e i, s.U] + s.q i * s.σ
def slide (i) := ∑ j, s.u i j * s.offset j
def driftNull := ½ * ∑ i, s.slide i * s.offset i
def Y (a) := s.U a - (∑ i, s.slide i * s.e i a) + s.driftNull * s.X a
def y6 := s.σ - (∑ i, s.slide i * s.q i) + s.driftNull * s.Ω

theorem g_slide (i) : ∑ j, s.g i j * s.slide j = s.offset i := by
  tensor_linear over ℚ unfolding [slide] [s.u_sym, s.gu]

namespace Skilled

variable {s} (h : s.Skilled)
include h

theorem eX (i) : ip[s; s.e i, s.X] + s.q i * s.Ω = 0 := by
  tensor_linear over ℚ [s.e_eq, s.EX, s.η_sym, h.A]

theorem XY : ip[s; s.X, s.Y] + s.Ω * s.y6 = 1 := by
  tensor_linear over ℚ unfolding [Y, y6] [h.eX, s.η_sym, s.XX, s.XU]

theorem eY (i) : ip[s; s.e i, s.Y] + s.q i * s.y6 = 0 := by
  tensor_linear over ℚ unfolding [Y, y6] [h.eX, s.g_eq => [1], formula% s.offset => [1], s.g_slide]

omit h in
private theorem YU : ip[s; s.Y, s.U] + s.y6 * s.σ = -s.driftNull := by
  tensor_linear over ℚ unfolding [Y, y6]
    [formula% s.offset => [1], s.XU, s.UU, formula% s.driftNull]

theorem YY : ip[s; s.Y, s.Y] + s.y6 * s.y6 = 0 := by
  tensor_linear over ℚ [formula% s.Y, formula% s.y6, YU (s := s), h.XY, h.eY, s.η_sym]

end Skilled

def dualX (a) := ∑ d, s.η a d * s.X d
def dualY (a) := ∑ d, s.η a d * s.Y d
def dualE (i a) := ∑ j, s.u i j * ∑ d, s.η a d * s.e j d
def grad (i) := ∑ j, s.u i j * s.q j

namespace Skilled

-- Row vectors

private def basis : Matrix (Fin 6) (Fin 6) S.R :=
  Matrix.of (Fin.cons (Fin.cons s.Ω s.X)
    (Fin.cons (Fin.cons s.y6 s.Y) (fun i => Fin.cons (s.q i) (s.e i))))

private def dual : Matrix (Fin 6) (Fin 6) S.R :=
  Matrix.of (Fin.cons (Fin.cons s.y6 s.dualY)
    (Fin.cons (Fin.cons s.Ω s.dualX) (fun i => Fin.cons (s.grad i) (s.dualE i))))

variable {s} (h : s.Skilled)
include h

private theorem inverse : basis s * (dual s)ᵀ = 1 := by
  ext i j
  have cases (P : Fin 6 → Prop) (a : P 0) (b : P (Fin.succ 0))
      (c : ∀ k : i4, P k.succ.succ) (n) : P n :=
    Fin.cases a (Fin.cases b c) n
  induction i using cases <;> induction j using cases
  all_goals
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply, basis, dual, Matrix.of_apply,
      Fin.cons_zero, Fin.cons_succ, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _), ite_true, ite_false]
    tensor_linear over ℚ unfolding [dualX, dualY, dualE, grad]
      [h.eX, h.eY, h.XY, h.YY, s.XX, s.η_sym, s.g_eq => [1], s.gu]

private theorem duality (a c) :
    (dual s) 0 a * (basis s) 0 c +
      ((dual s) (Fin.succ 0) a * (basis s) (Fin.succ 0) c +
       ∑ i : i4, (dual s) i.succ.succ a * (basis s) i.succ.succ c) = δ[a,c] := by
  have e := Matrix.ext_iff.mpr (mul_eq_one_comm.mp h.inverse) a c
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Matrix.one_apply] at e
  exact e

theorem splitDual (a c) :
    s.dualY a * s.X c + (s.dualX a * s.Y c + ∑ i, s.dualE i a * s.e i c) = δ[a,c] := by
  simpa only [dual, basis, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_inj] using h.duality a.succ c.succ

theorem split6 (a) :
    s.y6 * s.X a + (s.Ω * s.Y a + ∑ i, s.grad i * s.e i a) = 0 := by
  simpa only [dual, basis, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    Ne.symm (Fin.succ_ne_zero _), ite_false] using h.duality 0 a.succ

theorem split66 :
    s.y6 * s.Ω + (s.Ω * s.y6 + ∑ i, s.grad i * s.q i) = 1 := by
  simpa only [dual, basis, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    ite_true] using h.duality 0 0

theorem split (a c) :
    s.X a * s.Y c + s.Y a * s.X c +
      (∑ i, ∑ j, s.u i j * s.e i a * s.e j c) = s.η a c := by
  calc
    _ = ∑ d, s.η a d * (s.dualY d * s.X c +
          (s.dualX d * s.Y c + ∑ i, s.dualE i d * s.e i c)) := by
      tensor_linear over ℚ unfolding [dualX, dualY, dualE] [s.η_sym, s.η_η, s.u_sym]
    _ = _ := by tensor_linear over ℚ [h.splitDual]

theorem expand (Z : i5 → S.R) (z : S.R) (a) :
    Z a =
      (ip[s; Z, s.Y] + z * s.y6) * s.X a + (ip[s; Z, s.X] + z * s.Ω) * s.Y a +
      ∑ i, ∑ j, s.u i j * (ip[s; Z, s.e i] + z * s.q i) * s.e j a := by
  tensor_linear over ℚ unfolding [dualX, dualY, dualE, grad] [h.splitDual, h.split6, s.u_sym]

theorem expand6 (Z : i5 → S.R) (z : S.R) :
    z =
      (ip[s; Z, s.Y] + z * s.y6) * s.Ω + (ip[s; Z, s.X] + z * s.Ω) * s.y6 +
      ∑ i, ∑ j, s.u i j * (ip[s; Z, s.e i] + z * s.q i) * s.q j := by
  tensor_linear over ℚ unfolding [grad] [h.split6, h.split66, s.u_sym]

end Skilled

/-! ## Covariant derivative of the moving frame -/

variable [ArcTheory]

def Dvec (i) (Z : i5 → S.R) (a) :=
  ∂[i] (Z a) + ∑ c, s.conn i a c * Z c

/-- ∇ᵢ eⱼ. -/
def II (i j a) :=
  s.Dvec i (s.e j) a - ∑ p, s.Γ p i j * s.e p a

/-- Hessian of Ω, also sixth component of II. -/
def HessΩ (i j) :=
  ∂[i] (s.q j) - ∑ p, s.Γ p i j * s.q p

def ν (i j) :=
  ip[s; s.II i j, s.Y] + s.HessΩ i j * s.y6

def cont (i j k) :=
  ip[s; s.II i j, s.e k] + s.HessΩ i j * s.q k

def tangent (i j a) :=
  ∑ k, ∑ p, s.u k p * s.cont i j k * s.e p a

def tangent6 (i j) :=
  ∑ k, ∑ p, s.u k p * s.cont i j k * s.q p

def covII (i j k a) :=
  s.Dvec i (s.II j k) a -
    ∑ p, (s.Γ p i j * s.II p k a + s.Γ p i k * s.II j p a)

def covII6 (i j k) :=
  ∂[i] (s.HessΩ j k) -
    ∑ p, (s.Γ p i j * s.HessΩ p k + s.Γ p i k * s.HessΩ j p)

def covCont (i j k l) :=
  ∂[i] (s.cont j k l) -
    ∑ p, (s.Γ p i j * s.cont p k l + s.Γ p i k * s.cont j p l + s.Γ p i l * s.cont j k p)

theorem II_eq (i j a) :
    s.II i j a =
      ∂[i] (s.e j a) + (∑ c, s.conn i a c * s.e j c) - ∑ p, s.Γ p i j * s.e p a := rfl

section

variable [ZoomTheory]

theorem HessΩ_sym (i j) : s.HessΩ i j = s.HessΩ j i := by
  tensor_linear over ℚ unfolding [HessΩ] [dd% s.q_eq => [1], s.Γ_sym, fun i j => diff_comm i s.Ω j]

theorem tor_eq (i j a) : s.tor i j a = s.II i j a - s.II j i a := by
  tensor_linear over ℚ unfolding [II, Dvec, tor]
    [dd% s.d_X => [1], s.d_X, s.Γ_sym, s.F_eq, fun i j a => diff_comm i (s.X a) j]

theorem covII_comm (i j k a) :
    s.covII i j k a - s.covII j i k a =
      (∑ c, s.F i j a c * s.e k c) - ∑ p, s.Rm i j k p * s.e p a := by
  tensor_linear over ℚ unfolding [covII, Dvec]
    [dd% s.II_eq, s.II_eq, s.Γ_sym, s.F_eq, s.Rm_eq, fun i j k a => diff_comm i (s.e k a) j]

theorem covII6_comm (i j k) : s.covII6 i j k - s.covII6 j i k = -∑ p, s.Rm i j k p * s.q p := by
  tensor_linear over ℚ unfolding [covII6]
    [dd% formula% s.HessΩ, formula% s.HessΩ, s.Γ_sym, s.Rm_eq, fun i j k => diff_comm i (s.q k) j]

end

theorem cont_torsion [ZoomTheory] (i j k) :
    s.cont i j k - s.cont j i k = ip[s; s.tor i j, s.e k] := by
  tensor_linear over ℚ unfolding [cont] [s.tor_eq, s.HessΩ_sym]

namespace Skilled

variable {s} (h : s.Skilled)

include h

theorem cont_anti (i j k) : s.cont i j k = -s.cont i k j := by
  tensor_linear over ℚ unfolding [cont, II, Dvec, HessΩ]
    [dd% s.g_eq => [1], s.η_sym, s.g_eq => [1], s.d_g, s.d_η, h.conn]

theorem cont_eq [ZoomTheory] (i j k) :
    s.cont i j k = ½ *
      (ip[s; s.tor i j, s.e k] - ip[s; s.tor j k, s.e i] + ip[s; s.tor k i, s.e j]) := by
  tensor_linear over ℚ [h.cont_anti, s.cont_torsion => [2]]

theorem II_X (i j) : ip[s; s.II i j, s.X] + s.HessΩ i j * s.Ω = -s.g i j := by
  tensor_linear over ℚ unfolding [II, Dvec, HessΩ]
    [dd% h.eX, h.eX, h.conn, s.d_η, s.d_X, s.q_eq, s.g_eq, s.η_sym]

theorem II_split (i j a) :
    s.II i j a = s.ν i j * s.X a - s.g i j * s.Y a + s.tangent i j a := by
  rw [h.expand (s.II i j) (s.HessΩ i j), h.II_X, neg_mul, ← sub_eq_add_neg]; rfl

theorem HessΩ_split (i j) :
    s.HessΩ i j = s.ν i j * s.Ω - s.g i j * s.y6 + s.tangent6 i j := by
  rw [h.expand6 (s.II i j) (s.HessΩ i j), h.II_X, neg_mul, ← sub_eq_add_neg]; rfl

end Skilled

/-! ## Gauss equation -/

def quad (i j k l) := ip[s; s.II i j, s.II k l] + s.HessΩ i j * s.HessΩ k l

def quadCont (i j k l) := ∑ p, ∑ t, s.u p t * s.cont i j p * s.cont k l t

def gaussErr (i j k l) :=
  s.covCont i j k l - s.covCont j i k l - s.quadCont j k i l + s.quadCont i k j l

def ambient (i j k l) :=
  ip[s; (fun a => ∑ c, s.F i j a c * s.e k c), s.e l]

namespace Skilled

variable {s} (h : s.Skilled)
include h

theorem quad_eq (i j k l) :
    s.quad i j k l = s.quadCont i j k l - s.g i j * s.ν k l - s.ν i j * s.g k l := by
  simp only [Studio.quad, h.II_split k l, h.HessΩ_split k l]
  tensor_linear over ℚ unfolding [tangent, tangent6, quadCont]
    [formula% s.cont => [1], formula% s.ν => [1], h.II_X, s.u_sym]

theorem covCont_eq (i j k l) :
    s.covCont i j k l =
      ip[s; s.covII i j k, s.e l] + s.covII6 i j k * s.q l + s.quad j k i l := by
  tensor_linear over ℚ unfolding [covCont, covII, Dvec, covII6, quad]
    [dd% formula% s.cont, formula% s.cont, h.conn, s.II_eq => [1],
     formula% s.HessΩ => [1], s.d_η, s.η_sym]

variable [ZoomTheory]

theorem gauss (i j k l) :
    s.ambient i j k l =
      (∑ p, s.Rm i j k p * s.g p l) +
      (s.g j k * s.ν i l - s.g i k * s.ν j l + s.ν j k * s.g i l - s.ν i k * s.g j l) +
      s.gaussErr i j k l := by
  tensor_linear over ℚ unfolding [ambient, gaussErr]
    [h.covCont_eq, s.covII_comm, s.covII6_comm, h.quad_eq, s.g_eq => [1]]

end Skilled

/-! ## Compact Einstein -/

def contract (T : i4 → i4 → S.R) := ∑ i, ∑ j, s.u i j * T i j

def reverse (T) (i j) := T i j - (½ * s.contract T) * s.g i j

def Ric (i j) := ∑ k, s.Rm k j i k

def defect (i j) :=
  s.Ω ^ 2 * s.Ric i j +
    (2 * s.Ω) * s.HessΩ i j +
    (s.Ω * s.contract s.HessΩ + 3 * (1 - ∑ k, s.q k * s.grad k)) * s.g i j

def ein := s.reverse s.defect

def projection (j k) := -ip[s; s.v j, s.e k]

omit [ArcTheory] in
theorem reverse_reverse (T) (i j) : s.reverse (s.reverse T) i j = T i j := by
  tensor_linear over ℚ unfolding [reverse, contract] [s.gu]

theorem reverse_ein (i j) : s.reverse s.ein i j = s.defect i j := s.reverse_reverse ..

def ricErr (j k) := ∑ i, ∑ l, s.u i l * s.gaussErr i j k l

namespace Skilled

variable {s} (h : s.Skilled)
include h

theorem projection_eq (j k) : s.projection j k = ∑ i, ∑ l, s.u i l * s.ambient i j k l := by
  tensor_linear over ℚ unfolding [projection, v, ambient] [h.F, s.η_sym]

variable [ZoomTheory]

theorem Ric_eq (j k) :
    s.Ric k j =
      s.projection j k - s.g j k * s.contract s.ν - 2 * s.ν j k - s.ricErr j k := by
  tensor_linear over ℚ unfolding [Ric, ricErr, contract]
    [h.projection_eq, h.gauss, s.gu, s.g_sym, s.u_sym]

/-- The compact Ricci defect, in terms of tone. Only Ω enters,
not its inverse. -/
theorem defect_eq (j k) :
    s.defect k j =
      s.Ω ^ 2 * (s.projection j k - s.ricErr j k) +
      s.Ω * (2 * s.tangent6 j k + s.g j k * s.contract s.tangent6) := by
  unfold Studio.defect
  rw [s.HessΩ_sym k j]
  tensor_linear over ℚ unfolding [contract]
    [h.Ric_eq, h.HessΩ_split, s.g_sym, s.gu, h.split66 => [2]]

end Skilled

end Studio

/-! ## Reading at a point -/

namespace Fabric

variable [ArcTheory]

theorem du_eq (m : Fabric S) (i j k) :
    ∂[i] (m.u j k) =
      -∑ l, (∑ p, m.u j p * ∂[i] (m.g p l)) * m.u l k := by
  tensor_linear over ℚ [m.du_raw, dd% m.g_sym, m.u_sym]

theorem dΓ_eq (m : Fabric S) (p k i j) :
    ∂[p] (m.Γ k i j) =
      (½ * ∑ l, m.u k l *
          (∂[p] (∂[i] (m.g j l)) + ∂[p] (∂[j] (m.g i l)) - ∂[p] (∂[l] (m.g i j)))) +
      (½ * ∑ l, ∂[p] (m.u k l) *
          (∂[i] (m.g j l) + ∂[j] (m.g i l) - ∂[l] (m.g i j))) := by
  tensor_linear over ℚ [dd% formula% m.Γ]

namespace Shows

open EE.Spot

variable {m : Fabric S} {g : S.Obj → KV 4 → Sq 4 K} (h : m.Shows g)
include h

omit [ArcTheory] in
theorem isMetricAt (p : S.Point) : IsMetricAt (g p.obj) p.x where
  nice := niceM_zoom.mpr (holAt_of_hol (h.hol _) p.mem)
  eventually_isSymm :=
    Filter.mem_of_superset (mem_nhds p.mem) (fun _ hx => h.sym ⟨_, _, hx⟩)
  det_ne := h.det p

theorem dm (p : S.Point) (i j k) :
    p.ev (∂[i] (m.g j k)) = EE.Spot.dm (g p.obj) p.x i j k :=
  ev_diff0 (fun o x => g o x j k) (fun p => h p j k) p i

theorem ddm (p : S.Point) (i j k l) :
    p.ev (∂[i] (∂[j] (m.g k l))) = EE.Spot.ddm (g p.obj) p.x i j k l :=
  ev_diff0 (fun o x => EE.Spot.dm (g o) x j k l) (fun p => h.dm p j k l) p i

theorem christ (p : S.Point) (k i j) :
    p.ev (m.Γ k i j) = EE.Spot.christ (g p.obj) p.x k i j := by
  reading [Γ, h.dm, h.inv]

theorem linInv (p : S.Point) (i j k) :
    p.ev (∂[i] (m.u j k)) =
      EE.linInv (g p.obj p.x)⁻¹ (EE.Spot.dm (g p.obj) p.x i) j k := by
  reading [du_eq, h.dm, h.inv]

theorem dChrist (p : S.Point) (i j k l) :
    p.ev (∂[i] (m.Γ j k l)) = EE.Spot.dChrist (g p.obj) p.x i j k l := by
  rw [dΓ_eq]
  reading [h.inv, h.linInv, h.ddm, h.dm]

theorem riemannUp (p : S.Point) (i j k l) :
    p.ev (m.Rm i j k l) = EE.Spot.riemannUp (g p.obj) p.x l k i j := by
  reading [Rm, h.dChrist, h.christ]

end Shows

end Fabric

namespace Studio

variable [ArcTheory] (s : Studio S)

theorem ev_dz (p : S.Point) (i) :
    p.ev (s.q i) = WAction.dz K omega p.x i :=
  s.ev_q p i

theorem ev_ddz (p : S.Point) (i j) :
    p.ev (∂[i] (s.q j)) = WAction.ddz K omega p.x i j :=
  ev_diff0 (fun _ x => WAction.dz K omega x j) (fun p => s.ev_dz p j) p i

variable {g' : S.Obj → KV 4 → Sq 4 K} (h : s.dynamic.Shows g')
include h

theorem ev_Ric (p : S.Point) (i j) :
    p.ev (s.Ric i j) = EE.Spot.ricci (g' p.obj) p.x i j := by
  reading [Ric, Rm, h.riemannUp]

theorem ev_HessΩ (p : S.Point) (i j) :
    p.ev (s.HessΩ i j) = WAction.hessZ omega (g' p.obj) p.x i j := by
  reading [HessΩ, Γ, h.christ, s.ev_ddz, s.ev_dz]

variable [ZoomTheory] [WAction.Theory]

theorem ev_defect (p : S.Point) (i j) :
    p.ev (s.defect i j) = WAction.N omega (g' p.obj) p.x i j := by
  have n : nice omega p.x :=
    nice_zoom.mpr (holAt_of_hol (s.round _).cos p.mem)
  rw [(WAction.Theory.regular (Fintype.card_fin _) n (h.isMetricAt p)).N_conformal]
  have g (i j) : p.ev (s.g i j) = g' p.obj p.x i j := h ..
  have u (i j) : p.ev (s.u i j) = (g' p.obj p.x)⁻¹ i j := h.inv ..
  reading [defect, s.ev_Ω, s.ev_Ric h, s.ev_HessΩ h, contract, grad, s.ev_dz, g, u]

theorem ev_ein (p : S.Point) (i j) :
    p.ev (s.ein i j) = WAction.B omega (g' p.obj) p.x i j := by
  have m : EE.IsMetric (g' p.obj p.x) := ⟨h.sym p, isUnit_iff_ne_zero.mpr (h.det p)⟩
  rw [WAction.B_rev _ (Fintype.card_fin _) m]
  have g (i j) : p.ev (s.g i j) = g' p.obj p.x i j := h ..
  have u (i j) : p.ev (s.u i j) = (g' p.obj p.x)⁻¹ i j := h.inv ..
  reading [ein, reverse, contract, g, u, s.ev_defect h]

omit h in
theorem codes_ein (i j) :
    Codes s.kit (s.ein i j) (fun k x => k.ein x i j) :=
  codes (fun p => s.ev_ein s.dynamic_shows p i j)

end Studio

/-! ## Ideal accounting, also for first derivatives

If we price an expression at weight n in the jet filtration,
its derivatives are automatically available to weight n+1.
Thus we can count a derivative on an error term, even though
the ideal itself need not be differential.
-/

variable [ArcTheory]

def Bill.jet (b : Bill ℕ S.R) : Bill ℕ S.R where
  cost n u := b.cost n u ∧ ∀ i, b.cost (n+1) (∂[i] u)
  zero := ⟨b.zero, fun i => by rw [diff_zero]; exact b.zero⟩
  add h k := ⟨b.add h.1 k.1, fun i => by rw [diff_add]; exact b.add (h.2 i) (k.2 i)⟩
  neg h := ⟨b.neg h.1, fun i => by rw [diff_neg]; exact b.neg (h.2 i)⟩
  mono h e := ⟨b.mono h.1 e, fun i => b.mono (h.2 i) (Nat.succ_le_succ e)⟩

def Scale.jet (t : Scale ℕ S.R) : Scale ℕ S.R where
  toBill := t.toBill.jet
  mul h k := ⟨t.mul h.1 k.1, fun i => by
    rw [diff_mul]
    exact t.add (t.mono (t.mul (h.2 i) k.1) (by omega))
      (t.mono (t.mul h.1 (k.2 i)) (by omega))⟩
  rat q := ⟨t.rat q, fun i => by rw [diff_coeff]; exact t.zero⟩

namespace Claim

variable {t : Scale ℕ S.R} (c : Claim t)

def jet : Claim t.jet where
  toBill := c.toBill.jet
  mul h k := ⟨c.mul h.1 k.1, fun i => by
    rw [diff_mul]
    exact c.add (c.mono (c.mul (h.2 i) k.1) (by omega))
      (c.mono (c.mul h.1 (k.2 i)) (by omega))⟩

theorem drop (n u) (h : c.jet.cost n u) : c.cost n u := h.1

theorem diff (n u) (h : c.jet.cost n u) (i) : c.cost (n+1) (∂[i] u) := h.2 i

end Claim

namespace Studio

variable (s : Studio S)

theorem wt_jet (n u) (h : s.wt.cost n u) (le : n ≤ 1) : s.wt.jet.cost n u :=
  ⟨h, fun i => s.wt_diff i n u h le⟩

omit [ArcTheory] in
theorem wt_offset (i) : s.wt.cost 0 (s.offset i) := by
  unfold offset
  billing [s.wt_fixed, s.fixed_η, s.wt_e, s.fixed_U, s.fixed_q, s.fixed_σ]

theorem wt_slide (i) : s.wt.cost 0 (s.slide i) := by
  unfold slide
  billing [s.wt_offset, s.wt_u]

theorem wt_Y (a) : s.wt.cost 0 (s.Y a) := by
  unfold Y driftNull
  billing [s.wt_slide, s.wt_offset, s.wt_e, s.wt_fixed, s.fixed_U, s.fixed_X]

theorem wt_y6 : s.wt.cost 0 s.y6 := by
  unfold y6 driftNull
  billing [s.wt_slide, s.wt_offset, s.wt_fixed, s.fixed_σ, s.fixed_q, s.fixed_Ω]

theorem wt_II (i j a) : s.wt.cost 1 (s.II i j a) := by
  unfold II Dvec
  billing [s.wt_diff, s.wt_e, s.wt_conn, s.wt_Γ]

theorem wt_HessΩ (i j) : s.wt.cost 1 (s.HessΩ i j) := by
  unfold HessΩ
  billing [s.wt_Γ, s.wt_diff, s.wt_fixed, s.fixed_q]

theorem wt_ν (i j) : s.wt.cost 1 (s.ν i j) := by
  unfold ν
  billing [s.wt_HessΩ, s.wt_II, s.wt_Y, s.wt_y6, s.wt_fixed, s.fixed_η]

theorem wt_cont (i j k) : s.wt.cost 1 (s.cont i j k) := by
  unfold cont
  billing [s.wt_HessΩ, s.wt_II, s.wt_e, s.wt_fixed, s.fixed_q, s.fixed_η]

/-- Charging tone (with first derivatives) as an error. -/
structure Charge (c : Claim s.wt) : Prop extends s.Skilled where
  tor (i j a) : c.jet.cost 1 (s.tor i j a)
  v (i a) : c.jet.cost 1 (s.v i a)

namespace Charge

variable [ZoomTheory] {s} {c : Claim s.wt} (h : s.Charge c)
include h

theorem cont (i j k) : c.jet.cost 1 (s.cont i j k) := by
  rw [h.cont_eq]
  billing [h.tor, s.wt_jet, s.wt_e, s.wt_fixed, s.fixed_η]

theorem covCont (i j k l) : c.cost 2 (s.covCont i j k l) := by
  unfold Studio.covCont
  billing [c.drop, c.diff, h.cont, s.wt_Γ]

theorem tangent (i j a) : c.jet.cost 1 (s.tangent i j a) := by
  unfold Studio.tangent
  billing [h.cont, s.wt_jet, s.wt_u, s.wt_e]

theorem tangent6 (i j) : c.jet.cost 1 (s.tangent6 i j) := by
  unfold Studio.tangent6
  billing [h.cont, s.wt_jet, s.wt_u, s.wt_fixed, s.fixed_q]

theorem quadCont (i j k l) : c.cost 2 (s.quadCont i j k l) := by
  unfold Studio.quadCont
  billing [c.drop, h.cont, s.wt_cont, s.wt_u]

theorem gaussErr (i j k l) : c.cost 2 (s.gaussErr i j k l) := by
  unfold Studio.gaussErr
  billing [h.covCont, h.quadCont]

theorem ricErr (j k) : c.cost 2 (s.ricErr j k) := by
  unfold Studio.ricErr
  billing [h.gaussErr, s.wt_u]

omit [ZoomTheory] in
theorem projection (j k) : c.cost 1 (s.projection j k) := by
  unfold Studio.projection
  billing [c.drop, h.v, s.wt_e, s.wt_fixed, s.fixed_η]

theorem defect (i j) : c.cost 2 (s.defect i j) := by
  rw [h.defect_eq]
  unfold contract
  billing [h.projection, h.ricErr, h.tangent6, c.drop, s.wt_g, s.wt_u, s.wt_fixed, s.fixed_Ω]

theorem ein (i j) : c.cost 2 (s.ein i j) := by
  unfold Studio.ein reverse contract
  billing [h.defect, s.wt_g, s.wt_u]

end Charge

end Studio

/-! ## Return to samples -/

abbrev toneSignal (i : ToneIx) : Scalar := fun s x => toneRow i (s.tone x)
abbrev gaugeSignal (i : GaugeIx) : Scalar := fun s x => gaugeRow i (s.gauge x)
abbrev yangSignal (i : PaintIx) : Scalar := fun s x => paintRow i (s.yang x)
abbrev waveSignal (i : PaintIx) : Scalar := fun s x => paintRow i (s.wave x)

variable {ι : Type} {d : Sample ι}

theorem Site.Session.charge {s : Studio S} (b : Session s.kit d) (h : s.Skilled)
    (c : Claim d.scale) (ht : ∀ i, Extraction.Priced d c 1 (toneSignal i)) :
    s.Charge (b.claim c) where
  toSkilled := h
  tor i j a := (b.priced_iff _ _ (s.codes_tor i j a)).mp (ht (.inl (i,j,a,())))
  v i a := (b.priced_iff _ _ (s.codes_v i a)).mp (ht (.inr (i,a,())))

variable [ZoomTheory]

theorem HasRound.ein [WAction.Theory] (R : HasRound) (h : d.Sound) (E : Test d)
    (ht : ∀ i, E.One (toneSignal i)) (i j) :
    E.Zero (fun s x => s.ein x i j) := by
  obtain ⟨S,s,k,⟨b⟩⟩ := R.soundSession d.trim (fun a => h a.val a.property)
  have t := b.charge k E.trim.claim (fun l =>
    ⟨(E.trim_one (ht l)).value, (E.trim_one (ht l)).dif⟩)
  exact (E.trim_zero _).mp
    ((b.claim_iff E.trim.claim 2 (s.codes_ein i j)).mp (t.ein i j))

namespace Studio

/-- The torsion-free case of the Gauss calculation. -/
structure TorsionFree (s : Studio S) : Prop extends s.Skilled where
  tor (i j a) : s.tor i j a = 0

namespace TorsionFree

variable {s : Studio S} (h : s.TorsionFree)
include h

theorem cont (i j k) : s.cont i j k = 0 := by
  tensor_linear over ℚ [h.cont_eq, h.tor]

theorem tangent (i j a) : s.tangent i j a = 0 := by
  tensor_linear over ℚ unfolding [Studio.tangent] [h.cont]

theorem tangent6 (i j) : s.tangent6 i j = 0 := by
  tensor_linear over ℚ unfolding [Studio.tangent6] [h.cont]

theorem covCont (i j k l) : s.covCont i j k l = 0 := by
  tensor_linear over ℚ unfolding [Studio.covCont] [dd% h.cont, h.cont]

theorem gaussErr (i j k l) : s.gaussErr i j k l = 0 := by
  tensor_linear over ℚ unfolding [Studio.gaussErr, quadCont] [h.cont, h.covCont]

theorem defect (j k) : s.defect k j = s.Ω ^ 2 * s.projection j k := by
  tensor_linear over ℚ unfolding [ricErr, contract] [h.defect_eq, h.gaussErr, h.tangent6]

end TorsionFree

end Studio

/-! ## Empty bundle -/

namespace Ground

variable (b : Ground S)

section
omit [ArcTheory] [ZoomTheory]

theorem clear_e (i a) : b.clear.e i a = b.E i a := b.frame_zero ..
theorem clear_g (i j) : b.clear.g i j = b.blank i j := b.metric_zero ..
theorem clear_u (i j) : b.clear.u i j = b.inv i j := rfl

theorem clear_dynamic : b.clear.dynamic = b.fabric := by
  unfold Studio.dynamic fabric
  simp only [show b.clear.g = b.blank from funext fun i => funext (b.clear_g i)]
  rfl

theorem clear_conn (i a c) : b.clear.conn i a c = b.P i a c := add_zero _

theorem clear_ground : b.clear.toGround = b := rfl

theorem clear_offset (i) : b.clear.offset i = 0 := by
  simp only [Studio.offset, clear_ground, clear_e, b.EU]

theorem clear_Y (a) : b.clear.Y a = b.U a := by
  simp [Studio.Y, Studio.slide, Studio.driftNull, b.clear_offset, clear_ground]

theorem clear_y6 : b.clear.y6 = b.σ := by
  simp [Studio.y6, Studio.slide, Studio.driftNull, b.clear_offset, clear_ground]

theorem splitFrame (a c) :
    b.X a * b.U c + b.U a * b.X c +
      (∑ i, ∑ j, b.inv i j * b.E i a * b.E j c) = b.η a c := by
  simpa only [clear_u, clear_e, clear_Y, clear_ground] using b.clear_skilled.split a c

theorem splitFrame6 (a) :
    b.σ * b.X a + (b.Ω * b.U a + ∑ i, (∑ j, b.inv i j * b.q j) * b.E i a) = 0 := by
  simpa only [Studio.grad, clear_u, clear_e, clear_Y, clear_y6, clear_ground]
    using b.clear_skilled.split6 a

theorem expand (Z : i5 → S.R) (z : S.R) (a) :
    Z a =
      (ip[b; Z, b.U] + z * b.σ) * b.X a + (ip[b; Z, b.X] + z * b.Ω) * b.U a +
      ∑ i, ∑ j, b.inv i j * (ip[b; Z, b.E i] + z * b.q i) * b.E j a := by
  simpa only [clear_u, clear_e, clear_Y, clear_y6, clear_ground]
    using b.clear_skilled.expand Z z a

def sch (i j) := -(½ * b.blank i j) - b.time i * b.time j

end

section
omit [ZoomTheory]

theorem clear_Γ (p i j) : b.clear.Γ p i j = b.lc p i j := by
  rw [Studio.Γ, clear_dynamic]; rfl

theorem clear_Rm (i j k p) : b.clear.Rm i j k p = b.curv i j k p := by
  rw [Studio.Rm, clear_dynamic]; rfl

theorem clear_F (i j a c) : b.clear.F i j a c = 0 := by
  tensor_linear over ℚ [b.clear.F_eq, b.clear_conn, dd% b.clear_conn, b.P_flat, b.d_P]

theorem clear_projection (i j) : b.clear.projection i j = 0 := by
  tensor_linear over ℚ unfolding [Studio.projection, Studio.v] [b.clear_F]

theorem clear_free : b.clear.TorsionFree where
  toSkilled := b.clear_skilled
  tor := by tensor_linear over ℚ unfolding [Studio.tor] [b.clear_F]

theorem d_σ (i) : ∂[i] b.σ = ½ * b.q i := by
  tensor_linear over ℚ [dd% formula% b.σ, b.q_eq]

theorem clear_ν (i j) : b.clear.ν i j = b.sch i j := by
  simp only [Studio.ν, Studio.II_eq, Studio.HessΩ,
    clear_e, clear_Y, clear_y6, clear_ground, clear_conn]
  tensor_linear over ℚ unfolding [sch]
    [dd% b.EU, b.EU, b.conn_U, b.d_σ, b.d_η, b.P_skew, b.η_sym, b.EH, b.EE]

end

theorem d_E (i j a) :
    ∂[i] (b.E j a) + (∑ c, b.P i a c * b.E j c) - ∑ k, b.lc k i j * b.E k a =
      b.sch i j * b.X a - b.blank i j * b.U a := by
  simpa only [Studio.II_eq, clear_e, clear_conn, clear_Γ, clear_ν, clear_ground,
    clear_g, clear_Y, b.clear_free.tangent, add_zero] using b.clear_skilled.II_split i j a

theorem d_q (i j) :
    ∂[i] (b.q j) - ∑ k, b.lc k i j * b.q k =
      b.sch i j * b.Ω - b.blank i j * b.σ := by
  simpa only [Studio.HessΩ, clear_Γ, clear_ν, clear_ground, clear_g, clear_y6,
    b.clear_free.tangent6, add_zero] using b.clear_skilled.HessΩ_split i j

theorem curv_low (i j k l) :
    ∑ p, b.curv i j k p * b.blank p l =
      -(b.blank j k * b.sch i l - b.blank i k * b.sch j l +
        b.sch j k * b.blank i l - b.sch i k * b.blank j l) := by
  have e := b.clear_skilled.gauss i j k l
  simp only [clear_Rm, clear_g, clear_ν, b.clear_free.gaussErr] at e
  tensor_linear over ℚ unfolding [Studio.ambient] [e => [1], b.clear_F]

section

omit [ArcTheory] [ZoomTheory]

theorem blank_n (i) : ∑ j, b.blank i j * b.n j = b.n i := by
  tensor_linear over ℚ unfolding [n] [b.blank_radial]

theorem n_n : ∑ i, b.n i * b.n i = 1 := by
  tensor_linear over ℚ unfolding [n] [b.radial_radial]

theorem time_n : ∑ i, b.time i * b.n i = 0 := by
  tensor_linear over ℚ unfolding [n] [b.time_radial]

theorem sch_sym (i j) : b.sch i j = b.sch j i := by
  tensor_linear over ℚ unfolding [sch] [b.blank_sym]

theorem sch_n (i) : ∑ j, b.sch i j * b.n j = -(½ * b.n i) := by
  tensor_linear over ℚ unfolding [sch] [b.blank_n, b.time_n]

theorem inv_n (i) : ∑ j, b.inv i j * b.n j = b.n i := by
  calc
    _ = ∑ j, b.inv i j * ∑ k, b.blank j k * b.n k := by
      tensor_linear over ℚ [b.blank_n]
    _ = _ := by tensor_linear over ℚ [b.blank_sym, b.blank_inv]

theorem inv_time (i) : ∑ j, b.inv i j * b.time j = -b.tick i := by
  tensor_linear over ℚ [b.blank_tick => [1], b.blank_sym, b.blank_inv]

theorem sch_trace : ∑ i, ∑ j, b.inv i j * b.sch i j = -1 := by
  tensor_linear over ℚ unfolding [sch] [b.blank_inv, b.inv_time, b.time_tick]

end

theorem curv_trace_n_low (p) :
    ∑ i, ∑ j, ∑ k, b.n i * b.inv j k * ∑ l, b.curv j i k l * b.blank l p = -2 * b.n p := by
  tensor_linear over ℚ
    [b.curv_low, b.sch_n, b.sch_sym, b.blank_n, b.blank_sym, b.inv_sym, b.sch_trace, b.blank_inv]

theorem curv_trace_n (p) :
    ∑ i, ∑ j, ∑ k, b.n i * b.inv j k * b.curv j i k p = -2 * b.n p := by
  calc
    _ = ∑ q, ∑ i, ∑ j, ∑ k, b.n i * b.inv j k *
          (∑ l, b.curv j i k l * b.blank l q) * b.inv p q := by
      tensor_linear over ℚ [b.blank_inv]
    _ = _ := by tensor_linear over ℚ [b.curv_trace_n_low, b.inv_n]

/-- Hessian of the depth function. -/
def dn (i j) := ∂[i] (b.n j) - ∑ k, b.lc k i j * b.n k

/-- Covariant derivative of n as a vector. -/
def shape (i j) := ∂[i] (b.n j) + ∑ k, b.lc j i k * b.n k

theorem dn_eq (i j) : b.dn i j = -b.sn * b.Ω * b.angular i j := by
  tensor_linear over ℚ unfolding [dn, radialCoeff] [b.lc_radial, dd% formula% b.n, formula% b.n]

theorem dn_sym (i j) : b.dn i j = b.dn j i := by
  tensor_linear over ℚ [b.dn_eq, b.angular_sym]

theorem dn_n (i) : ∑ j, b.dn i j * b.n j = 0 := by
  tensor_linear over ℚ unfolding [angular, n] [b.dn_eq, b.angle_radial]

omit [ZoomTheory] in
theorem shape_dn (i j) : b.shape i j = ∑ k, b.inv j k * b.dn i k := by
  tensor_linear over ℚ unfolding [shape, dn] [dd% b.inv_n => [1], b.d_inv, b.inv_n, b.inv_sym]

theorem n_shape (j) : ∑ i, b.n i * b.shape i j = 0 := by
  tensor_linear over ℚ [b.shape_dn, b.dn_sym, b.dn_n]

theorem nn (j) : ∑ i, b.n i * ∂[i] (b.n j) = 0 := by
  tensor_linear over ℚ [dd% b.d_depth => [0,1], fun i j => diff_comm i b.depth j, dd% b.n_n]

theorem lc_nn (j) : ∑ i, ∑ k, b.n i * b.n k * b.lc j i k = 0 := by
  tensor_linear over ℚ unfolding [shape] [b.n_shape => [1], b.nn]

theorem clear_defect (i j) : b.clear.defect i j = 0 := by
  tensor_linear over ℚ [b.clear_free.defect, b.clear_projection]

theorem clear_ein (i j) : b.clear.ein i j = 0 := by
  tensor_linear over ℚ unfolding [Studio.ein, Studio.reverse, Studio.contract] [b.clear_defect]

theorem ein [WAction.Theory] (p : S.Point) :
    WAction.B omega (b.d p.obj).blank p.x = 0 := by
  have shows : b.clear.dynamic.Shows (fun o => (b.d o).blank) := by
    rw [clear_dynamic]; exact b.shows
  ext i j
  rw [← b.clear.ev_ein shows p i j, clear_ein, map_zero]; rfl

end Ground

/-! ## The two subsidiary systems

First the gauge field C. Its wave equation follows from δJ=0 by
writing J as W minus covariant gradient of C.

For the second system we propagate K (`tor`) and v. Use d and δ
for exterior covariant derivative and divergence (+ sign), both
using conn on the bundle index. Schematically:

* dK = F ∧ e; δK = J X + v
* δv is a contraction of J with e plus a contraction of F with K
* δdK − dv = Ward, a combination of J and K.

Thus one controls (δd + dδ)K using Ward, and (δd + dδ)v
using −δ Ward (and the fact that δδ is algebraic with just
the bundle curvature). This gives the second wave system.

We use vector-valued forms: the fixed sixth-axis slot is unnecessary
as an additional unknown. All these arguments are carried out in
filtered ideals to get the identities and weights, in particular
the right order even for terms involving the spacetime connection.
-/

-- Reopen to scope the variables anew.

end

section

open ZoomCalc Cal Site
open scoped Accounting

variable [Zoom] [ArcTheory] {S : Site}

namespace Studio

variable (s : Studio S)

/-- connection on densities -/
def den (i) (x : S.R) :=
  ∂[i] x + s.dynamic.tr i * x

theorem tr_eq (i) : s.dynamic.tr i = ∑ j, s.Γ j i j := rfl

/-! ### Gauge -/

def Fup (i j a c) :=
  ∑ k, ∑ l, s.u i k * s.u j l * s.F k l a c

def Jup (i a c) := ∑ j, s.u i j * s.J j a c

def divJ (a c) :=
  ∑ i, ∑ j, s.u i j *
    (s.cov (s.J j) i a c - ∑ k, s.Γ k i j * s.J k a c)

theorem Fup_anti (i j a c) : s.Fup i j a c = -s.Fup j i a c := by
  tensor_linear over ℚ unfolding [Fup] [s.F_anti]

theorem Jup_eq (j a c) :
    s.Jup j a c =
      ∑ i, (∂[i] (s.Fup i j a c) + s.dynamic.tr i * s.Fup i j a c +
        br[s.conn i, s.Fup i j; a,c]) := by
  tensor_linear over ℚ unfolding [Jup, J, dF, cov]
    [dd% formula% s.Fup, formula% s.Fup, s.d_u, s.tr_eq, s.u_sym, s.Γ_sym, s.F_anti]

theorem divJ_up (a c) :
    s.divJ a c =
      ∑ i, (s.den i (s.Jup i a c) + br[s.conn i, s.Jup i; a,c]) := by
  tensor_linear over ℚ unfolding [divJ, cov, den]
    [dd% formula% s.Jup, formula% s.Jup, s.d_u, s.tr_eq, s.u_sym, s.Γ_sym]

theorem divJ_square [ZoomTheory] (a c) :
    s.divJ a c = ½ * ∑ i, ∑ j, br[s.F i j, s.Fup j i; a,c] := by
  tensor_linear over ℚ unfolding [den]
    [s.divJ_up, dd% s.Jup_eq, s.Jup_eq, s.dynamic.dtr, s.F_eq,
     s.Fup_anti, dd% s.Fup_anti, dd% dd% s.Fup_anti,
     fun i j k l a c => diff_comm i (s.Fup k l a c) j]

theorem divJ_zero [ZoomTheory] (a c) : s.divJ a c = 0 := by
  tensor_linear over ℚ unfolding [Fup] [s.divJ_square, s.u_sym]

def shiftC (i a c) := s.W i a c - br[s.conn i, s.C; a,c]

theorem J_eq (i a c) : s.J i a c = s.shiftC i a c - ∂[i] (s.C a c) := by
  tensor_linear over ℚ unfolding [shiftC, W, cov]

theorem waveC [ZoomTheory] (a c) :
    s.box (s.C a c) =
      ∑ i, ∑ j, s.u i j *
        (∂[i] (s.shiftC j a c) + br[s.conn i, s.J j; a,c] - ∑ k, s.Γ k i j * s.J k a c) := by
  tensor_linear over ℚ unfolding [box, divJ, cov] [dd% s.J_eq => [2], s.divJ_zero]

theorem cost_gauge [ZoomTheory] (c : Claim s.wt)
    (h : ∀ a d, c.jet.cost 1 (s.C a d))
    (w : ∀ i a d, c.jet.cost 2 (s.W i a d))
    (a d) : c.cost 3 (s.box (s.C a d)) := by
  have p (i a d) : c.jet.cost 2 (s.shiftC i a d) := by
    unfold shiftC
    billing [w, h, s.wt_jet, s.wt_conn]
  have j (i a d) : c.cost 2 (s.J i a d) := by
    rw [s.J_eq]
    billing [c.drop, p, c.diff, h]
  rw [s.waveC]
  billing [j, c.diff, p, s.wt_u, s.wt_conn, s.wt_Γ]

/-! ### Forms -/

def action (i) (Z : i5 → S.R) (a) := ∑ c, s.conn i a c * Z c

/-- Connection terms. -/
def action₁ (Z : i4 → i5 → S.R) (i j a) :=
  s.action i (Z j) a - ∑ p, s.Γ p i j * Z p a

def action₂ (Z : i4 → i4 → i5 → S.R) (i j k a) :=
  s.action i (Z j k) a -
    ∑ p, (s.Γ p i j * Z p k a + s.Γ p i k * Z j p a)

def action₃ (Z : i4 → i4 → i4 → i5 → S.R) (i j k l a) :=
  s.action i (Z j k l) a -
    ∑ p, (s.Γ p i j * Z p k l a + s.Γ p i k * Z j p l a + s.Γ p i l * Z j k p a)

def cov₁ (Z : i4 → i5 → S.R) (i j a) := ∂[i] (Z j a) + s.action₁ Z i j a
def cov₂ (Z : i4 → i4 → i5 → S.R) (i j k a) := ∂[i] (Z j k a) + s.action₂ Z i j k a
def cov₃ (Z : i4 → i4 → i4 → i5 → S.R) (i j k l a) := ∂[i] (Z j k l a) + s.action₃ Z i j k l a

def div₁ (Z : i4 → i5 → S.R) (a) := ∑ i, ∑ p, s.u p i * s.cov₁ Z p i a
def div₂ (Z : i4 → i4 → i5 → S.R) (j a) := ∑ i, ∑ p, s.u p i * s.cov₂ Z p i j a
def div₃ (Z : i4 → i4 → i4 → i5 → S.R) (j k a) := ∑ i, ∑ p, s.u p i * s.cov₃ Z p i j k a

def dv (i j a) := s.cov₁ s.v i j a - s.cov₁ s.v j i a
def dK (i j k a) := s.cov₂ s.tor i j k a + s.cov₂ s.tor j k i a + s.cov₂ s.tor k i j a

/-- Curvature times e -/
def Fe (i j k a) := ∑ c, s.F i j a c * s.e k c

theorem tor_anti (i j a) : s.tor i j a = -s.tor j i a := by
  tensor_linear over ℚ unfolding [tor] [s.F_anti]

theorem Fe_anti (i j k a) : s.Fe i j k a = -s.Fe j i k a := by
  tensor_linear over ℚ unfolding [Fe] [s.F_anti]

theorem v_eq (i a) : s.v i a = ∑ j, ∑ k, s.u j k * s.Fe j i k a := by
  tensor_linear over ℚ unfolding [v, Fe]

theorem cov_K (i j k a) :
    s.cov₂ s.tor i j k a = (∑ c, s.dF i j k a c * s.X c) + s.Fe j k i a := by
  tensor_linear over ℚ unfolding [cov₂, action₂, action, dF, cov, Fe]
    [dd% formula% s.tor, formula% s.tor, s.d_X]

theorem div_K (i a) : s.div₂ s.tor i a = (∑ c, s.J i a c * s.X c) + s.v i a := by
  tensor_linear over ℚ unfolding [div₂, J] [s.cov_K, s.v_eq, s.u_sym]

theorem bianchi [ZoomTheory] (i j k a c) :
    s.dF i j k a c + s.dF j k i a c + s.dF k i j a c = 0 := by
  tensor_linear over ℚ unfolding [dF, cov]
    [s.Γ_sym, s.F_anti, dd% s.F_eq, s.F_eq, fun i j k a c => diff_comm i (s.conn k a c) j]

theorem dF_anti (i j k a c) : s.dF i j k a c = -s.dF i k j a c := by
  tensor_linear over ℚ unfolding [dF, cov] [dd% s.F_anti, s.F_anti]

theorem cov_Fe (i j k l a) :
    s.cov₃ s.Fe i j k l a =
      ∑ c, (s.dF i j k a c * s.e l c + s.F j k a c * s.II i l c) := by
  tensor_linear over ℚ unfolding [cov₃, action₃, action, dF, cov, II, Dvec]
    [dd% formula% s.Fe, formula% s.Fe]

theorem cov_v (i j a) : s.cov₁ s.v i j a = ∑ p, ∑ k, s.u p k * s.cov₃ s.Fe i p j k a := by
  tensor_linear over ℚ unfolding [cov₁, action₁, cov₃, action₃, action]
    [dd% s.v_eq, s.v_eq, s.d_u, s.u_sym]

section

variable [ZoomTheory]

theorem dK_eq (i j k a) : s.dK i j k a = s.Fe i j k a + s.Fe j k i a + s.Fe k i j a := by
  tensor_linear over ℚ unfolding [dK] [s.cov_K, s.bianchi]

theorem cov_dK (p i j k a) :
    s.cov₃ s.dK p i j k a =
      s.cov₃ s.Fe p i j k a + s.cov₃ s.Fe p j k i a + s.cov₃ s.Fe p k i j a := by
  tensor_linear over ℚ unfolding [cov₃, action₃, action] [dd% s.dK_eq, s.dK_eq]

theorem div_v (a) :
    s.div₁ s.v a =
      - (∑ i, ∑ j, s.u i j * ∑ c, s.J i a c * s.e j c) -
      ½ * ∑ i, ∑ j, ∑ p, ∑ l, s.u i p * s.u j l * ∑ c, s.F i j a c * s.tor p l c := by
  tensor_linear over ℚ unfolding [div₁, J]
    [s.cov_v, s.cov_Fe, s.dF_anti, s.F_anti, s.tor_eq, s.u_sym]

end

/-! ### Ward combination

Differentiate dK = cyclic Fe. By Bianchi, the terms with a
derivative on F can be converted into J and derivatives of v.
This leaves a `combo` of F acting on II.

Precisely in dimension four the −gY part of II drops out of this
combination; it would have contributed the uncontrolled
(4−dim) times F acting on Y.
-/

def Je (i j a) :=
  ∑ c, s.J i a c * s.e j c

def FII (i j k l a) :=
  ∑ c, s.F i j a c * s.II k l c

def block (i j k l a) :=
  s.tor i j a * s.ν k l + ∑ c, s.F i j a c * s.tangent k l c

def combo (f : i4 → i4 → i4 → i4 → i5 → S.R) (i j a) :=
  ∑ k, ∑ l, s.u k l *
    (f i j k l a + (f k i l j a + f k i j l a) - (f k j l i a + f k j i l a))

def Ward (i j a) :=
  s.Je i j a - s.Je j i a + s.combo s.block i j a

theorem ward_raw [ZoomTheory] (i j a) :
    s.div₃ s.dK i j a =
      s.dv i j a + (s.Je i j a - s.Je j i a) + s.combo s.FII i j a := by
  tensor_linear over ℚ unfolding [div₃, dv, Je, J, combo, FII]
    [s.cov_dK, s.cov_v, s.cov_Fe, s.bianchi, s.dF_anti, s.u_sym, s.F_anti]

namespace Skilled

variable {s} (h : s.Skilled)

include h

theorem FII_eq (i j k l a) :
    s.FII i j k l a = s.block i j k l a - s.g k l * ∑ c, s.F i j a c * s.Y c := by
  tensor_linear over ℚ unfolding [FII, block, tor] [h.II_split]

theorem combo_eq (i j a) : s.combo s.FII i j a = s.combo s.block i j a := by
  tensor_linear over ℚ unfolding [combo] [h.FII_eq, s.gu, s.u_sym, s.g_sym, s.F_anti]

theorem ward [ZoomTheory] (i j a) : s.div₃ s.dK i j a = s.dv i j a + s.Ward i j a := by
  tensor_linear over ℚ unfolding [Ward] [s.ward_raw, h.combo_eq]

theorem ward_div [ZoomTheory] (i a) :
    s.div₂ s.dv i a = s.div₂ (s.div₃ s.dK) i a - s.div₂ s.Ward i a := by
  tensor_linear over ℚ unfolding [div₂, cov₂, action₂, action] [dd% h.ward, h.ward]

end Skilled

namespace TorsionFree

variable {s} (h : s.TorsionFree)
include h

theorem v_eq (i a) : s.v i a = -∑ c, s.J i a c * s.X c := by
  tensor_linear over ℚ unfolding [div₂, cov₂, action₂, action] [s.div_K => [4], dd% h.tor, h.tor]

theorem dK (i j k a) : s.dK i j k a = 0 := by
  tensor_linear over ℚ unfolding [Studio.dK, cov₂, action₂, action] [dd% h.tor, h.tor]

theorem block [ZoomTheory] (i j k l a) : s.block i j k l a = 0 := by
  tensor_linear over ℚ unfolding [Studio.block] [h.tor, h.tangent]

theorem ward_eq [ZoomTheory] (i j a) : s.Je i j a - s.Je j i a = -s.dv i j a := by
  tensor_linear over ℚ unfolding [div₃, cov₃, action₃, action, Ward, combo]
    [h.ward => [5], h.block, dd% h.dK, h.dK]

end TorsionFree

/-! ### Second divergence

Use raised forms and density connection to see δδ dK
is an algebraic combination of F and dK.
-/

def high (i j k a) :=
  ∑ p, ∑ q, ∑ r, s.u i p * s.u j q * s.u k r * s.dK p q r a

def once (i j a) :=
  ∑ p, ∑ q, s.u i p * s.u j q * s.div₃ s.dK p q a

def twice (i a) :=
  ∑ p, s.u i p * s.div₂ (s.div₃ s.dK) p a

theorem raise_cov (p i j k a) :
    ∂[p] (s.high i j k a) + (∑ c, s.conn p a c * s.high i j k c) +
      ∑ l, (s.Γ i p l * s.high l j k a + s.Γ j p l * s.high i l k a +
        s.Γ k p l * s.high i j l a) =
    ∑ q, ∑ r, ∑ t, s.u i q * s.u j r * s.u k t * s.cov₃ s.dK p q r t a := by
  have du (p i j) :
      ∂[p] (s.u i j) = -∑ l, (s.Γ i p l * s.u l j + s.Γ j p l * s.u i l) := by
    tensor_linear over ℚ [s.d_u, s.u_sym]
  tensor_linear over ℚ unfolding [cov₃, action₃, action]
    [dd% formula% s.high, formula% s.high, du]

section
variable [ZoomTheory]

theorem dK_left (i j k a) : s.dK i j k a = -s.dK j i k a := by
  tensor_linear over ℚ [s.dK_eq, s.Fe_anti]

theorem dK_right (i j k a) : s.dK i j k a = -s.dK i k j a := by
  tensor_linear over ℚ [s.dK_eq, s.Fe_anti]

theorem high_left (i j k a) : s.high i j k a = -s.high j i k a := by
  tensor_linear over ℚ unfolding [high] [s.dK_left]

theorem high_right (i j k a) : s.high i j k a = -s.high i k j a := by
  tensor_linear over ℚ unfolding [high] [s.dK_right]

theorem once_eq (j k a) :
    s.once j k a =
      ∑ i, (∂[i] (s.high i j k a) + s.dynamic.tr i * s.high i j k a +
        ∑ c, s.conn i a c * s.high i j k c) := by
  tensor_linear over ℚ unfolding [once, div₃]
    [s.raise_cov, s.high_left, s.high_right, s.Γ_sym, s.tr_eq]

theorem div_dK_anti (j k a) : s.div₃ s.dK j k a = -s.div₃ s.dK k j a := by
  tensor_linear over ℚ unfolding [div₃, cov₃, action₃, action] [dd% s.dK_right, s.dK_right]

theorem twice_eq (k a) :
    s.twice k a = ∑ i, (s.den i (s.once i k a) + ∑ c, s.conn i a c * s.once i k c) := by
  tensor_linear over ℚ unfolding [twice, div₂, cov₂, action₂, action, den]
    [dd% formula% s.once, formula% s.once, s.d_u, s.tr_eq, s.u_sym, s.Γ_sym, s.div_dK_anti]

theorem twice_square (k a) : s.twice k a = ½ * ∑ i, ∑ j, ∑ c, s.F i j a c * s.high j i k c := by
  tensor_linear over ℚ unfolding [den]
    [s.twice_eq, dd% s.once_eq, s.once_eq, s.dynamic.dtr, s.F_eq, s.high_left, dd% s.high_left,
     dd% dd% s.high_left, fun i j p q k a => diff_comm i (s.high p q k a) j]

end

theorem twice_low (k a) : s.div₂ (s.div₃ s.dK) k a = ∑ p, s.g k p * s.twice p a := by
  tensor_linear over ℚ unfolding [twice] [s.gu, s.u_sym]

/-! ### Reaching the wave principal part -/

theorem dv_plain (i j a) :
    s.dv i j a = ∂[i] (s.v j a) - ∂[j] (s.v i a) +
      s.action₁ s.v i j a - s.action₁ s.v j i a := by
  tensor_linear over ℚ unfolding [dv, cov₁]

theorem dK_plain (i j k a) :
    s.dK i j k a = ∂[i] (s.tor j k a) - ∂[j] (s.tor i k a) + ∂[k] (s.tor i j a) +
      s.action₂ s.tor i j k a + s.action₂ s.tor j k i a + s.action₂ s.tor k i j a := by
  tensor_linear over ℚ unfolding [dK, cov₂] [dd% s.tor_anti]

def flatV (a) := ∑ p, ∑ k, s.u p k * ∂[p] (s.v k a)
def flatK (i a) := ∑ p, ∑ k, s.u p k * ∂[p] (s.tor k i a)

theorem flatV_eq (a) : s.flatV a = s.div₁ s.v a - ∑ p, ∑ k, s.u p k * s.action₁ s.v p k a := by
  tensor_linear over ℚ unfolding [flatV, div₁, cov₁]

theorem flatK_eq (i a) :
    s.flatK i a = s.div₂ s.tor i a - ∑ p, ∑ k, s.u p k * s.action₂ s.tor p k i a := by
  tensor_linear over ℚ unfolding [flatK, div₂, cov₂]

theorem waveV [ZoomTheory] (i a) :
    s.box (s.v i a) = s.div₂ s.dv i a + ∂[i] (s.flatV a) -
      ∑ p, ∑ k, (∂[i] (s.u p k) * ∂[p] (s.v k a) + s.u p k *
        (s.action₂ s.dv p k i a + ∂[p] (s.action₁ s.v k i a) - ∂[p] (s.action₁ s.v i k a))) := by
  tensor_linear over ℚ unfolding [box, div₂, cov₂]
    [dd% s.dv_plain, dd% formula% s.flatV, fun i j k a => diff_comm i (s.v k a) j]

theorem waveK [ZoomTheory] (i j a) :
    s.box (s.tor i j a) =
      s.div₃ s.dK i j a + ∂[i] (s.flatK j a) - ∂[j] (s.flatK i a) -
      ∑ p, ∑ k, (∂[i] (s.u p k) * ∂[p] (s.tor k j a) - ∂[j] (s.u p k) * ∂[p] (s.tor k i a) +
        s.u p k *
        (s.action₃ s.dK p k i j a + ∂[p] (s.action₂ s.tor k i j a) +
          ∂[p] (s.action₂ s.tor i j k a) + ∂[p] (s.action₂ s.tor j k i a))) := by
  tensor_linear over ℚ unfolding [box, div₃, cov₃]
    [dd% s.dK_plain, dd% formula% s.flatK, fun i j k l a => diff_comm i (s.tor k l a) j]

/-! ### Propagation -/

/-- Charging tone and J (with first derivatives) as errors. -/
structure Package (c : Claim s.wt) : Prop extends s.Charge c where
  yang (i a d) : c.jet.cost 2 (s.J i a d)

namespace Package

variable {s} {c : Claim s.wt} (h : s.Package c)
include h

theorem actionV (i j a) : c.jet.cost 2 (s.action₁ s.v i j a) := by
  unfold action₁ action
  billing [h.v, s.wt_jet, s.wt_Γ, s.wt_conn]

theorem actionK (i j k a) : c.jet.cost 2 (s.action₂ s.tor i j k a) := by
  unfold action₂ action
  billing [h.tor, s.wt_jet, s.wt_Γ, s.wt_conn]

theorem dv (i j a) : c.cost 2 (s.dv i j a) := by
  rw [s.dv_plain]
  billing [c.drop, c.diff, h.v, h.actionV]

theorem dK (i j k a) : c.cost 2 (s.dK i j k a) := by
  rw [s.dK_plain]
  billing [c.drop, c.diff, h.tor, h.actionK]

theorem high (i j k a) : c.cost 2 (s.high i j k a) := by
  unfold Studio.high
  billing [h.dK, s.wt_u]

theorem flatK (i a) : c.jet.cost 2 (s.flatK i a) := by
  rw [s.flatK_eq, s.div_K]
  billing [h.yang, h.v, s.wt_jet, s.wt_fixed, s.fixed_X, h.actionK, s.wt_u]

theorem Je (i j a) : c.jet.cost 2 (s.Je i j a) := by
  unfold Studio.Je
  billing [h.yang, s.wt_jet, s.wt_e]

variable [ZoomTheory]

theorem twice (k a) : c.cost 3 (s.twice k a) := by
  rw [s.twice_square]
  billing [h.high, s.wt_F]

theorem div_div_dK (k a) : c.cost 3 (s.div₂ (s.div₃ s.dK) k a) := by
  rw [s.twice_low]
  billing [h.twice, s.wt_g]

theorem flatV (a) : c.jet.cost 2 (s.flatV a) := by
  rw [s.flatV_eq, s.div_v]
  billing [h.yang, h.tor, s.wt_jet, s.wt_e, s.wt_F, h.actionV, s.wt_u]

theorem block (i j k l a) : c.jet.cost 2 (s.block i j k l a) := by
  unfold Studio.block
  billing [h.tor, s.wt_jet, s.wt_ν, s.wt_F, h.tangent]

theorem Ward (i j a) : c.jet.cost 2 (s.Ward i j a) := by
  unfold Studio.Ward combo
  billing [h.Je, s.wt_jet, s.wt_u, h.block]

theorem div_Ward (i a) : c.cost 3 (s.div₂ s.Ward i a) := by
  unfold div₂ cov₂ action₂ action
  billing [c.drop, c.diff, h.Ward, s.wt_Γ, s.wt_conn, s.wt_u]

theorem div_dv (i a) : c.cost 3 (s.div₂ s.dv i a) := by
  rw [h.ward_div]
  billing [h.div_Ward, h.div_div_dK]

theorem div_dK (i j a) : c.cost 2 (s.div₃ s.dK i j a) := by
  rw [h.ward]
  billing [h.dv, h.Ward, c.drop]

theorem waveV (i a) : c.cost 3 (s.box (s.v i a)) := by
  rw [s.waveV]
  unfold action₂ action
  billing [h.div_dv, c.diff, h.flatV, h.v, h.dv, h.actionV, s.wt_u, s.wt_du,
    s.wt_Γ, s.wt_conn]

theorem waveK (i j a) : c.cost 3 (s.box (s.tor i j a)) := by
  rw [s.waveK]
  unfold action₃ action
  billing [h.div_dK, c.diff, h.flatK, h.tor, h.dK, h.actionK, s.wt_u, s.wt_du,
    s.wt_Γ, s.wt_conn]

end Package

end Studio

namespace HasRound

variable [ZoomTheory] (R : HasRound)
include R

/-- Key inputs to coefficient extraction for the two subsidiary systems. -/
theorem gauge : Extraction.Criterion waveSignal gaugeSignal := by
  intro ι d h c g w j
  obtain ⟨S,s,_,⟨b⟩⟩ := R.soundSession d h
  exact (b.claim_iff c _ (s.codes_box (s.codes_C j.1 j.2.1))).mp <|
    s.cost_gauge (b.claim c)
      (fun a t => (b.priced_iff c _ (s.codes_C a t)).mp (g (a,t,())))
      (fun i a t => (b.priced_iff c _ (s.codes_W i a t)).mp (w (i,a,t,())))
      _ _

theorem tone : Extraction.Criterion yangSignal toneSignal := by
  intro ι d h c t y j
  obtain ⟨S,s,sk,⟨b⟩⟩ := R.soundSession d h
  have p : s.Package (b.claim c) :=
    ⟨b.charge sk c t,
      fun i a l => (b.priced_iff c _ (s.codes_J i a l)).mp (y (i,a,l,()))⟩
  rcases j with ⟨i,j,a,_⟩ | ⟨i,a,_⟩
  · exact (b.claim_iff c _ (s.codes_box (s.codes_tor i j a))).mp (p.waveK i j a)
  · exact (b.claim_iff c _ (s.codes_box (s.codes_v i a))).mp (p.waveV i a)

end HasRound

end

/-! ## Linearization

We need polynomial coefficients for the first variation in the
skew part of a variation v of the paint field. Moreover, they must
make sense as an operator with the given principal part on all
variations, commuting with skew projection.

Take the line of paint fields in the skew direction; consider

    wave − r * square(skew v),

with square the principal part **along the line**, r the line
parameter. This removes all occurrences of second derivatives
of v, leaving an expression whose derivative at 0 is a linear
combination of v and its first derivatives, with the right weights.
We see this by the light-recipe representation of the lower-order
terms of the wave. Moreover, this derivative is skew and does not
see the non-skew part of v. Thus we can simply use it as the
lower-order operator.
-/

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

open Filter

theorem HasRound.wave_skew [Zoom] [ArcTheory] [ZoomTheory] (R : HasRound)
    {s : Kit} {x} (h : s.SoundAt x) :
    Drum.skew (s.wave x) = s.wave x := by
  let d : Sample Unit := ⟨fun _ => s, fun _ => x, Set.univ⟩
  obtain ⟨_,b,k,⟨f⟩⟩ := R.soundSession d (fun _ => h)
  have e := b.wave_skew (f.p ()) k
  rw [f.kit, f.pt] at e
  exact e

namespace Variation

variable [Zoom]

/-! ### Variations of principal part -/

def row (j : PaintIx) : Paint K →ₗ[K] K where
  toFun := paintRow j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section

variable [ArcTheory] {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {f g : KV 4 → A} {x} (hf : HolAt f x)
include hf

theorem hol_D (i) : HolAt (D i f) x :=
  let ⟨_,h⟩ := hf
  ⟨_, h.hol_difZ_const (.disc ..) _⟩

theorem D_line (hg : HolAt g x) (t : K) (i) :
    D i (fun y => f y + t • g y) x = D i f x + t • D i g x :=
  ((hf.hasDifZ _).add ((hg.hasDifZ _).const_smul t)).difZ

theorem DD_line (hg : HolAt g x) (t : K) (i j) :
    D i (D j (fun y => f y + t • g y)) x = D i (D j f) x + t • D i (D j g) x :=
  ((((hol_D hf j).hasDifZ _).add (((hol_D hg j).hasDifZ _).const_smul t)).congr
    ((hf.eventually.and hg.eventually).mono fun _ hy => (D_line hy.1 hy.2 t j).symm)).difZ

theorem D_linear (L : A →ₗ[K] B) (i) : L (D i f x) = D i (fun y => L (f y)) x :=
  ((hf.hasDifZ _).linear L).difZ.symm

theorem DD_linear (L : A →ₗ[K] B) (i j) :
    L (D i (D j f) x) = D i (D j (fun y => L (f y))) x :=
  ((((hol_D hf j).hasDifZ _).linear L).congr
    (hf.eventually.mono fun _ hy => D_linear hy L j)).difZ.symm

end

def principal (s : Kit) (f : KV 4 → Paint K) (x : KV 4) :=
  ∑ i, ∑ j, s.u x i j • D i (D j f) x

section

variable [ArcTheory] (s : Kit) {f : KV 4 → Paint K} {x} (hf : HolAt f x)
include hf

theorem principal_skew :
    Drum.skew (principal s f x) = principal s (fun y => Drum.skew (f y)) x := by
  change Drum.skewLinear _ = principal _ (fun y => Drum.skewLinear (f y)) x
  simp only [principal, map_sum, map_smul, DD_linear hf]

theorem principal_row (l) :
    paintRow l (principal s f x) = s.principal (fun y => paintRow l (f y)) x := by
  change row l (principal s f x) = _
  simp only [principal, map_sum, map_smul, DD_linear hf]
  rfl

end

/-! ### Accounting on paths -/

section

variable {ι : Type} {t : Scale ℕ (ι → K)}

/-- A family of paths, priced in a given scale at zero,
with derivative at zero charged to a claim one weight higher. -/
structure Fee (c : Claim t) (n : ℕ) (f : ι → K → K) : Prop where
  nice (i) : niceAt (f i) 0
  value : t.cost n (fun i => f i 0)
  slope : c.cost (n+1) (fun i => dot (f i) 0)

namespace Fee

variable [ZoomTheory] {c : Claim t} {n m : ℕ} {f g : ι → K → K}

theorem congr (h : Fee c n f) (e : ∀ i, f i =ᶠ[hoodAt 0] g i) :
    Fee c n g := by
  have at0 (i) : f i 0 = g i 0 := by
    have q := e i
    rw [hoodAt_zoom] at q
    have q' := of_eventually_nhdsZ (show ∀ᶠ x in nhdsZ (0 : K), f i x = g i x from q)
    exact q'
  exact ⟨fun i => (h.nice i).congr (e i),
    funext at0 ▸ h.value, funext (fun i => dot_congr (h.nice i) (e i)) ▸ h.slope⟩

omit [ZoomTheory] in
theorem mono (h : Fee c n f) (le : n ≤ m) : Fee c m f :=
  ⟨h.nice, t.mono h.value le, c.mono h.slope (Nat.succ_le_succ le)⟩

theorem const {v} (h : t.cost n v) : Fee c n (fun i _ => v i) where
  nice i := .const _
  value := h
  slope := by simp only [dot_const]; exact c.zero

theorem dir {v} (h : c.cost (n+1) v) : Fee c n (fun i r => r * v i) where
  nice i := niceAt.id.mul (.const _)
  value := by simp only [zero_mul]; exact t.zero
  slope := by
    simp only [dot_mul niceAt.id (niceAt.const _), dot_id, one_mul, zero_mul, add_zero]
    exact h

theorem add (h : Fee c n f) (k : Fee c n g) :
    Fee c n (fun i r => f i r + g i r) where
  nice i := (h.nice i).add (k.nice i)
  value := t.add h.value k.value
  slope := by
    simp only [dot_add (h.nice _) (k.nice _)]
    exact c.add h.slope k.slope

theorem neg (h : Fee c n f) : Fee c n (fun i r => -f i r) where
  nice i := (h.nice i).neg
  value := t.neg h.value
  slope := by
    simp only [dot_neg (h.nice _)]
    exact c.neg h.slope

theorem mul (h : Fee c n f) (k : Fee c m g) :
    Fee c (n+m) (fun i r => f i r * g i r) where
  nice i := (h.nice i).mul (k.nice i)
  value := t.mul h.value k.value
  slope := by
    simp only [dot_mul (h.nice _) (k.nice _)]
    exact c.add (c.mono (c.mul_right h.slope k.value) (by omega))
      (c.mono (c.mul h.value k.slope) (by omega))

theorem sum {α : Type} (s : Finset α) {u : α → ι → K → K}
    (h : ∀ a, Fee c n (u a)) : Fee c n (fun i r => ∑ a ∈ s, u a i r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const (v := 0) t.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem inv {α : Type} [Fintype α] [DecidableEq α]
    (F : ι → K → Matrix α α K)
    (h : ∀ j k, Fee c 0 (fun i r => F i r j k))
    (hd : ∀ i, (F i 0).det ≠ 0)
    (hv : ∀ j k, t.cost 0 (fun i => (F i 0)⁻¹ j k))
    (j k) : Fee c 0 (fun i r => (F i r)⁻¹ j k) := by
  have ht (i) : niceAtM (F i) 0 := fun a b => (h a b).nice i
  refine ⟨fun i => (ht i).inv (hd i) j k, hv j k, ?_⟩
  let u (a b) := fun i => (F i 0)⁻¹ a b
  let d (a b) := fun i => dotM (F i) 0 a b
  have hu (a b) : t.cost 0 (u a b) := hv a b
  have he (a b) : c.cost 1 (d a b) := (h a b).slope
  change c.cost 1 (fun i => dotM (fun r => (F i r)⁻¹) 0 j k)
  have e : (fun i => dotM (fun r => (F i r)⁻¹) 0 j k) =
      -∑ b, (∑ a, u j a * d a b) * u b k := by
    funext i
    simp only [dotM_inv (ht i) (hd i), Matrix.neg_apply, Matrix.mul_apply, Pi.neg_apply,
      Finset.sum_apply, Pi.mul_apply, u, d]
  rw [e]
  billing [hu, he]

end Fee

theorem form_cost (t : Scale ℕ (ι → K)) (a d) :
    t.cost 0 (fun _ => Drum.form a d) := by
  simp only [Drum.form, Matrix.diagonal_apply]
  split
  · split
    · exact t.neg t.one
    · exact t.one
  · exact t.zero

theorem skew_cost (c : Claim t) {n} (F : ι → Paint K)
    (h : ∀ i, c.cost n (fun p => paintRow i (F p))) (i a b) :
    c.cost n (fun p => Drum.skew (F p) i a b) := by
  have f (a b) : c.cost n (fun p => F p i a b) := h (i,a,b,())
  have e : (fun p => Drum.skew (F p) i a b) =
      (½ : ι → K) *
      ((fun p => F p i a b) -
       ∑ d, (∑ l, (fun _ => Drum.form a l) * (fun p => F p i d l)) * (fun _ => Drum.form d b)) := by
    funext p
    simp only [Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, Drum.skew, Drum.sk,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [Pi.algebraMap_apply, map_inv₀, map_ofNat]
  rw [e]
  have left (x y) (h : t.cost 0 x) (g : c.cost n y) : c.cost n (x*y) :=
    c.mono (c.mul h g) (zero_add _).le
  exact left _ _ (t.rat _) (by
    rw [sub_eq_add_neg]
    refine c.add (f ..) (c.neg (c.sum _ ?_))
    intro d
    exact c.mul_right (c.sum _ (fun l => left _ _ (form_cost ..) (f ..))) (form_cost ..))

end

/-! ### Playing the variation

Consider **all** sound loci and perturbation directions v at once.
Along the path in the skew part of v the variation of a weight n
expression costs n+1 (in the claim generated by v, ∂v), provided
its recipe doesn't use ∂²A. This applies precisely to the lower
order part of the wave.
-/

structure Play where
  s : Kit
  x : KV 4
  good : s.SoundAt x
  v : KV 4 → Paint K
  hol : HolAt v x

def castList : Sample Play :=
  ⟨Play.s, Play.x, Set.univ⟩

namespace Play

variable (p : Play)

def cue (y) := Drum.skew (p.v y)

theorem hol_cue : HolAt p.cue p.x := p.hol.linear Drum.skewLinear

def move (r : K) : Kit :=
  { p.s with A := p.s.A + r • p.cue }

theorem move_zero : p.move 0 = p.s := by simp [move]

theorem sound {r} (h : ((p.move r).g p.x).det ≠ 0) : (p.move r).SoundAt p.x where
  loc := p.good.loc
  A := p.good.A.add ((HolAt.const r).smul p.hol_cue)
  ink := p.good.ink
  det := h
  skew := p.good.skew.mono fun y hy => by
    change Drum.skewLinear (p.s.A y + r • p.cue y) = p.s.A y + r • p.cue y
    rw [map_add, map_smul, Drum.skewLinear_apply, hy, cue, Drum.skewLinear_apply, Drum.skew_skew]

theorem det_zero : ((p.move 0).g p.x).det ≠ 0 := p.move_zero.symm ▸ p.good.det

def e (r) := p.s.d.coframe p.x ((p.move r).A p.x)

theorem e_eq (i a r) :
    p.e r i a = p.e 0 i a + ∑ b, (r * p.cue p.x i a b) * Drum.X p.x b := by
  unfold e
  rw [move_zero]
  simp only [move, Drum.coframe, Pi.add_apply, Pi.smul_apply]
  tensor_linear

end Play

abbrev Cap := Claim castList.scale

structure Supply (c : Cap) : Prop where
  round : HasRound
  v (i) : c.cost 1 (fun p => paintRow i (p.v p.x))
  dv (a i) : c.cost 2 (fun p => D a (fun y => paintRow i (p.v y)) p.x)

theorem on_cast {n f} (h : Poly n f) : castList.scale.cost n (fun p => f p.s p.x) :=
  ⟨_, h, rfl⟩

namespace Supply

variable {c : Cap} (h : Supply c)
include h

theorem cue (i) : c.cost 1 (fun p => paintRow i (p.cue p.x)) :=
  skew_cost c (fun p => p.v p.x) h.v i.1 i.2.1 i.2.2.1

variable [ZoomTheory] [ArcTheory]

theorem fromStudio (f : Scalar)
    (h0 : ∀ (S : Site) (s : Studio S), ∃ u,
      s.wt.cost 0 u ∧ ∀ p : S.Point, p.ev u = f (s.kit p.obj) p.x) :
    Fee c 0 (fun p _ => f p.s p.x) := by
  obtain ⟨S,s,_,⟨b⟩⟩ := HasRound.soundSession h.round castList (fun p => p.good)
  obtain ⟨u,hu,e⟩ := h0 S s
  apply Fee.const
  change castList.scale.cost 0 (castList.read f)
  rw [← b.read (codes e)]
  exact b.priced hu

theorem X (a) : Fee c 0 (fun p _ => Drum.X p.x a) :=
  h.fromStudio (fun _ x => Drum.X x a)
    (fun _ s => ⟨_, s.wt_fixed _ _ (s.fixed_X a), fun p => s.ev_X p a⟩)

theorem q (i) : Fee c 0 (fun p _ => D i omega p.x) :=
  h.fromStudio (fun _ => D i omega)
    (fun _ s => ⟨_, s.wt_fixed _ _ (s.fixed_q i), fun p => s.ev_q p i⟩)

theorem e_zero (i a) : Fee c 0 (fun p _ => p.e 0 i a) := by
  simp only [Play.e, Play.move_zero]
  exact h.fromStudio (fun s x => s.d.coframe x (s.A x) i a)
    (fun _ s => ⟨_, s.wt_e i a, fun p => s.ev_e p i a⟩)

theorem e (i a) : Fee c 0 (fun p r => p.e r i a) := by
  refine ((h.e_zero i a).add (Fee.sum Finset.univ fun b =>
    (Fee.dir (n := 0) (h.cue (i,a,b,()))).mul (h.X b))).congr ?_
  exact fun p => Eventually.of_forall (fun r => (p.e_eq i a r).symm)

theorem g (i j) : Fee c 0 (fun p r => (p.move r).g p.x i j) :=
  (Fee.sum Finset.univ (fun a =>
    (h.e i a).mul (Fee.sum Finset.univ (fun b =>
      (Fee.const (form_cost _ a b)).mul (h.e j b))))).add ((h.q i).mul (h.q j))

theorem nice_g (p : Play) : niceAtM (fun r => (p.move r).g p.x) 0 :=
  fun i j => (h.g i j).nice p

theorem sound (p : Play) : ∀ᶠ r in hoodAt 0, (p.move r).SoundAt p.x :=
  ((h.nice_g p).det.eventually_ne p.det_zero).mono fun _ => p.sound

theorem u (i j) : Fee c 0 (fun p r => (p.move r).u p.x i j) := by
  simp only [Kit.u]
  exact Fee.inv (c := c) (fun p r => (p.move r).g p.x) h.g Play.det_zero (fun a b => by
    simp only [Play.move_zero]
    have w := on_cast (Poly.u a b)
    simp only [Kit.u] at w
    exact w) i j

omit [ZoomTheory] in
theorem dcue (a i) : c.cost 2 (fun p => D a (fun y => paintRow i (p.cue y)) p.x) := by
  have dv' (j) : c.cost 2 (fun p => paintRow j (D a p.v p.x)) := by
    have e (p : Play) :
        paintRow j (D a p.v p.x) = D a (fun y => paintRow j (p.v y)) p.x :=
      D_linear p.hol (row j) a
    simp only [e]
    exact h.dv a j
  have e (p : Play) :
      paintRow i (Drum.skew (D a p.v p.x)) = D a (fun y => paintRow i (p.cue y)) p.x :=
    D_linear p.hol ((row i).comp Drum.skewLinear) a
  simp only [← e]
  exact skew_cost c (fun p => D a p.v p.x) dv' i.1 i.2.1 i.2.2.1

theorem dA (a i) : Fee c 1 (fun p r => D a (fun y => paintRow i ((p.move r).A y)) p.x) :=
  ((Fee.const (on_cast (Poly.dA a i))).add (Fee.dir (h.dcue a i))).congr
    (fun p => Eventually.of_forall (fun r =>
      (D_line (p.good.A.linear (row i)) (p.hol_cue.linear (row i)) r a).symm))

theorem poly {n f} (a : Poly n f) (le : n ≤ 1) :
    Fee c n (fun p r => f (p.move r) p.x) := by
  induction a with
  | rat q => exact .const (on_cast (Poly.rat q))
  | basic b =>
    refine (Fee.const (on_cast (Poly.basic b))).congr (fun p => Eventually.of_forall (fun r => ?_))
    cases b <;> rfl
  | A i => exact (Fee.const (on_cast (Poly.A i))).add (Fee.dir (h.cue i))
  | u i j => exact h.u i j
  | dA a i => exact h.dA a i
  | ddA => omega
  | target i => exact .const (on_cast (Poly.target i))
  | dtarget => omega
  | add _ _ hf hg => exact (hf le).add (hg le)
  | mul _ _ hf hg => exact (hf (by omega)).mul (hg (by omega))
  | mono _ e hf => exact (hf (e.trans le)).mono e
  | congr _ e hf =>
    exact (hf le).congr fun p => (h.sound p).mono fun _ hr => e _ _ hr.toFitAt

theorem light {n f} (a : Light n f) :
    Fee c n (fun p r => f (p.move r) p.x) := by
  induction a with
  | poly b le => exact h.poly b le
  | target a i => exact .const (on_cast (Poly.dtarget a i))
  | add _ _ hf hg => exact hf.add hg
  | neg _ hf => exact hf.neg
  | mul _ _ hf hg => exact hf.mul hg
  | mono _ e hf => exact hf.mono e

end Supply

def square (i : PaintIx) (s : Kit) (v : KV 4 → Paint K) :=
  s.principal (fun y => paintRow i (v y))

namespace Play

variable (p : Play)

def rate (i : PaintIx) (r) := square i (p.move r) p.cue p.x
def basePart (i : PaintIx) (r) := square i (p.move r) p.s.A p.x

theorem square_move [ArcTheory] (i r) :
    square i (p.move r) (p.move r).A p.x = p.basePart i r + r * p.rate i r := by
  have e (a b : i4) :
      D a (D b (fun y => paintRow i ((p.move r).A y))) p.x =
        D a (D b (fun y => paintRow i (p.s.A y))) p.x +
        r * D a (D b (fun y => paintRow i (p.cue y))) p.x :=
    DD_line (p.good.A.linear (row i)) (p.hol_cue.linear (row i)) r a b
  simp only [basePart, rate, square, Kit.principal, e, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_left_comm r]

def path (i) (r) := paintRow i ((p.move r).wave p.x)

def change := difZ (fun A => p.s.d.wave p.s.ink A p.x) p.s.A p.cue

end Play

variable [ZoomTheory] [ArcTheory]

theorem recipe (R : HasRound) (i : PaintIx) :
    ∃ f, Light 2 f ∧ ∀ (s : Kit) x, s.FitAt x →
      f s x = paintRow i (s.wave x) - square i s s.A x := by
  obtain ⟨_,s,h⟩ := R.full
  obtain ⟨a,b,d,_⟩ := i
  obtain ⟨f,hf,e⟩ := s.light_lower a b d
  exact ⟨f,hf,h.eq e (fun o =>
    (s.codes_W a b d o).sub (s.codes_box (s.codes_A a b d) o))⟩

namespace Supply

variable {c : Cap} (h : Supply c)
include h

theorem basePart (i) : Fee c 2 (fun p => p.basePart i) :=
  Fee.sum Finset.univ fun a => Fee.sum Finset.univ fun b =>
    (h.u a b).mul (Fee.const (on_cast (Poly.ddA a b i)))

theorem rate (p : Play) (i) : niceAt (p.rate i) 0 :=
  niceAt_sum (s := Finset.univ) (fun a => niceAt_sum (s := Finset.univ) (fun b =>
    ((h.u a b).nice p).mul (.const (D a (D b (fun y => paintRow i (p.cue y))) p.x))))

theorem adjusted (i) : Fee c 2 (fun p r => p.path i r - r * p.rate i r) := by
  obtain ⟨_,l,e⟩ := recipe h.round i
  refine ((h.light l).add (h.basePart i)).congr fun p =>
    (h.sound p).mono fun r hr => ?_
  dsimp only
  rw [e _ _ hr.toFitAt, p.square_move, Play.path]
  abel

theorem nice (p : Play) (i) : niceAt (p.path i) 0 := by
  simpa only [sub_add_cancel] using
    ((h.adjusted i).nice p).add (niceAt.id.mul (h.rate p i))

theorem variation_fee (i) :
    c.cost 3 (fun p => dot (p.path i) 0 - square i p.s p.cue p.x) := by
  have e (p : Play) :
      dot (fun r => p.path i r - r * p.rate i r) 0 =
        dot (p.path i) 0 - square i p.s p.cue p.x := by
    rw [dot_sub (h.nice p i) (niceAt.id.mul (h.rate p i)), dot_mul niceAt.id (h.rate p i),
      dot_id, zero_mul, one_mul, add_zero, Play.rate, Play.move_zero]
  simp only [← e]
  exact (h.adjusted i).slope

end Supply

def free : Cap where
  cost _ _ := True
  zero := trivial
  add _ _ := trivial
  neg _ := trivial
  mono _ _ := trivial
  mul _ _ := trivial

variable (R : HasRound)
include R

omit [ArcTheory] [ZoomTheory] in
theorem supply : Supply free :=
  ⟨R, fun _ => trivial, fun _ _ => trivial⟩

namespace Play

variable (p : Play)

theorem has : HasDifZ (fun r => (p.move r).wave p.x) 0 1 p.change := by
  have g : HolAt (fun r => (p.move r).wave p.x) 0 :=
    holAt_pi_iff.mpr fun i =>
      niceAtM_zoom.mp (fun a b => (supply R).nice p (i,a,b,()))
  unfold Play.change
  rw [← difZ_line]
  exact g.hasDifZ 1

theorem path_dot (i) : dot (p.path i) 0 = paintRow i p.change :=
  ((p.has R).linear (row i)).difZ

theorem skew : Drum.skew p.change = p.change := by
  have h := (supply R).sound p
  rw [hoodAt_zoom] at h
  exact (((p.has R).linear Drum.skewLinear).congr
    (h.mono fun _ hr => R.wave_skew hr)).difZ.symm.trans (p.has R).difZ

end Play

/-! ### Extracting polynomial coefficients -/

/-- The lower-order coefficients give the correct linearization
on skew paints and don't see the complementary component. -/
def Good (b : Coeff PaintIx) : Prop :=
  ∀ (p : Play) (i),
    b.lower p.s (fun j y => paintRow j (p.v y)) i p.x =
      paintRow i p.change - square i p.s p.cue p.x

theorem lower : ∃ b : Coeff PaintIx, b.Polynomial ∧ Good b := by
  obtain ⟨b,h,f⟩ := Extraction.lower castList.zeroTest
    (fun p j y => paintRow j (p.v y))
    (fun i p => -(dot (p.path i) 0 - square i p.s p.cue p.x))
    (fun c _ v dv i => c.neg ((Supply.mk R v dv).variation_fee i))
  refine ⟨b,h,fun p i => ?_⟩
  rw [← p.path_dot R]
  exact (neg_add_eq_zero.mp (f i p trivial)).symm

variable {L : Systems}

omit R [ZoomTheory] in
theorem Good.linOp (h : Good L.lin) (p : Play) :
    L.linOp p.s p.v p.x =
      principal p.s p.v p.x + (p.change - principal p.s p.cue p.x) := by
  refine paint_ext (fun i => ?_)
  rw [Systems.linOp, paintRow_pack, Coeff.op_eq, h p]
  change square _ _ _ _ + _ =
    paintRow i (principal _ _ _) + (paintRow i p.change - paintRow i (principal _ _ _))
  rw [principal_row _ p.hol, principal_row _ p.hol_cue]
  rfl

theorem Good.skew_op (h : Good L.lin) (p : Play) :
    Drum.skew (L.linOp p.s p.v p.x) = p.change := by
  change Drum.skewLinear _ = _
  rw [h.linOp p, map_add, map_sub]
  simp only [Drum.skewLinear_apply, p.skew R,
    principal_skew _ p.hol, principal_skew _ p.hol_cue,
    Play.cue, Drum.skew_skew]
  abel

omit R [ZoomTheory] in
theorem Good.op_skew (h : Good L.lin) (p : Play) :
    L.linOp p.s p.cue p.x = p.change := by
  let q : Play := { p with v := p.cue, hol := p.hol_cue }
  have e : q.cue = p.cue := funext fun _ => Drum.skew_skew _
  have f : q.change = p.change := by rw [Play.change, e]; rfl
  have g := h.linOp q
  rw [f, e, show q.v = p.cue from rfl, add_sub_cancel] at g
  exact g

end Variation

open Variation

theorem HasRound.systems [Zoom] [ArcTheory] [ZoomTheory] (R : HasRound) :
    ∃ L, Laws L := by
  obtain ⟨b,hb,f⟩ := lower R
  obtain ⟨g,hg,e⟩ := Extraction.subsidiary _ _ R.gauge
  obtain ⟨t,ht,y⟩ := Extraction.subsidiary _ _ R.tone
  let L : Systems := ⟨b,g,t⟩
  have h : Good L.lin := f
  exact ⟨L,
    { lin := hb
      gauge := hg
      tone := ht
      lin_eq {_ _} hs {_} hv := (h.skew_op R ⟨_,_,hs,_,hv⟩).symm
      skew_comm {_ _} hs {_} hv :=
        (h.op_skew ⟨_,_,hs,_,hv⟩).trans (h.skew_op R _).symm
      gauge_eq hd := e _ _ hd
      tone_eq hd := y _ _ hd }⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums
