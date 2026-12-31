module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wall.CenterCells
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing.WaveWBaseActionBlock

/-!
# Flat Einstein jets and completion of the wall solver

Translation from compact variational equations to the flat block formulas.
No bulk gauge-fixing is needed here.

* We expand compact dS via compact Ricci, using the conformal formula
  on dual-number jets (`dS_jet`). For the flat 1+1 dependence we
  verify the cell block formulas, working with trace reversal to
  keep the contraction algebra short (`dS_cells`, `Equation.bridge`).
* The compact dS and divergence operators in this calculation are
  local. For fields given locally by ribbons, ordinary derivatives
  become ribbon derivatives, reducing both equations to our formulas
  (`Equation.dS`, `Plays.divB`).
* `feed` lifts the forcing profile. `deliver` descends the reply,
  cutting it off beyond switching depth (`switch`), proving the wall,
  residual and overlap properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal use in a single solver; keep a uniform environment through
-- calculations using the same set of APIs.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open ZoomCalc
variable [Zoom]

open Matrix Ext Ext.EE WAction
open scoped DualNumber
abbrev Ix := Fin 4
abbrev DJ := Ix → Tn
abbrev DDJ := Ix → DJ

def sign (i : Ix) : K := if i.val = 0 then -1 else 1

lemma eta_apply (i j : Ix) : η i j = if i = j then sign i else 0 := by simp [η, keta, sign, diagonal_apply]

lemma eta_mv (x : V) (i : Ix) : (η *ᵥ x) i = sign i * x i := by simp [mulVec, dotProduct, eta_apply]

lemma tr_sign (H : Tn) : tr H = ∑ i, sign i * H i i := by
  simp [tr, Matrix.trace, Matrix.mul_apply, eta_apply]

lemma pair_eta (H : Tn) : pair η H = tr H := by simp [pair, eta_apply, tr_sign]

lemma halfK : (EE.half : K) = 1/2 := by norm_num [EE.half]

lemma christ_eta (d : DJ) (a i j) :
    christ η d a i j = 1/2 * (sign a * (d i j a + d j i a - d a i j)) := by
  simp [christ, eta_apply, halfK]

def box (d : DDJ) : Tn := ∑ i, sign i • d i i

def ddiv (d : DDJ) : Tn := Matrix.of fun i j => ∑ a, sign a * d i a j a

def traceJet (d : DDJ) : Tn := Matrix.of fun i j => tr (d i j)

def ric (d : DDJ) := ddiv d + (ddiv d)ᵀ - box d - traceJet d

lemma christ_nil (g : Tn) : christ g 0 = 0 := by funext a i j; simp [christ]
lemma nil_christ (d : DJ) : christ 0 d = 0 := by funext a i j; simp [christ]

lemma linChrist_nil (g h : Tn) (d : DJ) : linChrist g 0 h d = christ g d := by
  simp [linChrist, christ_nil]

lemma linDChrist_nil (g h : Tn) (d : DJ) (dd : DDJ) (a) :
    linDChrist g 0 0 h d dd a = christ g (dd a) := by
  simp [linDChrist, linChrist_nil, linInv, raise, nil_christ, christ_nil]

lemma ricci_nil : ricci η 0 0 = 0 := by
  ext i j
  simp [ricci, contract, riemannUp, curl, dChrist, linChrist_nil, christ_nil, wedge]

lemma ric_eq (h : Tn) (d : DJ) (dd : DDJ)
    (hs : ∀ i j, (dd i j).IsSymm) (hc : ∀ i j, dd i j = dd j i) :
    (2:K) • linRicci η 0 0 h d dd = ric dd := by
  ext i j
  simp [linRicci, contract, linRiemannUp, christ_nil, wedge, curl,
    linDChrist_nil, christ_eta, ric, ddiv, box, Matrix.sum_apply, traceJet, tr_sign,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hc a j, hc a i, hc j i, (hs a a).apply, (hs j a).apply i a]
  ring

lemma eta_mul : η * η = 1 := keta_mul_self _
lemma eta_inv : η⁻¹ = η := Matrix.inv_eq_left_inv eta_mul

lemma eta_metric : IsMetric η where
  isSymm := eta_symm
  isUnit_det := Matrix.isUnit_det_of_left_inverse eta_mul

variable {n : KS2}

abbrev basis (z : K) (n : KS2) : Raw.State Ix K :=
  (Raw.weight z (e n) 0 (η,0,0), η, 1)

abbrev WN (z : K) (n : KS2) (h : Tn) (d : DJ) (dd : DDJ) :=
  Raw.weight z (e n) 0 (h,d,dd)

def E (n : KS2) (d : DJ) := hess (christ η d) (e n) 0

lemma norm_duo (h : Tn) :
    duoV (e n) 0 ⬝ᵥ duoM η (linInv η h) *ᵥ duoV (e n) 0 =
      duo 1 (-(e n ⬝ᵥ h *ᵥ e n)) := by
  have i : e n ⬝ᵥ η *ᵥ e n = 1 := by rw [eta_e, ee]
  have j : e n ⬝ᵥ linInv η h *ᵥ e n = -(e n ⬝ᵥ h *ᵥ e n) := by
    rw [linInv, raise, neg_mulVec, ← mulVec_mulVec, eta_e, ← mulVec_mulVec,
      dotProduct_neg, dotProduct_mulVec, vec_mul eta_symm, eta_e]
  rw [← i, ← j]
  simp only [mulVec, dotProduct, duoV_apply, duoM_apply, duo_mul, sum_duo, Pi.zero_apply,
    mul_zero, zero_mul, zero_add, add_zero]

lemma hess_duo (h : Tn) (d : DJ) :
    hess (christ (duoM η (linInv η h)) (fun i => duoM ((0 : DJ) i) (d i)))
      (duoV (e n) 0) (duoM 0 0) = duoM 0 (E n d) := by
  rw [christ_duo, christ_nil, linChrist_nil]
  apply Matrix.ext
  intro i j
  simp only [E, hess, nablaCov, of_apply, duoV_apply, duoM_apply, duo_mul, duo_sub,
    Pi.zero_apply, Matrix.zero_apply, zero_mul, zero_add, sum_duo, Finset.sum_const_zero, sub_self]

lemma symm_duo {h k : Tn} (a : h.IsSymm) (b : k.IsSymm) : (duoM h k).IsSymm := by
  apply Matrix.ext
  intro i j
  rw [transpose_apply, duoM_apply, duoM_apply, a.apply, b.apply]

abbrev DU (d : DJ) (i : Ix) := duoM ((0 : DJ) i) (d i)
abbrev DDU (d : DDJ) (i j : Ix) := duoM ((0 : DDJ) i j) (d i j)

variable {h : Tn} {d : DJ} {dd : DDJ}

lemma dual_metric (s : IsSymmJet h d dd) :
    IsMetricJet (duoM η h) (DU d) (DDU dd) where
  isUnit_det := isUnit_det_duoM eta_metric.isUnit_det h
  isSymm := symm_duo eta_symm s.isSymm
  d_symm i := symm_duo (by simp) (s.d_symm i)
  dd_symm i j := symm_duo (by simp) (s.dd_symm i j)
  comm i j := by simp [DDU, s.comm i j]

lemma three_duo : (3 : K[ε]) = duo 3 0 := by
  rw [show (3:K[ε]) = 2+1 by ring, two_duo, one_duo, duo_add]; norm_num

lemma tangent_basis (z : K) :
    Raw.tangent (basis z n) (WN z n h d dd) =
    (Raw.weight (duo z 0) (duoV (e n) 0) (duoM 0 0) (duoM η h, DU d, DDU dd),
      (duoM η h)⁻¹, duo 1 (Raw.dvol 1 η h)) := by
  rw [inv_duoM eta_metric.isUnit_det, eta_inv]
  exact Prod.ext (Raw.weight_duo _ _ _ _ _).symm rfl

lemma pair_nil (h : Tn) : pair h 0 = 0 := by simp [pair]

lemma N_duo [Theory] (z : K) (s : IsSymmJet h d dd) :
    duoM (Raw.T .ric (basis z n)) (Raw.dT .ric (basis z n) (WN z n h d dd)) =
      duoM 0 (z^2 • linRicci η 0 0 h d dd + (2*z) • E n d +
        (z * tr (E n d) + 3 * (e n ⬝ᵥ h *ᵥ e n)) • η) := by
  rw [← Raw.T_tangent, tangent_basis, ← Raw.N,
    OnRing.N_jet _ _ _ (by simp) (symm_duo (by simp) (by simp)) (dual_metric s),
    inv_duoM eta_metric.isUnit_det, eta_inv]
  simp only [hess_duo, ricci_duo, ricci_nil, norm_duo, pow_two,
    one_duo, two_duo, three_duo, pair_duo, duo_add, duo_mul, duo_sub, duoM_smul,
    duoM_add, pair_nil, pair_eta]
  simp

def ein (h : Tn) := η * h * η - (tr h / 2) • η

lemma tr_ein (h : Tn) : tr (ein h) = -tr h := by
  have a : tr (η * h * η) = tr h := by
    rw [tr, ← mul_assoc, ← mul_assoc, eta_mul, one_mul, trace_mul_comm, ← tr]
  have b : tr η = 4 := by simp [tr]
  rw [ein, tr_sub, a, tr_smul, b]; ring

lemma ein_ein (h : Tn) : ein (ein h) = h := by
  rw [ein, tr_ein, ein, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, eta_mul, one_mul,
    mul_assoc, eta_mul, mul_one, Matrix.mul_smul, eta_mul, Matrix.smul_mul, one_mul]
  module

lemma convert_basis (z : K) (h : Tn) :
    Raw.convertOut .den (basis z n) h = ein ((2:K) • h) := by
  change (2*1 : K) • raise η (rev η η h) = _
  simp only [raise, rev, halfK, pair_eta, ein, mul_sub, sub_mul,
    Matrix.mul_smul, eta_mul, Matrix.smul_mul, one_mul, tr_smul]
  module

def L (z : K) (n : KS2) (h : Tn) (d : DJ) (dd : DDJ) :=
  let b := (2:K) • E n d
  z^2 • ric dd + (2*z) • b + (z * tr b + 6 * (e n ⬝ᵥ h *ᵥ e n)) • η

lemma duo_inj {a b c d : Tn} (h : duoM a b = duoM c d) : a = c ∧ b = d :=
  ⟨congrArg (Matrix.map · TrivSqZeroExt.fst) h, congrArg (Matrix.map · TrivSqZeroExt.snd) h⟩

lemma dS_jet [Theory] (z : K) (s : IsSymmJet h d dd) :
    Raw.dT .den (basis z n) (WN z n h d dd) = ein (L z n h d dd) := by
  have sound : Raw.Sound (basis z n) := ⟨eta_metric, eta_inv.symm⟩
  obtain ⟨vac,f⟩ := duo_inj (N_duo (n:=n) z s)
  have sym : (WN z n h d dd).1.IsSymm := s.isSymm
  rw [sound.convert_dT (by simp) _ sym vac, convert_basis, Raw.dN, f]
  apply congrArg
  simp only [L, ← ric_eq h d dd s.dd_symm s.comm, tr_smul]
  module

def d1 (n : KS2) (t z : Tn) (i : Ix) := u i • t + e n i • z
def d2 (n : KS2) (t c z : Tn) (i j : Ix) :=
  u i • d1 n t c j + e n i • d1 n c z j

variable {t c z : Tn}

lemma E_apply (i j) :
    ((2:K) • E n d) i j =
      (∑ a, e n a * d a i j) - (d i *ᵥ e n) j - (d j *ᵥ e n) i := by
  simp only [E, hess, nablaCov, Matrix.smul_apply, of_apply, christ_eta, smul_eq_mul,
    Matrix.zero_apply, zero_sub, mulVec, dotProduct, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : sign a * e n a = e n a := by rw [← eta_mv, eta_e]
  linear_combination (-(d i j a + d j i a - d a i j)) * h

lemma d1_dot (v : V) (i j) :
    ∑ a, v a * d1 n t z a i j = (v ⬝ᵥ u) * t i j + (v ⬝ᵥ e n) * z i j := by
  simp only [dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib, d1,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_; ring

lemma E_plane :
    (2:K) • E n (d1 n t z) = z - sy u (t *ᵥ e n) - sy (e n) (z *ᵥ e n) := by
  ext i j
  rw [E_apply, d1_dot, eu, ee]
  simp [d1, add_mulVec, smul_mulVec, sy, vecMulVec_apply]
  ring

lemma box_plane : box (d2 n t c z) = -t + z := by
  ext i j
  simp only [box, d2, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, mul_add, ← mul_assoc, ← eta_mv, Finset.sum_add_distrib,
    d1_dot, eta_u, eta_e, neg_dotProduct, uu, ue, eu, ee, Matrix.neg_apply]
  ring

lemma trace_plane : traceJet (d2 n t c z) =
    tr t • sq u + tr c • sy u (e n) + tr z • sq (e n) := by
  ext i j
  simp [traceJet, d2, d1, tr_add, tr_smul, sq, sy, vecMulVec_apply]; ring

lemma ddiv_plane : ddiv (d2 n t c z) =
    vecMulVec u (c *ᵥ e n) - vecMulVec u (t *ᵥ u) +
    vecMulVec (e n) (z *ᵥ e n) - vecMulVec (e n) (c *ᵥ u) := by
  ext i j
  simp only [ddiv, of_apply, d2, d1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have x : sign a * e n a = e n a := by rw [← eta_mv, eta_e]
  have y : sign a * u a = -u a := by rw [← eta_mv, eta_u]; rfl
  linear_combination (u i * c j a + e n i * z j a) * x + (u i * t j a + e n i * c j a) * y

lemma ric_plane : ric (d2 n t c z) =
    sy u (c *ᵥ e n) - sy u (t *ᵥ u) + sy (e n) (z *ᵥ e n) - sy (e n) (c *ᵥ u) +
    t - z - (tr t • sq u + tr c • sy u (e n) + tr z • sq (e n)) := by
  rw [ric, ddiv_plane, box_plane, trace_plane]
  simp only [transpose_sub, transpose_add, transpose_vecMulVec, sy]; abel

lemma d2_comm (i j) : d2 n t c z i j = d2 n t c z j i := by unfold d2 d1; module

lemma d1_symm (h : t.IsSymm) (k : z.IsSymm) (i) : (d1 n t z i).IsSymm :=
  (h.smul _).add (k.smul _)

lemma d2_symm (h : t.IsSymm) (g : c.IsSymm) (k : z.IsSymm) (i j) : (d2 n t c z i j).IsSymm :=
  ((d1_symm h g j).smul _).add ((d1_symm g k j).smul _)

/-!
Now compare the Ricci and compact density jets, in cell coordinates.
We verify the easier direction, computing the covariant Ricci cells
from h, and checking the density cells convert back into those.
-/

section

def cE (t z : Cells) :=
  cells (z.1.1.1 - 2*t.1.1.2) (-t.1.2.1) (-z.1.2.1)
    (z.1.2.2 + 2*t.1.1.2 - 2*z.1.2.1)
    (z.2.1.1 - t.2.1.2) 0 z.2.2

variable {a b : Cells}

lemma E_cells (ht : Shape n a) (hz : Shape n b) :
    (2:K) • E n (d1 n (build n a) (build n b)) = build n (cE a b) := by
  rw [E_plane, ht.col_e, hz.col_e, sy_u_build, sy_e_build, ← map_sub, ← map_sub]
  apply congrArg
  simp [Prod.ext_iff, cells, cE]
  ring

lemma tr_E_cells (ht : Shape n a) (hz : Shape n b) :
    tr ((2:K) • E n (d1 n (build n a) (build n b))) = (cE a b).1.2.2 := by
  rw [E_plane, tr_sub, tr_sub, hz.trace, tr_sy, tr_sy, eta_u, eta_e, dotProduct_neg,
    ht.col_e, hz.col_e, flat_ut _ _ ht.snd, flat_ez _ _ hz.snd]
  simp only [cE, cells]; ring

def cR (t c z : Cells) :=
  cells
    (2*c.1.1.2 - t.1.1.1 - z.1.1.1 - t.1.2.2)
    (c.1.2.1 - c.1.1.1 - c.1.2.2)
    (z.1.2.1 - 2*c.1.1.2 + t.1.2.1 - z.1.2.2)
    (2 * (t.1.1.1 + z.1.2.1 - 2*c.1.1.2 + t.1.2.2 - z.1.2.2))
    (c.2.1.2 - z.2.1.1)
    (t.2.1.2 - c.2.1.1)
    (t.2.2 - z.2.2)

lemma ric_cells {i : Cells} (ht : Shape n a) (hc : Shape n i) (hz : Shape n b) :
    ric (d2 n (build n a) (build n i) (build n b)) = build n (cR a i b) := by
  rw [ric_plane, hc.col_e, ht.col_u, hz.col_e, hc.col_u, ht.trace, hc.trace, hz.trace]
  simp only [sy_u_build, sy_e_build, sq_u_build n, sy_ue_build, sq_e_build, ← map_add,
    ← map_sub, ← map_smul]
  apply congrArg
  simp [Prod.ext_iff, cells, cR]
  repeat' apply And.intro
  all_goals ring
def cη : Cells := cells (-1) 0 1 4 0 0 0

def cL (r : K) (h t z tt tz zz : Cells) :=
  r^2 • cR tt tz zz + (2*r) • cE t z + (r * (cE t z).1.2.2 + 6*h.1.2.1) • cη

def revCells (b : Cells) :=
  cells b.1.1.1 (-b.1.1.2) b.1.2.1 b.1.2.2 (-b.2.1.1) b.2.1.2 b.2.2 - (b.1.2.2/2) • cη

lemma dS_cells [Theory] {r : K} {h t z tt tz zz a : Cells}
    (hh : Shape n h) (ht : Shape n t) (hz : Shape n z)
    (htt : Shape n tt) (htz : Shape n tz) (hzz : Shape n zz) (ha : Shape n a)
    (q : cL r h t z tt tz zz = revCells a) :
    Raw.dT .den (basis r n)
      (WN r n (build n h) (d1 n (build n t) (build n z))
        (d2 n (build n tt) (build n tz) (build n zz))) = build n a := by
  rw [dS_jet, ← ein_ein (build n a)]
  · apply congrArg
    simp only [L]
    rw [ric_cells htt htz hzz, tr_E_cells ht hz, E_cells ht hz, dotProduct_comm,
      hh.col_e, flat_ez _ _ hh.snd, ein, ha.eta, ha.trace, eta_build n]
    simp only [← map_add, ← map_sub, ← map_smul]
    exact congrArg (build n) q
  · exact ⟨hh.symm,d1_symm ht.symm hz.symm, d2_symm htt.symm htz.symm hzz.symm,d2_comm⟩

end
end

section
namespace Ribbon
open ZoomCalc

variable [Zoom]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [TimeTheory] [ElemTheory]
variable {N : Net} {h a : Ribbon N Cells}

lemma Equation.bridge (q : Equation h a) (t z n) :
    cL z (h t z n) (dt h t z n) (dz h t z n) (dt (dt h) t z n)
      (dt (dz h) t z n) (dz (dz h) t z n) = revCells (a t z n) := by
  obtain ⟨s,g,p,l,v,x,y,rfl,rfl⟩ := q
  simp only [dt_kit, dz_kit, map_add, map_sub, run_kit,
    aTT, aTZ, aZZ, traceEq, aTA, aZA, aShear, run_Z, run_add, run_sub,
    run_neg, run_smul]
  simp only [cL, cR, cE, revCells, cη, cells, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_zero, add_zero, sub_zero]
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · ring
  · ring
  · ring
  · ring
  · module
  · module
  · module

end Ribbon
end

section

open ZoomCalc Matrix Ext Ext.EE
variable [Zoom] [ArcTheory]

abbrev ax (i : Ix) : V := Pi.single i 1

def ent (i j : Ix) : Tn →ₗ[K] K where
  toFun H := H i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Filter

lemma dm_local {F G : V → Tn} {x : V} (h : HolAt G x) (g : F =ᶠ[nhdsZ x] G)
    (i : Ix) : Spot.dm F x i = difZ G x (ax i) := by
  ext j k
  change difZ (fun y => ent j k (F y)) x (ax i) = ent j k (difZ G x (ax i))
  rw [← h.difZ_linear]
  exact difZ_congr (g.fun_comp _) _

lemma dm_const (B : Tn) (x : V) : Spot.dm (fun _ => B) x = 0 := by
  funext i
  rw [dm_local (.const B) .rfl, difZ_const]; rfl

lemma ddm_const (B : Tn) (x : V) : Spot.ddm (fun _ => B) x = 0 := by
  funext i j
  simp [Spot.ddm, dm_const]

def depth (n : KS2) : V →ₗ[K] K where
  toFun x := x ⬝ᵥ e n
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

variable {n : KS2} {x : V}

lemma hol_depth : HolAt (depth n) x := HolAt.id.linear _

lemma dif_depth (i : Ix) : difZ (depth n) x (ax i) = e n i := by
  rw [HolAt.id.difZ_linear (depth n), difZ_id]
  change ax i ⬝ᵥ e n = _
  simp [ax]

lemma dz_depth : WAction.dz K (depth n) x = e n := by
  funext i
  exact dif_depth i

lemma ddz_depth : WAction.ddz K (depth n) x = 0 := by
  ext i j
  simp only [WAction.ddz, dz_depth, of_apply]
  exact difZ_const _ _ _

def timeL : V →ₗ[K] K := dotProductBilin K K u

lemma timeL_eq : timeL x = x 0 := (dotProduct_comm _ _).trans (dot_u _)

def planeL (n : KS2) (x : V) := (x 0, depth n x)

lemma dif_plane (i : Ix) : difZ (planeL n) x (ax i) = (u i, e n i) := by
  unfold planeL
  simp only [← timeL_eq]
  rw [(HolAt.id.linear timeL).difZ_pair hol_depth, HolAt.id.difZ_linear, difZ_id, dif_depth]
  simp [timeL, ax]

lemma hol_plane : HolAt (planeL n) x := by
  unfold planeL
  simp only [← timeL_eq]
  exact (HolAt.id.linear timeL).pair hol_depth

lemma depth_near : ∀ᶠ y in nhdsZ x, depth n y ∈ kBall 0 (depth n x) := by
  rw [Filter.eventually_iff, mem_nhdsZ_iff]
  refine ⟨1, fun y h => ?_⟩
  change High 0 (depth n y - depth n x)
  rw [← map_sub]
  exact (h.kdot price_e).high (by norm_num)

namespace Ribbon

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [TimeTheory] [ElemTheory]
variable {N : Net} {H : Ribbon N Cells} {F : V → Tn}

/-- Agreement with a cell body locally at x. -/
def Plays (F : V → Tn) (n : KS2) (H : Ribbon N Cells) (x : V) : Prop :=
  ∀ᶠ y in nhdsZ x, depth n y ∈ half ∧ F y = body H (y 0) (depth n y) n

lemma Plays.here (h : Plays F n H x) :
    depth n x ∈ half ∧ F x = body H (x 0) (depth n x) n := by
  unfold Plays at h
  have t := mem_of_mem_nhdsZ h
  exact t

def hit (H : Ribbon N Cells) (n : KS2) (i : Ix) :=
  u i • dt H + e n i • dz H

lemma Plays.dm_hit (h : Plays F n H x) (i : Ix) :
    Spot.dm F x i = body (hit H n i) (x 0) (depth n x) n := by
  have s : HolAt (fun p : K × K => H p.1 p.2 n) (planeL n x) := H.joint _ _ h.here.1
  rw [dm_local ((s.comp hol_plane).linear (build n)) (h.mono (fun _ hy => hy.2)),
    (s.comp hol_plane).difZ_linear, s.difZ_comp hol_plane, dif_plane, planeL,
    H.dif_pair _ _ h.here.1]
  rfl

lemma Plays.hit (h : Plays F n H x) (i : Ix) :
    Plays (fun y => Spot.dm F y i) n (hit H n i) x :=
  (eventually_eventually_nhdsZ h).mono fun y (hy : Plays F n H y) => ⟨hy.here.1, hy.dm_hit i⟩

lemma Plays.dm (h : Plays F n H x) : Spot.dm F x = d1 n
    (body (dt H) (x 0) (depth n x) n)
    (body (dz H) (x 0) (depth n x) n) := by
  funext i
  rw [h.dm_hit, Ribbon.hit, body, run_add, run_smul, run_smul, map_add, map_smul, map_smul]
  rfl

lemma Plays.ddm (h : Plays F n H x) : Spot.ddm F x = d2 n
    (body (dt (dt H)) (x 0) (depth n x) n)
    (body (dt (dz H)) (x 0) (depth n x) n)
    (body (dz (dz H)) (x 0) (depth n x) n) := by
  funext i j
  rw [Spot.ddm, (h.hit j).dm_hit i]
  simp only [Ribbon.hit, body, map_add, map_smul, dz_dt, run_add, run_smul, d2, d1]

lemma data_basis :
    WAction.data (depth n) 1 (fun _ => η) x = basis (depth n x) n := by
  rw [WAction.data, WAction.wjet, WAction.jet, dm_const, ddm_const, eta_inv,
    dz_depth, ddz_depth]
  rfl

lemma Equation.dS [Theory] {A : Ribbon N Cells} (q : Equation H A) (h : Plays F n H x) :
    WAction.dS (depth n) 1 (fun _ => η) F x = body A (x 0) (depth n x) n := by
  rw [WAction.dS, WAction.dT, data_basis, WAction.wjet, WAction.jet,
    h.dm, h.ddm, h.here.2, dz_depth, ddz_depth]
  exact dS_cells (shape ..) (shape ..) (shape ..) (shape ..) (shape ..) (shape ..)
    (shape ..) (q.bridge _ _ _)

lemma divDen_nil {h t z : Tn} (ht : t.IsSymm) (hz : z.IsSymm) :
    divDen 0 h (d1 n t z) = t *ᵥ u + z *ᵥ e n := by
  rw [← vec_mul ht, ← vec_mul hz]
  ext i
  simp [divDen, d1, vecMul, dotProduct, Finset.sum_add_distrib]

lemma Plays.divB (h : Plays F n H x) :
    WAction.divB (depth n) (fun _ => η) F x = div H (x 0) (depth n x) n := by
  rw [WAction.divB, Spot.divDen, Spot.christ, dm_const, christ_nil, h.dm, h.here.2, dz_depth,
    eta_inv, eta_e, pair_eta, divDen_nil]
  · rfl
  · exact (shape ..).symm
  · exact (shape ..).symm

end Ribbon
end

section

open ZoomCalc Wave Ext Matrix Ribbon

variable [Request] [Design] [Block]

structure Scene where
  p : ℝ
  T : BandSpec
  pn : 0 ≤ p
  ok : T.OK
  lo : T.lower = true

set_option exponentiation.threshold 4096 in
lemma slotNat (a : ℚ) (ha : Slot.Valid a) : 100 ≤ s a :=
  (show 100 ≤ 2^7 from by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 4096)).trans
      ((Slot.base_step _).le.trans (s_start ha)))

lemma slot (a : ℚ) (ha : Slot.Valid a := by decide) : 100 ≤ (s a : ℝ) := by
  exact_mod_cast slotNat a ha

lemma gap (a b : ℚ) (ha : Slot.Valid a := by decide) (hb : Slot.Valid b := by decide)
    (h : a < b := by decide) : 10 * (s a : ℝ) ≤ (s b : ℝ) := by
  have k := slotNat a ha
  have i : 10 * s a ≤ (s a)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast i.trans ((Nat.pow_le_pow_right (by omega) (show 2 ≤ s a + 2^4096 by
    exact le_trans (by omega : 2 ≤ s a) (Nat.le_add_right ..))).trans
    ((Slot.pow_step _).le.trans (s_step ha hb h)))

lemma Scene.room (S : Scene) : 21 ≤ S.T.β := by
  linarith [S.ok.buffer.1, slot 445]

def Scene.net (S : Scene) : Net where
  p := S.p
  β := S.T.β
  l := S.T.l - S.T.r
  h := S.T.h - S.T.r
  pnn := S.pn
  room := S.room
  lo := by linarith [S.ok.narrow]
  hi := sub_nonpos.mpr S.ok.freq

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [TimeTheory] [ElemTheory]
variable {S : Scene} {v : ℝ}

lemma sound_in {B : Tail} (h : Ringing S.p S.T v B) :
    ∃ b : Ribbon S.net Tn, Tone v b ∧ ∀ t n, b t 0 n = shore (B t n) := by
  have r : Regular S.net (fun t _ n => shoreL (B t n)) := by
    refine ⟨?_, fun _ _ _ _ => .const _, fun _ _ _ _ => (h.angle _ _).linear _, ?_,
      fun _ _ _ _ => proj_tn.mpr (shore_tt (h.symm ..) (h.normal ..) (h.trace ..)), ?_, ?_⟩
    · exact (h.lifts.comp (.pair LiftsOn.id.fst LiftsOn.id.snd.snd)
        (fun _ _ => trivial)).linear shoreL
    · intro n _ _
      have g := (h.band n).band
      rw [S.lo] at g
      exact g.linear _
    · intro t n _ _
      rw [h.even]; rfl
    · intro n _ _ q hq _ t ht
      have hz : B t n = 0 := by
        by_contra s
        exact ht (((h.band n).support t s).mono (neg_le_neg hq.le))
      rw [hz, map_zero]
  refine ⟨pack _ r, ⟨flat_of (fun z hz t n => ?_), ?_⟩, fun t n => run_pack _ _ _ _ zero_half⟩
  · rw [run_pack _ _ _ _ hz, run_pack _ _ _ _ zero_half]
  · intro r t z n l
    rw [run_pack _ _ _ _ l.1]
    exact price_shore (h.price _ _)

lemma sound_out {j : Ribbon S.net Tn} (h : Pays 0 v j) :
    Ringing S.p S.T v (fun t n => land (j t 0 n)) where
  even t n := by rw [j.flip]; rfl
  symm _ _ := (j.tt ..).land_symm
  normal _ _ := (j.tt ..).land_norm
  trace _ _ := (j.tt ..).land_trace
  angle _ _ := (j.good.angle _ _ zero_half).linear _
  lifts := (j.good.lift.comp (.pair LiftsOn.id.fst (.pair (.const 0) LiftsOn.id.snd))
    (fun _ _ => ⟨trivial,zero_half,trivial⟩)).linear _
  band n := by
    constructor
    · rw [S.lo]
      exact (j.good.band _ zero_half).linear _
    · intro t ht
      apply Prices.close
      intro q k
      by_contra a
      have e : ¬ Price (- -q) t := by simpa using a
      exact ht (by rw [j.sw n (show S.T.β < -q by linarith) .zero e, map_zero])
  price _ _ := price_land (h _ _ _ (.small zero_half .zero))

lemma slab_depth (n : KS2) : Slab.depth n = depth n :=
  funext fun x => (dot_e n x).symm

lemma point_depth (t z : K) (n) : depth n (Slab.point t z n) = z := by
  simp [← slab_depth, Slab.point, Slab.depth, n.property]

lemma point_time (t z : K) (n) : Slab.point t z n 0 = t := rfl

lemma plays_point {F : Slab.Field} {t z : K} {n} {f : Ribbon S.net Cells}
    (hz : z ∈ half) (h : ∀ y ∈ kBall 0 z, ∀ t, F t y n = body f t y n) :
    Plays (Slab.restrict n F) n f (Slab.point t z n) := by
  have a := depth_near (n:=n) (x:=Slab.point t z n)
  rw [point_depth] at a
  exact a.mono fun y k => ⟨in_half hz k, by rw [Slab.restrict, slab_depth]; exact h _ k _⟩

lemma peel {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceSMul K A] {k : K} {r}
    (h : ExactPrice r k) {x : A} (g : Price v (k • x)) : Price (v-r) x := by
  have a := h.inv.price.smul g
  rwa [inv_smul_smul₀ h.ne_zero, neg_add_eq_sub] at a

lemma feed {F : Slab.Field} (h : Slab.Need S.p S.T v F) :
    ∃ f : Ribbon S.net Cells, Source v f ∧ Small (v + s 444) f ∧
      ∀ t z n, z ∈ half → F t z n = body f t z n := by
  have r : Regular S.net (fun t z n => split n (F t z n)) := by
    refine ⟨lifts_split LiftsOn.id.snd.snd h.lifts,
      fun _ _ _ k => (h.depth _ _ _ k).linear _, fun _ _ _ k => hol_split .id (h.angle _ _ _ k),
      ?_, fun _ _ _ k => proj_cells.mpr (shape_split (h.symm _ _ _ k)), ?_, ?_⟩
    · intro n z k
      have a := (h.band _ n k).band
      rw [S.lo] at a
      exact a.linear _
    · intro t n z k
      rw [h.even _ _ _ k]
      exact split_neg n (h.symm _ _ _ k)
    · intro n z k q hq _ t ht
      have a : F t z n = 0 := by
        by_contra e
        exact ht (((h.band _ _ k).support t e).mono (neg_le_neg hq.le))
      rw [a, map_zero]
  let f := pack _ r
  have e : ∀ t z n, z ∈ half → F t z n = body f t z n := by
    intro t z n k
    rw [body, show f t z n = split n (F t z n) from run_pack _ _ _ _ k, build_split]
  refine ⟨f, ?_, ?_, e⟩
  · intro p hp w hw t z n l
    unfold f
    rw [run_pack _ _ _ _ l.1]
    apply price_split
    rcases hw with rfl|far
    · exact peel (by simpa using l.2.pow 2) (h.price _ _ _ l.1)
    · by_cases a : F t z n = 0
      · rw [a]; exact .zero
      exact ((far_lt l far).2 (h.support _ _ _ l.1 a)).elim
  · intro t z n p l
    have u : Plays (Slab.restrict n F) n f (Slab.point t z n) :=
      plays_point l.1 (fun _ k _ => e _ _ _ (in_half l.1 k))
    have g := h.small t z n l.1
    rw [Slab.defect, slab_depth, u.divB, point_depth, point_time] at g
    exact peel l.2 g

lemma sheet {β : ℝ} (hb : S.T.β < β) (h : Ribbon S.net Cells)
    (off : ∀ t z n, z ∈ half → ¬ Price (-β) z → h t z n = 0) :
    Slab.Sheet S.p { S.T with β := β } h.body where
  lifts := lifts_build LiftsOn.id.snd.snd h.good.lift
  symm _ _ _ _ := (h.shape ..).symm
  even t z n _ := by
    rw [body, h.flip, (h.shape ..).build_flip]; rfl
  depth _ _ _ k := (h.good.depth _ _ k).linear _
  angle _ _ _ k := hol_build .id (h.good.angle _ _ k)
  support _ _ _ k g := by
    by_contra e
    exact g (by rw [body, off _ _ _ k e, map_zero])
  band z n k := by
    constructor
    · change TimeBand S.T.lower _ _ _
      rw [S.lo]
      exact (h.good.band _ k).linear _
    · intro t g
      by_contra e
      apply g
      have zz : h t z n = 0 := by
        by_cases p : Price (-β) z
        · exact h.sw n hb p e
        · exact off _ _ _ k p
      rw [body, zz, map_zero]

lemma gap441 : (s 441 : ℝ) + 70 + (s 443 : ℝ) ≤ S.T.β := by
  linarith [gap 441 445, gap 443 445, slot 445, S.ok.buffer.1]

lemma switch {β d : ℝ} (hd : S.T.β < d) (hd' : d < β) (hb : β ≤ s 446)
    (h : Ribbon S.net Cells)
    (price : ∀ r, r ≤ 0 → Pays r (v - s 441 + r - 70) h) :
    ∃ H, Slab.Sheet S.p { S.T with β := β } H ∧
      (∀ t z n, z ∈ half → Price (v - s 447) (H t z n)) ∧
      (∀ t z n, Price (-d) z → H t z n = h.body t z n) := by
  have hp : 0 ≤ β := by linarith [S.room]
  have c := ExactPrice.mon β
  let g := cutoff _ (c.price.mono hp) h
  have off (t z n) (k : z ∈ half) (q : ¬ Price (-β) z) : g t z n = 0 := by
    have zp := k.resolve_right fun m => q (m.price.mono (by linarith))
    have a : 4 ≤ mon β * z := by
      by_contra! b
      have y : Price 0 (mon β • z) := (Price.ofNat 4).of_le
        (mul_nonneg (mon_pos _).le zp) b.le
      exact q (by simpa using peel c y)
    unfold g
    rw [run_cutoff, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr a), zero_smul]
  refine ⟨g.body, sheet (hd.trans hd') _ off, ?_, ?_⟩
  · intro t z n k
    apply price_build
    by_cases q : Price (-β) z
    · obtain ⟨r,l⟩ := layers k
      have a := l.2.price_iff.mp ((Price.one.mono (by linarith)).add q)
      unfold g
      rw [run_cutoff]
      exact ((Price.smoothTransition _).smul (price _ l.nonpos _ _ _ l)).mono (by
        linarith [gap 441 447, gap 446 447, slot 447])
    · rw [off _ _ _ k q]
      exact .zero
  · intro t z n q
    have a : High 0 (mon β * z) := (c.price.mul q).high (by linarith)
    have b := a.abs_lt ExactPrice.one.low
    rw [abs_one, abs_lt] at b
    unfold g body
    rw [run_cutoff, K.smoothTransition.one_of_one_le (by linarith), one_smul]

lemma core_price {d : ℝ} {z : K} (l : 0 ≤ z) (h : z ≤ 2 * mon (-d)) : Price (-d) z :=
  ((exact_two.mul (ExactPrice.mon _)).price.mono (by simp)).of_le l h

variable [EE.Theory]

lemma deliver {β d : ℝ} (hd : S.T.β < d) (hd' : d < β) (hb : β ≤ s 446)
    {F : Slab.Field} {f : Ribbon S.net Cells} (ef : ∀ t z n, z ∈ half → F t z n = body f t z n)
    {B J : Tail} {b j : Ribbon S.net Tn}
    (eb : ∀ t n, b t 0 n = shoreL (B t n)) (ej : ∀ t n, j t 0 n = shoreL (J t n))
    {h} (q : Reply (v + s 444) (v - s 441) f b j h) :
    ∃ H, Slab.Answer S.p { S.T with β := β } v (mon (-d)) F B J H := by
  obtain ⟨H,sheet,price,e⟩ := switch hd hd' hb h q.bulk
  have p : -d ≤ 0 := by linarith [S.room]
  have c (t n i) : coeffZ (fun z => H t z n) i = coeffZ (fun z => body h t z n) i := by
    apply coeffZ_congr
    refine mem_nhdsZ_iff.mpr ⟨-d, fun z kz => e t z n (by simpa using kz)⟩
  refine ⟨H,sheet,price,?_,?_,?_,?_,?_⟩
  · intro t z n k
    have dn : ktx 0 n.val = -Wall.e n := by simp [Wall.e, ← ktx_neg]
    rw [e _ _ _ (k.price.mono p), dn, Matrix.mulVec_neg, q.radial _ _ _ k, neg_zero]
  · intro t n i hi
    rw [c]
    unfold body
    rw [(h.arc t n).coeffZ_linear, q.van.coeff _ _ _ hi, map_zero]
  · intro t n
    rw [c]
    have a : Arc (fun z => body h t z n) := (h.arc t n).linear _
    change trL _ = 0
    rw [← a.coeffZ_linear]
    exact q.trace t n
  · rintro t z n ⟨zp,zu⟩
    obtain ⟨a,L,r,ea,m⟩ := q.law
    have k : z ∈ half := .inl zp.le
    have play : Plays (Slab.restrict n H) n h (Slab.point t z n) := by
      refine plays_point k (fun y ky t => e t y n ?_)
      change High 0 (y-z) at ky
      simpa using (ky.price.mono p).add (core_price zp.le zu)
    rw [Slab.density, slab_depth, L.dS play, point_depth, point_time, ef _ _ _ k,
      body, body, ea, run_z4, run_add, map_smul, map_add, inv_smul_smul₀ (pow_ne_zero _ zp.ne'),
      add_sub_cancel_left]
    obtain ⟨u,l⟩ := layers k
    exact ((l.2.pow 2).price.smul (price_build (m _ l.nonpos _ _ _ l))).mono (by
      push_cast
      linarith [gap 443 444, slot 444])
  · rintro t z n ⟨zl,zu⟩
    have far : Far S.net z := (far_mon _ (neg_lt_neg hd)).mono zl
    have a := q.tail t z n far
    rw [eb, eb, ej, ← map_add, ← map_add] at a
    obtain ⟨r,l⟩ := layers far.mem
    have u : r < -S.T.β := far.lt l
    have ez := l.exact (by linarith [S.room])
    rw [e _ _ _ (core_price far.1 zu)]
    have g := ez.inv.price.smul a
    rw [smul_sub, inv_smul_smul₀ ez.ne_zero] at g
    exact g.mono (by linarith [gap441 (S:=S)])

theorem wallTheory : WallTheory where
  solve {p T v F} hp ok lo h := by
    let S : Scene := ⟨p,T,by linarith [hp.1],ok,lo⟩
    obtain ⟨f,hf,df,ef⟩ := feed (S:=S) h
    obtain ⟨j,tj,r⟩ := reply hf df
    have cost : Pays 0 (v - s 438) j := (tj.2 0).mono (by linarith [slot 438])
    refine ⟨_,sound_out cost,?_⟩
    intro B hB d β hd hd' hb
    obtain ⟨b,tb,eb⟩ := sound_in (S:=S) hB
    obtain ⟨a,q⟩ := r (v - s 441) (by linarith [slot 441]) b tb
    exact deliver hd hd' hb ef eb (fun _ _ => (j.tt ..).shore_land.symm) q

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Pulse.Wall.wallTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wall
