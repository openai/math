module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnLinear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram.RamStage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLinearity
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# The ramified AP law

Change depth by w = x^d where d = 2N+1 is odd; write r for the
signed square root of the derivative. If u denotes the original
field, take the new field to be T u where T scales ψ₄ by r.
Let S be complementary, ST = r. The new residual will then
be r S times the original residual.

The depth matrix in AP splits as P+wC with P the projection
off ψ₄. All principal matrices only depend on u through P u,
and the lower part F is affine at fixed P u. Thus we can
write the new system with regular coefficients on the nose:

* for a tangential matrix A, take S A S;
* for depth, take P + (x/d) S C S;
* for the lower part, take S applied to
  `F(z) - (1-r) F(P z) - (N/d) C (I-P) z`
  where z is the new field.

The last summand compensates for differentiating T in depth.
The symmetric hyperbolic structure remains intact even at x=0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram

set_option autoImplicit false
noncomputable section

open AP.Extensions SmoothBranching
open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Two complementary projections

Put P = `core`, I-P = `tip`, T = `scale r`, S = `coScale r`. The key facts for ramifying the system:

* Scaling this component does not change the connection or the frame.
* The radial matrix at scri is the orthogonal projection off this component.
* The lower-order part is affine in this component.
-/

section

open ContinuousLinearMap

/-- Projection off ψ₄: also the radial matrix at scri. -/
public def core : State →L[ℝ] State := State.symBlock 1 0 0

public def tip : State →L[ℝ] State := ContinuousLinearMap.id ℝ _ - core

/-- Scale ψ₄. -/
public def scale (r : ℝ) : State →L[ℝ] State := core + r • tip

/-- Scale everything except ψ₄. -/
public def coScale (r : ℝ) : State →L[ℝ] State :=
  r • core + tip

section
variable (r : ℝ) (s : State)

public lemma tip_apply : tip s = s - core s := by rfl

lemma coScale_apply : coScale r s = r • core s + tip s := by rfl

lemma scale_split : scale r s = core s + r • tip s := by rfl

lemma scale_zero : scale 0 = core := by simp [scale]

public lemma core_matrix : core = State.symBlock 1 0 0 := by rfl

public lemma core_conn : (core s).conn = s.conn := by rw [core, State.symBlock_conn, one_smul]

public lemma core_ψ (j : ℕ) : (core s).ψ j = if j < 4 then s.ψ j else 0 := by
  by_cases h : j < 5
  · rw [core, State.symBlock_ψ _ _ _ _ h]; simp
  · simp [State.ψ, h]

lemma scale_conn : (scale r s).conn = s.conn := by
  rw [scale_split, tip_apply]; simp [core_conn]

lemma scale_ψ (j : ℕ) :
    (scale r s).ψ j = (if j < 4 then (1 : ℝ) else r) • s.ψ j := by
  rw [scale_split, tip_apply]; by_cases h : j < 4 <;> simp [core_ψ, h]

public lemma scale_turn (d : ℂ) : scale r (State.turnL d s) = State.turnL d (scale r s) := by
  refine State.ext_ψ
    (by simp only [scale_conn, State.turnL_apply, State.turn_conn]) fun j _ => ?_
  simp only [scale_ψ, State.turnL_apply, State.turn_ψ, mul_smul_comm]

lemma scale_one : scale 1 s = s := by rw [scale_split, one_smul, tip_apply, add_sub_cancel]

lemma scale_scale (t : ℝ) : scale r (scale t s) = scale (r * t) s := by
  refine State.ext_ψ (by simp only [scale_conn]) fun j _ => ?_
  by_cases h : j < 4 <;> simp [scale_ψ, h, mul_smul]

lemma scale_inv (hr : r ≠ 0) : scale r (scale r⁻¹ s) = s := by
  rw [scale_scale, mul_inv_cancel₀ hr, scale_one]

lemma inv_scale (hr : r ≠ 0) : scale r⁻¹ (scale r s) = s := by
  rw [scale_scale, inv_mul_cancel₀ hr, scale_one]

public lemma core_scale : core (scale r s) = core s := by rw [← scale_zero, scale_scale, zero_mul]
lemma core_idem : core (core s) = core s := by simpa only [scale_zero] using core_scale 0 s
lemma core_tip : core (tip s) = 0 := by rw [tip_apply, map_sub, core_idem, sub_self]
public lemma tip_core : tip (core s) = 0 := by rw [tip_apply, core_idem, sub_self]
lemma tip_idem : tip (tip s) = tip s := by rw [tip_apply, core_tip, sub_zero]

lemma tip_scale : tip (scale r s) = r • tip s := by
  rw [scale_split, map_add, tip_core, zero_add, map_smul, tip_idem]

lemma core_add_tip : core s + tip s = s := by rw [tip_apply, add_sub_cancel]

lemma coScale_turn (d : ℂ) : coScale r (State.turnL d s) = State.turnL d (coScale r s) := by
  simp only [coScale_apply, tip_apply, ← scale_zero, scale_turn, map_add, map_smul, map_sub]

lemma coScale_scale : coScale r (scale r s) = r • s := by
  rw [coScale_apply, core_scale, tip_scale, ← smul_add, core_add_tip]

lemma coScale_core : coScale r (core s) = r • core s := by
  rw [coScale_apply, core_idem, tip_core, add_zero]

lemma coScale_tip : coScale r (tip s) = tip s := by
  rw [coScale_apply, core_tip, tip_idem, smul_zero, zero_add]

lemma core_coScale : core (coScale r s) = r • core s := by
  rw [coScale_apply, map_add, map_smul, core_idem, core_tip, add_zero]

lemma scale_coScale : scale r (coScale r s) = r • s := by
  rw [scale_split, core_coScale, coScale_apply, map_add, map_smul, tip_core, smul_zero,
    zero_add, tip_idem, ← smul_add, core_add_tip]

lemma coScale_zero (h : r ≠ 0) (z : coScale r s = 0) : s = 0 := by
  apply (smul_eq_zero.mp ?_).resolve_left h
  rw [← scale_coScale, z, map_zero]

lemma core_sym : PDE.IsSym State.energy core :=
  State.symBlock_sym _ _ _

lemma coScale_sym : PDE.IsSym State.energy (coScale r) := by
  intro x y
  simp only [coScale_apply, tip_apply, map_add, map_smul, map_sub, add_apply, sub_apply,
    smul_apply, core_sym x]

lemma tip_v : State.symBlock 0 r 0 (tip s) = r • tip s := by
  refine State.ext_ψ ?_ (fun j hj => ?_)
  · simp [State.symBlock_conn, tip_apply, core_conn]
  · rw [State.symBlock_ψ _ _ _ _ hj]
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · simp [tip_apply, core_ψ]
    · simp [hj', Complex.real_smul]

public lemma cd_coScale {n : ℕ∞ω} : ContDiff ℝ n coScale :=
  (contDiff_id.smul contDiff_const).add contDiff_const

public lemma cd_scale {n : ℕ∞ω} : ContDiff ℝ n scale :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

end

end

-- Don't need to unfold these in the rest of the file, which saves some defeq time.

attribute [local irreducible] core tip scale coScale

/-! ### Invariants -/

public lemma core_frame (s) : SameFrame (core s) s := core_conn _
public lemma scale_frame (r s) : SameFrame (scale r s) s := scale_conn _ _

/-- Scaling does not change the connection; use linearity in curvature. -/
lemma lower_scale (s : State) (w l r : ℝ) :
    (scale r s).lower w l = r • s.lower w l + (1 - r) • (core s).lower w l := by
  simp only [State.lower_eq, scale_conn, core_conn, ← map_smul, ← map_add]
  congr 1
  rw [scale_split, tip_apply]
  simp only [State.add_psi, State.smul_psi, State.sub_psi, smul_sub, sub_smul, one_smul]
  abel

/-!
## The regular ramified law
-/

section

open ContinuousLinearMap

/-- Ramified law. Parameters are x and lapse. -/
public def law (N : ℕ) : Law (ℝ × ℝ) State where
  dom := {z | z.2.Good (depth N z.1.1) z.1.2}
  A i
    | ((x, l), u) =>
      let w := depth N x
      let S := coScale (weight N x)
      if i = 3 then
        core + (x / denom N) • (S ∘L u.conRad w l ∘L S)
      else
        S ∘L apLaw.A i ((1, w, l), u) ∘L S
  F
    | ((x, l), u) =>
      let w := depth N x
      let r := weight N x
      coScale r
        (u.lower w l - (1 - r) • (core u).lower w l - (N / denom N) • u.conRad w l (tip u))
  H := State.energy

variable (N : ℕ) (x l : ℝ) (u : State)

local notation "w" => depth N x
local notation "r" => weight N x
local notation "T" => scale r
local notation "S" => coScale r

lemma law_dom : (law N).dom = {z | z.2.Good (depth N z.1.1) z.1.2} := by rfl
lemma law_H : (law N).H = State.energy := by rfl

lemma law_normal :
    (law N).A 3 ((x, l), u) = core + (x / denom N) • (S ∘L u.conRad w l ∘L S) := by
  rfl

lemma law_tan {i} (hi : i ≠ (3 : Fin 4)) :
    (law N).A i ((x, l), u) = S ∘L apLaw.A i ((1, w, l), u) ∘L S := by
  exact ite_eq_right hi

lemma law_F :
    (law N).F ((x, l), u) =
      S (u.lower w l - (1 - r) • (core u).lower w l - (N / denom N) • u.conRad w l (tip u)) := by rfl

lemma law_A_scale (i) :
    (law N).A i ((x, l), T u) = (law N).A i ((x, l), u) := by
  rcases eq_or_ne i 3 with rfl | hi
  · rw [law_normal, law_normal, (scale_frame r u).rad]
  · rw [law_tan _ _ _ _ hi, law_tan _ _ _ _ hi, apLaw_A, apLaw_A, (scale_frame r u).symbol]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {A L : E →L[ℝ] E}

lemma sym_sandwich (h : PDE.IsSym B L) (a : PDE.IsSym B A) :
    PDE.IsSym B (L ∘L A ∘L L) := by
  intro v y
  simpa only [comp_apply] using ((h (A (L v)) y).trans
    ((a (L v) (L y)).trans (h v (A (L y)))))

lemma sym_comb (h : PDE.IsSym B L) (a : PDE.IsSym B A) (c : ℝ) :
    PDE.IsSym B (L + c • A) := by
  intro v y
  simp only [add_apply, smul_apply, map_add, map_smul, h v, a v]

end

lemma law_sym (i z) : PDE.IsSym (law N).H ((law N).A i z) := by
  rcases z with ⟨⟨x, l⟩, u⟩
  rw [law_H]
  rcases eq_or_ne i 3 with rfl | hi
  · rw [law_normal]
    exact sym_comb core_sym (sym_sandwich (coScale_sym _) (State.symBlock_sym _ _ _)) _
  · rw [law_tan _ _ _ _ hi, apLaw_A]
    exact sym_sandwich (coScale_sym _) (State.symBlock_sym _ _ _)

/-! ### Intertwining -/

lemma normal_apply (v) :
    (law N).A 3 ((x, l), u) v = core v + (x / denom N) • S (u.conRad w l (S v)) := by
  rw [law_normal]; rfl

lemma ap_normal (v) :
    apLaw.A 3 ((1, w, l), u) v = core v + w • u.conRad w l v := by
  rw [apLaw_A3, ← core_matrix]; rfl

lemma normal_scale (v) :
    r ^ 2 • (law N).A 3 ((x, l), u) (T v) =
      r • S (apLaw.A 3 ((1, w, l), u) v) := by
  rw [normal_apply, ap_normal, core_scale, coScale_scale, map_smul, map_smul,
    map_add, coScale_core, map_smul, smul_add, smul_add, smul_smul r r, ← sq]
  rw [smul_comm (r ^ 2) (x / denom N), smul_smul (x / denom N) (r ^ 2), ← depth_factor, smul_comm r w]

lemma tangent_scale {i} (hi : i ≠ 3) (v) :
    (law N).A i ((x, l), u) (T v) =
      r • S (apLaw.A i ((1, w, l), u) v) := by
  rw [law_tan _ _ _ _ hi, comp_apply, comp_apply, coScale_scale, map_smul, map_smul]

lemma drift :
    (law N).A 3 ((x, l), u) (deriv (weight N) x • tip u) + (law N).F ((x, l), T u) =
      r • S (apLaw.F ((1, w, l), u)) := by
  rw [map_smul, normal_apply, core_tip, zero_add, coScale_tip, smul_smul]
  have h : deriv (weight N) x * (x / denom N) = (N / denom N) * r := by
    rw [← mul_div_assoc, mul_comm _ x, euler_weight, mul_div_right_comm]
  rw [law_F, lower_scale, core_scale, add_sub_cancel_right, tip_scale, (scale_frame r u).rad,
    map_smul, smul_smul, h, ← map_smul, ← map_add, add_sub_cancel, map_smul]
  rfl

lemma graph_apply {P} (L : Law P State) (d z v) :
    L.graph d z v = L.A 3 z v - d • L.A 0 z v := rfl

lemma graph_scale (d : ℝ) (v) :
    r ^ 2 • (law N).graph d ((x, l), u) (T v) =
      r • S (apLaw.graph (r ^ 2 * d) ((1, w, l), u) v) := by
  rw [graph_apply, graph_apply, smul_sub, normal_scale, tangent_scale _ _ _ _ (by decide),
    map_sub, map_smul, smul_sub, smul_smul (r ^ 2), smul_comm r (r ^ 2 * d)]

/-! ### Positivity -/

lemma energy_smul (a : ℝ) (p q) :
    State.energy (a • p) q = a * State.energy p q := by
  rw [map_smul, smul_apply, smul_eq_mul]

lemma bridge_energy (p q) :
    State.energy (r • S p) (T q) = r ^ 2 * State.energy p q := by
  rw [energy_smul, coScale_sym, coScale_scale, map_smul, smul_eq_mul, sq, mul_assoc]

public lemma timely_of_speed {d : ℝ} (hx : x ≠ 0) (g : u.Good w l)
    (s : r ^ 2 * d < u.speed w l) :
    (law N).Timely d ((x, l), u) := by
  unfold Law.Timely
  rw [law_dom, law_H]
  refine ⟨g, fun v hv => ?_⟩
  have hr := weight_ne N hx
  let v₀ := scale r⁻¹ v
  have eq : T v₀ = v := scale_inv _ _ hr
  have h₀ : v₀ ≠ 0 := fun h => hv (by rw [← eq, h, map_zero])
  refine pos_of_mul_pos_right ?_ (sq_nonneg r)
  rw [← eq, ← energy_smul, graph_scale, bridge_energy]
  exact mul_pos (sq_pos_of_ne_zero hr) ((apLaw_timely (e := 1) g s).2 _ h₀)

public lemma boundary_v (hl : 0 < l) (v) :
    0 ≤ (law N).H ((law N).A 0 ((x, l), u) v) v := by
  rw [law_H, law_tan _ _ _ _ (by decide), comp_apply, comp_apply, coScale_sym]
  exact apLaw_A0_nonneg _ _ _ hl _

lemma normal_zero (v) : (law N).A 3 ((0, l), u) v = core v := by
  rw [normal_apply, zero_div, zero_smul, add_zero]

lemma flux_core (v) :
    State.energy (core v) v = State.energy (core v) (core v) :=
  (by rw [← core_sym (core v) v, core_idem])

public lemma boundary_scri (v) :
    0 ≤ (law N).H ((law N).graph 0 ((0, l), u) v) v := by
  rw [law_H, graph_apply, zero_smul, sub_zero, normal_zero, flux_core]
  exact State.isEnergy.nonneg _

lemma tangent_tip (v) :
    (law N).A 0 ((x, l), u) (tip v) = l⁻¹ • tip v := by
  rw [law_tan _ _ _ _ (by decide), apLaw_A0, comp_apply, comp_apply, coScale_tip, tip_v,
    map_smul, coScale_tip]

public lemma timely_zero {d : ℝ} (hd : d < 0) (g : u.Good (depth N 0) l) :
    (law N).Timely d ((0, l), u) := by
  unfold Law.Timely
  rw [law_dom]
  refine ⟨g, fun v hv => ?_⟩
  have h := boundary_v N 0 l u g.1 v
  rw [law_H] at h ⊢
  rw [graph_apply, normal_zero, map_sub, sub_apply, energy_smul, flux_core, sub_pos]
  rcases eq_or_ne (core v) 0 with hc | hc
  · have ht : tip v = v := by rw [tip_apply, hc, sub_zero]
    refine lt_of_lt_of_le (mul_neg_of_neg_of_pos hd ?_) (State.isEnergy.nonneg _)
    rw [← ht, tangent_tip, ht, energy_smul]
    exact mul_pos (inv_pos.mpr g.1) (State.isEnergy.2 v hv)
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hd.le h) (State.isEnergy.2 _ hc)

end

public lemma sound (N : ℕ) : (law N).Sound where
  op := by
    rw [law_dom]
    exact isOpen_iff_mem_nhds.mpr fun _ hz =>
      State.Good.eventually hz continuousAt_snd
        ((depth N).continuous.continuousAt.comp continuousAt_fst.fst) continuousAt_fst.snd
  energy := State.isEnergy
  sym i z _ := law_sym N i z
  cd_A i z hz := by
    apply ContDiffAt.contDiffWithinAt
    have cx : ContDiffAt ℝ ∞ _ z := contDiffAt_fst.fst
    have cw := (cd_depth N).contDiffAt.comp z cx
    have cs := cd_coScale.contDiffAt.comp z ((cd_weight N).contDiffAt.comp z cx)
    simp only [law]
    rcases eq_or_ne i 3 with hi | hi
    · simp only [hi, ↓reduceIte]
      exact contDiffAt_const.add ((cx.div_const _).smul (cs.clm_comp
        ((contDiffAt_snd.ap_conRad cw contDiffAt_fst.snd hz).clm_comp cs)))
    · simp only [hi, ↓reduceIte, apLaw_A]
      exact cs.clm_comp
        ((contDiffAt_snd.ap_symbol cw contDiffAt_fst.snd contDiffAt_const hz).clm_comp cs)
  cd_F z hz := by
    apply ContDiffAt.contDiffWithinAt
    have cx : ContDiffAt ℝ ∞ _ z := contDiffAt_fst.fst
    have cu : ContDiffAt ℝ ∞ _ z := contDiffAt_snd
    have cl : ContDiffAt ℝ ∞ _ z := contDiffAt_fst.snd
    have cw := (cd_depth N).contDiffAt.comp z cx
    have cr := (cd_weight N).contDiffAt.comp z cx
    have hg : (core z.2).Good (depth N z.1.1) z.1.2 := by
      rw [(core_frame _).good]
      exact hz
    exact (cd_coScale.contDiffAt.comp z cr).clm_apply
      (((cu.ap_lower cw cl hz).sub ((contDiffAt_const.sub cr).smul
        ((core.contDiff.contDiffAt.comp z cu).ap_lower cw cl hg))).sub
        ((contDiffAt_const (c := N / denom N)).smul
          ((cu.ap_conRad cw cl hz).clm_apply (tip.contDiff.contDiffAt.comp z cu))))

/-!
## Ramifying fields and equations

Pulling back solutions including at zero depth; unramifying off zero
depth. This uses pointwise identities (no domain geometry).

-/

@[expose] public section

variable (N : ℕ)

def coeff (l : Pt → ℝ) (p : Pt) : ℝ × ℝ :=
  (p.w, l (ram N p))

/-- Ramify a state field. -/
def pull (s : Pt → State) (p : Pt) : State :=
  scale (weight N p.w) (s (ram N p))

/-- Unramify off zero depth. -/
def push (u : Pt → State) (p : Pt) : State :=
  scale (weight N (back N p).w)⁻¹ (u (back N p))

variable {p : Pt} {l : Pt → ℝ} {s u : Pt → State} {n : ℕ∞ω}

private lemma spin_coeff (h : IsInv l) : IsInv (coeff N l) :=
  fun p hp d hd => Prod.ext rfl (h (ram N p) hp d hd)

lemma spin_push (h : IsEquiv u) : IsEquiv (push N u) := by
  intro p hp d hd
  change scale (weight N (back N p).w)⁻¹ (u ((back N p).turn d)) = _
  rw [h (back N p) hp d hd]
  exact scale_turn ..

lemma cd_pull (h : ContDiffAt ℝ n s (ram N p)) :
    ContDiffAt ℝ n (pull N s) p :=
  (cd_scale.contDiffAt.comp _ ((cd_weight N).contDiffAt.comp _ contDiffAt_fst.snd)).clm_apply
    (h.comp _ (cd_ram N).contDiffAt)

lemma cd_push (hw : p.w ≠ 0) (h : ContDiffAt ℝ n u (back N p)) :
    ContDiffAt ℝ n (push N u) p :=
  (cd_scale.contDiffAt.comp _ (((cd_weight N).contDiffAt.comp _ (cd_back N hw).fst.snd).inv
    (weight_ne N (root_ne N hw)))).clm_apply (h.comp _ (cd_back N hw))

lemma push_pull (s) (h : p.w ≠ 0) : push N (pull N s) p = s p := by
  rw [push, pull, ram_back, back_w, inv_scale _ _ (weight_ne N (root_ne N h))]

lemma pull_push (u) (h : p.w ≠ 0) : pull N (push N u) p = u p := by
  rw [pull, push, back_ram, scale_inv _ _ (weight_ne N h)]

lemma mem_law_dom :
    (coeff N l p, u p) ∈ (law N).dom ↔ (u p).Good (ram N p).w (l (ram N p)) := by
  rw [law_dom]; rfl

lemma pull_dom :
    (coeff N l p, pull N s p) ∈ (law N).dom ↔
      (s (ram N p)).Good (ram N p).w (l (ram N p)) := by
  rw [mem_law_dom, pull, (scale_frame _ _).good]

/-! ### Residual identity -/

private lemma pull_deriv (hs : DifferentiableAt ℝ s (ram N p)) {v v' : Pt}
    (hv : v' = ((v.v, weight N p.w ^ 2 * v.w), v.u)) :
    fderiv ℝ (pull N s) p v =
      scale (weight N p.w) (fderiv ℝ s (ram N p) v') +
        (deriv (weight N) p.w * v.w) • tip (s (ram N p)) := by
  have i := HasTan.id p v
  have d : HasTan p v (ram N) v' := by
    rw [hv]
    exact (i.fst.fst.prod (i.fst.snd.chain (hasDerivAt_depth N _))).prod i.snd
  have g := d.comp (.of_diff hs)
  unfold pull
  simp_rw [scale_split]
  rw [add_right_comm, add_assoc]
  exact ((g.clm core).add ((i.fst.snd.chain (hasDerivAt_weight N _)).smul (g.clm tip))).eq

private lemma tangent_derivative (hs : DifferentiableAt ℝ s (ram N p)) (i) (hi : i ≠ (3 : Fin 4)) :
    fderiv ℝ (pull N s) p (leg p i) =
      scale (weight N p.w) (fderiv ℝ s (ram N p) (leg (ram N p) i)) := by
  have hw : (leg p i).w = 0 := by fin_cases i <;> first | rfl | exact (hi rfl).elim
  rw [pull_deriv N hs (v' := leg (ram N p) i)]
  · rw [hw, mul_zero, zero_smul, add_zero]
  · rw [hw, mul_zero, ← hw]; rfl

private lemma normal_derivative (hs : DifferentiableAt ℝ s (ram N p)) :
    fderiv ℝ (pull N s) p (leg p 3) =
      weight N p.w ^ 2 • scale (weight N p.w) (fderiv ℝ s (ram N p) (leg (ram N p) 3)) +
        deriv (weight N) p.w • tip (s (ram N p)) := by
  rw [pull_deriv N hs (v' := weight N p.w ^ 2 • leg (ram N p) 3)]
  · rw [map_smul, map_smul, show (leg p 3).w = 1 from rfl, mul_one]
  · simp [leg, dw, Pt.v, Pt.w, Pt.u]

private lemma combine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {L : E →L[ℝ] E} {a b : Fin 4 → E} {x y : E}
    (tan : ∀ i, i ≠ 3 → a i = r • L (b i))
    (normal : a 3 + x = r • L (b 3 + y)) :
    (∑ i, a i) + x = r • L ((∑ i, b i) + y) := by
  have h := Finset.mem_univ (3 : Fin 4)
  rw [← Finset.sum_erase_add _ a h, ← Finset.sum_erase_add _ b h, add_assoc,
    add_assoc, map_add, smul_add, map_sum, Finset.smul_sum, normal]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun i hi => tan i (Finset.mem_erase.mp hi).1))

lemma pull_resid (hs : DifferentiableAt ℝ s (ram N p)) :
    (law N).resid (coeff N l) (pull N s) p =
      weight N p.w • coScale (weight N p.w) (apRes 1 l s (ram N p)) := by
  unfold apRes Law.resid
  refine combine ?_ ?_
  · intro i hi
    rw [tangent_derivative N hs i hi, coeff, pull, law_A_scale, apParam, ram_w,
      tangent_scale _ _ _ _ hi]
  · rw [normal_derivative N hs, coeff, pull, apParam, ram_w,
      law_A_scale, map_add, map_smul, normal_scale, add_assoc, drift, map_add, smul_add]

lemma resid_congr {P : Type} {L : Law P State} {a}
    (h : s =ᶠ[𝓝 p] u) : L.resid a s p = L.resid a u p := by
  unfold Law.resid
  rw [h.fderiv_eq, h.self_of_nhds]

private lemma push_cd_at (hw : p.w ≠ 0) (h : ContDiffAt ℝ n u p) :
    ContDiffAt ℝ n (push N u) (ram N p) := by
  have nz : (ram N p).w ≠ 0 :=
    fun e => hw ((depth N).injective (e.trans (depth_zero N).symm))
  apply cd_push N nz
  rwa [back_ram]

private lemma push_resid (hw : p.w ≠ 0) (h : ContDiffAt ℝ 1 u p) :
    (law N).resid (coeff N l) u p =
      weight N p.w • coScale (weight N p.w) (apRes 1 l (push N u) (ram N p)) := by
  have g : pull N (push N u) =ᶠ[𝓝 p] u :=
    (continuousAt_fst.snd.eventually_ne hw).mono fun _ hx => pull_push _ _ hx
  exact (resid_congr g).symm.trans (pull_resid N
    ((push_cd_at N hw h).differentiableAt one_ne_zero))

private lemma push_dom (hw : p.w ≠ 0) (h : (coeff N l p, u p) ∈ (law N).dom) :
    (push N u (ram N p)).Good (ram N p).w (l (ram N p)) :=
  (pull_dom _).mp (by rwa [pull_push _ _ hw])

lemma push_reduced (hw : p.w ≠ 0) (h : ContDiffAt ℝ 1 u p)
    (d : (coeff N l p, u p) ∈ (law N).dom)
    (e : (law N).resid (coeff N l) u p = 0) :
    ReducedAt 1 l (push N u) (ram N p) := by
  rw [push_resid N hw h] at e
  have nz := weight_ne N hw
  exact ⟨push_dom N hw d, coScale_zero _ _ nz ((smul_eq_zero.mp e).resolve_left nz)⟩

/-! ### Descent

Residual covariance is needed even for fields not obtained by
pullback. Unramify off zero, then use continuity.
-/

private def Ok (l : Pt → ℝ) (u : Pt → State) (p : Pt) : Prop :=
  ContDiffAt ℝ 1 (coeff N l) p ∧ ContDiffAt ℝ 1 u p ∧ (coeff N l p, u p) ∈ (law N).dom

variable {N}

private lemma Ok.near (h : Ok N l u p) : ∀ᶠ q in 𝓝 p, Ok N l u q :=
  (h.1.eventually (by decide)).and ((h.2.1.eventually (by decide)).and
    ((h.1.prodMk h.2.1).continuousAt.eventually ((sound N).op.mem_nhds h.2.2)))

private lemma Ok.cont (h : Ok N l u p) :
    ContinuousAt ((law N).resid (coeff N l) u) p :=
  ((sound N).cd_resid (m := 0) (h.1.of_le (by decide))
    h.2.1 (by decide) (by decide) h.2.2).continuousAt

private lemma Ok.unram (h : Ok N l u p) (hw : p.w ≠ 0) :
    ContDiffAt ℝ 1 (apParam 1 l) (ram N p) ∧ ContDiffAt ℝ 1 (push N u) (ram N p) ∧
      (apParam 1 l (ram N p), push N u (ram N p)) ∈ apLaw.dom := by
  refine ⟨contDiffAt_const.prodMk (contDiffAt_fst.snd.prodMk ?_),
    push_cd_at N hw h.2.1, push_dom N hw h.2.2⟩
  have nz : (ram N p).w ≠ 0 :=
    fun e => hw ((depth N).injective (e.trans (depth_zero N).symm))
  have c : ContDiffAt ℝ 1 (coeff N l) (back N (ram N p)) := by rw [back_ram]; exact h.1
  simpa only [Function.comp_apply, coeff, ram_back] using (c.comp _ (cd_back N nz)).snd

lemma descends (N : ℕ) (hi : IsInv l)
    (base : apLaw.Descends State.turnL (apParam 1 l)) :
    (law N).Descends State.turnL (coeff N l) where
  inv := spin_coeff N hi
  cov u p d hu hp hd good := by
    have g : Ok N l u p := good p (.inl rfl)
    have g' : Ok N l u (p.turn d) := good _ (.inr rfl)
    let f (w : ℝ) : Pt := ((p.v, w), p.u)
    have tf : Tendsto f (𝓝[≠] p.w) (𝓝 p) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).prodMk_nhds
        tendsto_const_nhds
    have tf' : Tendsto (fun w => (f w).turn d) (𝓝[≠] p.w) (𝓝 (p.turn d)) :=
      ((continuous_fst.tendsto p).comp tf).prodMk_nhds tendsto_const_nhds
    refine tendsto_nhds_unique_of_eventuallyEq (g'.cont.tendsto.comp tf')
      (((State.turnL d).continuous.tendsto _).comp (g.cont.tendsto.comp tf)) ?_
    have nz : ∀ᶠ w in 𝓝[≠] p.w, w ≠ 0 := by
      rcases eq_or_ne p.w 0 with e | e
      · rw [e]; exact self_mem_nhdsWithin
      · exact eventually_ne_nhdsWithin e
    filter_upwards [tf.eventually g.near, tf'.eventually g'.near, nz] with w gw gw' hw
    have key : apRes 1 l (push N u) (ram N ((f w).turn d)) =
        State.turnL d (apRes 1 l (push N u) (ram N (f w))) := by
      refine base.cov _ (ram N (f w)) d (spin_push _ hu) hp hd ?_
      rintro q (rfl | rfl)
      · exact gw.unram hw
      · exact gw'.unram hw
    simp only [Function.comp_apply]
    rw [push_resid (p := f w) N hw gw.2.1,
      push_resid (p := (f w).turn d) N hw gw'.2.1, key, coScale_turn, map_smul]
    rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram
