module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.RibbonSeparationPrinciple
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Refill
public import OAI.Analysis.AsymptoticField.Step

/-!
# Bank displacement: local estimates

The displacement of the inner bank obeys kinematics with
continued vacuum velocity. We prepare to compare it in close
passes by tracking ribbon area; to compare the velocity on the
reference bank, we prove it has a Lipschitz extension by blending.

## Vertical lines in the collar
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Gap

open Analysis.AsymptoticField MovingLoop Room Meridian Set
open scoped FastCol
variable [Scale]

/-- Small size of disk displacement. -/
abbrev tiny := scalePowerNorm (-0.8)

section

omit [Scale]

theorem fee_pos : 0 < fee := Real.exp_pos _
theorem tiny_pos : 0 < tiny := Real.exp_pos _
theorem tiny_lt : tiny < 1 := Real.exp_lt_one_iff.mpr (by norm_num [Ex.N])
theorem fee_tiny : fee ≤ tiny := Real.exp_le_exp.mpr (by norm_num [Ex.N])

end

section Lines
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

theorem line_bound {S : Set X} {f : X → Y} {A : ℝ} {x v : X} {t : 𝓡}
    (hs : IsOpen S) (hf : RegularOn f S)
    (hseg : ∀ r ∈ uIcc 0 t, x + r • v ∈ S)
    (h : ∀ r ∈ uIcc 0 t, ‖dirDerivWithin univ v f (x + r • v)‖ ≤ A) :
    ‖f (x + t • v) - f x‖ ≤ ‖t‖ * A := by
  refine hf.ni.dc_dirDerivWithin hf.diff hseg fun r hr => ?_
  have e : dirDerivWithin S v f (x + r • v) = dirDerivWithin univ v f (x + r • v) :=
    cds_of_mem_nhds (hs.mem_nhds (hseg r hr)) [v]
  exact e.symm ▸ h r hr

theorem unit_dir (w : X) : ∃ (t : 𝓡) (v : X), ‖t‖ = ‖w‖ ∧ ‖v‖ ≤ 1 ∧ t • v = w := by
  obtain rfl | h := eq_or_ne w 0
  · exact ⟨0, 0, by simp⟩
  have hw := norm_pos_iff.mpr h
  obtain ⟨t, ht⟩ : ∃ t : 𝓡, ‖t‖ = ‖w‖ :=
    ⟨cpowN (Real.log _), (norm_cpowN _).trans (Real.exp_log hw)⟩
  refine ⟨t, t⁻¹ • w, ht, ?_, smul_inv_smul₀ (norm_pos_iff.mp (ht.symm ▸ hw)) w⟩
  rw [norm_smul, norm_inv, ht, inv_mul_cancel₀ hw.ne']

end Lines

def vertical : Spot := (0, coord 0 1)

theorem vertical_line (p : Panel) (z : Label) (h k : 𝓡) :
    (p, coord z h) + k • vertical = (p, coord z (h + k)) := by
  refine Prod.ext (by simp [vertical]) ?_
  ext i
  fin_cases i <;> simp [vertical, coord]

theorem vertical_zero (p : Panel) (z : Label) (k : 𝓡) :
    (p, coord z 0) + k • vertical = (p, coord z k) := by rw [vertical_line, zero_add]

scoped instance spaceUltra : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist

/-- Velocity component. -/
abbrev flow (w : Water) (s : Spot) := (w s).2

variable [Params] [MovingLoop] [Wind] [Room]
variable {B : Set Panel} {V : Vacuum} {ε : ℝ}
variable {p : Panel}

-- Use uniform reference-geometry context in stretches of this file,
-- including on intermediate estimates that don't need all its hypotheses.

omit [Params] [Wind] [Room] in
theorem vertical_cheap (h : 0 < ε) (s) : vertical ∈ chartPrism ε s := by
  refine ⟨by simpa [vertical] using h.le, ?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp [vertical, coord]
  · change ‖(0 : 𝓡)‖ ≤ cost _
    rw [norm_zero]
    exact (cost_pos _).le

section
variable (ho : OpenRep B) (S : Store B V ε)
include ho S

theorem lift_bound {z k} (hk : (p, coord z k) ∈ wide B)
    (hd : p.1 ≤ ChargingGeometry.join) (i) :
    ‖flow (V.2 i) (p, coord z k) - flow (V.2 i) (p, coord z 0)‖ ≤ ‖k‖ * fee := by
  have hu (r) (hr : r ∈ uIcc 0 k) : (p, coord z r) ∈ wide B :=
    ⟨hk.1, abs_lt.mpr (ordConnected_Ioo.uIcc_subset
      (by simpa [← abs_lt] using broad_pos (p.1, coord z k 0)) (abs_lt.mp hk.2) hr)⟩
  rw [← vertical_zero p z k]
  refine line_bound (isOpen_wide ho.isOpen) (S.branch i).reg.snd ?_ ?_
  · simpa only [vertical_zero]
  intro r hr
  rw [vertical_zero]
  exact ((S.branch_disk i (hu r hr) hd).vel.cd (vertical_cheap S.pos _)).norm

omit ho S in
theorem tube_weight {x} (hx : (p, x) ∈ (reference B).tube) (hd : p.1 ≤ ChargingGeometry.join) :
    ‖x 2‖ < cost (p.1, x 0) := by
  have e : weight (p.1, x 0) = cost (p.1, x 0) := ite_eq_left hd
  exact e ▸ (tube_thin hx).small

theorem jump_tube {x} (hx : (p, x) ∈ (reference B).tube) (hd : p.1 ≤ ChargingGeometry.join) :
    ‖flow (V.2 .outer) (p, x) - flow (V.2 .inner) (p, x)‖ ≤ cost (p.1, x 0) * fee := by
  have h (i) :
      ‖flow (V.2 i) (p, x) - flow (V.2 i) (p, coord (label x) 0)‖ ≤ cost (p.1, x 0) * fee := by
    have hh := lift_bound ho S (z := label x) (k := x 2) (by simpa using tube_sub hx) hd i
    rw [coord_label] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (tube_weight hx hd).le fee_pos.le)
  have j := S.jump hx.1 hd (label x)
  rw [div_eq_mul_inv, mul_comm] at j
  have u := um_sub (um_add (h .outer) j) (h .inner)
  rw [sub_add_sub_cancel, sub_sub_sub_cancel_right] at u
  exact u

end

/-!
## Blending

In disk geometry the inner reference velocity trace is Lipschitz
in ambient distance. The jump across the surface is small on the
inverse-metric scale, allowing a blend across isolated collars.
This will be used to control the differences of displacements.
-/

namespace Blend

abbrev price : 𝓡 := cpowN 1

/-- Upper height of blending transition (zero is lower). -/
def limit (s : Panel × Label) : 𝓡 :=
  (price * g (s.1.1, s.2.1))⁻¹

omit [Params] [MovingLoop] [Wind] [Room] in
theorem price_pos : 0 < price := cpowN_pos _

omit [Params] [Wind] [Room] in
theorem limit_pos (s) : 0 < limit s :=
  inv_pos.mpr (mul_pos price_pos (g_pos _))

theorem limit_cut (B) : (reference B).Cut limit where
  ni :=
    ((NearlyInternalOn.const price).mul
      (regular_g.ni.after (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd.fst))).inv
        (fun _ _ => mul_ne_zero price_pos.ne' (g_pos _).ne')
  per := fun _ he => by
    rw [limit, limit, deck regular_g period_g (by simpa only [reference, div_one] using he.1)]
  near {_} _ z := by
    change |_ - (0 : 𝓡)| < width _
    rw [sub_zero]
    apply col_abs_lt (width_pos _).le
    rw [limit, width, norm_div, norm_mul, norm_inv, norm_mul, norm_cpowN, norm_cpowN]
    rw [lt_div_iff₀ (mul_pos (g_norm_pos _) (r_norm_pos _)),
      mul_inv, mul_assoc, inv_mul_cancel_left₀ (g_norm_pos _).ne', ← Real.exp_neg]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) (r_upper _)).trans_lt
      (Real.exp_lt_exp.mpr (by norm_num))

def dens (s : Spot) := g (s.1.1, s.2 0)
def arg (s : Spot) := price * (dens s * s.2 2)
def weight (s : Spot) := cstep (arg s)

omit [Params] [Wind] [Room] in
theorem dens_regular : Regular dens :=
  regular_g.comp ((RegularOn.id.fst.fst.prod (RegularOn.id.snd.apply 0))) (mapsTo_univ ..)

omit [Params] [Wind] [Room] in
theorem arg_regular : Regular arg :=
  .mul (.const _) (dens_regular.mul (RegularOn.id.snd.apply 2))

/-- Blend of branch velocities, in chart coordinates. -/
def woven (V : Vacuum) (s : Spot) : AsymptoticVector3 :=
  flow (V.2 .inner) s + weight s • (flow (V.2 .outer) s - flow (V.2 .inner) s)

/-- Away from the transition layer. -/
abbrev beyond (B) := (reference B).beyond 0 limit

omit [Params] [Room] in
theorem beyond_sub : beyond B ⊆ (reference B).outside 0 :=
  fun _ h => ⟨h.1, fun z => h.2 z _ left_mem_uIcc⟩

variable (ho : OpenRep B)
include ho

theorem cover :
    B ×ˢ univ ⊆ (reference B).move '' (reference B).tube ∪ beyond B := by
  intro s hs
  refine or_iff_not_imp_left.mpr fun hn => ⟨hs.1, fun z k hk e => ?_⟩
  apply hn
  exact ⟨_, (valid ho).center.between (limit_cut _) hs.1 hk, Prod.ext rfl e⟩

theorem beyond_open : OpenRep (beyond B) :=
  (valid ho).open_beyond (valid ho).center (limit_cut _)

variable (S : Store B V ε)
include S

theorem woven_same {s t} (hs : s ∈ (reference B).tube)
    (ht : t ∈ (reference B).tube) (e : (reference B).move s = (reference B).move t) :
    woven V s = woven V t := by
  rcases s with ⟨p, x⟩
  rcases t with ⟨q, y⟩
  have h : p = q := congrArg Prod.fst e
  subst q
  obtain ⟨hl, he⟩ := ((valid ho).chart_eq_iff hs ht).mp (congrArg Prod.snd e)
  have hd := deck regular_g period_g (x := x 0) (y := y 0)
    (by simpa only [reference, label, div_one] using hl.1) p.1
  simp only [woven, flow, weight, arg, dens, he, hd, S.good.per _ hs ht hl he]

omit ho [Params] [Room] in
theorem overlap {s} (hs : s ∈ (reference B).tube)
    (hb : (reference B).move s ∈ beyond B) : woven V s = flow V.1 ((reference B).move s) := by
  have h : s.2 2 ∉ Icc 0 (limit (s.1, label s.2)) := by
    intro hk
    apply hb.2 (label s.2) _ (mem_uIcc_of_le hk.1 hk.2)
    rw [coord_label]
    rfl
  rcases lt_or_ge (s.2 2) 0 with hn | hn
  · have he : weight s = 0 :=
      cstep_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos price_pos.le
        (mul_nonpos_of_nonneg_of_nonpos (g_pos _).le hn.le))
    rw [woven, he, zero_smul, add_zero]
    exact congrArg Prod.snd (S.good.agree (i := .inner) hs hn).symm
  · have hlt : limit (s.1, label s.2) < s.2 2 := lt_of_not_ge fun e => h ⟨hn, e⟩
    have he : weight s = 1 := by
      apply cstep_one_of_one_le
      rw [arg, dens, ← mul_assoc, ← div_le_iff₀' (mul_pos price_pos (g_pos _)), one_div]
      exact hlt.le
    rw [woven, he, one_smul, add_sub_cancel]
    exact congrArg Prod.snd (S.good.agree (i := .outer) hs ((limit_pos _).trans hlt)).symm

/-- Blended field, in physical coordinates: describes the inner branch
on the center and physical velocity away from the transition. Only for
Lipschitz estimation; we impose no harmonicity in this blending argument. -/
structure Fabric (B : Set Panel) (V : Vacuum) (f : Spot → AsymptoticVector3) : Prop where
  near : EqOn (f ∘ (reference B).move) (woven V) (reference B).tube
  far : EqOn f (flow V.1) (beyond B)

theorem assemble : ∃ f, Fabric B V f := by
  have h (s : Spot) : ∃ v, (∀ t ∈ (reference B).tube, (reference B).move t = s → v = woven V t)
      ∧ (s ∈ beyond B → v = flow V.1 s) := by
    by_cases hs : s ∈ (reference B).move '' (reference B).tube
    · obtain ⟨t, ht, rfl⟩ := hs
      exact ⟨_, fun _ hu e => woven_same ho S ht hu e.symm, overlap S ht⟩
    · exact ⟨_, fun _ ht e => (hs ⟨_, ht, e⟩).elim, fun _ => rfl⟩
  choose f hn hf using h
  exact ⟨f, fun _ ht => hn _ _ ht rfl, fun _ => hf _⟩

theorem fabric_reg {f} (w : Fabric B V f) : RegularOn f (B ×ˢ univ) := by
  have v := valid ho
  have hw : RegularOn (woven V) (reference B).tube :=
    (S.good.branch _).reg.snd.add ((arg_regular.cstep.mono (subset_univ _)).smul
      ((S.good.branch _).reg.snd.sub (S.good.branch _).reg.snd))
  have hn := v.descend v.open_tube subset_rfl (hw.congr w.near)
  have hf := (S.good.physical.reg.snd.mono beyond_sub).congr w.far
  exact (hn.union hf (v.open_image v.open_tube subset_rfl) (beyond_open ho)).mono (cover ho)

omit ho S

omit [Params] [MovingLoop] [Wind] [Room] in
theorem price_norm : ‖price‖ = Real.exp 1 := norm_cpowN _

/-- A unit-cost direction in the chart in disk geometry. -/
structure Cheap (p : Panel) (x d : AsymptoticVector3) : Prop where
  all : ‖d‖ ≤ 1
  first : ‖d 0‖ ≤ cost (p.1, x 0)

open Filter
variable {x d : AsymptoticVector3}

omit [Params] [Wind] [Room] in
theorem density_rate (h : Cheap p x d) :
    ‖dirDerivWithin univ (0, d) dens (p, x)‖ ≤ ‖dens (p, x)‖ := by
  have hi := RegularAt.id (p := (p, x))
  rw [show dens = fun s => g (s.1.1, s.2 0) from rfl,
    (regular_g.regAt univ_mem).cdr.dirDerivWithin_after (hi.fst.fst.prod (hi.snd.apply 0)).cdr,
    hi.fst.fst.cdr.dirDerivWithin_prod (hi.snd.apply _).cdr,
      hi.fst.cdr.dirDerivWithin_fst, hi.snd.cdr.dirDerivWithin_apply,
    hi.cdr.dirDerivWithin_fst, hi.cdr.dirDerivWithin_snd, dirDerivWithin_id_univ]
  exact ((jet_g _).cd ⟨by simp, h.first⟩).norm

omit [Params] [Wind] [Room] in
theorem weight_rate (h : Cheap p x d) (hx : ‖x 2‖ ≤ 1) :
    ‖dirDerivWithin univ (0, d) weight (p, x)‖ ≤ Real.exp 1 * ‖dens (p, x)‖ := by
  unfold weight
  have hf : JetBound (Metric.closedBall 0 1) cstep (arg (p, x)) 1 :=
    (cjet_cstep _).mono_set (fun _ => mem_closedBall_zero_iff.mp)
  rw [hf.reg.cdr.dirDerivWithin_after (arg_regular.regAt univ_mem).cdr]
  refine (hf.dirDerivWithin_ball zero_lt_one _).norm.trans ?_
  have hi := RegularAt.id (p := (p, x))
  have hz := hi.snd.apply 2
  have hg := dens_regular.regAt (x := (p, x)) univ_mem
  rw [div_one, mul_one]
  rw [show arg = fun s => price * (dens s * s.2 2) from rfl]
  rw [(RegularAt.const _).cdr.dirDerivWithin_mul
    (hg.mul hz).cdr, dirDerivWithin_const, zero_mul, zero_add,
    norm_mul, price_norm, hg.cdr.dirDerivWithin_mul hz.cdr,
      hi.snd.cdr.dirDerivWithin_apply, hi.cdr.dirDerivWithin_snd, dirDerivWithin_id_univ]
  refine mul_le_mul_of_nonneg_left (um_add ?_ ?_) (Real.exp_nonneg _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans (density_rate h)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm d _).trans h.all)

omit [Scale] [Params] in
theorem price_fee : Real.exp 1 * fee ≤ tiny := by
  rw [fee, tiny, scalePowerNorm, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by norm_num [Ex.N])

include ho S

/-- Unit-cost bound survives blending: the jump is small throughout the
tube, paying for the potentially large derivative of the cutoff. -/
theorem woven_rate (h : Cheap p x d) (hx : (p, x) ∈ (reference B).tube)
    (hd : p.1 ≤ ChargingGeometry.join) :
    ‖dirDerivWithin univ (0, d) (woven V) (p, x)‖ ≤ tiny := by
  let v i := flow (V.2 i)
  change ‖dirDerivWithin _ _ (fun s => v .inner s + weight s • (v .outer s - v .inner s)) _‖ ≤ _
  have hj (i) := (S.branch_disk i (tube_sub hx) hd).vel
  have hi : RegularAt (v .inner) (p, x) := (hj _).reg
  have he : RegularAt (v .outer) (p, x) := (hj _).reg
  have hw : RegularAt weight (p, x) := arg_regular.cstep.regAt univ_mem
  have hc : (0, d) ∈ chartPrism ε (p, x) := ⟨by simpa using S.pos.le, h.all, h.first⟩
  rw [hi.cdr.dirDerivWithin_add (hw.smul (he.sub hi)).cdr, hw.cdr.dirDerivWithin_smul (he.sub hi).cdr]
  have hd' (i) : ‖dirDerivWithin univ (0, d) (v i) (p, x)‖ ≤ tiny :=
    ((hj i).cd hc).norm.trans fee_tiny
  refine um_add (hd' _) (um_add ?_ ?_)
  · rw [norm_smul]
    have hr := weight_rate h (((tube_thin hx).small.trans_le (weight_le _)).le)
    refine (mul_le_mul hr (jump_tube ho S hx hd) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc, dens, cost, mul_inv_cancel_left₀ (g_norm_pos _).ne']
    exact price_fee
  · rw [norm_smul, he.cdr.dirDerivWithin_sub hi.cdr]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cjet_cstep _).norm).trans
      (um_sub (hd' _) (hd' _))

omit ho S in
theorem lift_dir (hx : (p, x) ∈ (reference B).tube)
    (hd : p.1 ≤ ChargingGeometry.join) (hv : ‖d‖ ≤ 1) :
    ∃ e, Cheap p x e ∧ dirDerivWithin univ (0, e) (reference B).move (p, x) = (0, d) := by
  obtain ⟨e, he⟩ := (nonsing (tube_sub hx)).surjective d
  have hb := rate (tube_sub hx) e
  rw [he] at hb
  rw [hb, tariff, r_disk (p := (p.1, x 0)) hd, one_mul,
    max_le_iff, max_le_iff] at hv
  have hc : ‖e 0‖ ≤ cost (p.1, x 0) := by
    rw [cost, ← one_div, le_div_iff₀' (g_norm_pos _)]
    exact hv.1.1
  refine ⟨e, ⟨?_, hc⟩, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · exact hc.trans (cost_le _)
    · exact hv.2
    · exact hv.1.2
  · have hr := regular_chart.regAt (x := (p, x)) univ_mem
    have hj := hr.dirDerivWithin_right e
    rw [dirDerivWithin_univ (fun y => _)] at hj
    change dirDerivWithin _ _ (fun s => (s.1, chart s)) _ = _
    rw [RegularAt.id.fst.cdr.dirDerivWithin_prod hr.cdr,
      RegularAt.id.cdr.dirDerivWithin_fst, dirDerivWithin_id_univ, ← hj]
    exact Prod.ext rfl he

theorem fabric_rate {f} (w : Fabric B V f) {s}
    (hp : s.1 ∈ B) (hd : s.1.1 ≤ ChargingGeometry.join) (hv : ‖d‖ ≤ 1) :
    ‖dirDerivWithin univ (0, d) f s‖ ≤ tiny := by
  have hr := (fabric_reg ho S w).regAt
    ((ho.isOpen.prod isOpen_univ).mem_nhds (show s ∈ B ×ˢ univ from ⟨hp, trivial⟩))
  rcases cover ho (a := s) ⟨hp, trivial⟩ with ⟨⟨p, x⟩, hx, rfl⟩ | hb
  · obtain ⟨e, he, hc⟩ := lift_dir hx hd hv
    have v := valid ho
    have hn := v.open_tube.isOpen.mem_nhds hx
    have ha := hr.cdr.dirDerivWithin_after (v.reg_move.regAt hn).cdr (0, e)
    rw [hc] at ha
    have hb' : dirDerivWithin univ (0, e) (fun s => f ((reference B).move s))
      (p, x) = dirDerivWithin univ (0, e) (woven V) (p, x) :=
      cds_congr_nhds (eventually_of_mem hn fun _ h => w.near h) [(0, e)]
    rw [← ha, hb']
    exact woven_rate ho S he hx hd
  · have hb' : dirDerivWithin univ (0, d) f s = dirDerivWithin univ (0, d) (flow V.1) s :=
      cds_congr_nhds (eventually_of_mem ((beyond_open ho).isOpen.mem_nhds hb) fun _ h => w.far h)
        [(0, d)]
    rw [hb']
    have hh : (0, d) ∈ prism ε := ⟨norm_zero.trans_le S.pos.le, hv⟩
    exact ((S.physical_disk (beyond_sub hb) hd).vel.cd hh).norm.trans fee_tiny

theorem fabric_lip {f} (w : Fabric B V f) (hp : p ∈ B)
    (hd : p.1 ≤ ChargingGeometry.join) (x y : AsymptoticVector3) :
    ‖f (p, y) - f (p, x)‖ ≤ tiny * ‖y - x‖ := by
  obtain ⟨t, v, ht, hv, he⟩ := unit_dir (y - x)
  have hs (r : 𝓡) : (p, x) + r • ((0, v) : Spot) = (p, x + r • v) := by
    exact Prod.ext (by simp) rfl
  rw [mul_comm, ← ht]
  have ha : (p, y) = (p, x) + t • ((0, v) : Spot) := by rw [hs, he, add_sub_cancel]
  rw [ha]
  refine line_bound (ho.isOpen.prod isOpen_univ) (fabric_reg ho S w)
    (fun r _ => by rw [hs]; exact ⟨hp, trivial⟩) ?_
  intro r _
  rw [hs]
  exact fabric_rate ho S w hp hd hv

theorem lip (hp : p ∈ B) (hd : p.1 ≤ ChargingGeometry.join) (x y : 𝓡) :
    ‖flow (V.2 .inner) (p, coord (y, 0) 0) - flow (V.2 .inner) (p, coord (x, 0) 0)‖ ≤
      tiny * ‖MovingLoop.Y (p.1, y) - MovingLoop.Y (p.1, x)‖ := by
  obtain ⟨f, w⟩ := assemble ho S
  have e (a) : flow (V.2 .inner) (p, coord (a, 0) 0) = f (p, rev 0 (MovingLoop.Y (p.1, a))) := by
    have hw : weight (p, coord (a, 0) 0) = 0 := by simp [weight, arg]
    have hh : f (p, chart (p, coord (a, 0) 0)) = woven V (p, coord (a, 0) 0) :=
      w.near (center_tube hp _)
    rw [woven, hw, zero_smul, add_zero, center_chart] at hh
    exact hh.symm
  rw [e, e, ← norm_rev_sub 0 (MovingLoop.Y (p.1, y))]
  exact fabric_lip ho S w hp hd _ _

end Blend

/-!
## Local estimates on the meridian

For the prescribed inner bank. Disk pointwise and first
derivative estimates, kinematics, and the easy Lipschitz estimate
for near labels.
-/

namespace Ribbon
open Filter
variable {H : Offset} {t σ x y : 𝓡}

/-- Displacement as a spacetime field on the meridian. -/
def push (H : Offset) (q : Panel × 𝓡) : Vec := H q • nu (q.1.1, q.2)

/-- Displacement time trace at fixed label. -/
abbrev shift (H : Offset) (σ x t : 𝓡) := push H ((t, σ), x)

/-- Label derivative of displacement. -/
abbrev tilt (H : Offset) (σ x t : 𝓡) :=
  dirDerivWithin univ (0, 1) (push H) ((t, σ), x)

/-- Hypotheses of the restoration criterion. -/
structure Bank (B : Set Panel) (V : Vacuum) (H : Offset) : Prop where
  clock : Window B
  store : ∃ ε, Store B V ε
  drift : Drift B V H

namespace Bank

variable (C : Bank B V H)
include C

theorem reg : RegularOn (push H) (B ×ˢ univ) :=
  C.drift.reg.smul (regular_nu.after (RegularOn.id.fst.fst.prod RegularOn.id.snd))

theorem reg_at (hp : (t, σ) ∈ B) (x) : RegularAt (push H) ((t, σ), x) :=
  C.reg.regAt ((C.clock.op.isOpen.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)

theorem shift_at (hp : (t, σ) ∈ B) (x) : RegularAt (shift H σ x) t :=
  (C.reg_at hp x).comp (f := fun t => ((t, σ), x)) ((RegularAt.id.prod (.const _)).prod (.const _))

theorem shift_on {I : Set 𝓡} (hp : ∀ t ∈ I, (t, σ) ∈ B) (x) :
    RegularOn (shift H σ x) I :=
  C.reg.comp ((RegularOn.id.prod (.const _)).prod (.const _)) fun _ h => ⟨hp _ h, trivial⟩

theorem shift_deriv (hp : (t, σ) ∈ B) (x) :
    deriv (shift H σ x) t = dirDerivWithin univ ((1, 0), 0) (push H) ((t, σ), x) := by
  have hz := RegularAt.id (p := t)
  have h := hz.prod (.const σ)
  unfold shift
  rw [deriv, ← dirDerivWithin_univ,
    (C.reg_at hp x).cdr.dirDerivWithin_after (f := fun t => ((t, σ), x)) (h.prod (.const x)).cdr,
    h.cdr.dirDerivWithin_prod (RegularAt.const x).cdr,
      hz.cdr.dirDerivWithin_prod (RegularAt.const σ).cdr,
    dirDerivWithin_id_univ, dirDerivWithin_const, dirDerivWithin_const]

omit C [Params] [MovingLoop] [Wind] [Room] in
theorem project_dirDerivWithin {f : Vec → Vec} (hf : Regular f) (d q : Panel × 𝓡) :
    dirDerivWithin univ d (fun z => f (z.1.1, z.2)) q =
      dirDerivWithin univ (d.1.1, d.2) f (q.1.1, q.2) := by
  have hi := RegularAt.id (p := q)
  rw [(hf.regAt univ_mem).cdr.dirDerivWithin_after (hi.fst.fst.prod hi.snd).cdr,
    hi.fst.fst.cdr.dirDerivWithin_prod hi.snd.cdr,
      hi.fst.cdr.dirDerivWithin_fst, hi.cdr.dirDerivWithin_fst,
    hi.cdr.dirDerivWithin_snd, dirDerivWithin_id_univ]

theorem position_dirDerivWithin (hp : (t, σ) ∈ B) (x) (d : Panel × 𝓡) :
    dirDerivWithin univ d (position H) ((t, σ), x) =
      dirDerivWithin univ (d.1.1, d.2) MovingLoop.Y (t, x) +
      dirDerivWithin univ d (push H) ((t, σ), x) := by
  have hr : Regular (fun z : Panel × 𝓡 => MovingLoop.Y (z.1.1, z.2)) :=
    regular_Y.after (RegularOn.id.fst.fst.prod RegularOn.id.snd)
  change dirDerivWithin _ _ (fun z => MovingLoop.Y (z.1.1, z.2) + push H z) _ = _
  rw [(hr.regAt univ_mem).cdr.dirDerivWithin_add
    (C.reg_at hp x).cdr, project_dirDerivWithin regular_Y]

theorem push_dirDerivWithin (hp : (t, σ) ∈ B) (x) (d : Panel × 𝓡) :
    dirDerivWithin univ d (push H) ((t, σ), x) =
      dirDerivWithin univ d H ((t, σ), x) • N x t +
      H ((t, σ), x) • dirDerivWithin univ (d.1.1, d.2) nu (t, x) := by
  have hr := C.drift.reg.regAt (x := ((t, σ), x))
    ((C.clock.op.isOpen.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
  have hn : Regular (fun z : Panel × 𝓡 => nu (z.1.1, z.2)) :=
    regular_nu.after (RegularOn.id.fst.fst.prod RegularOn.id.snd)
  unfold push
  rw [hr.cdr.dirDerivWithin_smul (hn.regAt univ_mem).cdr, project_dirDerivWithin regular_nu]

variable (hp : (t, σ) ∈ B) (hd : t ≤ ChargingGeometry.join)
include hp hd

theorem small (x) : ‖shift H σ x t‖ ≤ tiny :=
  (norm_smul ..).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (tight _).normal).trans
    (C.drift.small hp hd x))

theorem time (x) : ‖deriv (shift H σ x) t‖ ≤ tiny := by
  rw [C.shift_deriv hp, C.push_dirDerivWithin hp]
  refine um_add ?_ ?_
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (tight _).normal).trans (C.drift.time hp hd x)
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((jet_nu _).cd ⟨norm_one.le, by simp⟩).norm).trans (C.drift.small hp hd x)

theorem space (x) : ‖tilt H σ x t‖ ≤ tiny * G x t := by
  rw [tilt, C.push_dirDerivWithin hp]
  refine um_add ?_ ?_
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (tight _).normal).trans (C.drift.space hp hd x)
  · rw [norm_smul]
    have hj := (jet_nu (t, x)).mono_set (bill (p := (t, x)) (by simpa using cost_pos (t, x)))
    refine mul_le_mul (C.drift.small hp hd x) ?_ (norm_nonneg _) tiny_pos.le
    change ‖dirDerivWithin univ (0, 1) nu _‖ ≤ _
    simpa [cost, G] using (hj.dirDerivWithin_ball (cost_pos _) (0, 1)).norm

omit hp hd [Params] [Room] in
theorem deck_H {p} (hp : p ∈ B) (h : x - y ∈ cInt) : H (p, x) = H (p, y) :=
  eq_of_periodic zero_lt_one
    (C.drift.reg.ni.comp ((NearlyInternalOn.const p).prod .id) fun _ _ => ⟨hp, trivial⟩)
    (C.drift.period hp) (by simpa using h)

omit hd in
theorem deck_shift (h : x - y ∈ cInt) : shift H σ x t = shift H σ y t := by
  simp only [shift, push, C.deck_H hp h, deck regular_nu period_nu h]

theorem short (n : ‖y - x‖ < cost (t, x)) :
    ‖shift H σ y t - shift H σ x t‖ ≤ tiny * ‖gap x y t‖ := by
  have path (r : 𝓡) : (((t, σ), x) : Panel × 𝓡) + r • (0, 1) = ((t, σ), x + r) := by
    ext <;> simp
  unfold shift gap Y
  rw [chord_rev n, ← mul_assoc, mul_comm _ ‖y - x‖]
  nth_rw 1 [← add_sub_cancel x y]
  rw [← path]
  refine line_bound (C.clock.op.isOpen.prod isOpen_univ) C.reg
    (fun _ _ => by rw [path]; exact ⟨hp, trivial⟩) ?_
  intro r hr
  have hn := (dc_norm_step hr).trans_lt n
  have he : ‖g (t, x + r)‖ = ‖g (t, x)‖ :=
    norm_g_eq (by simp) (by simpa using hn)
  rw [path, ← he]
  exact C.space hp hd _

theorem local_lip (h : G x t * ‖gap x y t‖ < 1) :
    ‖shift H σ y t - shift H σ x t‖ ≤ tiny * ‖gap x y t‖ := by
  have hw : ‖MovingLoop.Y (t, y) - MovingLoop.Y (t, x)‖ < weight (t, x) := by
    rw [weight, ite_eq_left hd, ← one_div, lt_div_iff₀' (g_norm_pos _)]
    exact h
  obtain ⟨z, hz, n⟩ := align hw
  unfold gap Y
  rw [← C.deck_shift hp hz, ← deck_Y hz]
  exact C.short hp hd n

end Bank

/-- Meridian components of the inner-branch vacuum velocity, at angle zero. -/
abbrev stream (V : Vacuum) (σ x t h : 𝓡) :=
  restrictMeridian (flow (V.2 .inner) ((t, σ), coord (x, 0) h))

/-- The same evaluated on the displaced graph. -/
abbrev edge (V : Vacuum) (H : Offset) (σ x t : 𝓡) :=
  stream V σ x t (H ((t, σ), x))

omit [Params] [MovingLoop] [Wind] [Room] in
theorem restrict_le (v : AsymptoticVector3) : ‖restrictMeridian v‖ ≤ ‖v‖ :=
  max_le (norm_le_pi_norm v 0) (norm_le_pi_norm v 2)

namespace Bank
variable (C : Bank B V H) (hp : (t, σ) ∈ B) (hd : t ≤ ChargingGeometry.join)
include C hp hd

theorem kin (y) : ∃ b : 𝓡,
    U t (Y y t) + deriv (shift H σ y) t + b • (T y t + tilt H σ y t)
      = U t (Y y t + shift H σ y t) + edge V H σ y t := by
  obtain ⟨b, he⟩ := C.drift.kin hp hd y
  rw [C.position_dirDerivWithin hp, C.position_dirDerivWithin hp, move_Y, ← C.shift_deriv hp] at he
  exact ⟨b, he⟩

theorem speed (x) : ‖stream V σ x t 0‖ ≤ tiny := by
  obtain ⟨_, S⟩ := C.store
  have h := S.branch_disk .inner (tube_sub (center_tube hp (x, 0))) hd
  exact (restrict_le _).trans (h.vel.norm.trans fee_tiny)

/-- Compare velocities on the center, using blending. -/
theorem current_lip (x y) :
    ‖stream V σ y t 0 - stream V σ x t 0‖ ≤ tiny * ‖gap x y t‖ := by
  obtain ⟨_, S⟩ := C.store
  exact (restrict_le (_ - _)).trans (Blend.lip C.clock.op S hp hd x y)

/-- Going out to the actual displacement only costs a quadratic error;
uses **wide** continuation of the branch, not just the collar width. -/
theorem current_lift (y) :
    ‖edge V H σ y t - stream V σ y t 0‖ ≤ tiny * tiny := by
  obtain ⟨_, S⟩ := C.store
  let h := H ((t, σ), y)
  have hh := C.drift.small hp hd y
  have hw : ((t, σ), coord (y, 0) h) ∈ wide B := by
    refine ⟨hp, col_abs_lt (broad_pos _).le ?_⟩
    change ‖h‖ < ‖broad (t, y)‖
    rw [norm_broad, r_disk hd, mul_one]
    exact hh.trans_lt (Real.exp_lt_exp.mpr (by norm_num [Ex.N]))
  exact (restrict_le (_ - _)).trans ((lift_bound C.clock.op S hw hd .inner).trans
    (mul_le_mul hh fee_tiny fee_pos.le tiny_pos.le))

end Bank
end Ribbon
end HarmonicTransfer.Gap

end

end OAI.MathematicalPhysics.NavierStokes
