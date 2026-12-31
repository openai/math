module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Prices
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.MatrixJet

/-!
# Plane scripts

From the two-mode command to full-plane polarization, with price bounds.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open Matrix
open scoped FastCol Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Two representations of a plane command

A Duo profile fixes the trace-free part along the normal, then `crown`
adds back trace by the known budget equation. A TF profile fixes the
in-plane trace-free part; `extend` adds back trace via the same budget.
`script` converts Duo to TF; here we show that this conversion gives
exactly the same command (`cmdTF_script`).
-/

section

variable {d : AsymptoticVector3} {A : AsymptoticMatrix3}

theorem planeTF_trace (hd : d ≠ 0) (A : AsymptoticMatrix3) : (planeTF d A).trace = 0 := by
  rw [planeTF, trace_sub, trace_smul, smul_eq_mul, trace_screen hd,
    div_mul_cancel₀ _ two_ne_zero, sub_self]

theorem planeTF_stf (hd : d ≠ 0) (h : Aᵀ = A) : STF (planeTF d A) := by
  refine ⟨?_, planeTF_trace hd A⟩
  rw [planeTF, transpose_sub, h, transpose_smul, screen_sym]

theorem planeTF_kill (h : A *ᵥ d = 0) : planeTF d A *ᵥ d = 0 := by
  rw [planeTF, sub_mulVec, h, smul_mulVec, screen_kill, smul_zero, sub_self]

namespace Lamp

theorem w_dot_n (l : Lamp) (u) : l.w u ⬝ᵥ l.n = 0 := by
  rw [dotProduct_comm, w, dot_self_cross]

theorem w_dot_V (l : Lamp) (u) : l.w u ⬝ᵥ (l.V *ᵥ u) = 0 := by
  rw [dotProduct_comm, w, dot_cross_self]

variable {l : Lamp} {u : AsymptoticVector3}

namespace OK

theorem n_dot_V (h : l.OK) (hu : Horizontal u) : l.n ⬝ᵥ (l.V *ᵥ u) = 0 := by
  rw [h.unit, smul_dotProduct, h.dual_V, show u 2 = 0 from hu, smul_zero]

theorem normal_kill (h : l.OK) (hu : Horizontal u) :
    l.normal *ᵥ (l.V *ᵥ u) = 0 := by
  rw [normal, outer_mulVec, h.n_dot_V hu, zero_smul]

theorem birth_STF (h : l.OK) (u c) : STF (l.birth u c) := by
  unfold birth modeD modeM
  dsimp only
  refine (STF.smul ⟨?_, ?_⟩ _).add (STF.smul ⟨?_, ?_⟩ _)
  · rw [transpose_sub, transpose_smul, transpose_normal, transpose_vecMulVec]
  · rw [trace_sub, trace_smul, h.trace_normal, trace_vecMulVec, smul_eq_mul, mul_one, sub_self]
  · rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]
  · rw [trace_add, trace_vecMulVec, trace_vecMulVec, w_dot_n,
      dotProduct_comm, w_dot_n, add_zero]

theorem birth_kill (h : l.OK) (hu : Horizontal u) (c) :
    l.birth u c *ᵥ (l.V *ᵥ u) = 0 := by
  simp only [birth, modeD, modeM, add_mulVec, sub_mulVec, smul_mulVec, outer_mulVec,
    w_dot_V, h.n_dot_V hu, h.normal_kill hu, smul_zero, zero_smul, add_zero, sub_zero]

end OK
end Lamp

theorem Lamp.OK.undo {l : Lamp} (h : l.OK) (u : AsymptoticVector3) :
    l.Gᵀ *ᵥ (l.V *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_eq_one_comm.mp h.VG, one_mulVec]

variable {u : AsymptoticVector3 → AsymptoticVector3} {p : Event}

namespace Lantern

variable {L : Lantern}

theorem direction_ne (h : (L p).OK) (hn : u p.2 ≠ 0) :
    L.direction u p ≠ 0 := by
  unfold direction
  intro e
  apply hn
  rw [← h.undo (u _), e, mulVec_zero]

/-- Pointwise TF and support plane of a script. -/
theorem script_plane (h : (L p).OK) (hu : Horizontal (u p.2)) (hn : u p.2 ≠ 0) (a c) :
    STF (L.script a u c p) ∧ L.script a u c p *ᵥ L.direction u p = 0 := by
  unfold script tf
  refine ⟨planeTF_stf (direction_ne h hn) ?_, planeTF_kill ?_⟩
  · rw [crown, transpose_add, transpose_smul, Lamp.transpose_normal, birth, (h.birth_STF _ _).1]
  · rw [crown, add_mulVec, direction, birth, h.birth_kill hu,
      smul_mulVec, h.normal_kill hu, smul_zero, add_zero]

end Lantern

variable {g : Vie} {b : Board} {a : 𝓡}

namespace Vie.OK

variable (hg : g.OK b)
include hg

theorem reg_direction (hu : RegularOn u b.Ω) :
    RegularOn (g.L.direction u) b.dom :=
  hg.regV.mulVec hu.liftRight

theorem D_direction (hb : b.OK) (hu : RegularOn u b.Ω) (hp : p ∈ b.dom) :
    HasRegularDerivAlongAt p (1, 0) (g.L.direction u) (g.Av p *ᵥ g.L.direction u p) := by
  have h : HasRegularDerivAlongAt p.2 0 u 0 := ⟨hu.regAt (hb.openΩ.isOpen.mem_nhds hp.2), map_zero _⟩
  refine ((hg.D_V hb hp).mulVec (h.comp HasRegularDerivAlongAt.id.snd)).of_eq ?_
  rw [mulVec_zero, add_zero, ← mulVec_mulVec]
  rfl

/-- Homogeneous rate for the integrating factor: direction length. -/
private theorem D_length (hb : b.OK) (hu : RegularOn u b.Ω) (hp : p ∈ b.dom)
    (hn : g.L.direction u p ≠ 0) :
    let d := g.L.direction u p
    HasRegularDerivAlongAt p (1, 0) (fun q => clen (g.L.direction u q))
      (-2 * (contract (g.Av p) (screen d) / 2) * clen d) := by
  apply HasRegularDerivAlongAt.comp (g := clen) _ (hg.D_direction hb hu hp)
  refine ⟨regularAt_clen hn, ?_⟩
  have ht : (g.Av p).trace = 0 := (hg.spot p hp).lamp.trace
  rw [dirDerivWithin_clen hn, dotProduct_comm, stretch_screen ht, contract_comm]
  ring

/-- Any balanced field is recovered from its TF part. -/
theorem extend_tf (hb : b.OK) (ha : a ∈ b.U)
    (hu : RegularOn u b.Ω) (hn : ∀ x ∈ b.Ω, u x ≠ 0)
    {S : FieldOn AsymptoticMatrix3} (h : Balance g b a S) :
    EqOn (g.L.extend a u (g.L.tf u S)) S b.dom := by
  let d := g.L.direction u
  let M := g.L.tf u S
  have hd : RegularOn d b.dom := hg.reg_direction hu
  have nd (p) (hp : p ∈ b.dom) : d p ≠ 0 :=
    Lantern.direction_ne (hg.spot p hp).lamp (hn _ hp.2)
  have hq := hd.clen nd
  have nq (p) (hp : p ∈ b.dom) : clen (d p) ≠ 0 := (clen_pos.mpr (nd p hp)).ne'
  let F := fun q => contract (g.Av q) (M q) / clen (d q)

  intro p hp
  have t : (S p).trace = -2 * clen (d p) * integrate a F p := by
    refine h.trace_eq hb ha hq nq (fun q hq => hg.D_length hb hu hq (nd q hq)) ?_ hp
    intro q hq
    unfold F
    rw [mul_div_cancel₀ _ (nq q hq)]
    simp only [M, Lantern.tf, planeTF, contract_sub, contract_smul]
    ring
  have s : (S p).trace / 2 = -(clen (d p) * integrate a F p) := by rw [t]; ring
  change planeTF (d p) (S p) - (clen (d p) * integrate a F p) • screen (d p) = _
  rw [planeTF, s, neg_smul, sub_neg_eq_add, add_sub_cancel_right]

variable {c : FieldOn Duo}

theorem extend_script (hb : b.OK) (ha : a ∈ b.U)
    (hu : RegularOn u b.Ω) (hn : ∀ x ∈ b.Ω, u x ≠ 0)
    (hc : RegularOn c b.dom) :
    EqOn (g.L.extend a u (g.L.script a u c)) (g.L.crown a (g.L.birth u c)) b.dom := by
  have hs : RegularOn (basicScene (g.L, u)) b.dom :=
    hg.regL.prod hu.liftRight
  have hr := (Performs.birth.natural hb ha hs).reg hc
  exact hg.extend_tf hb ha hu hn
    (hg.balance_crown hb ha hr fun p hp => ((hg.spot p hp).lamp.birth_STF _ _).2)

theorem cmdTF_script (hb : b.OK) (ha : a ∈ b.U)
    (hu : RegularOn u b.Ω) (hn : ∀ x ∈ b.Ω, u x ≠ 0)
    (hc : RegularOn c b.dom) :
    EqOn (g.L.cmdTF a u (g.L.script a u c)) (g.L.cmd a u c) b.dom :=
  (Performs.red.natural hb ha hg.regL).congr (hg.extend_script hb ha hu hn hc)

end Vie.OK

end

/-!
## The scene prices on a pressure day

Coefficients for the column-operator estimates in Score.
-/

section

variable [p : Params] {v : Venue} {g : Vie} {c : Cut}

omit [Scale] in
theorem fine_lt_one : fine < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (p.B_pos _) (by norm_num))

/-! ### The basic scenes -/

namespace ClearDay

theorem dir_unit (h : ClearDay v c) (i) {x} (hx : x ∈ v.b.Ω) :
    ‖c.v.dir i x‖ = 1 :=
  um_eq (fixed_unit i) (((h.dir i).norm hx trivial).trans_lt fine_lt_one)

theorem dir_ne (h : ClearDay v c) (i) {x} (hx : x ∈ v.b.Ω) :
    c.v.dir i x ≠ 0 :=
  norm_ne_zero_iff.mp ((h.dir_unit i hx).trans_ne one_ne_zero)

theorem tab_dir (h : ClearDay v c) (i) :
    Tab ((cloudy v).spatial v.b.Ω) (c.v.dir i) 1 := by
  have r := (h.dir i).add (Tab.const (fixed i))
  simpa only [fixed_unit, max_eq_right fine_lt_one.le, sub_add_cancel] using r

theorem basic (h : ClearDay v c) (i) :
    Tab ((cloudy v).box v.b) (basicScene (c.v.g.L, c.v.dir i)) (cost 545) :=
  (h.rate.L.prod (h.tab_dir i).static).mono (max_le le_rfl (one_le_cost _))

end ClearDay

theorem Day.basic (h : Day v g) (i) :
    Tab (sunny.box v.b) (basicScene (g.L, fun _ => fixed i)) (cost 545) :=
  (h.rate.L.prod (Tab.const (fixed i))).mono
    (max_le le_rfl ((fixed_unit i).trans_le (one_le_cost _)))

variable [HarmonicTransfer.FarApart]

namespace Drum.Gives

private theorem width_545 : width ⊆ hor (cost 545) :=
  hor_subset (by tfast)

theorem sunny_comparison : sunny.Gives comparison :=
  ⟨Subset.rfl, fun _ => empty_subset _, fun _ => width_545.trans hor_ball, .inr (.inl rfl)⟩

theorem cloudy_comparison : (cloudy v).Gives comparison :=
  ⟨Subset.rfl, fun _ => empty_subset _, fun _ => width_545.trans hor_pose, .inr (.inl rfl)⟩

theorem comparison_body {k} : comparison.Gives (body k) :=
  to_body span_wide (fun _ => Subset.rfl)

end Drum.Gives

namespace Matchup

open Drum.Gives

theorem pair_of_gap
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f f' : FieldOn E} {A : ℝ}
    (h : Tab (sunny.box v.b) f A)
    (j : Tab ((cloudy v).box v.b) f' A)
    (e : Tab (comparison.box v.b) (f' - f) fine)
    (ha : 1 ≤ A) :
    PairTab (comparison.box v.b) f f' fine A :=
  ⟨h.restrict sunny_comparison.box, j.restrict cloudy_comparison.box,
   e.mono (le_mul_of_one_le_right e.nonneg ha), e.nonneg⟩

theorem pair_lamp (h : Matchup v g c) :
    PairTab (comparison.box v.b) g.L c.v.g.L fine (cost 545) :=
  pair_of_gap h.day.rate.L h.clear.rate.L h.companion.L (one_le_cost _)

theorem pair_basic (h : Matchup v g c) (i) :
    PairTab (comparison.box v.b) (basicScene (g.L, fun _ => fixed i))
      (basicScene (c.v.g.L, c.v.dir i)) fine (cost 545) := by
  have r := pair_of_gap ((Tab.const (fixed i)).mono (fixed_unit i).le)
    (h.clear.tab_dir i).static
    ((h.clear.dir i).static.restrict cloudy_comparison.box) le_rfl
  exact (h.pair_lamp.prod r).mono (max_le le_rfl (one_le_cost _))

end Matchup

/-! ### The plane scene in a cleared station

The direction d is V times u (vacuum), so never too short. It is
also F times u (actual), so has jet controlled proportionally to
its length: changing F relatively costs one, changing u is very
cheap. This is where we use the `relative` geometry provision.

Thus we can bill both lengths and their inverses at these anisotropic
widths, without paying any loss of radius.
-/

namespace ClearDay

variable (h : ClearDay v c) (i : Station)
include h

local notation "u" => c.v.dir i
local notation "d" => c.v.g.L.direction u
local notation "window" => Drum.box (cloudy v) v.b

omit [HarmonicTransfer.FarApart] in
theorem direction_tab : Tab window d (cost 545) :=
  (h.rate.L.fst.fst.mulVec (h.tab_dir i).static).mono (mul_one _).le

omit [HarmonicTransfer.FarApart] in
private theorem direction_lower (x) (hx : x ∈ (window).U) (ht : x ∈ (window).test) :
    1 ≤ cost 545 ^ 2 * ‖d x‖ := by
  have hg : ‖(c.v.g x).L.Gᵀ‖ ≤ cost 545 ^ 2 :=
    h.rate.L.fst.fst.adjugate.transpose.transpose.norm hx ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  refine le_trans ?_ (norm_mulVec_le _ _)
  rw [Lantern.direction, Vie.L, (h.vie.spot x hx).lamp.undo, h.dir_unit i hx.2]

theorem direction_prop : Proportional window d := by
  refine ⟨(h.direction_tab i).reg,
    fun x hx => Lantern.direction_ne (h.vie.spot x hx).lamp (h.dir_ne i hx.2), ?_⟩
  intro x hx ht
  have act (y) (hy : y ∈ (window).U) : d y = c.v.g.F y *ᵥ u y.2 :=
    (h.vie.spot y hy).horiz _ (h.horizontal i _ hy.2)
  have var := (h.dir i).static.cjet hx ht
  have rel := h.rate.relative x hx ht
  have main := rel.mulVec (JetBound.const (d x))
  have tail := (h.rate.F.cjet hx ht).mulVec
    (var.sub ((JetBound.const _).mono var.norm))
  have small : cost 545 * fine ≤ ‖d x‖ := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (Real.exp_pos _) : 0 < cost 545 ^ 2)
    exact le_trans (by tfast) (h.direction_lower i x hx ht)
  rw [max_self] at tail
  refine ((main.add tail).mono (max_le (one_mul _).le small)).congr ?_
  filter_upwards [h.venue.board.isOpen.mem_nhds hx] with y hy
  rw [act y hy, act x hx, mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul (c.v.g.F x) (isUnit_iff_ne_zero.mpr (h.vie.spot x hx).det.ne'),
    mul_one, ← mulVec_add, sub_sub_sub_cancel_right, add_sub_cancel]

theorem scene : Tab window (planeScene (c.v.g.L, u)) (cost 545.1) := by
  have z := h.direction_tab i
  have hp := h.direction_prop i
  have length := hp.tab_length rfl z
  have inv : Tab window (fun x => (clen (d x))⁻¹) (cost 545 ^ 2) := by
    apply hp.length.inv.tab rfl (sq_nonneg _) (fun x hx ht => ?_)
    rw [Pi.inv_apply, norm_inv, norm_clen, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hp.ne x hx))]
    exact h.direction_lower i x hx ht
  have eye := Tab.const (b := window) (1 : AsymptoticMatrix3)
  rw [norm_one] at eye
  have shade : Tab window (fun x => screen (d x)) (cost 545.1) := by
    simp only [screen, ← sq_clen, sq, mul_inv]
    exact (eye.sub ((inv.mul inv).smul (z.vecMulVec z))).mono (max_le (one_le_cost _) (by tfast))
  exact ((h.basic i).prod (shade.prod (length.prod inv))).mono
    (max_le (by tfast) (max_le le_rfl (max_le (by tfast) (by tfast))))

end ClearDay

end

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
