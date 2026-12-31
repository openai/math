module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Reg.Grid
public import OAI.Analysis.NormEstimates.Triangle
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Reg

open VortexLayer Phys
open Set Filter Metric
open scoped FastVector Topology ContDiff

/-! ### Packets -/

/-- Product of four entry types: position / derivative / impulse / vorticity. -/
abbrev Cell := (R3 × M3) × R3 × R3
/-- Registration packet, indexed via `Pack` projections. -/
abbrev Pack := (Cell × M3) × Cell × R3
/-- Graph state and its variation. -/
abbrev State := GS × GS

-- cached instances
@[reducible] scoped instance (priority := high) : NormedAddCommGroup Cell := inferInstance
@[reducible] scoped instance (priority := high) : NormedSpace ℝ Cell := inferInstance
@[reducible] scoped instance (priority := high) : Norm Cell := inferInstance
@[reducible] scoped instance (priority := high) : TopologicalSpace Cell := inferInstance
@[reducible] scoped instance (priority := high) : Zero Cell := inferInstance
@[reducible] scoped instance (priority := high) : Add Cell := inferInstance
@[reducible] scoped instance (priority := high) : Sub Cell := inferInstance
@[reducible] scoped instance (priority := high) : NormedAddCommGroup Pack := inferInstance
@[reducible] scoped instance (priority := high) : NormedSpace ℝ Pack := inferInstance
@[reducible] scoped instance (priority := high) : Norm Pack := inferInstance
@[reducible] scoped instance (priority := high) : TopologicalSpace Pack := inferInstance
@[reducible] scoped instance (priority := high) : Zero Pack := inferInstance
@[reducible] scoped instance (priority := high) : Add Pack := inferInstance
@[reducible] scoped instance (priority := high) : Sub Pack := inferInstance

/-- Projection or other contractive linear readout. -/
structure Pick (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  read : E →L[ℝ] F
  one : ‖read‖ ≤ 1

namespace Pick

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

instance : CoeFun (Pick E F) (fun _ => E → F) := ⟨fun p => p.read⟩

lemma le (p : Pick E F) (x : E) : ‖p x‖ ≤ ‖x‖ :=
  shrinks_norm p.one x

def comp (q : Pick F X) (p : Pick E F) : Pick E X :=
  ⟨q.read.comp p.read, comp_bound_left q.one p.one⟩

def fst : Pick (E × F) E :=
  ⟨ContinuousLinearMap.fst .., opNorm_le_one_iff.mpr fun _ => le_max_left ..⟩

def snd : Pick (E × F) F :=
  ⟨ContinuousLinearMap.snd .., opNorm_le_one_iff.mpr fun _ => le_max_right ..⟩

lemma jet {k : ℕ} {σ r A : ℝ} {f : X → E} {x : X}
    (p : Pick E F) (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => p (f y)) x A :=
  hf.map_of_le_one p.read p.one

end Pick

def cell (p : R3) (k : M3) (m w : R3) : Cell := ((p, k), m, w)
def pack (b : Cell) (h : M3) (t : Cell) (a : R3) : Pack := ((b, h), t, a)

@[simp] lemma cell_zero : cell 0 0 0 0 = 0 := rfl
@[simp] lemma pack_zero : pack 0 0 0 0 = 0 := rfl

namespace Cell

def p : Pick Cell R3 := Pick.fst.comp .fst
def k : Pick Cell M3 := Pick.snd.comp .fst
def m : Pick Cell R3 := Pick.fst.comp .snd
def w : Pick Cell R3 := Pick.snd.comp .snd

@[simp] lemma p_cell (a b c d) : p (cell a b c d) = a := rfl
@[simp] lemma k_cell (a b c d) : k (cell a b c d) = b := rfl
@[simp] lemma m_cell (a b c d) : m (cell a b c d) = c := rfl
@[simp] lemma w_cell (a b c d) : w (cell a b c d) = d := rfl

end Cell

namespace Pack

def base : Pick Pack Cell := Pick.fst.comp .fst
/-- Inverse Jacobian minus identity. -/
def H : Pick Pack M3 := Pick.snd.comp .fst
/-- Tangent entries (except drift). -/
def tan : Pick Pack Cell := Pick.fst.comp .snd
/-- Variation drift converted to label coordinates (alignment region).
See `drift_eq` in `Link`. -/
def drift : Pick Pack R3 := Pick.snd.comp .snd

/-- Displacement of registration (multiplied by R). -/
def P : Pick Pack R3 := Cell.p.comp base
/-- Jacobian minus identity. -/
def K : Pick Pack M3 := Cell.k.comp base
/-- Impulse (scaled, localized in the core packet). -/
def M : Pick Pack R3 := Cell.m.comp base
/-- Vorticity (scaled, localized in the core packet). -/
def W : Pick Pack R3 := Cell.w.comp base

/-- Variation of displacement (multiplied by R). -/
def Y : Pick Pack R3 := Cell.p.comp tan
/-- Variation of Jacobian, times the inverse Jacobian. -/
def T : Pick Pack M3 := Cell.k.comp tan
/-- Impulse tangent in gauge (scaled, localized in the core packet —
including cutoff-derivative term for splicing). -/
def Pot : Pick Pack R3 := Cell.m.comp tan
/-- Covariant vorticity tangent (scaled, localized). -/
def Ω : Pick Pack R3 := Cell.w.comp tan

@[simp] lemma H_pack (b h t a) : H (pack b h t a) = h := rfl
@[simp] lemma drift_pack (b h t a) : drift (pack b h t a) = a := rfl
@[simp] lemma P_pack (b h t a) : P (pack b h t a) = Cell.p b := rfl
@[simp] lemma K_pack (b h t a) : K (pack b h t a) = Cell.k b := rfl
@[simp] lemma M_pack (b h t a) : M (pack b h t a) = Cell.m b := rfl
@[simp] lemma W_pack (b h t a) : W (pack b h t a) = Cell.w b := rfl
@[simp] lemma Y_pack (b h t a) : Y (pack b h t a) = Cell.p t := rfl
@[simp] lemma T_pack (b h t a) : T (pack b h t a) = Cell.k t := rfl
@[simp] lemma Pot_pack (b h t a) : Pot (pack b h t a) = Cell.m t := rfl
@[simp] lemma Ω_pack (b h t a) : Ω (pack b h t a) = Cell.w t := rfl

end Pack

/-! ### Symbol on normalized states (divided by c = R^0.05) -/

/-- Label back-shift, in balanced units. -/
def jump (a : GS) := -(GS.s a • ez)
/-- Forward graph shift Jacobian minus identity, in balanced units. -/
def tilt (a : GS) := outer ez (GS.j a)
def invert (k : M3) := (1 + k).inverse

/-- `χ` cutoff cell giving P, K, and M, W on full region.
Arguments: cutoff (value, scaled gradient), raw position, reference
inverse frame, back-shifted frame and inverse, state. -/
def starter (χ : ℝ × R3) (p : R3) (A B C : M3) (a : GS) : Cell :=
  cell (χ.1 • p)
    (χ.1 • (B * invert (tilt a) * A - 1) + outer p χ.2)
    (χ.1 • transp C (GS.m a))
    (χ.1 • B (GS.w a))

open Cell in
/-- Final assembly including gauges. -/
def coat (β : ℝ × R3) (b t : Cell) (S A : M3) : Pack :=
  let H := invert (k b)
  let T := k t * H
  let i := m t + transp T (m b) + cross (p t) (w b)
  let j := w t - T (w b) + mtrace T • w b
  let r := dot (p t) (m b) • transp H β.2
  pack (cell (p b) (k b) (β.1 • m b) (β.1 • w b))
    (H - 1)
    (cell (p t) T (β.1 • i + r) (β.1 • j))
    (S (A (H (p t))))

namespace Grid

variable (g : Grid)

/-- Shifted label. -/
def back (y : R3) (a : GS) := g.atZ y (jump a)

/-- First-stage packet (before outer cutoff β); the other entries
are computed using its tangent. -/
def raw (y : R3) (a : GS) : Cell :=
  let z := g.back y a
  starter (g.brush 81 y) (g.focus y z) (g.frame y).inverse (g.frame z) (g.frame z).inverse a

/-- Tangent of `raw`, varying its base-state input. -/
def tan (y : R3) (s : State) : Cell := fderiv ℝ (g.raw y) s.1 s.2

/-- Registration symbol on label and state. For core packet evaluation:
use normalized state from a fluid and push by the reference chart.
This puts all entries on a common physical domain, whichever fluid we register. -/
def sym (y : R3) (s : State) : Pack :=
  coat (g.brush 83 y) (g.raw y s.1) (g.tan y s) g.S (g.frame y).inverse

/-- Reference point and frame are also read for the spectrum. -/
def refSym (y : R3) (_ : State) : R3 × M3 :=
  (g.brush 81 y).1 • (g.point y, g.frame y)

end Grid

/-! ### Elementary identities -/

lemma outer_zero (p : R3) : outer p (0 : R3) = 0 :=
  map_zero (outerCLM ℝ p)

lemma zero_outer (p : R3) : outer (0 : R3) p = 0 := by
  rw [← outerCLM_apply, map_zero]
  rfl

@[simp] lemma jump_zero : jump 0 = 0 := by simp [jump]
@[simp] lemma tilt_zero : tilt 0 = 0 := by simp [tilt, outer_zero]
@[simp] lemma invert_zero : invert 0 = 1 := by
  rw [invert, add_zero]; exact ContinuousLinearMap.inverse_id

lemma starter_zero (p A B C a) : starter 0 p A B C a = 0 := by
  simp [starter, outer_zero]

lemma coat_zero (β S A) : coat β 0 0 S A = 0 := by
  simp [coat]

namespace Grid

variable {g : Grid} {y : R3}

@[simp] lemma back_zero (g : Grid) (y) : g.back y 0 = y := by simp [back]

lemma base_fst (g : Grid) (y : R3) (s : State) :
    Pack.base (g.sym y s) = Pack.base (g.sym y (s.1, 0)) := rfl

namespace Good

variable (h : g.Good)
include h

lemma raw_per : ZPer g.per g.raw := by
  intro y
  let v := g.per • ez
  funext a
  have backEq : g.back (y + v) a = g.back y a + v := add_right_comm ..
  unfold raw focus
  dsimp only
  rw [backEq, h.brush_per 81 y, h.point_per y, h.point_per (g.back y a),
    h.frame_per y, h.frame_per (g.back y a)]

lemma sym_per : ZPer g.per g.sym := by
  intro y; funext s
  unfold sym tan
  rw [h.brush_per 83 y, h.raw_per y, h.frame_per y]

lemma ref_per : ZPer g.per g.refSym := by
  intro y; funext s
  unfold refSym
  rw [h.brush_per 81 y, h.point_per y, h.frame_per y]

lemma raw_cold (hy : g.b.hot y < 0.81) : g.raw y = 0 := by
  funext a
  unfold raw
  rw [h.brush_zero χ hy]
  exact starter_zero ..

lemma sym_cold (hy : g.b.hot y < 0.81) (s : State) : g.sym y s = 0 := by
  simp [sym, tan, h.raw_cold hy, coat_zero]

lemma ref_cold (hy : g.b.hot y < 0.81) (s : State) : g.refSym y s = 0 := by
  simp [refSym, h.brush_zero χ hy]

lemma raw_zero (y : R3) : g.raw y 0 = 0 := by
  by_cases hy : g.b.hot y < 0.81
  · rw [h.raw_cold hy]; rfl
  · have hd := h.dom ((show (0.1 : ℝ) ≤ 0.81 by norm_num).trans (le_of_not_gt hy))
    have he : g.frame y * (g.frame y).inverse = 1 := by
      rw [frame, clip_eq _ hd]
      exact (h.chart.inv_L h.time hd).self_comp_inverse
    simp [raw, starter, focus, he, zero_outer]

lemma sym_zero (y : R3) : g.sym y 0 = 0 := by
  simp [sym, tan, h.raw_zero, coat_zero]

end Good
end Grid

/-! ### Gevrey calculus for the symbol -/

section

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : X} {k : ℕ} {p : TierBudgets}

abbrev Mark (k : ℕ) (x : X) (a : ℝ) (f : X → E) := JetBoundAt k 2 a⁻¹ f x a

lemma transpose {r σ A : ℝ} {f : X → M3} (h : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => transp (f y)) x A :=
  h.map_of_le_one (transpCLM ℝ) norm_transpCLM_le

lemma starter_mark (fee : Allow p)
    {χ : X → ℝ × R3} {j : X → R3} {a : X → GS} {A B C : X → M3}
    (hχ : Mark k x (p.tierBudget 117000) χ)
    (hj : Mark k x (p.tierBudget 117000) j)
    (hA : Mark k x (p.tierBudget 117000) A)
    (hB : Mark k x (p.tierBudget 117000) B)
    (hC : Mark k x (p.tierBudget 117000) C)
    (ha : JetBoundAt k 2 (p.tierBudget 117000)⁻¹ a x (p.tierBudget 2)⁻¹) :
    Mark k x (p.tierBudget 120000) (fun y => starter (χ y) (j y) (A y) (B y) (C y) (a y)) := by
  have jt : JetBoundAt k 2 (p.tierBudget 117000)⁻¹ (fun y => tilt (a y)) x (p.tierBudget 1)⁻¹ :=
    ((JetBoundAt.const ez).outer (ha.map GS.j)).weaken (by payfund [norm_ez, GS.norm_j_le])
  have ji := ((fee.inverse _ jt.norm_le k).shrink (show (p.tierBudget 1)⁻¹ ≤ _ by payfund [])).comp
    (f := fun y => tilt (a y)) jt
  have jk := (hχ.fst.smul (((hB.mul ji).mul hA).sub (JetBoundAt.const 1))).add (hj.outer hχ.snd)
  have jm := hχ.fst.smul ((transpose hC).clm_apply (ha.map GS.m))
  have jw := hχ.fst.smul (hB.clm_apply (ha.map GS.w))
  exact ((((hχ.fst.smul hj).prodMk jk).prodMk (jm.prodMk jw)).shrink (by payfund [])).weaken
    (by rw [norm_one]; payfund [GS.norm_m_le, GS.norm_w_le])

-- Smallness required in the first-stage packet `b` (for inversion), not its tangent.
lemma coat_mark (fee : Allow p)
    {β : X → ℝ × R3} {b t : X → Cell} {S A : X → M3}
    (hn : JetBoundAt k 2 (p.tierBudget 128000)⁻¹ b x (p.tierBudget 1)⁻¹)
    (ht : Mark k x (p.tierBudget 128000) t)
    (hβ : Mark k x (p.tierBudget 128000) β)
    (hS : Mark k x (p.tierBudget 128000) S)
    (hA : Mark k x (p.tierBudget 128000) A) :
    Mark k x (p.tierBudget 130000) (fun y => coat (β y) (b y) (t y) (S y) (A y)) := by
  have jh := ((fee.inverse _ (Cell.k.jet hn).norm_le k).shrink
    (show (p.tierBudget 1)⁻¹ ≤ _ by payfund [])).comp
      (f := fun y => Cell.k (b y)) (Cell.k.jet hn)
  have hb : Mark k x (p.tierBudget 128000) b := hn.weaken (by payfund [])
  have jm := Cell.m.jet hb
  have jw := Cell.w.jet hb
  have jy := Cell.p.jet ht
  have jt := (Cell.k.jet ht).mul jh
  have ji := ((Cell.m.jet ht).add ((transpose jt).clm_apply jm)).add (jy.cross jw)
  have jj := ((Cell.w.jet ht).sub (jt.clm_apply jw)).add
    ((jt.map (mtraceCLM ℝ)).smul jw)
  have jr := (jy.dot jm).smul ((transpose jh).clm_apply hβ.snd)
  have jd := hS.clm_apply (hA.clm_apply (jh.clm_apply jy))

  have j0 := hb.fst.prodMk ((hβ.fst.smul jm).prodMk (hβ.fst.smul jw))
  have j1 := (jy.prodMk jt).prodMk (((hβ.fst.smul ji).add jr).prodMk (hβ.fst.smul jj))
  exact (((j0.prodMk (jh.sub (JetBoundAt.const 1))).prodMk (j1.prodMk jd)).shrink
    (by payfund [])).weaken (by rw [norm_one]; payfund [fee.trace])

namespace Grid

/-- Local representative on a balanced patch and state input. -/
def tile (g : Grid) (f : R3 → X → E) (y : R3) (z : R3 × X) := f (g.atZ y z.1) z.2

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma tile_zero (g : Grid) (f : R3 → X → E) (y : R3) (a : X) :
    g.tile f y (0, a) = f y a := by simp [tile]

/-- Gevrey-2 bounds in balanced label units and state variables (on a small ball).
No state field substituted yet. -/
def Stamp (g : Grid) (f : R3 → X → E) (C : ℝ) : Prop :=
  ∀ y a, ‖a‖ ≤ C⁻¹ → ∀ k, Mark k (0, a) C (g.tile f y)

variable {g : Grid}

lemma Stamp.slice {C : ℝ} {f : R3 → X → E} (hf : g.Stamp f C) (hC : 0 < C)
    (y : R3) (ha : ‖x‖ ≤ C⁻¹) : Mark k x C (f y) := by
  let m := ContinuousLinearMap.inr ℝ R3 X
  have hm : ‖m‖ ≤ 1 := opNorm_le_one_iff.mpr fun u => by simp [m]
  simpa [m] using (hf y x ha k).precomp m (z := x)
    (mul_le_of_le_one_left (inv_nonneg.mpr hC.le) hm)

lemma Stamp.lip {C : ℝ} {f : R3 → X → E} (hf : g.Stamp f C) (hC : 0 < C)
    (y : R3) {a b : X} (ha : ‖a‖ ≤ C⁻¹) (hb : ‖b‖ ≤ C⁻¹) :
    ‖f y a - f y b‖ ≤ C ^ 2 * ‖a - b‖ := by
  have j (x : X) (hx : x ∈ closedBall (0 : X) C⁻¹) : Mark 1 x C (f y) :=
    hf.slice hC y (mem_closedBall_zero_iff.mp hx)
  simpa [sq] using JetBoundOn.norm_sub_le j (by positivity) le_rfl (convex_closedBall ..)
    (mem_closedBall_zero_iff.mpr ha) (mem_closedBall_zero_iff.mpr hb)

lemma Good.stamp {f : R3 → X → E} {C : ℝ} (h : g.Good) (hC : 0 ≤ C)
    (cold : ∀ y, g.b.hot y < 0.81 → ∀ a, f y a = 0)
    (hot : ∀ y ∈ g.warm, ∀ a, ‖a‖ ≤ C⁻¹ → ∀ k, Mark k (0, a) C (g.tile f y)) :
    g.Stamp f C := by
  intro y a ha k
  by_cases hy : g.b.hot y < 0.805
  · refine (JetBoundAt.zero.weaken hC).congr ?_
    have ht : Tendsto (fun z : R3 × X => g.atZ y z.1) (𝓝 (0, a)) (𝓝 y) := by
      simpa using (((g.atZ_cont y).comp' continuous_fst).continuousAt (x := ((0 : R3), a))).tendsto
    filter_upwards [ht.eventually (h.isCold hy)] with z hz using cold _ hz _
  · exact hot y (mem_of_mem_nhds (h.isWarm (le_of_not_gt hy))) a ha k

end Grid

lemma partial_snd {f : E × X → F} {e : E} (h : DifferentiableAt ℝ f (e, x)) (b : X) :
    fderiv ℝ (fun x => f (e, x)) x b = fderiv ℝ f (e, x) (0, b) := by
  change fderiv ℝ (f ∘ Prod.mk e) x b = _
  rw [(h.hasFDerivAt.comp x ((hasFDerivAt_const e x).prodMk (hasFDerivAt_id x))).fderiv]
  rfl

lemma jet_id_small {A r : ℝ} (h : ‖x‖ + max 0 r ≤ A) :
    JetBoundAt k 2 r (fun x => x) x A :=
  JetBoundAt.id.weaken h

end

namespace Grid.Good

variable {g : Grid} (h : g.Good)
include h

lemma raw_stamp : g.Stamp g.raw (g.cash 120000) := by
  refine h.stamp (by payfund []) (fun y hy => by rw [h.raw_cold hy]; exact fun _ => rfl) ?_
  intro y hy a ha k
  let s (z : R3 × GS) := z.1 + jump z.2
  have backEq (z : R3 × GS) : g.back (g.atZ y z.1) z.2 = g.atZ y (s z) := by
    simp [atZ, back, s, add_assoc]
  have idj : JetBoundAt k 2 (g.cash 117000)⁻¹ (fun x => x) ((0 : R3), a) (g.cash 116000)⁻¹ :=
    jet_id_small (by simp; payfund [ha])
  -- Patch increments to the shifted point, on joint inputs.
  have js : JetBoundAt k 2 (g.cash 117000)⁻¹ s (0, a) 1 :=
    (idj.fst.add ((idj.snd.map GS.s).smul (JetBoundAt.const ez)).neg).weaken
      (by payfund [GS.norm_s_le, norm_ez])
  have jz := (h.patch_jet hy js.norm_le k).comp (f := s) js

  have jy := (h.patch_jet hy (z := 0) (by simp) k).comp (f := Prod.fst)
    (x := (0, a)) (idj.fst.weaken (by payfund []))
  have jb := (h.brush_jet χ hy k).comp (f := Prod.fst)
    (x := (0, a)) (idj.fst.weaken (by payfund []))
  have hw : g.cash 115000 ≤ g.cash 117000 := by payfund []
  refine (starter_mark h.fee (jb.weaken hw) ((jz.fst.sub jy.fst).weaken (by payfund []))
    (jy.snd.snd.weaken hw) (jz.snd.fst.weaken hw) (jz.snd.snd.weaken hw)
    (idj.snd.weaken (by payfund []))).congr ?_
  exact Eventually.of_forall fun z => by
    dsimp only [tile, raw, patch, view]
    rw [backEq, focus, focus, focus, ← smul_sub, sub_sub_sub_cancel_right]

lemma sym_stamp : g.Stamp g.sym (g.cash 130000) := by
  refine h.stamp (by payfund []) (fun _ => h.sym_cold) ?_
  intro y hy s hs k
  let q (z : R3 × State) := (z.1, z.2.1)
  have hs1 : ‖s.1‖ ≤ (g.cash 130000)⁻¹ := (le_max_left ..).trans hs
  have hs2 := hs1.trans (show _ ≤ (g.cash 120000)⁻¹ by payfund [])
  have idj : JetBoundAt k 2 (g.cash 128000)⁻¹ (fun x => x) ((0 : R3), s) (g.cash 127000)⁻¹ :=
    jet_id_small (by simp; payfund [hs])
  have jq : JetBoundAt k 2 (g.cash 128000)⁻¹ q (0, s) (g.cash 126000)⁻¹ :=
    (idj.fst.prodMk idj.snd.fst).weaken (by payfund [])
  have j := h.raw_stamp y s.1 hs2 (k + 1)

  -- For inversion, smallness from value at zero on a smaller ball.
  have jsmall : JetBoundAt k 2 (g.cash 126000)⁻¹ (g.tile g.raw y) (0, s.1) (g.cash 1)⁻¹ := by
    have l := h.raw_stamp.lip (by payfund []) y hs2 (b := 0) (by rw [norm_zero]; payfund [])
    rw [h.raw_zero, sub_zero, sub_zero] at l
    have jk := j.order (Nat.le_succ _)
    refine (jk.tighten (by payfund []) (by payfund [])).weaken ?_
    rw [tile_zero]
    payfund [hs1, l]

  -- Now estimate parameter tangents as entries of the symbol,
  -- still as a function of joint inputs.
  have jt : Mark k (0, s) (g.cash 128000) (g.tile g.tan y) := by
    have jd := j.fderiv_quarter (by payfund [])
    have jc := (jd.shrink (show (g.cash 126000)⁻¹ ≤ _ by payfund [])).comp
      (f := q) (x := (0, s)) jq
    refine ((jc.clm_apply (JetBoundAt.zero.prodMk idj.snd.snd)).weaken (by payfund [])).congr ?_
    filter_upwards [jq.smooth.continuousAt.eventually (j.smooth.eventually (by simp))] with z hz
    exact partial_snd (f := g.tile g.raw y) (hz.differentiableAt (by simp)) _
  have jb := (h.brush_jet β hy k).comp (f := Prod.fst)
    (x := (0, s)) (idj.fst.weaken (by payfund []))
  have jy := (h.patch_jet hy (z := 0) (by simp) k).comp (f := Prod.fst)
    (x := (0, s)) (idj.fst.weaken (by payfund []))
  have hw : g.cash 115000 ≤ g.cash 128000 := by payfund []
  exact coat_mark h.fee (jsmall.comp (f := q) (x := (0, s)) jq) jt (jb.weaken hw)
    ((JetBoundAt.const g.S).weaken (by payfund [h.sNorm])) (jy.snd.snd.weaken hw)

lemma ref_stamp : g.Stamp g.refSym (g.cash 130000) := by
  refine h.stamp (by payfund []) (fun _ => h.ref_cold) ?_
  intro y hy s hs k
  have idj : JetBoundAt k 2 (g.cash 130000)⁻¹ (fun x => x) ((0 : R3), s) (g.cash 115000)⁻¹ :=
    jet_id_small (by simp; payfund [hs])
  have jb := (h.brush_jet χ hy k).comp (f := Prod.fst) (x := (0, s)) idj.fst
  have jy := (h.view_jet hy (z := 0) (by simp) k).comp (f := Prod.fst)
    (x := (0, s)) (idj.fst.weaken (by payfund [h.deep]))
  exact (jb.fst.smul (jy.fst.prodMk jy.snd.fst)).weaken (by payfund [])

end Grid.Good

namespace Grid

/-- Abstract conditions for symbol calculus. Applies to `sym` and `refSym`. -/
structure Symbol (g : Grid) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → State → E) : Prop where
  per : ZPer g.per f
  cold : ∀ {y}, g.b.hot y < 0.81 → ∀ s, f y s = 0
  stamp : g.Stamp f (g.cash 130000)

lemma Good.symbol {g : Grid} (h : g.Good) :
    g.Symbol g.sym :=
  ⟨h.sym_per, h.sym_cold, h.sym_stamp⟩

lemma Good.reference {g : Grid} (h : g.Good) :
    g.Symbol g.refSym :=
  ⟨h.ref_per, h.ref_cold, h.ref_stamp⟩

end Grid

end VorticityPreparation.LayerGeneration.Reg

end

end OAI.MathematicalPhysics.NavierStokes
