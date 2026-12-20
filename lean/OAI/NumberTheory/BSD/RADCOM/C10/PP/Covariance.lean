module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Observable
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Theory
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Representation
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Erase
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Lip
import OAI.NumberTheory.BSD.RADCOM.HMat.DetCalculus
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.PP
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

variable {s : Kit} {I : Type} [Fintype I] {P : Pins I} {Y Z : s.N.Ob}

attribute [local wt] Desk.core_le

def value {s : Kit} {I : Type} [Finite I] {P : Pins I}
    (u : Ctx P → s.N.Cut) (c : Ctx P) : ℝ :=
  len (u c) / len (c.core s)

theorem value_modular (u v : Ctx P → s.N.Cut) (c : Ctx P) :
    value (u ⊓ v) c + value (u ⊔ v) c = value u c + value v c := by
  unfold value
  rw [Pi.inf_apply, Pi.sup_apply, ← add_div, ← add_div, len_val]

section

variable [s.AtomLaw] [s.RankLaw]

theorem Represented.invariant {u : Ctx P → s.N.Cut}
    (hu : Represented s Y u) : Invariant (value u) where
  iso {c _} e := by
    have := hu.well.bound_full c
    rwₒ [value, value, hu.equivariant e, ← e.map_core s, Mono.len_map, Mono.len_map]
  prod {a c _} k h ha := by
    rw [value, value, hu.product k h, k.core s,
      Cut.len_mul (a.core_le s) (hu.well.bound_full c),
      Cut.len_mul (a.core_le s) (c.core_le s),
      mul_div_mul_left _ _ (Desk.len_core_pos s ha).ne']
  anti e :=
    let ⟨_, _, _, _, _, k, h⟩ := e.witness
    k.len_div_le s e.pos (hu.well.bound_full _) (hu.bound _) (hu.adds_le k h)

namespace Form
variable {u : Ctx (Pins.empty I) → s.N.Cut}

theorem invariant (hu : Form s Y u) : Invariant (value u) := by
  have h := Represented.of_form (Pins.empty I) hu
  have e : (PinSplit.all (Pins.empty I)).left = .refl _ :=
    PinEmb.ext rfl (Function.Embedding.ext fun i => Empty.elim i)
  rw [e] at h
  exact h.invariant

omit [s.AtomLaw] in
variable (s) in
theorem controlled_sectionCut {B : Atom I} (hb : B.Clean) :
    Controlled (value (fun c : Ctx (Pins.empty I) => c.sectionCut s c.incl.anc B)) := by
  let u (c : Ctx (Pins.empty I)) := c.sectionCut s c.incl.anc B
  let g := s.vol B.bg ∘ B.res s.a
  have hg (c : Ctx (Pins.empty I)) (h : c.P.base.PosDef) :
      value u c = g (c.seen c.incl.anc) := by
    let j := c.joint c.incl.anc B (hb.sep _)
    rw [value, div_eq_iff (Desk.len_core_pos s h).ne', mul_comm]
    exact s.len_joint j h
  have hs : ContDiff ℝ 1 (B.res s.a) := by unfold Atom.res; fun_prop
  refine ⟨g, (s.locallyLipschitz_vol _).comp hs.locallyLipschitz,
    fun c d e => ?_⟩
  change value u c - value u d ≤ _
  rw [hg c e.pos_left, hg d e.pos]

theorem controlled_map (hu : Form s Y u) (hc : Controlled (value u))
    {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) :
    Controlled (value fun c => ((c.board s).id * f).map (u c)) := by
  obtain ⟨rfl,rfl⟩ := hf
  have hk := hu.inf (.external I f.ker_le_full)
  refine hc.summand ?_ hk.invariant
  intro c
  have := hu.well.bound_full c
  rwₒ [value, value, value, ← add_div, Pi.inf_apply,
    Arr.ker, mul_comap_cut (c.core_le s) bot_le, mul_bot_cut, comap_bot, ← inf_assoc,
    inf_eq_left.mpr (hu.well.bound c), len_map_add]

theorem controlled (hu : Form s Y u) : Controlled (value u) := by
  induction hu using Form.induction with
  | sectionCut B hb => exact controlled_sectionCut s hb
  | inf hu hv ihu ihv =>
    exact (ihu.add ihv).summand (value_modular _ _) (hu.sup hv).invariant
  | sup hu hv ihu ihv =>
    exact (ihu.add ihv).summand
      (fun c => (add_comm ..).trans (value_modular _ _ c)) (hu.inf hv).invariant
  | amp Z hu ih =>
    refine ih.mul Z.rk_nonneg fun c => ?_
    rw [value, value, Cut.len_mul (hu.well.bound_full c) le_rfl, len_full, mul_div_right_comm]
  | map hf hu ih => exact hu.controlled_map ih hf

end Form
end

/-! ## General display: uninstall -/

/-- Covariance and mass ratio are smooth. -/
theorem ll_uninstall (P : Pins I) (a : ℕ) {f : HMat I → ℝ}
    (hf : LocallyLipschitzOn {X | (Pins.empty I).Legal X} f) :
    LocallyLipschitzOn {X | P.Legal X}
      (fun X => f (P.before X) / (P.res (P.before X)).det ^ a) := by
  refine LipAt.locallyLipschitzOn fun X (h : P.Legal X) => ?_
  have hb : ContDiffAt ℝ 1 P.before X :=
    (P.precision_add_pos h.pos).contDiffAt_inv.comp X
      (h.pos.contDiffAt_inv.add contDiffAt_const)
  have hl := hf.lipAt ((Pins.isOpen_legal _).mem_nhds ((PinSplit.all P).legal_before h))
  have hr : ContDiff ℝ 1 P.res := by unfold Pins.res; fun_prop
  have hp := P.res_before_pos h.pos
  have hm : ContDiffAt ℝ 1 (fun Y => ((P.res (P.before Y)).det ^ a)⁻¹) X :=
    (((HMat.contDiffAt_det hp.isUnit).comp X (hr.contDiffAt.comp X hb)).pow a).inv
      (pow_ne_zero _ hp.det_pos.ne')
  simpa only [div_eq_mul_inv] using (hl.comp hb.lipAt).mul hm.lipAt

section
variable [s.AtomLaw] [s.RankLaw] (g : Geometry)
include g

theorem Represented.descent {u : Ctx P → s.N.Cut}
    (hu : Represented s Y u) :
    ∃ f, Reads (value u) f ∧ LocallyLipschitzOn {X | P.Legal X} f := by
  let α : P.J ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  obtain ⟨v, hv, ev⟩ := hu.formula α
  obtain ⟨f, hf, hl⟩ := g.descent hv.invariant hv.controlled
  refine ⟨_, ?_, ll_uninstall P s.a hl⟩
  intro d X w h
  obtain ⟨d', ⟨e⟩, hc⟩ := d.exists_iso_colors α
  let j := d'.pairRaw hc
  have w₀ := j.weighs_before (w.iso e)
  beta_reduce
  rw [← hu.invariant.iso e, ← hf w₀ ((PinSplit.all P).legal_before h),
    value, value, ev _ _ j, j.len_core s w₀ (P.res_before_pos h.pos), div_div]

theorem rank (U : Term s P Y) {c : Ctx P} {X}
    (w : c.Weighs X) (h : P.Legal X) :
    len (U.eval c) = len (c.core s) * U.rk X := by
  obtain ⟨f, hf, _⟩ := (Represented.of_term U).descent g
  have : ∃ r, ∀ d : Ctx P,
      d.Weighs X → len (U.eval d) = len (d.core s) * r := by
    refine ⟨f X, fun d wd => ?_⟩
    rw [mul_comm]
    exact (div_eq_iff (Desk.len_core_pos s wd.pos).ne').mp (hf wd h)
  exact Classical.epsilon_spec this c w

theorem reads_rk (U : Term s P Y) : Reads (value U.eval) U.rk := by
  intro c X w h
  rw [value, div_eq_iff (Desk.len_core_pos s w.pos).ne', mul_comm]
  exact rank g U w h

theorem ll (U : Term s P Y) : LocallyLipschitzOn {X | P.Legal X} U.rk := by
  obtain ⟨f, hf, hl⟩ := (Represented.of_term U).descent g
  refine LipAt.locallyLipschitzOn fun X (hx : P.Legal X) =>
    (hl.lipAt ((P.isOpen_legal).mem_nhds hx)).congr ?_
  filter_upwards [hx.eventually] with _ h
  obtain ⟨_, w⟩ := g.exists_ctx h
  rw [← hf w h, reads_rk g U w h]

variable (s I) in
theorem rankLaws : RankLaws s I where
  exists_ctx := g.exists_ctx
  core_pos w := Desk.len_core_pos s w.pos
  rank := rank g
  anti U := g.anti (Represented.of_term U).invariant (reads_rk g U)

end

public theorem theory_of_geometry (g : Geometry) : PPTheory where
  law s _ := law s
  rank s _ _ := ⟨fun I _ => rankLaws s I g⟩
  ll _ _ _ := ⟨ll g⟩

end OAI.NumberTheory.BSD.RADCOM.C10.PP
