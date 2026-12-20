module

public import OAI.NumberTheory.BSD.C13.Realize.Freeze
public import OAI.NumberTheory.BSD.C13.Realize.Glass
public import OAI.NumberTheory.BSD.C13.Renew.Energy
public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C07.Profile.API
import OAI.NumberTheory.BSD.C08.Ext.VerticalRed
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C12.BLex.XPProperties

/-!
# Profile dose at a frozen diagonal

Calculate quotient increments in an exterior-product family,
by transporting a vertical-extension bag projection.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C13.Realize
open ShaFiniteness Stage Obj AC AG MeasureTheory

variable {X : Case} {S T : ArithSys} {G : PhaseGroup} {e : S.Ext T}
  {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}
  (v : VerticalExt X.E (lam X) R R' (e.plus.map X.E) T.k)
  (F : BSD.Mixed.Bank X T) {d : ℕ} (L : Layout X d)

variable [BagAPI]

private theorem proj_ker (σ : VerticalSlot R) :
    ((v.projHom σ).eval 0).fiber.ker =
      (v.slotIso σ.toFull).fiber.hom.comap
        ((v.renew.obj σ.x).masks.slotKer σ.B σ.w (σ.K.profile σ.B)) := by
  have law := (v.renew.obj σ.x).base.bagLaw (v.renew.bagGood _ _ _ σ.good)
  have k := congrArg (fun f => (Bundle.Hom.fiber f).ker) (v.projHom_slotIso σ)
  rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, Bundle.Iso.hom_fiber, Bundle.Iso.hom_fiber,
    Obj.Hom.ker_comp, Iso.ker_hom, Obj.Hom.ker_comp, law.ker_bagProj] at k
  exact k

variable [Masks.InterpolationAPI]

private theorem slot_rank (σ : VerticalSlot R) :
    σ.bag.rank = σ.x.x.rho * (σ.K.profile σ.B).mass :=
  ((σ.x.base.bagLaw σ.good).rank_law _).trans (σ.x.good.rho_mul_mass _)

private theorem energy {j} (h : v.Energy F j) (hl : L.dir = j) (σ : VerticalSlot R)
    {U} (hu : GoodWidthIn L.free U) :
    σ.bag.rank * ((v.slot σ).box L.free (F.aux L.refs)).score U =
      σ.x.x.rho * ∫ z, L.lamp.g z.mark U ∂((LayerLaw.haar G).project (σ.K.profile σ.B)) := by
  rcases σ.bag.rank_nonneg.eq_or_lt with r|r
  · rw [← r, zero_mul]
    have e := (slot_rank σ).symm.trans r.symm
    rcases mul_eq_zero.mp e with a|a
    · rw [a, zero_mul]
    · have z : (LayerLaw.haar G).project (σ.K.profile σ.B) = 0 := by
        rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff,
          LayerLaw.project_real_univ, LayerLaw.mass_haar, a]
      rw [z, integral_zero_measure, mul_zero]
  exact h L hl σ.x σ.good _ r hu

variable [BSD.Mixed.PureAPI] [BLex.ScoreAPI]
  [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]
  [MarkAPI] [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI]

/-- Dose for a glass in a stage exterior product.
At the frozen vertical width, we require that each cut
is the vertical-slot profile kernel tensored with full references. -/
public theorem dose {j} (h : v.Energy F j) (hl : L.dir = j)
    {V : BLex (widthChart X.E (vScope X d)) T.A}
    {H : BLex (widthChart X.E L.stage) T.A} (p : BLex.IsBox₂ V (F.aux L.refs) H)
    {D} (hd : GoodWidthIn (vScope X d) D) (x : MObj R) (B : Box) (w : ℝ)
    (o : Offset V (v.slot (.full x B w)) D)
    {c : Cost G} (O : Glass c B H)
    (g : ∀ u : Shade c B, x.masks.BagGood B (.part u.p))
    (cut : ∀ u : Shade c B,
      (p.splitTo L.parts_stage D 0 D hd .zero (add_zero _).symm).fiber.hom.map
        ((O.cut u).eval D) =
      (((o.iso .zero (add_zero _).symm).trans (v.slotIso (.full x B w))).fiber.hom.comap
        ((v.renew.obj x).masks.slotKer B w u.p)) ⊗ₛ ⊤) :
    O.Dose L.lamp D x.x.rho := by
  have each (u : Shade c B) :
      O.rank u D = x.x.rho * u.p.mass ∧
      ∀ (I M : Width), GoodWidthIn L.free I → GoodWidthIn L.free M →
        O.mass u (D + (I + M)) - O.mass u (D + I) =
          x.x.rho * ∫ z, L.lamp.g z.mark M ∂(LayerLaw.haar G).project u.p := by
    let σ : VerticalSlot R := ⟨x, B, _, w, g u⟩
    let Q := (v.slot σ).box L.free (F.aux L.refs)
    let y : BLex.IsBox₂ (v.slot σ) (F.aux L.refs) Q :=
      (L.parts_free.canBBox T.k (v.linear_slot σ) (F.aux_linear L.refs_uniform)).isBox
    have er := F.aux_exact L.refs_uniform
    have ev := v.exact_slot σ
    have e := y.exact (L.parts_free.boxOK _) ev er
    have r : Q.base.rank = σ.bag.rank := by
      rw [y.base.rank_eq, Bundle.rank_tens, ← ev.rank_eval 0, ← er.rank_eval 0,
        F.aux_rank L.refs_uniform .zero, mul_one]
      exact v.rank_eval_zero _ _ _ _ σ.good
    -- Transport the quotient.
    have read {I} (hi : GoodWidthIn L.free I) :
        Reads (H.eval (D+I)) ((O.cut u).eval (D+I)) (Q.eval I) := by
      refine freeze L.parts_stage L.parts_free (parts_v X d).right L.parts_stage'.right
        p y hd o (v.exact_slot _) ev er (v.projHom σ) (v.projHom_surjective σ) _ ?_ hi
      rw [proj_ker]
      exact cut u
    constructor
    · have a : O.rank u (D+0) = (Q.eval 0).rank := (read .zero).rank
      rw [add_zero, e.rank_eval, r] at a
      exact a.trans (slot_rank σ)
    · have m {I} (hi : GoodWidthIn L.free I) :
          O.mass u (D+I) = Q.base.mass + σ.bag.rank * Q.score I := by
        rw [← r, ← e.mass_eval hi]
        exact (read hi).mass
      intro I M hi hm
      rw [m hi, m (hi.add hm), map_add, mul_add, ← add_assoc, add_sub_cancel_left]
      exact energy v F L h hl σ hm
  refine ⟨fun u => (each u).1, fun u I M => ?_⟩
  rw [L.lamp_scope]
  exact (each u).2 I M

end OAI.NumberTheory.BSD.C13.Realize
