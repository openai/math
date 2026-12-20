module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Platen
public import OAI.NumberTheory.BSD.RADCOM.C10.Spectator.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Pressure
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Visible
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift

/-!
# Platen

Close record visibility and apply recovery and spectator stability.
Extract natural root evaluations.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Filter

set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace Portfolio.Record.Presses
variable {s : Kit} {Ω : Samples} {I : Type 1} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  {p : Portfolio s Ω I}
  {G : Sheet} [G.Length] [G.Tensor] [G.Rectangle] [G.Ranked] [G.ProductLength]
  {Φ : s.N.Map G} [Φ.PP] [Φ.Sym]
  {r : p.Record Φ} {S : Slots Φ} (h : r.Presses S)
  {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J] [Nonempty C] [Nonempty C'] [Nonempty J]
  {y z : Φ.Link} {U V : G.Cut}
include h

variable [s.Law] {D : Type} [Fintype D] [Nonempty D]

theorem input (a : D ↪ C) (y) : (S.read a y).Input (S.host C y).full where
  visible_le hU := h.vis_le hU
  visible_host := h.vis_host C y
  visible_bot := h.vis_bot C y
  visible_sup hU hV := h.vis_sup hU hV
  visible_inf hU hV := h.vis_inf hU hV
  visible_closed := h.vis_closed C y
  full _ := h.full _ _
  deg_nonpos hU := h.deg_nonpos hU
  deg_host _ := h.deg_host _ _
  reg_smul hU hc x := by
    dsimp only [Slots.read]
    rw [QMat.mul_smul]
    exact h.smul_reg hU hc
  deg_smul hU hx hc := by
    dsimp only [Slots.read]
    rw [QMat.mul_smul]
    exact (h.smul_deg hU hx hc).2

theorem run_le (a : D ↪ C) (y) {i j : I} (hij : i ≤ j) :
    (r.run a y).Le i j :=
  ⟨(p.step hij).ext a y.src, h.lift hij y⟩

theorem run_law (hp : p.Law) (a : D ↪ C) (y) :
    (r.run a y).Law (S.read a y) (S.host C y).full where
  toInput := h.input a y
  nonempty := inferInstanceAs (Nonempty I)
  directed i j := by
    obtain ⟨k, hi, hj⟩ := exists_ge_ge (α := I) i j
    exact ⟨k, h.run_le a y hi, h.run_le a y hj⟩
  cofinal i _ e := by
    obtain ⟨j, hij, f, hf⟩ := hp.absorb (a := a) (Y := y.src) (i := i) e
    refine ⟨j, f, fun T => ?_⟩
    exact (congrArg ((r.eval j).atWord C y) (hf.lift_eq T)).trans (h.lift hij y T)
  bot i := (h.natural i).bot C y
  top i := (h.natural i).top C y
  inf i := (h.natural i).inf y
  sup i := (h.natural i).sup y
  rank i := h.len a i y
  visible i := h.vis_eval i y
  dense _ hU := h.mem_vis hU
  pressure i x _ hv := h.exact_P a i y x hv

theorem stageLaw (hp : p.Law) : r.StageLaw S where
  toCoherent := h.toCoherent
  law := h.run_law hp

omit [G.Ranked] in
theorem slotsLaw [SpectatorService] [s.CostLimit] [s.Recovery]
    [G.Ab] [G.Biexact] [G.Complete] (hp : p.Law) : S.Law where
  rk := h.rk
  read a y := (Kit.Recovery.out (h.run_law hp a y)).toLaw
  continuous_P := h.continuous_P
  scale_P := h.scale_P

  vis_coeff := h.vis_coeff
  vis_map hf hU := h.vis_map hf hU
  vis_comap hf hV := h.vis_comap hf hV
  vis_rename e _ _ hU := h.vis_rename e hU
  vis_amp z _ hU := h.vis_amp z hU
  vis_peel e _ _ _ _ hU hV := h.vis_peel e hU hV
  stable z := SpectatorService.stable (h.stageLaw hp) z

end Portfolio.Record.Presses

namespace Portfolio.Record.StageLaw

variable {s : Kit} {I : Type 1} [Preorder I] {G : Sheet} [G.Length] [G.Tensor] [G.Rectangle]
    {Φ : s.N.Map G} [Φ.PP] [Φ.Sym] {S : Slots Φ}

theorem extract_prog {Ω : Samples} {p : Portfolio s Ω I} {r : p.Record Φ}
    (h : r.StageLaw S) {g} {i} (hg : p.prog i = g) :
    ∃ e : g.Eval Φ, e.Natural S.M ∧
      ∀ {C D : Type} [Fintype C] [Fintype D] (a : D ↪ C) (y : Φ.Link),
        (r.run a y).Contains (g.stage a y.src) (e.atWord C y) := by
  subst g
  refine ⟨r.eval i, h.natural i, ?_⟩
  intro C D _ _ a y
  exact ⟨i, .refl _, fun T => congrArg ((r.eval i).atWord C y) (Stage.Ext.refl_lift T)⟩

theorem extract_root (g : Root s) {p : Portfolio s g.Ω I} {r : p.Record Φ}
    (h : r.StageLaw S) {i} (hg : p.prog i = g.prog) :
    ∃ e : SlotEval g Φ, e.Natural S ∧ e.RunOK S := by
  obtain ⟨e, he, hc⟩ := h.extract_prog hg
  refine ⟨⟨e.atWord⟩, ?_, ?_⟩
  · exact
      { eval_ext := he.exterior
        eval_cyl := by
          intro C J _ _ _ _ f y T
          -- Regard the cylinder as peel with second coefficient 1,
          -- changing the map codomain along mul_one.
          exact (congrArg (fun z : Φ.Link => e.atWord J z
            (((T.lift (g.geo.P.repeatEmb f)).amp (g.Cf.letter (Rest f) 1)).map
              _ (g.Cf.extract f y.src).inv)) (mul_one y).symm).trans
              (he.peel (Rest.split f) y 1 T)
        eval_image := he.image
        eval_amp := he.amp }
  · intro C D _ _ _ _ a y
    exact ⟨r.run a y, h.law a y, hc a y⟩

end Portfolio.Record.StageLaw

public theorem platen [SpectatorService] : Platen where
  close := by
    intro s _ _ _ Ω I _ _ _ p hp G _ _ _ _ _ _ _ _ Φ _ _ _ _ r S h
    exact ⟨h.stageLaw hp, h.slotsLaw hp⟩
  root := by
    intro s g I _ p G _ _ _ _ _ _ _ Φ _ _ _ _ r S h i hg
    exact h.extract_root g hg
