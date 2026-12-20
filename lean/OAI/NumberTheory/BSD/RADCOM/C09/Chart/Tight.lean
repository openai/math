module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import Mathlib.Tactic.LinearCombination

/-!
# Tight maps and cancellation

If `g` is a tight mono, postcomposition by `g` preserves and reflects
rationality, poles, integrality and tightness. Dually, precompose with
a tight epi.

See also degree rules for tight maps in Basic.lean.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Sheet.Ob Sheet.Arr

variable {G : Sheet} {f g : G.Arr}

namespace Sheet.Arr.On
variable {X Y Z : G.Ob}

theorem graph_comp_map (hg : g :ₒ Y ⟶ Z) (hf : f :ₒ X ⟶ Y) :
    (g ⊚ f).graph = (X.id ⊞ g).map f.graph := by
  rwₒ [graph, graph, ← im_comp, plus_pair, id_comp, src_comp]

theorem graph_comp_comap (hg : g :ₒ Y ⟶ Z) (hf : f :ₒ X ⟶ Y) :
    (g ⊚ f).graph = (f ⊞ Z.id).comap g.graph := by
  have on : g ⊚ f :ₒ X ⟶ Z := by wt
  refine Cut.ext_zip on.graph_le_full (by wt) ?_
  intro x hx y hy
  have hi : Z.id :ₒ Z ⟶ Z := by wt
  rw [on.zip_mem_graph hy, comp_apply, mem_comap, and_iff_right (by wt), hf.plus_zip hi,
    id_apply hy, hg.zip_mem_graph hy]

end Sheet.Arr.On

namespace Chart
variable {S : Shell G} {c : Chart S ℝ} {A B C : S.F}

section Post

theorem Rational.rational_post (hg : c.Rational B C g) (hc : c.Law)
    (m : g.Mono) (tgt : f.tgt = S.η B) :
    c.Rational A C (g ⊚ f) ↔ c.Rational A B f := by
  refine ⟨fun h => ?_, hg.comp hc⟩
  have on : f :ₒ S.η A ⟶ S.η B := ⟨h.on.src, tgt⟩
  refine ⟨h.ok_src, hg.ok_src, on, ?_⟩
  have hr := (hc.integral_id h.ok_src).toRational.plus hc hg
  rw [← hr.reg_map_mono hc ((iso_id _).mono.plus m)
    (by rw [S.eta_plus]; exact on.graph_le_full), ← hg.on.graph_comp_map on]
  exact h.reg

namespace Tight
variable (hg : c.Tight B C g) (hc : c.Law) (m : g.Mono)
include hg hc m

theorem pole_post_eq (hf : c.Rational A B f) :
    c.pole A C (g ⊚ f) = c.pole A B f := by
  have hr := (hc.isom_id hf.ok_src).toTight.plus hc hg
  rw [pole, hg.on.graph_comp_map hf.on, hr.deg_map_mono hc ((iso_id _).mono.plus m) hf.reg]
  rfl

theorem integral_post (tgt : f.tgt = S.η B) :
    c.Integral A C (g ⊚ f) ↔ c.Integral A B f := by
  refine ⟨fun h => ?_, hg.toIntegral.comp hc⟩
  have hf := (hg.rational_post hc m tgt).mp h.toRational
  exact ⟨hf, (hg.pole_post_eq hc m hf).symm.trans h.pole_eq⟩

private theorem ker_im_post (hf : c.Rational A B f) :
    c.deg A (g ⊚ f).ker + c.deg C (g ⊚ f).im = c.deg A f.ker + c.deg B f.im := by
  have := hg.on
  have := hf.on
  rwₒ [ker_comp, m.ker, im_comp, hg.deg_map_mono hc m (hf.im hc)]
  rfl

theorem comp_mono (hf : c.Tight A B f) :
    c.Tight A C (g ⊚ f) :=
  ⟨hg.toIntegral.comp hc hf.toIntegral, (hg.ker_im_post hc m hf.toRational).trans hf.deg_ker_im⟩

theorem tight_post (tgt : f.tgt = S.η B) :
    c.Tight A C (g ⊚ f) ↔ c.Tight A B f := by
  refine ⟨fun h => ?_, hg.comp_mono hc m⟩
  have hf := (hg.integral_post hc m tgt).mp h.toIntegral
  exact ⟨hf, (hg.ker_im_post hc m hf.toRational).symm.trans h.deg_ker_im⟩

end Tight

end Post

section Pre

theorem Rational.rational_pre (hf : c.Rational A B f) (hc : c.Law)
    (e : f.Epi) (src : g.src = S.η B) :
    c.Rational A C (g ⊚ f) ↔ c.Rational B C g := by
  refine ⟨fun h => ?_, fun hg => hg.comp hc hf⟩
  have on : g :ₒ S.η B ⟶ S.η C := ⟨src, h.on.tgt⟩
  refine ⟨hf.ok_tgt, h.ok_tgt, on, ?_⟩
  have hr := hf.plus hc (hc.integral_id h.ok_tgt).toRational
  rw [← hr.reg_comap_epi hc (e.plus (iso_id _).epi)
    (by rw [S.eta_plus]; exact on.graph_le_full), ← on.graph_comp_comap hf.on]
  exact h.reg

namespace Tight
variable (hf : c.Tight A B f) (hc : c.Law) (e : f.Epi)
include hf hc e

theorem pole_pre_eq (hg : c.Rational B C g) :
    c.pole A C (g ⊚ f) = c.pole B C g := by
  have hr := hf.plus hc (hc.isom_id hg.ok_tgt).toTight
  have ep := e.plus (iso_id (S.η C)).epi
  rw [pole, pole, hg.on.graph_comp_comap hf.on, hr.deg_comap_epi hc ep hg.reg,
    hr.deg_ker_epi ep, hc.d_plus hf.ok_src hg.ok_tgt, hc.d_plus hf.ok_tgt hg.ok_tgt]
  abel

theorem integral_pre (src : g.src = S.η B) :
    c.Integral A C (g ⊚ f) ↔ c.Integral B C g := by
  refine ⟨fun h => ?_, fun hg => hg.comp hc hf.toIntegral⟩
  have hg := (hf.rational_pre hc e src).mp h.toRational
  exact ⟨hg, (hf.pole_pre_eq hc e hg).symm.trans h.pole_eq⟩

private theorem ker_im_pre (hg : c.Rational B C g) :
    c.deg A (g ⊚ f).ker + c.deg C (g ⊚ f).im = c.d A ↔
      c.deg B g.ker + c.deg C g.im = c.d B := by
  have := hg.on
  have := hf.on
  rwₒ [ker_comp, hf.deg_comap_epi hc e (hg.ker hc), hf.deg_ker_epi e, im_comp,
    e.im, map_full]
  constructor <;> intro h <;> linear_combination h

theorem tight_pre (src : g.src = S.η B) :
    c.Tight A C (g ⊚ f) ↔ c.Tight B C g := by
  constructor
  · intro h
    have hg := (hf.integral_pre hc e src).mp h.toIntegral
    exact ⟨hg, (hf.ker_im_pre hc e hg.toRational).mp h.deg_ker_im⟩
  · intro hg
    exact ⟨hg.toIntegral.comp hc hf.toIntegral,
      (hf.ker_im_pre hc e hg.toRational).mpr hg.deg_ker_im⟩

end Tight

theorem Tight.comp_epi (hg : c.Tight B C g) (hc : c.Law) (hf : c.Tight A B f)
    (e : f.Epi) :
    c.Tight A C (g ⊚ f) :=
  (hf.tight_pre hc e hg.on.src).mpr hg

end Pre

section Equivalence

variable {X Y : G.Ob}

theorem Isom.symm (e : c.Isom A B X.id) (hc : c.Law) :
    c.Isom B A X.id := by
  have h : X.id.inv = X.id := X.iso_id.inv_eq_of_left rfl (comp_id rfl)
  exact h ▸ e.inv hc

theorem Rational.change_tgt (hf : c.Rational A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Rational A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.toRational.comp hc hf

theorem Rational.change_src (hf : c.Rational A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Rational C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp hc (e.symm hc).toRational

theorem Integral.change_tgt (hf : c.Integral A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Integral A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.toIntegral.comp hc hf

theorem Integral.change_src (hf : c.Integral A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Integral C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp hc (e.symm hc).toIntegral

theorem Tight.change_tgt (hf : c.Tight A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Tight A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.comp_mono hc e.iso.mono hf

theorem Tight.change_src (hf : c.Tight A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Tight C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp_epi hc (e.symm hc).toTight (iso_id _).epi

theorem Isom.change_tgt (hf : c.Isom A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Isom A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.comp hc hf

theorem Isom.change_src (hf : c.Isom A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Isom C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp hc (e.symm hc)

theorem Tight.isom_src (hf : c.Tight A B f) (hc : c.Law) (hf' : c.Tight C B f)
    (m : f.Mono) (x : f.src = X) :
    c.Isom A C X.id := by
  refine ⟨(hf'.tight_post hc m (show X = _ from x.symm.trans hf'.on.src)).mp ?_, iso_id X⟩
  rw [comp_id x]
  exact hf

theorem Tight.isom_tgt (hf : c.Tight A B f) (hc : c.Law) (hf' : c.Tight A C f)
    (e : f.Epi) (x : f.tgt = X) :
    c.Isom B C X.id := by
  refine ⟨(hf.tight_pre hc e (show X = _ from x.symm.trans hf.on.tgt)).mp ?_, iso_id X⟩
  rw [id_comp x]
  exact hf'

end Equivalence
end Chart
end OAI.NumberTheory.BSD.RADCOM
