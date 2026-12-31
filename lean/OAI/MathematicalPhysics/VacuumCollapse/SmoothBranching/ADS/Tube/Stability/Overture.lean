module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Blueprint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Common estimates for tube stability

The kinematics of `Trial`. By gauge, components are retarded primitives
of their exterior derivatives. In particular:

* Any of our negative norm estimates on the exterior derivative gives
  control with one derivative gained for the component.
* All first derivatives of lower components have L² size 0.
* The potential has kinetic derivative of L² size 0. (Also the
  coframe derivative satisfies some of the same bounds.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open Size.Extensions SmoothBranching.Extensions
open scoped Extensions.Matrix Toll.Tactic FilterAll Ultra.Grow

section

open Ultra _root_.Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open CEFE.FormCalc

omit [FiniteDimensional ℝ F] in
lemma extD_smul (d : Frm E →ₗ[ℝ] F) {f : Fld E} (hf : Fine f) (c : ℝ) :
    extD d (c • f) = c • extD d f := by
  let L := c • (LinearMap.id : E →ₗ[ℝ] E)
  funext x
  have e : parts (c • f) x = c • parts f x :=
    funext fun i => congrFun (hf.pdMap L.isLinear i) x
  simp only [extD, e, map_smul]
  rfl

variable [Setup]

section Tune
variable [UIdx]

/-- Equality with a retarded primitive. -/
structure Tuned (d : Frm E →ₗ[ℝ] F) (W : Wavelet F E) (f : Fld E) : Prop where
  quiet : Quiet f
  reads : slab.EqOn (W.send (extD d f)) f

namespace Tuned

variable {d : Frm E →ₗ[ℝ] F} {W : Wavelet F E} {f g : Fld E}

omit [FiniteDimensional ℝ F] in
lemma smul (hf : Tuned d W f) (c : ℝ) :
    Tuned d W (c • f) := by
  let L := c • (LinearMap.id : E →ₗ[ℝ] E)
  refine ⟨hf.quiet.map (L := L) L.isLinear, ?_⟩
  rw [extD_smul _ hf.quiet.toFine, W.send_smul (hf.quiet.extD d).toFine]
  exact fun _ hx => congrArg (c • ·) (hf.reads hx)

omit [FiniteDimensional ℝ F] in
lemma pds (hs : Span) (hf : Tuned d W f) (l : Word) :
    Tuned d W (pds l f) := by
  refine ⟨hf.quiet.pds l, ?_⟩
  rw [extD_pds _ hf.quiet.toFine, W.send_pds (hf.quiet.extD d)]
  exact hs.start.eq_pds (W.fine_send (hf.quiet.extD d).toFine) hf.quiet.toFine hf.reads l

lemma act (hs : Span) (hf : Tuned d W f) (i : Fin 4)
    {m : Mode} (hm : 0 ≤ m.radius) :
    Tuned d W ((brick i).act m f) := by
  refine ⟨(brick i).quiet_act hm hf.quiet, ?_⟩
  rw [← brick_extD _ _ _ hf.quiet, ← Wavelet.act_send,
    W.act_brick (show 0 ≤ (Mode.range reach).radius from reach_pos.le) hm i (hf.quiet.extD d)]
  exact (brick i).act_congr hm hs.start hf.reads

-- Gauge for a one-form.

lemma gauge (hs : Span) {u : Fld (Frm E)} (h : Tuned alt₁ H₂ u) :
    slab.EqOn (edge₀ (H₁.send u)) 0 :=
  fun _ hx => add_right_cancel ((cartan₁ hs h.quiet hx).trans
    ((h.reads hx).symm.trans (zero_add _).symm))

lemma one (hs : Span) {u : Fld (Frm E)} (hu : Quiet u)
    (h : slab.EqOn (edge₀ (H₁.send u)) 0) :
    Tuned alt₁ H₂ u :=
  ⟨hu, fun _ hx => by
    have e := cartan₁ hs hu hx
    rw [h hx, Pi.zero_apply, zero_add] at e
    exact e⟩

end Tuned

lemma Tuned.e {U : Fld (Frm TAlg)} (hs : Span)
    (h : Tuned alt₁ H₂ U) : Tuned alt₁ H₂ (legs ∘ U) := by
  refine .one hs (h.quiet.map (L := legs) Rules.linear.legs) ?_
  let L := Rules.linear.legs.tubeCL
  let p := Rules.linear.TAlg.e.tubeCL
  have hd : H₁.send (legs ∘ U) = fun x => p (H₁.send U x) := by
    funext x
    change H₁.send (fun x => L (U x)) x = _
    rw [H₁, H₁, contract_send _ h.quiet.toFine, map_sum,
      contract_send _ (h.quiet.lin L).toFine]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [brick_lin i L h.quiet.toFine]
    rfl
  rw [hd]
  intro x hx
  funext i
  exact (congrFun ((H₁.fine_send h.quiet.toFine).pdMap Rules.linear.TAlg.e i) x).trans
    ((congrArg p (congrFun (h.gauge hs hx) i)).trans (map_zero p))

structure Silent (v : Fld Split) : Prop where
  quiet : Quiet v
  tractor : Tuned alt₀ H₁ (Split.I ∘ v)
  connection : Tuned alt₁ H₂ (Split.U ∘ v)
  b : Tuned alt₂ H₃ (Split.b ∘ v)
  pot : Tuned alt₁ H₂ (Split.a ∘ v)

namespace Silent
variable {v : Fld Split}

lemma of_gauge (hs : Span) (hq : Quiet v) (hg : slab.EqOn (longitudinal v) 0) :
    Silent v := by
  have qI : Quiet (Split.I ∘ v) := by tollq [hq]
  have qb : Quiet (Split.b ∘ v) := by tollq [hq]
  exact
    { quiet := hq
      tractor := ⟨qI,fun _ hx => cartan₀ hs qI hx⟩
      connection := .one hs (by tollq [hq]) (fun _ hx => congrArg Split.U (hg hx))
      pot := .one hs (by tollq [hq]) (fun _ hx => congrArg Split.a (hg hx))
      b := ⟨qb, fun _ hx => by
        have e := cartan₂ hs qb hx
        rw [show edge₁ _ _ = 0 from congrArg Split.b (hg hx), zero_add] at e
        exact e⟩ }

lemma gauge (hs : Span) (h : Silent v) : slab.EqOn (longitudinal v) 0 := by
  intro x hx
  refine Prod.ext rfl (Prod.ext (h.connection.gauge hs hx) (Prod.ext ?_ (h.pot.gauge hs hx)))
  exact add_right_cancel ((cartan₂ hs h.b.quiet hx).trans
    ((h.b.reads hx).symm.trans (zero_add _).symm))

lemma smul (h : Silent v) (c : ℝ) : Silent (c • v) :=
  ⟨by tollq [h.quiet], h.tractor.smul c, h.connection.smul c, h.b.smul c, h.pot.smul c⟩

end Silent

end Tune

omit [Setup] [FiniteDimensional ℝ F] in
lemma pds_comp {L : E → F} (h : IsLinearMap ℝ L) {f : Fld E} (hf : Fine f)
    (l : Word) :
    pds l (L ∘ f) = L ∘ pds l f := hf.pdsMap h l

lemma Silent.pds [UIdx] (hs : Span) {v : Fld Split} (h : Silent v) (l : Word) :
    Silent (pds l v) := by
  have q := h.quiet.toFine
  refine ⟨h.quiet.pds _, ?_, ?_, ?_, ?_⟩
  · rw [← pds_comp Rules.linear.Split.I q]
    exact h.tractor.pds hs _
  · rw [← pds_comp Rules.linear.Split.U q]
    exact h.connection.pds hs _
  · rw [← pds_comp Rules.linear.Split.b q]
    exact h.b.pds hs _
  · rw [← pds_comp Rules.linear.Split.a q]
    exact h.pot.pds hs _

/-- Hy version. -/
def Loom (d : Frm E →ₗ[ℝ] F) (W : Wavelet F E) (f : HF E) : Prop :=
  Ev (Tuned d W f)

namespace Loom
variable {d : Frm E →ₗ[ℝ] F} {W : Wavelet F E} {f : HF E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma quiet (h : Loom d W f) : Ev (Quiet f) :=
  filter_all _ => (¡h).quiet

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma reads (h : Loom d W f) :
    Ev (slab.EqOn (W.send (extD d f)) f) :=
  filter_all _ => (¡h).reads

variable [Ready]

omit [FiniteDimensional ℝ F] in
lemma reads_pds (h : Loom d W f) (l : Word) :
    Ev (slab.EqOn (W.send (pds l (extD d f))) (pds l f)) :=
  filter_all _ => by
    rw [← extD_pds _ (¡h).quiet.toFine]
    exact ((¡h).pds ¡span l).reads

omit [FiniteDimensional ℝ F] in
lemma pd (h : Loom d W f) (i : Fin 4) :
    Loom d W (pd i f) :=
  filter_all _ => (¡h).pds ¡span [i]

variable [SlabAPI] {k : ℕ} {C : Currency} {A : Hy ℝ} {a : ℝ}

lemma reclaim (h : Loom d W f) (hm : Bond C (k+1) A (extD d f)) :
    Bond C k A f :=
  (hm.send W).eqOn h.quiet h.reads

lemma cash (h : Loom d W f) (hm : Cash (k+1) a (extD d f)) :
    Cash k a f := h.reclaim hm

lemma parts_plain (h : Loom d W f) (hm : Sea a (extD d f)) :
    Sea a (parts f) := by
  refine Surf.pi fun i => Cash.sea ((h.pd i).cash ?_)
  exact ((Cash.of_sea hm (filter_all _ => (¡h).quiet.extD d)).pd i).congr
    (filter_all _ => (extD_pds d (¡h).quiet.toFine [i]).symm)

end Loom

/-! ## The lower order part -/

abbrev Delay := Split × Two HP × Current

def rumble (u : Split) (y : Delay) : Res :=
  linger u y.1 y.2.1 y.2.2

omit [Setup] in
@[toll_rule]
lemma bi_rumble : IsBilinearMap ℝ rumble := Rules.bi.linger

def delay (u : Split) : Delay := (u,u.ell,u.J)
def delay₁ (u v : Split) : Delay := (v,ell₁ u v,J₁ u v)

omit [Setup] in
lemma low₁_eq (u v : Split) :
    low₁ u v = rumble v (delay u) + rumble u (delay₁ u v) := rfl

omit [Setup] in
lemma current_eq (e : Legs) (a : Pot) :
    waveCurrent e a = (2:ℝ)⁻¹ • JC e a a := rfl

lemma low₁_bound {u v : HF Split} {a : ℝ}
    (hu : Peak slab 0 u) (hv : Sea a v) :
    Sea a (fun x => low₁ (u x) (v x)) := by
  simp only [low₁_eq, delay, delay₁, Split.ell, Split.J, J₁, current_eq, JC]
  toll [hu,hv]

/-! ## Trial bounds -/

variable [Ready] [Pick] {u v : HF Split}

namespace Trial

lemma silent (t : Trial u v) : Ev (Silent v) :=
  filter_all _ => Silent.of_gauge ¡span ¡t.quiet ¡t.gauge

lemma tune (t : Trial u v) :
    Loom alt₁ H₂ (Split.a ∘ v) :=
  filter_all _ => (¡t.silent).pot

lemma tuneE (t : Trial u v) :
    Loom alt₁ H₂ (Split.e ∘ v) :=
  filter_all _ => (¡t.silent).connection.e ¡span

lemma loomI (t : Trial u v) :
    Loom alt₀ H₁ (Split.I ∘ v) :=
  filter_all _ => (¡t.silent).tractor

lemma loomU (t : Trial u v) :
    Loom alt₁ H₂ (Split.U ∘ v) :=
  filter_all _ => (¡t.silent).connection

lemma loomB (t : Trial u v) :
    Loom alt₂ H₃ (Split.b ∘ v) :=
  filter_all _ => (¡t.silent).b

section
omit [Ready]

lemma all (t : Trial u v) : Sea 0 v := by
  change Sea 0 (fun x => ((v x).I, (v x).U, (v x).b, (v x).a))
  toll [t.tractor,t.connection,t.b,t.pot]

lemma coframe (t : Trial u v) : Sea 2 (Split.e ∘ v) := by
  change Sea 2 (fun x => legs (v x).U)
  toll [t.connection]

end
end Trial

section
omit [Setup] [Ready] [Pick]

lemma lawI (u v : Fld Split) :
    edge₀ (Split.I ∘ v) =
      Res.E ∘ linT u v - fun x => (low₁ (u x) (v x)).E :=
  funext fun _ => (add_sub_cancel_right ..).symm

lemma lawU (u v : Fld Split) :
    edge₁ (Split.U ∘ v) =
      Res.F ∘ linT u v - fun x => (low₁ (u x) (v x)).F :=
  funext fun _ => (add_sub_cancel_right ..).symm

lemma lawB (u v : Fld Split) :
    edge₂ (Split.b ∘ v) =
      Res.G ∘ linT u v - fun x => (low₁ (u x) (v x)).G :=
  funext fun _ => (add_sub_cancel_right ..).symm

lemma lawEll (u v : Fld Split) :
    edge₂ (fun x => ell₁ (u x) (v x)) =
      Res.H ∘ linT u v - fun x => (low₁ (u x) (v x)).H :=
  funext fun _ => (add_sub_cancel_right ..).symm

end

namespace Trial

variable [SlabAPI]

lemma deriv_bounds (t : Trial u v) (h : Backdrop u)
    {a : ℝ} (hv : Sea a v) :
    Sea a (parts (Split.I ∘ v)) ∧
      Sea a (parts (Split.U ∘ v)) ∧
      Sea a (parts (Split.b ∘ v)) := by
  have hl := low₁_bound h.peak hv
  refine ⟨t.loomI.parts_plain ?_, t.loomU.parts_plain ?_, t.loomB.parts_plain ?_⟩
  · change Sea a (edge₀ (Split.I ∘ v))
    simp only [(fun [UIdx] => lawI u)]
    toll [hl, t.cleanE]
  · change Sea a (edge₁ (Split.U ∘ v))
    simp only [(fun [UIdx] => lawU u)]
    toll [hl, t.cleanF]
  · change Sea a (edge₂ (Split.b ∘ v))
    simp only [(fun [UIdx] => lawB u)]
    toll [hl, t.cleanG]

lemma coframe_pd_at (t : Trial u v) (h : Backdrop u)
    {a : ℝ} (hv : Sea a v) (i : Fin 4) :
    Sea a (pd i (Split.e ∘ v)) := by
  have hp := (t.deriv_bounds h hv).2.1
  have hl : Sea a (fun x => legs (parts (Split.U ∘ v) x i)) := by toll [hp]
  exact hl.congr (filter_all _ => ((¡t.silent).connection.quiet.toFine.pdMap Rules.linear.legs i).symm)

lemma coframe_pd (t : Trial u v) (h : Backdrop u) (i : Fin 4) :
    Sea 0 (pd i (Split.e ∘ v)) :=
  t.coframe_pd_at h t.all i

end Trial

namespace Backdrop

omit [Ready] in
lemma pot_peak (h : Backdrop u) : Peak slab 0 (Split.a ∘ u) := by
  toll [h.peak]

omit [Ready] in
lemma pot_pd (h : Backdrop u) (i : Fin 4) : Peak slab (-2) (pd i (Split.a ∘ u)) := by
  have hp : Peak slab (-2) (fun x => (parts u x i).a) := by toll [h.grad]
  exact peak_congr hp (filter_all _ => ((¡h.peak.fine).pdMap Rules.linear.Split.a i).symm)

end Backdrop
namespace Trial
variable [SlabAPI]

lemma backbeat (t : Trial u v) (h : Backdrop u) :
    Sea 0 (parts (fun x => kinetic (v x).e (u x).a)) := by
  refine Surf.pi fun i => ?_
  refine Surf.congr ?_ (filter_all _ =>
    ((¡t.coframe.fine).pdBi ¡h.pot_peak.fine Rules.bi.kinetic i).symm)
  toll [t.coframe_pd h i, h.pot_peak, t.coframe, h.pot_pd i]

lemma kinetic_bound (t : Trial u v) (h : Backdrop u) :
    Sea 0 (soundboard u v) := by
  have allEll : Sea 0 (edge₂ (fun x => ell₁ (u x) (v x))) := by
    simp only [lawEll]
    toll [t.source, low₁_bound h.peak t.all]
  have cost : Sea 0 (edge₂ (fun x => kinetic (v x).e (u x).a)) := by
    unfold edge₂
    toll [t.backbeat h]
  refine (allEll.sub cost).congr ?_
  filter_upwards [t.quiet,h.peak.fine] with _ hv hu
  have cf : Fine (fun x => kinetic (u x).e (v x).a) := by tollq [hu, hv]
  have cg : Fine (fun x => kinetic (v x).e (u x).a) := by tollq [hu, hv]
  exact sub_eq_of_eq_add (extD_add alt₂ cf cg)

end Trial

/-! ## Truncating the primitive -/

section
omit [Pick]

lemma Bond.test_twice {C : Currency} {A D : Hy ℝ} {k : ℕ} {f : HF E}
    {T : Hy (Fld E → Fld F)} {j : ℕ}
    (hf : Bond C (k+2) A f) (hT : Ev (Wire T))
    (h : ∀ (i l : Fin 4) (g : HF E), Bond C k A g → Bond C j D (T (pd i (pd l g)))) :
    Bond C j D (T f) :=
  hf.test_pd hT fun i _ hg => hg.test_pd
    (filter_all _ => (Wire.diff ¡span i).thenDo ¡hT) (h i)

omit [Ready] [FiniteDimensional ℝ E] in
lemma Wire.act [UIdx] (W : Wavelet E F) (hs : Span) {m : Mode} (hm : 0 ≤ m.radius) :
    Wire (W.act m) :=
  ⟨fun h => W.quiet_act hm h, fun hf hg => W.act_add m hf.toFine hg.toFine,
    fun _ _ => W.act_congr hm hs.start⟩

lemma Cash.run_error {f : HF E} {a c : ℝ} (hf : Cash 2 a f)
    (W : Wavelet E F) (hc : 0 < c) :
    Cash 0 (a-c) (W.send f - W.run (w^c) f) := by
  have hT : Ev (Wire (fun x => W.send x - W.run (w^c) x)) :=
    span.mono fun hs => (Wire.send W hs).sub (Wire.act W hs (m := .range _) (wppos c).le)
  apply hf.test_twice hT
  intro i j g hg
  have q : Ev (Quiet (pd i (pd j g))) := hg.quiet.mono fun h => (h.pd _).pd _
  refine ⟨filter_all _ => (¡hT).quiet ¡q, ?_⟩
  have hw := loss.of_bound (W.bound_tail_second (Λ := 0) (.of_forall le_rfl) (.of_forall (wppos c))
    ((wp_lt hc reach_pos).mono fun h => h.le) hg.quiet i j)
  have hg' : mass 0 g ≲[loss] w^a := hg.massBound
  have e : Ev (w^c * w^(a-c) = w^a) :=
    .of_forall (by intro; rw [← wp_add, add_sub_cancel])
  have hn : Ev (w^c ≠ 0) := .of_forall (wppos c).ne'
  change mass 0 _ ≲[loss] _
  ugrow [hw,hg',e,hn]

variable [SlabAPI]

lemma Bond.edge {C : Currency} {k : ℕ} {A : Hy ℝ} {f : HF E}
    (hf : Bond C k A f) (d : Frm E →ₗ[ℝ] F) :
    Bond C (k+1) A (extD d f) :=
  hf.parts.map d.isLinear

lemma Cash.edge {k : ℕ} {a : ℝ} {f : HF E} (hf : Cash k a f) (d : Frm E →ₗ[ℝ] F) :
    Cash (k+1) a (extD d f) := Bond.edge hf d

lemma Loom.short {d : Frm E →ₗ[ℝ] F} {W : Wavelet F E} {f : HF E}
    (h : Loom d W f) {a c : ℝ} (hf : Cash 1 a f) (hc : 0 < c) :
    Sea (a-c) (f - W.run (w^c) (extD d f)) :=
  ((hf.edge d).run_error W hc).sea.eqOn
    (filter_all _ => (¡hf.fine).sub (W.fine_act (.range _) ((¡hf.fine).extD d)))
    (filter_all _ => fun _ hx => congrArg (· - _) ((¡h.reads) hx))

/-- Bounds that give kinetic gauge exclusion. -/
structure Cable (f : HF (Frm E)) : Prop where
  sea : Sea 0 f
  cash : Cash 1 2 f
  tune : Loom alt₁ H₂ f

lemma Cable.short {f : HF (Frm E)} (h : Cable f) {c : ℝ} (hc : 0 < c) :
    Sea (2-c) (f - H₂.run (w^c) (edge₁ f)) :=
  h.tune.short h.cash hc

end

lemma Trial.cable (t : Trial u v) : Cable (Split.a ∘ v) :=
  ⟨t.pot,t.negA,t.tune⟩

lemma Trial.co_cable [SlabAPI] (t : Trial u v) (h : Backdrop u) (i : Fin 4) :
    Cable (pd i (Split.e ∘ v)) :=
  ⟨t.coframe_pd h i, (Cash.of_sea t.coframe t.tuneE.quiet).pd i, t.tuneE.pd i⟩

/-! ## Coefficient kit -/

section
omit [Ready] [Pick]
open Toll

abbrev Crisp (k : ℕ) : HF E → Prop := (firm k).fits

variable {k : ℕ} {f : HF E}

@[toll_rule]
lemma crispRule :
    SyntaxFor (FreeRate (Crisp (E := E) k)) (firm k).basket (fiber E)
      (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

namespace Crisp

lemma low (hf : Crisp k f) {j} (h : j ≤ k) : Crisp j f :=
  mint_relax (.refl _) h hf

lemma even (hf : Crisp k f) : Evenly k 0 f := firm_even hf

lemma peak (hf : Crisp k f) : Peak slab 0 f := hf.even.peak

lemma bound (hf : Crisp k f) {x : Hy (V 4)} (hx : Ev (x ∈ slab)) :
    ‖f x‖ ≲ 1 :=
  Budget.bound_base.mp (hf.self hx)

protected lemma pd (hf : Crisp (k+1) f) (i : Fin 4) : Crisp k (pd i f) :=
  mint_pd i (Nat.lt_succ_self _) hf

protected lemma parts (hf : Crisp (k+1) f) : Crisp k (CEFE.parts f) :=
  mint_parts (Nat.lt_succ_self _) hf

lemma post (hf : Crisp k f) {φ : E → F} (hφ : ContDiff ℝ ∞ φ) :
    Crisp k (φ ∘ f) :=
  firm_post hf hφ

lemma ceiling (hf : Crisp k f) :
    ∃ C : ℝ, Ev (∀ x ∈ slab, ‖f x‖ ≤ C) := by
  obtain ⟨_,h,_,ha⟩ := Stability.ceiling hf
  obtain ⟨C,hc⟩ := bound_one_iff.mp (Budget.bound_base.mp h)

  exact ⟨C, filter_all _ => fun x hx =>
    ((¡ha) [] (Nat.zero_le _) x hx).trans ((le_abs_self _).trans ¡hc)⟩

end Crisp

/-! Recover a strict bound from a power gain. -/

lemma crisp_gain (hf : Gain (Evenly k) 0 f) :
    Crisp k f := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨h.fine, fun l hl _ hx => Budget.bound_base.mpr ?_⟩
  have hs := wp_strict ha
  simp only [Real.rpow_zero] at hs
  exact (show _ ≺ 1 from fun g => hs ((loss.of_bound g).trans (h.est l hl hx))).bound

lemma crisp_peak_gain (hf : Gain (Peak slab) 0 f) :
    Crisp 0 f :=
  let ⟨_,ha,h⟩ := hf
  crisp_gain ⟨_,ha,even_zero h⟩

end

lemma crisp_ref : Crisp 19 refSol :=
  firm_of_tame (filter_all _ => (¡loaded).refFine) given.refTame (by decide)

lemma crisp_frame : Crisp 19 frame := by
  unfold frame
  tollq [crisp_ref]

lemma crisp_coframe : Crisp 19 (Split.e ∘ refSol) := by
  tollq [crisp_ref]

lemma crisp_det : Crisp 19 (fun x => (frame x).det) :=
  crisp_frame.post contDiff_id.matrix_det

/-! ## Perturbation of the coframe -/

omit [Ready] [Pick] [FiniteDimensional ℝ E] in
lemma peak_small {f : HF E} (hf : Gain (Peak slab) 0 f) {c : ℝ} (hc : 0 < c) :
    Ev (∀ x ∈ slab, ‖f x‖ < c) := by
  obtain ⟨a,ha,h⟩ := hf
  exact filter_all _ => fun x hx => ((¡(h.test (half_lt_self ha))) x hx).trans_lt
    ¡(wp_lt (half_pos ha) hc)

omit [Ready] in
lemma near_sail {e : HF Legs}
    (h : Gain (Peak slab) 0 (e - Split.e ∘ refSol)) {c : ℝ} (hc : 0 < c) :
    Ev (∀ x ∈ slab, dist (legsMat (e x)) (frame x) < c) := by
  have g : Gain (Peak slab) 0 (fun x => legsMat ((e - Split.e ∘ refSol) x)) := by toll [h]
  exact (peak_small g hc).mono fun hs x hx => by
    rw [dist_eq_norm]
    exact ((congrArg norm (Rules.linear.legsMat.map_sub _ _)).symm.le).trans_lt (hs x hx)

lemma near_protected {e : HF Legs}
    (h : Gain (Peak slab) 0 (e - Split.e ∘ refSol)) :
    Ev (∀ x ∈ slab, legsMat (e x) ∈ port.range) :=
  filter_all _ => fun x hx => (¡sound).inside _ _ hx
    ((¡(near_sail h sail_pos)) x hx).le

namespace Backdrop

omit [Ready] in
lemma near (h : Backdrop u) :
    Peak slab 1.9 (Split.e ∘ u - Split.e ∘ refSol) :=
  peak_congr (h.connection.map Rules.linear.legs)
    (.of_forall (funext fun _ => Rules.linear.legs.map_sub ..))

lemma protected_frame (h : Backdrop u) :
    Ev (∀ x ∈ slab, (u x).cof ∈ port.range) :=
  near_protected ⟨_,by norm_num,h.near⟩

lemma coframe_crisp (h : Backdrop u) : Crisp 0 (Split.e ∘ u) :=
  ((crisp_coframe.low (Nat.zero_le _)).add
    (crisp_peak_gain ⟨_,by norm_num,h.near⟩)).congr (.of_forall (add_sub_cancel ..))

lemma coframe_even (h : Backdrop u) : Evenly 1 0 (Split.e ∘ u) := by
  have d : Evenly 1 0 (Split.e ∘ u - Split.e ∘ refSol) :=
    (h.coldU.even.map Rules.linear.legs).congr
      (.of_forall (funext fun _ => Rules.linear.legs.map_sub ..))
  exact ((crisp_coframe.even.low (by decide : 1 ≤ 19)).add d).congr (.of_forall (add_sub_cancel ..))

end Backdrop

/-! ## Some symbol rules -/

section
omit [Setup] [Ready] [Pick]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma extD_latch (d : Frm E →ₗ[ℝ] F) {a : Fld ℝ} {f : Fld E}
    (ha : Fine a) (hf : Fine f) :
    extD d (fun x => a x • f x) = fun x =>
      d (long4 (parts a x) (f x)) + a x • extD d f x := by
  funext x
  unfold extD
  rw [← map_smul, ← map_add]
  refine congrArg d (funext fun i => ?_)
  exact pd_fun_smul (ha.diff _) (hf.diff _)

lemma d₁_long (p : V 4) (f : Frm E) :
    d₁ (long4 p f) = wedgeK p f :=
  rfl

lemma d₂_long (p : V 4) (f : Two E) :
    d₂ (long4 p f) = Lines.wedge₂ p f := by
  exact congrArg cyc (funext fun i => funext fun j => funext fun k =>
    get_map (p i • (LinearMap.id : E →ₗ[ℝ] E)).isLinear f j k)

lemma d₃_long (p : V 4) (f : Tri E) :
    d₃ (long4 p f) = contract4 p f :=
  rfl

lemma kin_edge (m : Mtx) (p : V 4) (a : Pot) :
    Wave.kin m p a = d₂ (long4 p (kinetic (colegs m) a)) :=
  (Wave.kin_eq ..).trans (d₂_long ..).symm

end

end

/-! # L¹ for the energy argument -/

section

open Ultra MeasureTheory Toll
open scoped FastInstances FastInstances.Normed Fleet

variable [Setup] {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

section
open Tube.Extensions
variable [UIdx]

/-- L¹ norm. -/
def tax (f : Fld E) : ℝ := ∫ x, ‖f x‖ ∂svol

variable {f g : Fld E} {u : Fld F}

lemma tax_nn : 0 ≤ tax f := integral_nonneg fun _ => norm_nonneg _

lemma tax_zero : tax (E := E) 0 = 0 := by simp [tax]

lemma tax_add (hf : Continuous f) (hg : Continuous g) :
    tax (f+g) ≤ tax f + tax g := by
  rw [tax, tax, tax, ← integral_add hf.norm.integrable_svol hg.norm.integrable_svol]
  exact integral_mono ((hf.add hg).norm.integrable_svol)
    ((hf.norm.add hg.norm).integrable_svol) fun _ => norm_add_le ..

lemma tax_le_mul (hf : Continuous f) (hu : Continuous u) {c : ℝ}
    (h : ∀ x ∈ slab, ‖u x‖ ≤ c * ‖f x‖) :
    tax u ≤ c * tax f := by
  rw [tax, tax, ← integral_const_mul]
  exact integral_mono_ae hu.norm.integrable_svol (hf.norm.integrable_svol.const_mul c)
    (ae_slab.mono fun x hx => h x hx)

lemma tax_mean [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hf : Continuous f) :
    ‖mean f‖ ≤ tax f := by
  rw [mean_eq hf]; exact norm_integral_le_integral_norm ..

lemma tax_pair {v : Fld G} (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ slab, ‖v x‖ ≤ c * (‖f x‖ * ‖u x‖)) :
    tax v ≤ c * (mass 0 f * mass 0 u) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_cauchy hf hu) hc)
  simp only [wt_zero, one_pow, one_mul]
  rw [← integral_const_mul]
  exact integral_mono_ae hv.norm.integrable_svol
    ((hf.norm.mul hu.norm).integrable_svol.const_mul _)
    (ae_slab.mono fun x hx => h x hx)

end

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- Bounds at power scale in L¹. -/
structure Net (a : ℝ) (f : HF E) : Prop where
  fine : Ev (Fine f)
  est : tax f ≲[loss] w^a

variable {f g : HF E} {u : HF F} {a b : ℝ}

namespace Net

lemma mono (hf : Net a f) (h : b ≤ a) : Net b f := ⟨hf.fine, hf.est.trans (wp_bound h)⟩

lemma zero : Net (E := E) a 0 :=
  ⟨.of_forall .zero,.trans (.of_ev_eq (.of_forall tax_zero)) .zero⟩

lemma add (hf : Net a f) (hg : Net a g) : Net a (f+g) :=
  ⟨filter_all _ => (¡hf.fine).add ¡hg.fine,
    .trans (.of_le (.of_forall tax_nn)
      (filter_all _ => tax_add (¡hf.fine).cont (¡hg.fine).cont)) (hf.est.add hg.est)⟩

lemma smaller (hf : Net a f) (hu : Ev (Fine u))
    (h : Ev (∀ x ∈ slab, ‖u x‖ ≤ ‖f x‖)) :
    Net a u :=
  ⟨hu, .trans (.of_le (.of_forall tax_nn)
    (filter_all _ => (tax_le_mul (¡hf.fine).cont (¡hu).cont
      (fun x hx => ((¡h) x hx).trans (one_mul _).symm.le)).trans (one_mul _).le))
    hf.est⟩

lemma eqOn (hf : Net a f) (hg : Ev (Fine g)) (e : Ev (slab.EqOn f g)) :
    Net a g :=
  hf.smaller hg (filter_all _ => fun _ hx => (congrArg norm ((¡e) hx).symm).le)

lemma congr (hf : Net a f) (e : Ev (f=g)) : Net a g :=
  hf.eqOn (filter_all _ => ¡e ▸ ¡hf.fine) (filter_all _ => ¡e ▸ fun _ _ => rfl)

lemma map [FiniteDimensional ℝ E] {L : E → F} (h : IsLinearMap ℝ L)
    (hf : Net a f) : Net a (fun x => L (f x)) := by
  have hg := filter_all _ => (¡hf.fine).map h
  exact ⟨hg, .trans (.of_le (.of_forall tax_nn)
    (filter_all _ => tax_le_mul (¡hf.fine).cont (¡hg).cont fun _ _ => h.tubeCL.le_opNorm _))
    (by ugrow [hf.est])⟩

lemma mean [FiniteDimensional ℝ E] (hf : Net a f) : Size a (mean f) :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (filter_all _ => tax_mean (¡hf.fine).cont)) hf.est

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : E → F → G}

lemma pair (h : IsBilinearMap ℝ L) (hf : Sea a f) (hu : Sea b u) :
    Net (a+b) (fun x => L (f x) (u x)) := by
  let M := h.toContinuousBilinearMap
  have hg := filter_all _ => (¡hf.fine).bilin M ¡hu.fine
  refine ⟨hg, .trans (.of_le (.of_forall tax_nn)
    (filter_all _ => tax_pair (¡hf.fine).cont (¡hu.fine).cont (¡hg).cont
      (norm_nonneg M) (fun _ _ => (M.le_opNorm₂ _ _).trans (mul_assoc ..).le))) ?_⟩
  simp only [wp_add]
  change ‖M‖ * (localMass _ _ _ * localMass _ _ _) ≲[loss] _
  ugrow [hf.bound,hu.bound]

lemma bi (h : IsBilinearMap ℝ L) (hf : Peak slab a f) (hu : Net b u) :
    Net (a+b) (fun x => L (f x) (u x)) := by
  obtain ⟨d,hd,_,he⟩ := ceiling (even_zero hf)
  let M := h.toContinuousBilinearMap
  have hg := filter_all _ => (¡hf.fine).bilin M ¡hu.fine
  refine ⟨hg, .trans (.of_le (.of_forall tax_nn)
    (filter_all _ => tax_le_mul (¡hu.fine).cont (¡hg).cont
      (fun _ hx => (M.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((¡he) [] le_rfl _ hx) (norm_nonneg _))
        (norm_nonneg _))))) ?_⟩
  simp only [wp_add]
  ugrow [hd,hu.est]

end Net

def mesh (a : ℝ) : Ply where
  fits := Net a
  gather := ⟨Net.zero, Net.add, Net.congr⟩
  map := Net.map

def rake : Basket Site :=
  Ply.scale mesh fun _ _ h => fun hf => Net.mono hf h

variable [FiniteDimensional ℝ E]

@[toll_rule]
lemma netRule :
    SyntaxFor (Net (E := E)) rake (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma rakePair : Times (surfs slab) (surfs slab) rake := fun h => Net.pair h

@[toll_rule]
lemma rakeBi : Times (summit slab) rake rake := fun h => Net.bi h

lemma reap (h : Gain Net a f) : Gain Size a (mean f) :=
  let ⟨_,ha,hf⟩ := h
  ⟨_,ha,hf.mean⟩

end

/-! ## Scalar bumps and masks -/

open scoped RealArith

open Ultra _root_.Filter CEFE Topology
open scoped FastInstances FastInstances.Normed Fleet _root_.ContDiff

structure Latch (φ : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ φ
  lo (x : ℝ) : x ≤ -2 → φ x = φ (-2)
  hi (x : ℝ) : 2 ≤ x → φ x = φ 2

def key (x : ℝ) : ℝ := Real.smoothTransition (x+2) * Real.smoothTransition (2-x)

variable {x : ℝ}

lemma key_on (h : |x| ≤ 1) : key x = 1 := by
  rw [abs_le] at h
  rw [key, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul] <;> rarith [h]

lemma key_lo (h : x ≤ -2) : key x = 0 := by
  rw [key, Real.smoothTransition.zero_of_nonpos (by rarith [h]), zero_mul]

lemma key_hi (h : 2 ≤ x) : key x = 0 := by
  rw [key, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), mul_zero]

lemma key_ne (h : key x ≠ 0) : |x| < 2 :=
  abs_lt.mpr ⟨lt_of_not_ge fun e => h (key_lo e), lt_of_not_ge fun e => h (key_hi e)⟩

lemma key_latch : Latch key :=
  ⟨(Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)),
    fun _ h => (key_lo h).trans (key_lo le_rfl).symm,
    fun _ h => (key_hi h).trans (key_hi le_rfl).symm⟩

open intervalIntegral

def sustain (x : ℝ) : ℝ := ∫ z in (-2)..x, key z ^ 2

lemma sustain_deriv (x : ℝ) : HasDerivAt sustain (key x ^ 2) x :=
  ((key_latch.cd.pow 2).continuous.integral_hasStrictDerivAt _ _).hasDerivAt

lemma sustain_pos : 0 < sustain 2 :=
  integral_pos (by rarith) (key_latch.cd.pow 2).continuous.continuousOn
    (fun _ _ => sq_nonneg _) ⟨0,⟨by rarith,by rarith⟩,
      by rw [key_on (by simp)]; rarith⟩

lemma sustain_lo (h : x ≤ -2) : sustain x = 0 := by
  unfold sustain
  rw [integral_symm, integral_of_le h, MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
  intro z hz
  rw [key_lo hz.2]
  rarith

lemma sustain_latch : Latch sustain := by
  have hc := (key_latch.cd.pow 2).continuous
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun _ => (sustain_deriv _).differentiableAt, ?_⟩,
    fun _ h => (sustain_lo h).trans (sustain_lo le_rfl).symm, fun x h => ?_⟩
  · rw [funext fun z => (sustain_deriv z).deriv]
    exact key_latch.cd.pow 2
  · unfold sustain
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-2) 2) (hc.intervalIntegrable 2 x),
      integral_of_le h, MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero, add_zero]
    intro z hz
    rw [key_hi hz.1.le]
    rarith

variable [Setup]

lemma Latch.safe {φ : ℝ → ℝ} (h : Latch φ) (x : Hy ℝ) :
    AllJetAt loss 1 φ x := by
  rcases ev_or.mp (.of_forall (lt_or_ge x (-2))) with hl|hl
  · exact (AllJetAt.const (loss.of_bound (Bound.const _))).congr
      (hl.mono fun e => (gt_mem_nhds e).mono fun _ hy => h.lo _ hy.le)
  rcases ev_or.mp (.of_forall (lt_or_ge 2 x)) with hr|hr
  · exact (AllJetAt.const (loss.of_bound (Bound.const _))).congr
      (hr.mono fun e => (lt_mem_nhds e).mono fun _ hy => h.hi _ hy.le)
  · exact .of_compact isCompact_Icc (fun _ _ => h.cd.contDiffAt) (ev_and.mpr ⟨hl,hr⟩)

lemma spot_safe {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hs : ∀ z : Hy ℝ, AllJetAt loss 1 φ z)
    {f : HF ℝ} (hf : Ev (Fine f)) {p : ℝ}
    (h : ∀ i : Fin 4, Spot slab p (-p) (pd i f)) :
    Spot slab p 0 (φ ∘ f) := by
  refine .of_unit_tilt (filter_all _ => (¡hf).post fun _ => hc.contDiffAt) fun x hx =>
    TiltAt.post_centered (f:=f) (g:=φ) ?_ (hs (f x))
  refine .of_pd (rate_nz _) (fun k => filter_all _ =>
    (((¡hf).cd.sub contDiff_const).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) ?_ fun i => ?_
  · simp only [sub_self, norm_zero]; exact .zero
  · simp only [one_mul]
    exact ((h i).tilt hx).congr (.of_forall (Eventually.of_forall fun _ => pd_sub_const _))

lemma Latch.spot {φ : ℝ → ℝ} (h : Latch φ)
    {p : ℝ} {f : HF ℝ} (hf : Spot slab p 0 f)
    {d : ℝ} (hd : 0 ≤ d) (z : Hy ℝ) :
    Spot slab (p+d) 0 (fun x => φ (w^(-d) * f x - z)) := by
  let g : HF ℝ := fun x => w^(-d) * f x - z
  refine spot_safe h.cd h.safe (f := g)
    (filter_all _ => ((¡hf.fine).smul _).sub (.const _)) fun i => ?_
  have he [UIdx] : pd i g = fun x => w^(-d) * pd i f x :=
    funext fun _ => (pd_sub_const _).trans (pd_const_mul _)
  simp only [he]
  toll [(hf.pd i).rate (le_add_of_nonneg_right hd), Spot.const (p:=p+d) (s:=slab) (Size.wp (-d))]

lemma Latch.mask {φ : ℝ → ℝ} (h : Latch φ)
    {p : ℝ} {f : HF ℝ} (hf : Spot slab p 0 f)
    {d : ℝ} (hd : 0 ≤ d) :
    Spot slab (p+d) 0 (fun x => φ (w^(-d) * f x)) := by
  simpa only [sub_zero] using h.spot hf hd 0

/-! ## Weights -/

lemma incline_size : Size 0 incline := by
  refine Size.real.mpr ?_
  simp only [Real.rpow_zero]
  exact incline_loss.1

def heed [UIdx] : Fld ℝ := fun x => wt incline (x 0)
def lull [UIdx] : Fld ℝ := fun x => heed x ^ 2 - wt incline topTime ^ 2

lemma wt_size (t : Hy ℝ) (h : Ev (firstTime ≤ t)) :
    Size 0 (wt incline t) :=
  Size.real.mpr (.of_le (.of_forall (wt_pos _ _).le)
    (filter_all _ => (wt_le (¡incline_huge.pos).le ¡h).trans (Real.rpow_zero w).symm.le))

lemma spot_heed : Spot slab 0 0 heed := by
  refine ⟨.of_forall (fine_wt _), fun l x hx => ?_⟩
  rw [zero_mul,sub_zero]
  induction l using List.reverseRecOn with
  | nil => exact wt_size _ (hx.mono fun h => h.1)
  | append_singleton l i ih =>
    let a : Hy ℝ := if i = 0 then -incline else 0
    have ha : Size 0 a := by
      by_cases h : i = 0
      · simp only [a, h, ↓reduceIte]
        toll [incline_size]
      · simp only [a, h, ↓reduceIte]
        exact .zero
    have h [UIdx] : pds [i] heed = fun y => a * heed y := by
      funext y
      change pd i heed y = _
      unfold heed; rw [pd_wt]
      unfold a
      split <;> simp
    simp only [pds_append, h, pds_const_mul]
    toll [ha,ih]

lemma lull_le [UIdx] (hn : 0 ≤ incline) {x : V 4} (hx : x ∈ slab) :
    |lull x| ≤ heed x ^ 2 := by
  have h := pow_le_pow_left₀ (wt_pos ..).le (wt_anti hn hx.2) 2
  rw [lull, heed, abs_of_nonneg (sub_nonneg.mpr h)]
  exact sub_le_self _ (sq_nonneg _)

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

def tempo [UIdx] [Pick] : Fld ℝ := fun x => lull x * (frame x).det

variable [Ready]

lemma spot_lull : Spot slab 0 0 lull := by
  have hw := wt_size topTime (span.mono fun h => h.order.le)
  unfold lull; simp only [sq]
  toll [spot_heed, Spot.const (p:=0) (s:=slab) hw]

variable [Pick]

lemma spot_frame : Spot slab q₀ 0 frame :=
  spotRef.map Rules.linear.Split.cof

lemma spot_det : Spot slab q₀ 0 (fun x => (frame x).det) := by
  have h : ContDiff ℝ ∞ (Matrix.det : Mtx → ℝ) := contDiff_id.matrix_det
  refine .of_unit_tilt (filter_all _ => (¡spot_frame.fine).post fun _ => h.contDiffAt) fun x hx => ?_
  obtain ⟨_,hc,_,hm⟩ := given.frameMargin x hx
  exact (spot_frame.unit_tilt hx).post (.of_compact hc (fun _ _ => h.contDiffAt) hm)

lemma spot_tempo : Spot slab q₀ 0 tempo := by
  unfold tempo
  toll [spot_lull.rate q₀_pos.le, spot_det]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
