module

public import OAI.NumberTheory.Langlands.Probe.Front
public import OAI.NumberTheory.Langlands.Price.FrameAPI
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
public import OAI.NumberTheory.Langlands.Price.LinearDisk.LinearAPI
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.Price.Lift
import OAI.NumberTheory.Langlands.Probe.Swap
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.LiftActions
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.LiftContraction
import Mathlib.Analysis.Complex.Convex

/-!
# Compatible framing of scaled lifts

Build a framing kit from the scaled probe-price lifts.
The linear part is defined on all functions via grid interpolation.
Comparison yields the needed functoriality of lifts (Respects);
swap on unframed prices follows by stack-swap; swap on framed prices
by the linear formula and continuation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open DG CategoryTheory Price
open scoped ComplexConjugate

namespace Price.Lift

variable {C D C' D' : TriCat.{0}}
  {T : Lift C D} {U : Lift C' D'} {f : C ⥤ C'} {g g' : D ⥤ D'}

lemma Respects.iso_target (h : T.Respects U f g) (e : g ≅ g') :
    T.Respects U f g' where
  source := h.source
  target := h.target.of_iso e
  lin _ w := (h.lin w).trans (funext fun X => (U.isCharge w).iso (e.app X))
  mapBounded P Q b := by
    obtain ⟨⟨_,hw⟩,K,k⟩ := h.mapBounded P Q b
    refine ⟨⟨_,hw.of_iso e⟩,K,fun X => ?_⟩
    rw [← Price.mass_iso _ (e.app X)]
    exact k X
  high P Q _ b d _ X i := (U.run Q).1.high_iso (h.high P Q b d i) (e.app X)
  low P Q _ b d _ X i := (U.run Q).1.low_iso (h.low P Q b d i) (e.app X)

end Price.Lift

namespace Probe.FrontKit

open Euler

variable {L M : Dial} {C D A B : DGCat.{0}} [Stable C] [Stable D] [Stable A] [Stable B]
  (t : Card L C D) (u : Card L A B)

def stencil : (C.triCat → ℂ) →ₗ[ℂ] (D.triCat → ℂ) where
  toFun W X := palette L.d L.z (fun j => W ((t.eval (sample j)).obj X))
  map_add' _ _ := funext fun _ => map_add (palette L.d L.z) _ _
  map_smul' c _ := funext fun _ => map_smul (palette L.d L.z) c _

lemma stencil_isCharge {W} (w : IsCharge W) : IsCharge (stencil t W) := by
  intro X Y Z e
  simp only [stencil, LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
  exact congrArg _ (funext fun j => w (e.map (t.exact _)))

variable [ComparisonAPI]

def seed : Lift C.triCat D.triCat where
  lin := stencil t
  isCharge _ := stencil_isCharge t
  run P := t.priced.run P L.z
  continuous := t.priced.continuousOn_run.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => L.mem)
  charge P := funext ((t.priced.model P).toView.palette L.mem)

lemma respects {f} (hf : TriCat.Exact f) (g : Enh D B)
    (s : t.Square u f g.h) : (seed t).Respects (seed u) f g.h := by
  have k (P : Val C) (Q : Val A) (h : P.1.MapBounded Q.1 f) {a b}
      (ge : ∀ ⦃p X⦄, P.1.Ge p X → Q.1.Ge (p-a) (f.obj X))
      (low : P.1.SendsLow Q.1 f b) :
      Reached ((seed t).run P).1 ((seed u).run Q).1 g.h a b :=
    ComparisonAPI.reach g (t.priced.model P).toView (u.priced.model Q)
      (Square.relay s ge low h.mass) L.mem
  refine ⟨hf,g.exact,?_,?_,?_,?_⟩
  · intro W w
    exact funext fun X => congrArg (palette L.d L.z)
      (funext fun j => (w.iso (s (sample j) X).some).symm)
  · intro P Q h
    obtain ⟨a,r⟩ := h.phase
    exact (k P Q h r.ge r.low).mapBounded
  · intro P Q a h j
    obtain ⟨b,r⟩ := h.phase
    have ge {p X} (e : P.1.Ge p X) : Q.1.Ge (p-a) (f.obj X) := by
      intro q l
      simpa using j (e (show q + a < p by linarith))
    intro _ _
    exact (k P Q h @ge r.low).high
  · intro P Q b h j
    obtain ⟨a,r⟩ := h.phase
    intro _ _
    exact (k P Q h r.ge j).low

def scaled := (Lift.scaling _ L.k L.rot).comp (seed t)

lemma scaled_run (P) : (scaled t).run P = Com.scale ((seed t).run P) L.k L.rot :=
  Lift.scaling_run L.pos L.rot _

lemma swap {v : Card M D B} {t' : Card L A B} {v' : Card M C A}
    (e : t.Swap v t' v') (P) :
    (scaled v).run ((scaled t).run P) = (scaled t').run ((scaled v').run P) := by
  have r : (seed v).run ((seed t).run P) = (seed t').run ((seed v').run P) :=
    t.priced.swap v.priced v'.priced t'.priced (fun x y => e y x) P M.mem L.mem
  simp only [scaled_run, Lift.run_scale _ _ L.pos, Lift.run_scale _ _ M.pos, r]
  apply Subtype.ext
  simp only [Com.scale]
  rw [Price.scale_scale _ L.pos M.pos, Price.scale_scale _ M.pos L.pos,
    add_comm, mul_comm]

def lens : Framing C D :=
  ⟨fun P w => ((scaled t).frame w).run P, (scaled t).frameLin⟩

lemma framed_respects [FrameAPI] {f g} (s : t.Square u f g)
    (hg : Enhances g) (hf : TriCat.Exact f) {z} (hz : z ∈ uhp) :
    ((scaled t).frame z).Respects ((scaled u).frame z) f g := by
  obtain ⟨G,⟨e⟩⟩ := hg
  have j : t.Square u f G.h := fun x X =>
    ⟨(u.eval x).mapIso (e.app X) ≪≫ (s x X).some⟩
  exact (FrameAPI.respects G ((Lift.scaling_respects L.pos L.rot G.exact).comp
    (respects t u hf G j)) hz).iso_target e

def coeff (L : Dial) (j : BoxPt L.d) : ℂ :=
  (L.k * ray L.rot) * tint L.d L.z j

def weight (L : Dial) (w : ℂ) (j : BoxPt L.d) : ℂ :=
  ((1 - Complex.I * w)/2) * coeff L j + ((1 + Complex.I * w)/2) * conj (coeff L j)

lemma lin [Fintype (BoxPt L.d)] (w W X) :
    (lens t).lin w W X = ∑ j, weight L w j * W ((t.eval (sample j)).obj X) := by
  have scaledLin (V) : (scaled t).lin V X =
      ∑ j, coeff L j * V ((t.eval (sample j)).obj X) := by
    change (Lift.scaling _ _ _).lin ((seed t).lin V) X = _
    rw [Lift.scaling_lin L.pos]
    change _ * palette L.d L.z (fun j => V ((t.eval (sample j)).obj X)) = _
    rw [palette_sum, Finset.mul_sum]
    simp only [coeff, mul_assoc]
  change (scaled t).frameLin w W X = _
  rw [Lift.frameLin_apply, Lift.barLin_apply, scaledLin, scaledLin, map_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [weight, map_mul, RCLike.conj_conj, add_mul, mul_assoc]

lemma square {f g} (s : t.Square u f g) {W} (h : IsCharge W) (w) :
    (lens t).lin w (W ∘ f.obj) = ((lens u).lin w W) ∘ g.obj := by
  classical
  funext X
  rw [Function.comp_apply, lin, lin]
  exact Finset.sum_congr rfl (fun _ _ => congrArg _ (h.iso (s _ X).some).symm)

lemma interchange {v : Card M D B} {t' : Card L A B} {v' : Card M C A}
    (e : t.Swap v t' v') {W} (h : IsCharge W) (w z) :
    (lens v).lin z ((lens t).lin w W) = (lens t').lin w ((lens v').lin z W) := by
  classical
  funext X
  simp -index only [lin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm, h.iso (e _ _ X).some]

variable [Deformation] [LinearDisk] [FrameAPI]

lemma spec : t.Spec (lens t) where
  base P := by
    change (((scaled t).frame Complex.I).run P).1 = _
    rw [Lift.frame_I, scaled_run]
    rfl
  cont := (scaled t).variesOn_frame.eval continuous_snd.continuousOn
    continuous_fst.continuousOn (fun _ h => h)
  charge P w hw := by
    change (((scaled t).frame w).run P).1.Z = _
    rw [Lift.charge, Lift.frame_lin _ hw]
    rfl
  isCharge h w X Y Z e := by
    classical
    rw [lin, lin, lin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h (e.map (t.exact _)), mul_add]
  affine w W X := by
    simp -index only [lens, Lift.frameLin_apply]
    ring
  bar w W X := by
    simp -index only [lens, Lift.frameLin_apply, Lift.barLin_apply, map_mul, map_add, RCLike.conj_conj,
      map_div₀, map_ofNat, map_sub, map_one, Complex.conj_I]
    ring
  contract P W k w h hk b hw := by
    change ∀ X, ‖(scaled t).frameLin w W X‖ ≤ _
    rw [← Lift.frame_lin _ hw]
    exact ((scaled t).frame w).contract P hk h b

omit [Deformation] [LinearDisk] in
lemma run_base (P) : (lens t).run P Complex.I = (scaled t).run P := by
  change ((scaled t).frame Complex.I).run P = _
  rw [Lift.frame_I]

lemma run_cont {S : Type} [TopologicalSpace S] {s : Set S} {p : S → Val C} {w : S → ℂ}
    (c : ContinuousOn p s) (a : ContinuousOn w s) (b : Set.MapsTo w s uhp) :
    ContinuousOn (fun x => (lens t).run (p x) (w x)) s :=
  (spec t).cont.comp (c.prodMk a) b

lemma swap_run {v : Card M D B} {t' : Card L A B} {v' : Card M C A}
    (e : t.Swap v t' v') (P) {w z} (hw : w ∈ uhp) (hz : z ∈ uhp) :
    (lens v).run ((lens t).run P w) z = (lens t').run ((lens v').run P z) w := by
  have h : IsPreconnected uhp := (convex_halfSpace_im_gt 0).isPreconnected
  have i : Complex.I ∈ uhp := one_pos.trans_eq Complex.I_im.symm
  let s := uhp ×ˢ uhp
  have f : Set.MapsTo Prod.fst s uhp := fun _ h => h.1
  have g : Set.MapsTo Prod.snd s uhp := fun _ h => h.2
  have c : ContinuousOn (fun _ => P) s := continuousOn_const
  refine Subtype.ext (eq_of_preconnected (h.prod h)
    (continuous_subtype_val.comp_continuousOn
      (run_cont v (run_cont t c continuousOn_fst f) continuousOn_snd g))
    (continuous_subtype_val.comp_continuousOn
      (run_cont t' (run_cont v' c continuousOn_snd g) continuousOn_fst f))
    ?_ (x := (Complex.I, Complex.I)) ⟨i,i⟩ ?_ (show (w,z) ∈ s from ⟨hw,hz⟩))
  · intro x hx
    dsimp only [Function.comp_apply]
    rw [(spec v).charge _ hx.2, (spec t').charge _ hx.1,
      (spec t).charge P hx.1, (spec v').charge P hx.2]
    exact interchange t e P.1.isCharge _ _
  · dsimp only [Function.comp_apply]
    rw [run_base, run_base, run_base, run_base, swap t e]

lemma law : Kit.Law ⟨fun t => lens t⟩ where
  spec t := spec t
  swap e := swap_run _ e
  swapLin e _ h := interchange _ e h
  natural s _ h := square _ _ s h
  display s g d h := (framed_respects _ _ s g d.exact h).display _ _ d
  product s g j p h :=
    p.lift_left (fun Y => framed_respects _ _ (s Y) (g Y) (p.left Y) h) j

end Probe.FrontKit

open Probe

public theorem Probe.frontAPI [ComparisonAPI] [Deformation] [LinearDisk] [FrameAPI] :
    FrontAPI :=
  ⟨_,FrontKit.law⟩

end OAI.NumberTheory.Langlands
