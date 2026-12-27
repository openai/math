module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic

/-!
# Analyticity on powers

Given a leaf, we prove analyticity of the charts on X (in holomorphic
coordinates). First on the affine parts, then use the group operation.
As with all other geometry here, points are taken on rings.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
open BSD.Common BSD.Common.Cubic

namespace BSD.P6.Esis.Y.Leaf

open Edge
open Sch (analyticRing analyticEval analyticBase)

variable {D t : ℕ} [NeZero D] {A : Type} [CommRing A] [Algebra ℚ A]
variable {W : WeierstrassCurve A} [W.IsElliptic]
variable (L : Leaf D W) (M : Label D)

public lemma analyticPt_pt {z : ℂ} (hz : 0 < z.im) :
    (base A).AnalyticPtAt (L.pt M) z :=
  Sch.analyticPtAt_spec.mpr (L.pt_hol M hz)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z : E → ℂ} (hz : ∀ q, 0 < (z q).im) {p : E} (ha : AnalyticAt ℂ z p)


section

variable (j : A →+* analyticRing ℂ p)
    (hj : ∀ q, (analyticEval p q).comp j = (L.pt M (z q)).val)

private def Goes (w : E → ℂ) : Prop :=
  ∃ u : (grp W).pt j, ∀ᶠ q in 𝓝 p,
    (grp W).map _ (hj q) u = L.fib M (z q) (per (z q) (w q))

include hz ha

private lemma goes_aff {w : E → ℂ} (hw : AnalyticAt ℂ w p)
    (h : ∀ q, per (z q) (w q) ≠ 0) : Goes L M j hj w := by
  obtain ⟨hX,hY⟩ := L.xy_hol M (hz p) (h p)
  let X : analyticRing ℂ p := ⟨_,hX.comp_of_eq (ha.prod hw) rfl⟩
  let Y : analyticRing ℂ p := ⟨_,hY.comp_of_eq (ha.prod hw) rfl⟩
  have hXY := fun q => L.fib_aff M (hz q) (h q)
  refine ⟨aff W j X Y ?_,?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    refine Subtype.ext (funext fun q => ?_)
    have := (WeierstrassCurve.Affine.equation_iff ..).mp (hXY q).choose
    rw [← hj q] at this
    exact this
  · exact Eventually.of_forall fun q => (map_aff ..).trans (hXY q).choose_spec.symm

private lemma goes {w : E → ℂ} (hw : AnalyticAt ℂ w p) : Goes L M j hj w := by
  classical
  have : Nontrivial Tor := (mark_injective 2).nontrivial
  obtain ⟨b,hb⟩ := exists_ne (0 : Tor)
  obtain ⟨a,rfl⟩ := proj_surjective b
  have h0 (q) : per (z q) (coord (z q) a) ≠ 0 := by rwa [per_coord (hz q)]
  have step {f : E → ℂ} (hf : AnalyticAt ℂ f p)
      (h : per (z p) (f p) ≠ 0) : Goes L M j hj f := by
    let g q := if per (z q) (f q) = 0 then coord (z q) a else f q
    have he : f =ᶠ[𝓝 p] g := by
      have h' : ContinuousAt (fun q => per (z q) (f q)) p :=
        ((per_cont (hz p) (f p)).tendsto.comp (ha.prod hf).continuousAt :)
      exact (h'.eventually_ne h).mono (fun _ hq => (_root_.ite_eq_right hq).symm)
    obtain ⟨u,hu⟩ := L.goes_aff M hz ha j hj (hf.congr he) (by
      intro q; dsimp [g]; split_ifs <;> [exact h0 q; assumption])
    exact ⟨u, (he.and hu).mono (fun _ hq => hq.1.symm ▸ hq.2)⟩
  by_cases hw0 : per (z p) (w p) = 0
  · let c : ℂ := coord (z p) a
    obtain ⟨u,hu⟩ := step (f := fun _ => c) analyticAt_const (h0 p)
    obtain ⟨v,hv⟩ := step (f := fun q => w q + c) (hw.add analyticAt_const)
      (by rw [map_add,hw0,zero_add]; exact h0 p)
    refine ⟨v-u,?_⟩
    filter_upwards [hu,hv] with q hu hv
    rw [map_sub, hu,hv,map_add,map_add, add_sub_cancel_right]
  · exact step hw hw0

end

public lemma analyticPt_fib {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    (space W).AnalyticPtAt (fun u => L.fib M τ (per τ u)) w :=
  L.goes M (z := fun _ => τ) (fun _ => hτ) analyticAt_const
    (analyticBase (L.pt M τ).val w) (fun _ => rfl) analyticAt_id

private def chHol (q : HolPlane t) : (X W t).pts ℂ :=
  ⟨L.pt M q.1,fun i => L.fib M q.1 (per q.1 (q.2 i))⟩

include hz ha in
private lemma analyticPt_hol {w : E → Fin t → ℂ}
    (hw : ∀ i, AnalyticAt ℂ (fun q => w q i) p) :
    (X W t).AnalyticPtAt (fun q => L.chHol M (z q,w q)) p := by
  let j : A →+* analyticRing ℂ p :=
    (RingHom.pi (fun q => (L.pt M (z q)).val)).codRestrict _
      (fun a => (L.pt_hol M (hz p) a).comp ha)
  choose u hu using fun i => L.goes M hz ha j (fun _ => rfl) (hw i)
  refine ⟨⟨⟨j,Subsingleton.elim _ _⟩,u⟩,?_⟩
  exact (eventually_all.mpr hu).mono (fun q h =>
    congrArg (Sigma.mk (L.pt M (z q))) (funext h))

public lemma ch_ofHol (q : HolPlane t) :
    L.ch M (ofHol q) =
      ⟨L.pt M q.1,fun i => L.fib M q.1 (per q.1 (q.2 i))⟩ := rfl

public lemma analyticPt_ch {q : HolPlane t} (hq : 0 < q.1.im) :
    (X W t).AnalyticPtAt (fun x => L.ch M (ofHol x)) q := by
  let z (x : HolPlane t) := if 0 < x.1.im then x.1 else q.1
  have hz x : 0 < (z x).im := by unfold z; split <;> assumption
  have h : Prod.fst =ᶠ[𝓝 q] z :=
    (continuous_fst.continuousAt.eventually (near_pos hq)).mono (fun _ h => (_root_.ite_eq_left h).symm)
  refine (L.analyticPt_hol M hz (((ContinuousLinearMap.fst ℂ _ _).analyticAt q).congr h)
    (w := Prod.snd) (analyticAt_pi_iff.mp ((ContinuousLinearMap.snd ℂ _ _).analyticAt q))).congr ?_
  filter_upwards [h] with x hx
  rw [← hx]
  rfl

end BSD.P6.Esis.Y.Leaf

end OAI.NumberTheory.BirchSwinnertonDyer
