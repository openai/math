module

public import OAI.NumberTheory.Langlands.AG.GPush
public import OAI.NumberTheory.Langlands.AG.Devissage.Proper
import OAI.NumberTheory.Langlands.AG.High
import OAI.NumberTheory.Langlands.AG.ClosedDevissage
import OAI.NumberTheory.Langlands.AG.QC.PushComp
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.K0.LES

/-!
# Proper push on G: proofs
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace PushProof

open Space QC Filter Devissage

variable {k : Type} [Field k] {X Y Z P : Space k}
    {s : Set X.Pt} {t : Set Y.Pt} {u : Set Z.Pt}
    {f : X ⟶ Y} {g : Y ⟶ Z} {M : QC X}
    [FTSep X] [FTSep Y] [FTSep Z]

omit [FTSep X] in
lemma alt (s : Set X.Pt) (F : ℕ → QC X) :
    altSum (fun i => G.cl s (F i)) = K0.alt (QC.CohOn s) F := by
  apply finsum_congr
  intro n
  rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,Int.cast_one]

variable [GBasic k]

lemma stable (motive : G s → Prop)
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (neg : ∀ a, motive a → motive (-a)) :
    Stable s (fun M => motive (G.cl s M)) where
  zero M h := by rw [show G.cl s M = 0 from K0.cl_of_isZero _ h]; exact zero
  middle _ _ _ _ _ e hb ha hc := (G.rel e hb).symm ▸ add _ _ ha hc
  left A B C _ _ e hb h₁ h₂ := by
    have h := add _ _ h₁ (neg _ h₂)
    rwa [G.rel e hb, add_assoc, add_neg_cancel, add_zero] at h

variable [GLengthAPI k] [AmpleAPI]

lemma induction_high {L : Line X} (hL : Ample L) {motive : G s → Prop} (x : G s)
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ (q : ℚ) a, motive a → motive (q • a))
    (high : ∀ (M : QC X), M.CohOn s →
      ∀ᶠ n : ℤ in atTop, motive (G.cl s (M.twist L n))) :
    motive x := by
  induction x using K0.induction with
  | zero => exact zero
  | add _ _ a b => exact add _ _ a b
  | smul _ _ a => exact smul _ _ a
  | cl M hm =>
    exact (stable motive zero add (fun a h => by simpa using smul (-1) a h)).of_high hL high hm

variable [RedClosedAPI k] [HigherAPI] [SerreAPI] [ChowLemma]

lemma coh (hm : M.CohOn s) (hf : Proper f)
    (h : Set.MapsTo (ptMap f) s t) (i : ℕ) :
    ((rpush f i).obj M).CohOn t :=
  ⟨proper_coherence hf hm.finite i,
    (rpush_support hf hm.finite i).trans ((Set.image_mono hm.support).trans h.image_subset)⟩

lemma push_cl (hf : Proper f) (h : Set.MapsTo (ptMap f) s t) (hm : M.CohOn s) :
    G.push f s t (G.cl s M) = altSum (fun i => G.cl t ((rpush f i).obj M)) := by
  let D := (HigherAPI.les f).data
  obtain ⟨d,hd⟩ := HigherAPI.cd f
  have high (N : QC X) : ∀ᶠ i in atTop, IsZero ((rpush f i).obj N) :=
    (eventually_ge_atTop d).mono fun i hi => hd i hi N
  refine K0.lift_cl ?_ hm
  constructor
  · intro A B _ _ e
    exact altSum_congr (fun i => G.cl_iso t ((rpush f i).mapIso e))
  · intro S hs ha hb hc
    have s' := SEPair.of hs
    simp only [alt]
    exact K0.api.les (G.sq t) (fun i => (rpush f i).map S.f) (fun i => (rpush f i).map S.g)
      (D.δ s') (D.mono s') (D.exact₁ s') (D.exact₂ s') (D.exact₃ s')
      (coh ha hf h) (coh hb hf h) (coh hc hf h) (high _) (high _) (high _)

lemma push_acyclic (hf : Proper f) (h : Set.MapsTo (ptMap f) s t)
    (hm : M.CohOn s) (ha : M.AcyclicOver f) :
    G.push f s t (G.cl s M) = G.cl t ((push f).obj M) := by
  rw [push_cl hf h hm]
  exact altSum_single (fun i => K0.cl_of_isZero _ (ha i))

section
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    {a b : G s →ₗ[ℚ] V}

lemma ext_high
    (high : ∀ {W : Space k} [QP W] (r : W ⟶ X), Proper r →
      Set.range (ptMap r) ⊆ s → ∀ M : QC W, M.IsFinite → ∀ L : Line W, Ample L →
      ∀ᶠ n in atTop, let z := G.cl s ((push r).obj (M.twist L n)); a z = b z) :
    a = b := by
  apply K0.ext
  intro M hm
  exact (stable (fun x => a x = b x) (by simp) (by intros; simp [*])
    (by intros; simp [*])).of_push_high high hm

public lemma _root_.OAI.NumberTheory.Langlands.AG.G.ext_qp
    (agree : ∀ {W : Space k} [QP W] (r : W ⟶ X), Proper r →
      Set.range (ptMap r) ⊆ s → ∀ x, a (G.push r Set.univ s x) = b (G.push r Set.univ s x)) :
    a = b := by
  apply ext_high
  intro W _ r hr hs M hm L hL
  filter_upwards [SerreAPI.vanishing hr hm (hL.relAmple (separated _))] with n hn
  dsimp only
  have hM : (M.twist L n).CohOn Set.univ :=
    ⟨SerreProof.finite_twist hm L n, Set.subset_univ _⟩
  rw [← push_acyclic hr (fun w _ => hs (Set.mem_range_self w)) hM hn]
  exact agree _ hr hs _

lemma ext_acyclic (hf : Proper f)
    (agree : ∀ M : QC X, M.CohOn s → M.AcyclicOver f → a (G.cl s M) = b (G.cl s M)) :
    a = b := by
  apply ext_high
  intro W _ r hr hs M hm L hL
  filter_upwards [SerreAPI.vanishing hr hm (hL.relAmple (separated _)),
    SerreAPI.vanishing (hr.comp hf) hm (hL.relAmple (separated _))] with n h₁ h₂
  have hM : (M.twist L n).CohOn Set.univ :=
    ⟨SerreProof.finite_twist hm L n, Set.subset_univ _⟩
  apply agree
  · exact coh hM hr (fun w _ => hs (Set.mem_range_self w)) 0
  · exact fun i => (h₂ i).of_iso (HigherAPI.leray h₁ f _).some.symm

end

lemma comp (hf : Proper f) (hg : Proper g)
    (hs : Set.MapsTo (ptMap f) s t) (ht : Set.MapsTo (ptMap g) t u) :
    G.push (f ≫ g) s u = (G.push g t u).comp (G.push f s t) := by
  apply ext_acyclic hf
  intro M hm hv
  have h : Set.MapsTo (ptMap (f ≫ g)) s u := by
    intro x hx; rw [ptMap_comp]; exact ht (hs hx)
  have h' : ((push f).obj M).CohOn t := coh hm hf hs 0
  rw [LinearMap.comp_apply,push_acyclic hf hs hm hv, push_cl hg ht h', push_cl (hf.comp hg) h hm]
  exact altSum_congr (fun i => G.cl_iso u (HigherAPI.leray hv g i).some)

lemma aff (hf : Proper f) (ha : Affine f) (h : Set.MapsTo (ptMap f) s t) (hm : M.CohOn s) :
    G.push f s t (G.cl s M) = G.cl t ((push f).obj M) :=
  push_acyclic hf h hm (HigherAPI.acyclicOver_affine ha M)

lemma pid {t : Set X.Pt} (h : s ⊆ t) :
    G.push (𝟙 X) s t = G.incl s t := by
  have hh : Set.MapsTo (ptMap (𝟙 X)) s t := by intro x hx; simpa using h hx
  apply K0.ext
  intro M hm
  rw [aff (.of_isIso _) (.of_isIso _) hh hm, G.incl_cl h hm]
  exact G.cl_iso t ((pushId X).app M)

lemma incl_push {t'} (hf : Proper f)
    (h : Set.MapsTo (ptMap f) s t) (ht : t ⊆ t') (x : G s) :
    G.incl t t' (G.push f s t x) = G.push f s t' x := by
  have hh : Set.MapsTo (ptMap (𝟙 Y)) t t' := by intro y hy; simpa using ht hy
  rw [← pid ht, ← LinearMap.comp_apply, ← comp hf (.of_isIso _) h hh, Category.comp_id]

lemma pull_push [FTSep P]
    {a : P ⟶ X} {b : P ⟶ Z} {g : Z ⟶ Y} {v : Set P.Pt}
    (sq : IsPullback a b f g) (hf : Proper f) (hg : Flat g)
    (hs : Set.MapsTo (ptMap f) s t) (ht : ptMap g ⁻¹' t ⊆ u)
    (ha : ptMap a ⁻¹' s ⊆ v) (hb : Set.MapsTo (ptMap b) v u) :
    (G.pull g u t).comp (G.push f s t) = (G.push b v u).comp (G.pull a v s) := by
  apply ext_acyclic hf
  intro M hm hv
  have hv' : ((pull a).obj M).AcyclicOver b := fun i =>
    ((pull g).map_isZero (hv i)).of_iso ((HigherAPI.flat sq hg _).some.app M).symm
  have h' : ((push f).obj M).CohOn t := coh hm hf hs 0
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_acyclic hf hs hm hv,
    G.pull_cl hg ht h', G.pull_cl (hg.base sq.flip) ha hm,
    push_acyclic (hf.base sq) hb (hm.pull a ha) hv']
  exact G.cl_iso u ((HigherAPI.flat sq hg 0).some.app M)

lemma closed (hf : ClosedImm f) (h : ptMap f '' s = t) :
    Function.Bijective (G.push f s t) := by
  have hs : Set.MapsTo (ptMap f) s t := fun x hx => h.subset ⟨x,hx,rfl⟩
  have hp := hf.finiteMap.proper
  exact ClosedDevissage.bijective hf h _
    (fun M hm => ⟨coh hm hp hs 0, aff hp hf.affine hs hm⟩)

public theorem api : GPushAPI k where
  rpush := coh
  push_cl := push_cl
  push_affine := aff
  push_id := pid
  push_comp hf hg hs ht x := DFunLike.congr_fun (comp hf hg hs ht) x
  incl_push := incl_push
  pull_push sq hf hg hs ht ha hb x := DFunLike.congr_fun (pull_push sq hf hg hs ht ha hb) x
  closed_devissage := closed
  induction_high := induction_high

end PushProof
end OAI.NumberTheory.Langlands.AG
