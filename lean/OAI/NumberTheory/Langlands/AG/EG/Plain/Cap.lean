module

public import OAI.NumberTheory.Langlands.AG.EG.Bridge
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.EG.ResolveMove

/-! # Cap is transported from EG; laws
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {s : Set X.Pt}

namespace EG.Plain

open Limits

variable [MeshAPI k] [FTSep X] [FTSep Y]
variable {t u : Set X.Pt} {P : WPerf X} {M : QC X}

variable (d : Plain X) (h : s ∩ t ⊆ u)

omit [FTSep X] in
include d h in
lemma tor_good (p : P.Supp s) (m : M.CohOn t) :
    CD.Good (Ok (D X) u) (torCD P M) :=
  d.coh.tensor (P := lifted P) p (d.good.mp m) h 0

include d h in
lemma tor_coh (p : P.Supp s) (m : M.CohOn t) (T : ℤ → QC X)
    (v : ∀ i, Nonempty (P.TorSystem M i (T i))) :
    (∀ i, (T i).CohOn u) ∧ Set.Finite {i | ¬ IsZero (T i)} := by
  obtain ⟨⟨a,b,r⟩,g⟩ := d.tor_good h p m
  choose f e using fun i => tor_bij (v i).some
  refine ⟨fun i => d.good.mpr ((replete.bij (e i)).mpr (g i)),
    (Set.finite_Icc a b).subset ?_⟩
  intro i n
  by_contra hi
  exact n (zero (vanishOfBij (e i) (r i (by rw [Set.mem_Icc] at hi; omega))))

def transport (d : Plain X) (h : s ∩ t ⊆ u) : WK s →ₗ[ℚ] G t →ₗ[ℚ] G u where
  toFun x := (d.equiv u).symm.toLinearMap ∘ₗ
    cap d.coh h (WK.discrete.symm x) ∘ₗ (d.equiv t).toLinearMap
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp

lemma spec : WK.CapSpec (d.transport h) := by
  intro P p M m T v
  apply (d.equiv u).injective
  change d.equiv u ((d.equiv u).symm (cap d.coh h _ (d.equiv t _))) = _
  erw [LinearEquiv.apply_symm_apply, lift_of p, d.cl m,
    cap_of_cl _ _ _ (d.good.mp m)]
  refine Eq.trans ?_ ((d.equiv u).toAddEquiv.map_finsum _).symm
  apply finsum_congr
  intro i
  obtain ⟨f,b⟩ := tor_bij (v i).some
  have g := (d.tor_coh h p m T v).1 i
  change (-1 : ℚ)^i • Groth.cl _ ((torCD P M).H i) = d.equiv u _
  rw [map_smul,d.cl g,Groth.eq (d.good.mp g) ((d.tor_good h p m).2 i) b]

include d in
lemma cap_spec : WK.CapSpec (WK.cap h) := by
  have e := Exists.intro _ (d.spec h) (p := WK.CapSpec)
  rw [WK.cap,dite_eq_left e]
  exact e.choose_spec

lemma formula (x : WK s) (z : G t) :
    d.equiv u (WK.cap h x z) = cap d.coh h (WK.discrete.symm x) (d.equiv t z) := by
  have eq : WK.cap h = d.transport h := by
    refine WK.ext fun P p => K0.ext fun M m => ?_
    obtain ⟨T,v⟩ := tor d.coh.can P M
    exact (d.cap_spec h p m T v).trans (d.spec h p m T v).symm
  rw [eq]
  exact (d.equiv u).apply_symm_apply _

lemma of_cl (p : P.Supp s) (m : M.CohOn t) :
    d.equiv u (WK.cap h (WK.of P p) (G.cl t M)) = Groth.euler _ (torCD P M) := by
  erw [formula,lift_of p,d.cl m,cap_of_cl _ _ _ (d.good.mp m)]

lemma gclass (x : WK s) :
    d.equiv s (WK.gclass x) = euler d.coh (WK.discrete.symm x) := by
  have m : (QC.unit X).CohOn Set.univ := QC.IsFinite.cohOn (fun A _ => inferInstanceAs (Module.Finite A A))
  rw [WK.gclass_eq,formula,d.cl m]
  exact cap_right _ _ (d.good.mp m) rfl

include d

lemma gclass_bij (h : ∀ M : QC X, M.CohOn s → M.Res) :
    Function.Bijective (WK.gclass (s := s)) := by
  have b : Function.Bijective ((d.equiv s) ∘ WK.gclass) := by
    rw [show ((d.equiv s) ∘ WK.gclass) = _ from funext d.gclass]
    exact ((d.regular h).bijective d.coh).comp WK.discrete.symm.bijective
  refine ⟨Function.Injective.of_comp b.1, fun x => ?_⟩
  obtain ⟨y,e⟩ := b.2 (d.equiv s x)
  exact ⟨y,(d.equiv s).injective e⟩

lemma gclass_res (p : P.Supp s) (m : M.CohOn s) (r : P.Resolves M) :
    WK.gclass (WK.of P p) = G.cl s M := by
  obtain ⟨_,_,i⟩ := of_resolves r
  apply (d.equiv s).injective
  erw [gclass,d.cl m,lift_of p,euler_of]
  exact (Groth.euler_qi (d.coh.wide s) (d.coh.good (P := lifted P) p) i).trans
    (Groth.euler_single replete (d.good.mp m))

lemma unit (z : G s) :
    WK.cap (s := Set.univ) Set.inter_subset_right 1 z = z := by
  apply (d.equiv s).injective
  have e : WK.discrete.symm (1 : WK (Set.univ : Set X.Pt)) = 1 :=
    WK.pullF_one (GD.backSteps X)
  rw [formula,e,cap_unit]

lemma assoc {v r r' : Set X.Pt}
    (a : s ∩ t ⊆ r) (b : r ∩ u ⊆ v) (c : t ∩ u ⊆ r') (e : s ∩ r' ⊆ v)
    (x : WK s) (y : WK t) (z : G u) :
    WK.cap b (WK.mul a x y) z = WK.cap e x (WK.cap c y z) := by
  apply (d.equiv v).injective
  have g : WK.discrete.symm (WK.mul a x y) =
      WK.mul a (WK.discrete.symm x) (WK.discrete.symm y) :=
    WK.pullF_mul _ WK.over_id WK.over_id WK.over_id _ _ _ _
  rw [formula,formula,formula,g,cap_assoc _ a b c e,LinearMap.comp_apply]

lemma cap_pull (d' : Plain Y) {f : Y ⟶ X} (hf : Flat f)
    {s' t' u' : Set Y.Pt} (hs : ptMap f ⁻¹' s ⊆ s') (ht : ptMap f ⁻¹' t ⊆ t')
    (hu : ptMap f ⁻¹' u ⊆ u') (h' : s' ∩ t' ⊆ u') (x : WK s) (z : G t) :
    G.pull f u' u (WK.cap h x z) = WK.cap h' (WK.pull f hs x) (G.pull f t' t z) := by
  have e : WK.pullG ((D X).fromDiscrete f) hs (WK.discrete.symm x) =
      WK.discrete.symm (WK.pull f hs x) := by
    apply WK.discrete.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (WK.forget_pullG ..).trans
      (congrArg (WK.pull f hs) (WK.discrete.apply_symm_apply x))
  apply (d'.equiv u').injective
  rw [d.natural d' hf hu, formula, formula, pull_cap _ d'.coh _ _ hs ht hu h h', e,
    d.natural d' hf ht]

lemma enlarge {s' t' u' : Set X.Pt} (hs : s ⊆ s') (ht : t ⊆ t') (hu : u ⊆ u')
    (h' : s' ∩ t' ⊆ u') (x : WK s) (z : G t) :
    G.incl u u' (WK.cap h x z) = WK.cap h' (WK.enlarge hs x) (G.incl t t' z) := by
  have e : WK.enlarge (F := Arrows.plain X) hs =
      WK.pull (𝟙 X) (WK.over_id.trans hs) :=
    WK.ext fun _ p => by rw [WK.enlarge_of,WK.pull_of]; rfl
  have hf : Flat (𝟙 X) := (OpenImm.of_isIso _).locally _
  have g {s s' : Set X.Pt} (a : s ⊆ s') : G.incl s s' = G.pull (𝟙 X) s' s :=
    K0.ext fun _ m => (G.incl_cl a m).trans (pull_cl hf (WK.over_id.trans a) m).symm
  rw [e,g ht,g hu]
  exact d.cap_pull h d hf (WK.over_id.trans hs) (WK.over_id.trans ht) (WK.over_id.trans hu) h' x z

omit d
variable (all : ∀ X : Space k, [FTSep X] → Plain X)
include all

lemma api : CapAPI k where
  tor := tor (all _).coh.can
  tor_coh p _ m _ v := (all _).tor_coh (Set.Subset.refl _) p m _ v
  cap_spec := (all _).cap_spec
  cap_unit := (all _).unit
  cap_assoc := (all _).assoc
  cap_enlarge hs ht hu h := (all _).enlarge h hs ht hu
  cap_pull hf _ _ _ _ _ _ hs ht hu h := (all _).cap_pull h (all _) hf hs ht hu
  gclass_bijective := (all _).gclass_bij

lemma resolve_api : CapResolveAPI k where
  resolves m := resolves (all _).coh ((all _).good.mp m)
  resolves_gclass := (all _).gclass_res
  resolves_pull hf _ _ r m _ _ _ sq := resolves_pull hf r m sq

end EG.Plain
end OAI.NumberTheory.Langlands.AG
