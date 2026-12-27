module

public import OAI.NumberTheory.BirchSwinnertonDyer.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Triangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Local

/-! # The embedding coordinates -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
open BSD BSD.Common Abelian CategoryTheory
section
variable {F : Type} [Field F] [NumberField F]
  (M : Type) [Field M] [NumberField M] [Algebra F M] (A : AV F)

abbrev Full : AV F := (A.bc (algebraMap F M)).res F

@[instance_reducible] def Inner : Variant → AV F
| .full => Full M A
| .kernel => A.traceKernel M

abbrev Out (k : Variant) : AV ℚ := (Inner M A k).res ℚ

lemma output_eq (k : Variant) : output M A.spec k = (Out M A k).spec := by
  cases k
  · rfl
  · change (A.spec.traceKernel M).res ℚ = _
    rw [A.spec_traceKernel M]
    rfl

def incl : (k : Variant) → (Inner M A k).Hom (Full M A)
| .full => 𝟙 _
| .kernel => A.traceKernelι M

end

variable {K : Base} [NumberField K]
local notation "H" => K.fixingSubgroup
local notation "σ" => K.fixingSubgroupEquiv
local notation "η" => algebraMap K Ω
local notation "η₀" => algebraMap ℚ Ω

namespace Outer
open scoped WeilSep

variable (X : AV K)

abbrev ob : GS Ω := (X.res ℚ).toGS.bc η₀

def pr : ob X ⟶ X.toGS.bc η :=
  X.resCoord η₀ η (Subsingleton.elim _ _)

def ins : X.toGS.bc η ⟶ ob X :=
  X.resIns η₀ η (Subsingleton.elim _ _)

lemma ins_pr : ins X ≫ pr X = 𝟙 _ :=
  X.resIns_resCoord _

/-- Read coordinate i via the marked coordinate of a translate. -/
lemma read (g : G) (i : K →+* Ω) (w : g.toRingEquiv.toRingHom.comp η = i)
    (x : (X.res ℚ).pts Ω) :
    (X.resCoord η₀ i (Subsingleton.elim _ _)).app (.id Ω) (g • x) =
    X.map _ w ((pr X).app (.id Ω) x) := by
  have coord :
      (pr X).app (.id Ω) x = X.resPt (.id Ω) (Subsingleton.elim _ _) x := by
    nth_rw 1 [← (X.res ℚ).map_id x]
    exact X.resCoord_app_map _ _ _ _ _ _
  rw [coord]
  refine Eq.trans ?_ (X.map_resPt _ w (.id Ω) (Subsingleton.elim _ _) x).symm
  exact X.resCoord_app_map _ _ _ g.toRingEquiv.toRingHom (Subsingleton.elim _ _) x

abbrev P : (X.res ℚ).pts Ω →+ X.pts Ω := (pr X).app (.id Ω)
abbrev E : X.pts Ω →+ (X.res ℚ).pts Ω := (ins X).app (.id Ω)

lemma equiv (g : H) (x) : P X ((g : G) • x) = σ g • P X x :=
  read X g η (σ g).toAlgHom.comp_algebraMap x

lemma detect (x) (h : ∀ g : G, P X (g • x) = 0) : x = 0 := by
  apply (GS.isoPt (X.resSplit (RingPushout.embeddings ℚ K Ω)) (.id Ω)).injective
  rw [map_zero]
  funext i
  change (X.resCoord η₀ i.toRingHom i.comp_algebraMap).app (.id Ω) x = 0
  let g : G := AlgEquiv.ofBijective (i.liftNormal Ω) (AlgHom.normal_bijective ℚ Ω Ω _)
  have hr := read X g i.toRingHom (RingHom.ext (i.liftNormal_commutes Ω)) (g⁻¹ • x)
  erw [smul_inv_smul, h g⁻¹, map_zero] at hr
  exact hr

lemma support (g : G) (hg : g ∉ H) (y) : P X (g • E X y) = 0 := by
  let i := g⁻¹.toRingEquiv.toRingHom.comp η
  have ne : η ≠ i := by
    intro h
    apply hg
    rw [← Subgroup.inv_mem_iff]
    exact DFunLike.congr_fun h.symm
  have hr := read X g⁻¹ i rfl (g • E X y)
  rw [inv_smul_smul] at hr
  have hz := congr($(X.resIns_resCoord_of_ne (f := η₀)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) ne).app (.id Ω) y)
  apply (show Function.Bijective (X.map (f := η) (g := i) _ rfl) from
    X.space.map_bijective_equiv g⁻¹.toRingEquiv rfl).injective
  rw [map_zero]
  exact hr.symm.trans hz

end Outer

variable {M : Type} [Field M] [NumberField M] [Algebra K M] (A : AV K)
local notation "Letter" => M →ₐ[K] Ω
local notation "Ao" => A.toGS.bc η
local notation "Wo" => GS.bc (AV.toGS (Full M A)) η

namespace Middle

def pr (i : Letter) : Wo ⟶ Ao :=
  A.resBCoord η _ i.comp_algebraMap

open scoped Classical

def ins (i : Letter) : Ao ⟶ Wo :=
  GS.piι (fun _ => Ao) i ≫ (A.resBSplit (RingPushout.embeddings K M Ω)).inv

lemma ins_pr (i j : Letter) :
    ins A i ≫ pr A j = if j = i then 𝟙 _ else 0 := by
  change (_ ≫ _) ≫ (A.resBSplit (RingPushout.embeddings K M Ω)).hom ≫ GS.piπ _ j = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  split
  · subst j; exact GS.piι_π_same _ i
  · exact GS.piι_π_ne _ (Ne.symm ‹_›)

lemma ins_trace (i : Letter) : ins A i ≫ (A.resTrace M).bc η = 𝟙 _ := by
  rw [A.resTrace_split (RingPushout.embeddings K M Ω), Preadditive.comp_sum]
  change ∑ j : Letter, (ins A i ≫ pr A j) = _
  simp only [ins_pr, Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true]

abbrev P (i : Letter) : (Full M A).pts Ω →+ A.pts Ω :=
  (pr A i).app (.id Ω)

lemma detect (x) (h : ∀ i : Letter, P A i x = 0) : x = 0 := by
  apply (GS.isoPt (A.resBSplit (RingPushout.embeddings K M Ω)) (.id Ω)).injective
  rw [map_zero]
  exact funext h

lemma equiv (g : H) (i : Letter) (x) : P A (move g i) (σ g • x) = σ g • P A i x :=
  (A.map_resBCoord _ (σ g).toAlgHom.comp_algebraMap (i := i.toRingHom)
    (h := i.comp_algebraMap) (h' := (move g i).comp_algebraMap) rfl x).symm

def pair (i u : Letter) : (k : Variant) → (Ao ⟶ (Inner M A k).toGS.bc η)
| .full => ins A i - ins A u
| .kernel => GS.kerLift (u := (A.resTrace M).bc η) (ins A i - ins A u)
    (by rw [Preadditive.sub_comp, ins_trace, ins_trace, sub_self])

lemma pair_incl (i u : Letter) (k : Variant) :
    pair A i u k ≫ (incl M A k).bc η = ins A i - ins A u := by
  cases k <;> rfl

end Middle

namespace Coord

variable (k : Variant)
local notation "X" => Inner M A k
local notation "Y" => Out M A k
local notation "Yo" => GS.bc (AV.toGS Y) η₀

def pr (i : Letter) : Yo ⟶ Ao :=
  Outer.pr X ≫ (incl M A k).bc η ≫ Middle.pr A i
def anti (i u : Letter) : Ao ⟶ Yo :=
  Middle.pair A i u k ≫ Outer.ins X

open scoped Classical in
lemma anti_pr (i u v : Letter) :
    anti A k i u ≫ pr A k v =
    (if v = i then 𝟙 _ else 0) - (if v = u then 𝟙 _ else 0) := by
  rw [anti, pr, Category.assoc, ← Category.assoc (Outer.ins X), Outer.ins_pr,
    Category.id_comp, ← Category.assoc, Middle.pair_incl, Preadditive.sub_comp,
    Middle.ins_pr, Middle.ins_pr]

/-- Transport to the algebraic closure used by our conventions for torsion. -/
def e : A.pts Ω ≃+ A.spec.geom :=
  AddEquiv.ofBijective (A.mapPts (axis K).toAlgHom)
    (A.space.map_bijective_equiv _ (axis K).toAlgHom.comp_algebraMap)

omit [NumberField K] in
lemma e_action (g : H) (x) :
    e A (σ g • x) = A.spec.act (galAxis K g) (e A x) := by
  change A.mapPts _ (A.mapPts _ x) =
    A.mapPts (galAxis K g).toAlgHom (A.mapPts _ x)
  rw [GS.mapPts_mapPts, GS.mapPts_mapPts]
  exact congrArg (A.mapPts · x) (AlgHom.ext fun _ => (galAxis_axis K g _).symm)

def proj (i : Letter) : (Y).spec.geom →+ A.spec.geom :=
  (e A).toAddMonoidHom.comp ((pr A k i).app (.id Ω))
def insert (i u : Letter) : A.spec.geom →+ (Y).spec.geom :=
  ((anti A k i u).app (.id Ω)).comp (e A).symm.toAddMonoidHom

lemma proj_def (i : Letter) (x) :
    proj A k i x = e A (Middle.P A i ((incl M A k).onPts Ω (Outer.P X x))) := rfl

lemma equiv (i : Letter) (g : H) (x) :
    proj A k (move g i) ((Y).spec.act g x) = A.spec.act (galAxis K g) (proj A k i x) := by
  rw [proj_def, proj_def, ← e_action, ← Middle.equiv,
    ← GS.NatHom.onPts_smul, ← Outer.equiv]
  rfl

lemma incl_inj : Function.Injective ((incl M A k).onPts Ω) := by
  cases k
  · exact fun _ _ h => h
  · exact fun _ _ h => Subtype.ext h

lemma detect (x) (h : ∀ (i : Letter) g, proj A k i ((Y).spec.act g x) = 0) : x = 0 := by
  refine Outer.detect X x fun g => incl_inj A k ?_
  rw [map_zero]
  exact Middle.detect A _ (fun i => (e A).injective ((h i g).trans (map_zero _).symm))

lemma support (i u v : Letter) (g : G) (hg : g ∉ H) (x) :
    proj A k v ((Y).spec.act g (insert A k i u x)) = 0 := by
  rw [proj_def, show Outer.P X ((Y).spec.act g (insert A k i u x)) = 0 from
    Outer.support X g hg ((Middle.pair A i u k).app (.id Ω) ((e A).symm x))]
  rw [map_zero, map_zero, map_zero]

lemma proj_l {i u : Letter} (h : i ≠ u) (x) : proj A k i (insert A k i u x) = x := by
  change e A ((anti A k i u ≫ pr A k i).app (.id Ω) _) = _
  rw [anti_pr, _root_.ite_eq_left rfl, _root_.ite_eq_right h, sub_zero]
  exact (e A).apply_symm_apply x

lemma proj_r {i u : Letter} (h : i ≠ u) (x) : proj A k u (insert A k i u x) = -x := by
  change e A ((anti A k i u ≫ pr A k u).app (.id Ω) _) = _
  rw [anti_pr, _root_.ite_eq_right h.symm, _root_.ite_eq_left rfl, zero_sub]
  change e A (-(e A).symm x) = _
  rw [map_neg, AddEquiv.apply_symm_apply]

lemma proj_z {i u v : Letter} (hi : v ≠ i) (hu : v ≠ u) (x) :
    proj A k v (insert A k i u x) = 0 := by
  change e A ((anti A k i u ≫ pr A k v).app (.id Ω) _) = _
  rw [anti_pr, _root_.ite_eq_right hi, _root_.ite_eq_right hu, sub_zero]
  exact map_zero (e A)

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
