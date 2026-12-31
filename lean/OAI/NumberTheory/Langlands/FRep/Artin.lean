module

public import OAI.NumberTheory.Langlands.FRep.Tower
public import OAI.NumberTheory.Langlands.FRep.GermEval
public import OAI.NumberTheory.Langlands.FRep.Inflate
import OAI.NumberTheory.Langlands.FRep.GermTransport
import OAI.NumberTheory.Langlands.GlobalMap

/-!
# Artin multiplicities and Galois actions on the Selmer tower
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

/-!
## Artin isotypic parts of the Selmer tower
-/

namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F)) (T : Finset (FinPlace F)) (i : ClosureHom F K)

open Langlands.FinPlace

open Topology

lemma postGerm_mem_selmerTowerSpace {Y : FRep E (AbsGal F)} (f : X →ₗ[E] Y)
    (hf : ∀ᶠ g in 𝓝 1, ∀ x, f (X.ρ g x) = Y.ρ g (f x)) {z}
    (hz : z ∈ X.selmerTowerSpace p T) :
    postGerm f hf z ∈ Y.selmerTowerSpace p T := by
  obtain ⟨l,hl,h⟩ := X.exists_good_level p T hz hf
  obtain ⟨c,hc,e⟩ := (X.mem_selmerLevel p T l.emb _).mp hl
  let u : (X.galRes l.emb).Hom (Y.galRes l.emb) :=
    ⟨f, fun g => LinearMap.ext (h _ ⟨g,rfl⟩)⟩
  exact Y.selmerLevel_le p T l.emb ((Y.mem_selmerLevel ..).mpr
    ⟨u.pushH1 c, selmerOver_functorial p _ u hc,
      resGerm_rep_post l.emb.galMap.toMonoidHom l.emb.galMap.continuous u hf e⟩)

variable {τ : FRep E (AbsGal F)} (h : τ.OpenKer)

lemma evalGerm_mem_selmerTowerSpace_iff (z) :
    z ∈ (τ.linHom X).selmerTowerSpace p T ↔
      ∀ t, X.evalGerm h z t ∈ X.selmerTowerSpace p T :=
  X.evalGerm_mem_iff h (fun Y => Y.selmerTowerSpace p T)
    (fun _ _ => postGerm_mem_selmerTowerSpace p _ T _ _) z

def selmerEval :
    (τ.linHom X).selmerOver p T →ₗ[E] τ.ρ.IntertwiningMap (X.selmerTower p T) :=
  let Y := τ.linHom X
  { toFun := fun c =>
      ⟨(X.evalGerm h (Y.germH1 c)).codRestrict _
        ((X.evalGerm_mem_selmerTowerSpace_iff p T h _).mp
          ((Y.germH1_mem_selmerTowerSpace p T _).mpr c.property)),
        fun g => LinearMap.ext fun t => Subtype.ext
          ((X.evalGerm_fixed_iff h _).mp (fun g => Y.germH1_fixed g c) g t)⟩
    map_add' := fun c d => DFunLike.ext _ _ fun t => Subtype.ext (by
      change X.evalGerm h (Y.germH1 (c.val + d.val)) t = _
      rw [map_add, map_add]; rfl)
    map_smul' := fun a c => DFunLike.ext _ _ fun t => Subtype.ext (by
      change X.evalGerm h (Y.germH1 (a • c.val)) t = _
      rw [map_smul, map_smul]; rfl) }

lemma selmerEval_bijective : Function.Bijective (X.selmerEval p T h) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  let Y := τ.linHom X
  constructor
  · exact fun c d he => Subtype.ext (Y.germH1_injective ((X.bijective_evalGerm h).1
      (LinearMap.ext fun t => congrArg Subtype.val (DFunLike.congr_fun he t))))
  · intro f
    obtain ⟨z,he⟩ := (X.bijective_evalGerm h).2
      ((X.selmerTowerSpace p T).subtype ∘ₗ f.toLinearMap)
    have hz : z ∈ Y.selmerTowerSpace p T :=
      (X.evalGerm_mem_selmerTowerSpace_iff p T h _).mpr (fun t => by rw [he]; exact (f t).property)
    have hf := (X.evalGerm_fixed_iff h z).mpr (fun g t => by
      rw [he]
      exact congrArg Subtype.val (f.isIntertwining _ _ g t))
    obtain ⟨c,hc,rfl⟩ := Y.selmerTower_descent p T hz hf
    exact ⟨⟨c,hc⟩, DFunLike.ext _ _ fun t => Subtype.ext (DFunLike.congr_fun he t)⟩

/-- Evaluation isomorphism from the Selmer group of Hom(τ,X)
to the multiplicity space of τ in the Selmer tower. -/
def selmerEvalEquiv :
    (τ.linHom X).selmerOver p T ≃ₗ[E] τ.ρ.IntertwiningMap (X.selmerTower p T) :=
  LinearEquiv.ofBijective _ (X.selmerEval_bijective p T h)

lemma selmerEvalEquiv_apply (c) (t) :
    (X.selmerEvalEquiv p T h c t).val = X.evalGerm h ((τ.linHom X).germH1 c) t :=
  rfl

def evalHomAtLevel (hk : i.range ≤ τ.ρ.ker) (t : τ) :
    ((τ.linHom X).galRes i).Hom (X.galRes i) :=
  ⟨LinearMap.applyₗ t, fun g => LinearMap.ext fun (f : τ →ₗ[E] X) => by
    have e : τ.ρ (i.galMap g)⁻¹ = 1 := hk (i.range.inv_mem ⟨g,rfl⟩)
    change X.ρ _ (f (τ.ρ (i.galMap g)⁻¹ t)) = X.ρ _ (f t)
    rw [e]; rfl⟩

/-- Evaluation in the tower really is restriction and evaluation of classes. -/
lemma selmerEval_at (hk : i.range ≤ τ.ρ.ker) (c) (t) :
    (X.selmerEvalEquiv p T h c t).val =
      X.galAtGerm i ((X.evalHomAtLevel i hk t).pushH1 ((τ.linHom X).galResH1 i c)) := by
  apply (X.galResGerm_bijective i).1
  rw [selmerEvalEquiv_apply, galResGerm_at]
  induction c.val using H1.inductionOn
  rfl

variable {κ : FRep E (AbsGal K)} (hκ : κ.OpenKer)

/-- Evaluation at arbitrary base. -/
def selmerEvalOver :
    (κ.linHom (X.galRes i)).selmerOver p (above i.base T) ≃ₗ[E]
      κ.ρ.IntertwiningMap ((X.selmerTower p T).along i.galMap.toMonoidHom) :=
  ((X.galRes i).selmerEvalEquiv p (above i.base T) hκ).trans
    (κ.ρ.homIntoCongr (X.selmerTower_res p T i).symm)

end OAI.NumberTheory.Langlands.FRep

/-!
## Conjugation of cochains for a normal level
-/

namespace OAI.NumberTheory.Langlands.FRep

open Topology

variable {G H : Type} [Group G] [Group H]
    (i : H →* G) (s : G)

lemma exists_conjugate (hinj : Function.Injective i) (hn : i.range.Normal) :
    ∃ u : H →* H, ∀ g, i (u g) = s⁻¹ * i g * s := by
  choose u hu using fun g => hn.conj_mem' (i g) ⟨g,rfl⟩ s
  let v : H →* H :=
    { toFun := u
      map_one' := hinj (by simp [hu])
      map_mul' g h := hinj (by rw [hu, map_mul, map_mul, hu, hu]; group) }
  exact ⟨v, hu⟩

variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [TopologicalSpace G] [TopologicalSpace H] (X : FRep k G) (hi : IsOpenEmbedding i) [IsTopologicalGroup G]
    (u : H →* H) (hu : ∀ g, i (u g) = s⁻¹ * i g * s)

include hi hu

def conjugateZ1 (c : (X.comp i).Z1) : (X.comp i).Z1 :=
  have hc : Continuous u := hi.isEmbedding.continuous_iff.mpr (by
    rw [show i ∘ u = fun g => s⁻¹ * i g * s from funext hu]
    exact (continuous_const.mul hi.continuous).mul continuous_const)
  .mk (fun g => X.ρ s (c (u g)))
    (fun g g' => by
      rw [map_mul, c.map_mul, map_add]
      change _ + X.ρ s (X.ρ (i _) _) = _ + X.ρ (i _) (X.ρ s _)
      rw [hu, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul]
      rfl)
    (fun l => (c.continuous (l ∘ₗ X.ρ s)).comp hc)

lemma conjugateZ1_apply (c g) :
    X.conjugateZ1 i s hi u hu c g = X.ρ s (c (u g)) := rfl

lemma germRep_atGerm (c : (X.comp i).Z1) :
    X.germRep s (X.atGerm i hi ((X.comp i).mkH1 c)) =
      X.atGerm i hi ((X.comp i).mkH1 (X.conjugateZ1 i s hi u hu c)) := by
  obtain ⟨j,hj⟩ := hi.injective.hasLeftInverse
  have e : X.atGerm i hi ((X.comp i).mkH1 c) = X.germ (fun g => c (j g)) := by
    apply (X.bijective_resGerm i hi).1
    rw [resGerm_atGerm, germH1_mkH1, resGerm_germ]
    congr 1
    funext g
    rw [hj]
  apply (X.bijective_resGerm i hi).1
  rw [e, germRep_germ, resGerm_germ, resGerm_atGerm, germH1_mkH1]
  congr 1
  funext g
  rw [conjugateZ1_apply, ← hu, hj]

end OAI.NumberTheory.Langlands.FRep

/-!
## Galois group action and descent on a Selmer group
-/

namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F)) (T : Finset (FinPlace F)) (i : ClosureHom F K)

open Langlands.FinPlace

variable (h : i.base.IsGalois)

/-- Action of Gal(K/F) on a Selmer group, induced by the action on the tower. -/
def selmerGal :
    Representation E i.base.Gal ((X.galRes i).selmerOver p (above i.base T)) :=
  (X.selmerTower p T).descending _ (i.surjective_res i.finite h)
    (i.ker_res i.finite h) (X.selmerFixedEquiv p T i)

/-- Compatibility with the tower action by conjugation. -/
lemma galAtGerm_selmerGal (g c) :
    X.galAtGerm i (X.selmerGal p T i h (i.res i.finite h g) c) =
      X.germRep g (X.galAtGerm i c) :=
  congrArg Subtype.val ((X.selmerTower p T).descending_apply _
    (i.surjective_res i.finite h) (i.ker_res i.finite h) (X.selmerFixedEquiv p T i) g c)

/-- On a class represented by a cocycle, the action is conjugation of
the argument together with the given action on coefficients. -/
lemma selmerGal_cochain (s) (c) (hc : (X.galRes i).mkH1 c ∈ (X.galRes i).selmerOver p (above i.base T)) :
    ∃ (u : AbsGal K →* AbsGal K) (d : (X.galRes i).Z1),
      (∀ g, i.galMap (u g) = s⁻¹ * i.galMap g * s) ∧
      (∀ g, d g = X.ρ s (c (u g))) ∧
      (X.selmerGal p T i h (i.res i.finite h s) ⟨_,hc⟩).val = (X.galRes i).mkH1 d := by
  have hi := i.isOpenEmbedding_galMap i.finite
  have hn : i.range.Normal := by rw [← i.ker_res i.finite h]; infer_instance
  obtain ⟨u,hu⟩ := exists_conjugate i.galMap.toMonoidHom s hi.injective hn
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  refine ⟨u, X.conjugateZ1 i.galMap.toMonoidHom s hi u hu c, hu, fun _ => rfl, ?_⟩
  have hinj : Function.Injective (X.galAtGerm i) := X.atGerm_injective _ _
  apply hinj
  rw [galAtGerm_selmerGal]
  exact X.germRep_atGerm i.galMap.toMonoidHom s hi u hu c

variable (τ : FRep E i.base.Gal)

def fromSelmerGal :
    τ.ρ.IntertwiningMap (X.selmerGal p T i h) ≃ₗ[E]
      (τ.inflateGal i h).ρ.IntertwiningMap (X.selmerTower p T) :=
  (X.selmerTower p T).fromLevelEquiv _ (i.surjective_res i.finite h)
    (i.ker_res i.finite h) (X.selmerFixedEquiv p T i) τ.ρ

/-- Degree-one descent isomorphism of Proposition art:descent. -/
def selmerGalEval :
    ((τ.inflateGal i h).linHom X).selmerOver p T ≃ₗ[E]
      τ.ρ.IntertwiningMap (X.selmerGal p T i h) :=
  (X.selmerEvalEquiv p T (τ.openKer_inflateGal i h)).trans
    (X.fromSelmerGal p T i h τ).symm

/-- The isomorphism is given by restriction and evaluation. -/
lemma selmerGalEval_apply (c) (t : τ) :
    (X.selmerGalEval p T i h τ c t).val =
      (X.evalHomAtLevel i (τ.range_le_ker_inflateGal i h) t).pushH1
        (((τ.inflateGal i h).linHom X).galResH1 i c) := by
  let f := X.fromSelmerGal p T i h τ
  let z := X.selmerEvalEquiv p T (τ.openKer_inflateGal i h) c
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have hinj : Function.Injective (X.galAtGerm i) := X.atGerm_injective _ _
  exact hinj ((congrArg Subtype.val (DFunLike.congr_fun (f.apply_symm_apply z) t)).trans
    (X.selmerEval_at p T i _ _ _ _))

end OAI.NumberTheory.Langlands.FRep

/-!
## Degree-zero tower and descent
-/

namespace OAI.NumberTheory.Langlands.FRep

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    {E : Type} [Field E]
    (X : FRep E (AbsGal F)) (i : ClosureHom F K)

/-- The degree-zero tower: smooth vectors of X. -/
abbrev towerZero := X.ρ.smoothPart

omit [NumberField F] in
lemma smooth_towerZero : X.towerZero.Smooth := X.ρ.smooth_smoothPart

omit [NumberField F] in
lemma admissible_towerZero : X.towerZero.Admissible := X.towerZero.admissible_of_finite

def towerZeroFixedEquiv :
    (X.galRes i).ρ.invariants ≃ₗ[E] X.towerZero.fixed i.range :=
  X.ρ.smoothPartFixed i.galMap.toMonoidHom (i.isOpen_range i.finite)

lemma towerZeroFixedEquiv_apply (x) :
    (X.towerZeroFixedEquiv i x).val.val = (x.val : X) := rfl

lemma mem_towerZero (x : X) :
    x ∈ X.ρ.smoothVectors ↔ ∃ l : NFLevel F, x ∈ (X.galRes l.emb).ρ.invariants := by
  constructor
  · intro hx
    obtain ⟨l, _, hl⟩ := NFLevel.exists_normal_level (S := {g | X.ρ g x = x}) hx
    exact ⟨l, fun g => hl ⟨g,rfl⟩⟩
  · rintro ⟨l,h⟩
    exact (X.towerZeroFixedEquiv l.emb ⟨x,h⟩).val.property

def towerZeroEval {τ : FRep E (AbsGal F)} (hτ : τ.OpenKer) :
    (τ.linHom X).ρ.invariants ≃ₗ[E] τ.ρ.IntertwiningMap X.towerZero :=
  (Representation.invariantsEquivIntertwiningMap τ.ρ X.ρ).trans
    (X.ρ.smoothPartHom (.id _) IsOpenMap.id hτ.smooth).symm

omit [NumberField F] in
lemma towerZeroEval_apply {τ : FRep E (AbsGal F)} (hτ : τ.OpenKer) (x) (t) :
    (X.towerZeroEval hτ x t).val = (show τ →ₗ[E] X from x.val) t :=
  DFunLike.congr_fun ((X.ρ.smoothPartHom (.id _) IsOpenMap.id hτ.smooth).apply_symm_apply
    (Representation.invariantsEquivIntertwiningMap τ.ρ X.ρ x)) t

def towerZeroEvalOver {τ : FRep E (AbsGal K)} (hτ : τ.OpenKer) :
    (τ.linHom (X.galRes i)).ρ.invariants ≃ₗ[E]
      τ.ρ.IntertwiningMap (X.towerZero.along i.galMap.toMonoidHom) :=
  (Representation.invariantsEquivIntertwiningMap τ.ρ (X.galRes i).ρ).trans
    (X.ρ.smoothPartHom i.galMap.toMonoidHom
      (i.isOpenEmbedding_galMap i.finite).isOpenMap hτ.smooth).symm

variable (h : i.base.IsGalois)

def invariantsGal : Representation E i.base.Gal (X.galRes i).ρ.invariants :=
  X.towerZero.descending _ (i.surjective_res i.finite h) (i.ker_res i.finite h)
    (X.towerZeroFixedEquiv i)

lemma invariantsGal_apply (g x) :
    (X.invariantsGal i h (i.res i.finite h g) x).val = X.ρ g x.val :=
  congrArg Subtype.val (X.towerZero.descending_apply _
    (i.surjective_res i.finite h) (i.ker_res i.finite h) (X.towerZeroFixedEquiv i) g x)

variable (τ : FRep E i.base.Gal)

def fromInvariantsGal :
    τ.ρ.IntertwiningMap (X.invariantsGal i h) ≃ₗ[E]
      (τ.inflateGal i h).ρ.IntertwiningMap X.towerZero :=
  X.towerZero.fromLevelEquiv _ (i.surjective_res i.finite h)
    (i.ker_res i.finite h) (X.towerZeroFixedEquiv i) τ.ρ

/-- Degree-zero descent isomorphism of Proposition art:descent. -/
def invariantsGalEval :
    ((τ.inflateGal i h).linHom X).ρ.invariants ≃ₗ[E]
      τ.ρ.IntertwiningMap (X.invariantsGal i h) :=
  (X.towerZeroEval (τ.openKer_inflateGal i h)).trans
    (X.fromInvariantsGal i h τ).symm

lemma invariantsGalEval_apply (x) (t : τ) :
    (X.invariantsGalEval i h τ x t).val = (show τ →ₗ[E] X from x.val) t := by
  let f := X.fromInvariantsGal i h τ
  let z := X.towerZeroEval (τ.openKer_inflateGal i h) x
  exact (congrArg Subtype.val (DFunLike.congr_fun (f.apply_symm_apply z) t)).trans
    (X.towerZeroEval_apply _ _ _)

end OAI.NumberTheory.Langlands.FRep
