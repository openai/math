module

public import OAI.NumberTheory.Langlands.SelmerGlobal
public import OAI.NumberTheory.Langlands.FRep.GermTransfer
public import OAI.NumberTheory.Langlands.FRep.FRepConjMap
public import OAI.NumberTheory.Langlands.ArtinSmooth
public import OAI.NumberTheory.Langlands.FinPlace.Above
public import OAI.NumberTheory.Langlands.GaloisLevel
import OAI.NumberTheory.Langlands.FRep.GermTransport
import OAI.NumberTheory.Langlands.GlobalMap
import OAI.NumberTheory.Langlands.FRep.GlobalRestrict
import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-!
# The Selmer tower
-/

@[expose] public section
noncomputable section

/-!
## Selmer groups over all finite extensions

Paper 9, Definition art:unions (degree one). We realize all the groups
inside a single space, of germs modulo boundaries. Define the level
space and the tower space (sum/supremum of the level spaces). It will
follow from restriction for Selmer groups that this sum is a union.
-/

namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F)) (T : Finset (FinPlace F)) (i : ClosureHom F K)

open FinPlace

/-- Restrict a germ to K. -/
abbrev galResGerm : X.Germ →ₗ[E] (X.galRes i).Germ :=
  X.resGerm i.galMap.toMonoidHom i.galMap.continuous

/-- Insert a class into the common space. -/
abbrev galAtGerm : (X.galRes i).H1 →ₗ[E] X.Germ :=
  X.atGerm i.galMap.toMonoidHom (i.isOpenEmbedding_galMap i.finite)

section

omit [PeriodRings] [Fact p.Prime] [Algebra ℚ_[p] E]

omit [TopologicalSpace E] [IsTopologicalRing E] in
lemma galResGerm_bijective : Function.Bijective (X.galResGerm i) :=
  X.bijective_resGerm _ (i.isOpenEmbedding_galMap i.finite)

lemma galResGerm_at (c) :
    X.galResGerm i (X.galAtGerm i c) = (X.galRes i).germH1 c :=
  X.resGerm_atGerm _ _ _

lemma galAtGerm_res (c) :
    X.galAtGerm i (X.galResH1 i c) = X.germH1 c :=
  X.atGerm_res _ _ _

end

/-- The level K inside the common space. -/
def selmerLevel : Submodule E X.Germ :=
  ((X.galRes i).selmerOver p (above i.base T)).map (X.galAtGerm i)

lemma mem_selmerLevel (z) :
    z ∈ X.selmerLevel p T i ↔
      ∃ c ∈ (X.galRes i).selmerOver p (above i.base T),
        X.galResGerm i z = (X.galRes i).germH1 c := by
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, X.galResGerm_at ..⟩
  · rintro ⟨c, hc, e⟩
    exact ⟨c, hc, (X.galResGerm_bijective i).1 ((X.galResGerm_at ..).trans e.symm)⟩

/-- The sum (a posteriori, union) of all the levels. -/
def selmerTowerSpace : Submodule E X.Germ :=
  ⨆ l : NFLevel F, X.selmerLevel p T l.emb

lemma selmerLevel_le : X.selmerLevel p T i ≤ X.selmerTowerSpace p T :=
  le_iSup (fun l : NFLevel F => X.selmerLevel p T l.emb) i.level

lemma action_mem_selmerLevel (s : AbsGal F) {z} (hz : z ∈ X.selmerLevel p T i) :
    X.germRep s z ∈ X.selmerLevel p T (i.comp (.auto s⁻¹)) := by
  rw [mem_selmerLevel] at hz ⊢
  obtain ⟨c, hc, he⟩ := hz
  let j := i.comp (.auto s⁻¹)
  have hs (g) : s * i.galMap g = j.galMap g * s := by
    rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, inv_inv, inv_mul_cancel_right]
  let e : (X.galRes i).Equiv (X.galRes j) := X.conjMapEquiv _ _ s hs
  exact ⟨e.congrH1 c, selmerOver_functorial p _ e.toIntertwiningMap hc,
    X.resGerm_rep_conjugate _ _ _ _ s hs he⟩

/-- The Selmer tower $\mathcal H^1(X,T)$, with Galois action. -/
def selmerTower : Representation E (AbsGal F) (X.selmerTowerSpace p T) :=
  X.germRep.subrepresentation _ (fun s => iSup_le (fun l _ hz =>
    X.selmerLevel_le p T _ (X.action_mem_selmerLevel p T l.emb s hz)))

lemma selmerTower_apply (s z) : (X.selmerTower p T s z).val = X.germRep s z := rfl

end OAI.NumberTheory.Langlands.FRep

/-!
## The Selmer tower is a directed union
-/

namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F)) (T : Finset (FinPlace F)) (i : ClosureHom F K)

open FinPlace

private def fills (U : Finset (FinPlace K)) (z : X.Germ) (a : AbsGal K →ₜ* AbsGal F) : Prop :=
  ∃ c ∈ (X.comp a.toMonoidHom).selmerOver p U,
    X.resGerm _ a.continuous z = (X.comp a.toMonoidHom).germH1 c

lemma mem_selmerLevel_comp {L : Type} [Field L] [NumberField L] (j : ClosureHom K L) (z) :
    z ∈ X.selmerLevel p T (j.comp i) ↔
      X.galResGerm i z ∈ (X.galRes i).selmerLevel p (above i.base T) j := by
  have e : (j.comp i).galMap = i.galMap.comp j.galMap :=
    DFunLike.ext _ _ (j.comp_galMap_apply i)
  rw [mem_selmerLevel, mem_selmerLevel]
  change fills p X (above (j.base.comp i.base) T) z (j.comp i).galMap ↔ _
  rw [e, above_comp]
  have h := X.resGerm_comp i.galMap.toMonoidHom j.galMap.toMonoidHom
    i.galMap.continuous j.galMap.continuous z
  exact exists_congr fun c => and_congr_right fun _ =>
    ⟨fun hc => h.symm.trans hc, fun hc => h.trans hc⟩

lemma germH1_mem_selmerLevel {c} (hc : c ∈ X.selmerOver p T) :
    X.germH1 c ∈ X.selmerLevel p T i :=
  ⟨X.galResH1 i c, (X.galResH1_mem_selmerOver p T i c).mpr hc, X.galAtGerm_res i c⟩

lemma selmerLevel_mono {L : Type} [Field L] [NumberField L]
    (j : ClosureHom F L) (h : j.range ≤ i.range) :
    X.selmerLevel p T i ≤ X.selmerLevel p T j := by
  obtain ⟨a,rfl⟩ := i.exists_factor i.finite j h
  intro z
  rw [mem_selmerLevel_comp, mem_selmerLevel]
  rintro ⟨c,hc,e⟩
  rw [e]
  exact germH1_mem_selmerLevel _ _ _ _ hc

lemma directed_selmerLevel :
    Directed (· ≤ ·) (fun l : NFLevel F => X.selmerLevel p T l.emb) := by
  intro l m
  obtain ⟨n,h,h'⟩ := l.directed m
  exact ⟨n, X.selmerLevel_mono p T _ _ h, X.selmerLevel_mono p T _ _ h'⟩

lemma mem_selmerTowerSpace (z) :
    z ∈ X.selmerTowerSpace p T ↔ ∃ l : NFLevel F, z ∈ X.selmerLevel p T l.emb :=
  Submodule.mem_iSup_of_directed _ (X.directed_selmerLevel p T)

open Topology in
lemma exists_good_level {z} (hz : z ∈ X.selmerTowerSpace p T)
    {P : AbsGal F → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ l : NFLevel F, z ∈ X.selmerLevel p T l.emb ∧ ∀ g ∈ l.emb.range, P g := by
  rw [mem_selmerTowerSpace] at hz
  obtain ⟨m,hm⟩ := hz
  obtain ⟨l,hl,hl'⟩ := m.exists_sublevel h
  exact ⟨l, X.selmerLevel_mono p T _ _ hl hm, hl'⟩

lemma galResGerm_mem_selmerTowerSpace (z) :
    X.galResGerm i z ∈ (X.galRes i).selmerTowerSpace p (above i.base T) ↔
      z ∈ X.selmerTowerSpace p T := by
  constructor
  · rw [mem_selmerTowerSpace]
    rintro ⟨l,hl⟩
    exact X.selmerLevel_le p T _ ((X.mem_selmerLevel_comp p T i l.emb z).mpr hl)
  · intro hz
    obtain ⟨l,hl,hl'⟩ := X.exists_good_level p T hz i.level.eventually_range
    obtain ⟨j,he⟩ := i.exists_factor i.finite l.emb (fun _ => hl' _)
    rw [← he, mem_selmerLevel_comp] at hl
    exact (X.galRes i).selmerLevel_le _ _ _ hl

end OAI.NumberTheory.Langlands.FRep

/-!
## Descent on the Selmer tower

Fixed spaces for open subgroups are the levels.
-/

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

variable [PeriodRings]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F)) (T : Finset (FinPlace F)) (i : ClosureHom F K)

open Langlands.FinPlace

lemma germH1_mem_selmerTowerSpace (c) :
    X.germH1 c ∈ X.selmerTowerSpace p T ↔ c ∈ X.selmerOver p T := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  constructor
  · rw [mem_selmerTowerSpace]
    rintro ⟨l,b,hb,e⟩
    rw [← galResH1_mem_selmerOver p _ _ l.emb]
    rw [← X.galAtGerm_res l.emb] at e
    have := l.emb.isOpenEmbedding_galMap l.emb.finite
    rwa [X.atGerm_injective _ this e] at hb
  · exact fun hc => X.selmerLevel_le p T _ (X.germH1_mem_selmerLevel p T (.id F) hc)

lemma selmerTower_descent {z} (hz : z ∈ X.selmerTowerSpace p T)
    (h : ∀ g, X.germRep g z = z) :
    ∃ c ∈ X.selmerOver p T, X.germH1 c = z := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  obtain ⟨l,b,hb,rfl⟩ := (X.mem_selmerTowerSpace p T z).mp hz
  obtain ⟨c, rfl⟩ := X.descends_of_fixed _ (l.emb.isOpenEmbedding_galMap l.emb.finite) b h
  exact ⟨c, (X.galResH1_mem_selmerOver p T l.emb c).mp hb, (X.galAtGerm_res _ _).symm⟩

lemma fixed_iff_mem_selmerLevel {z} (hz : z ∈ X.selmerTowerSpace p T) :
    (∀ g ∈ i.range, X.germRep g z = z) ↔ z ∈ X.selmerLevel p T i := by
  constructor
  · intro h
    obtain ⟨c, hc, e⟩ := (X.galRes i).selmerTower_descent _ _
      ((X.galResGerm_mem_selmerTowerSpace p T i z).mpr hz) (fun g =>
        (X.germRep_res i.galMap.toMonoidHom i.galMap.continuous g z).trans
          (congrArg _ (h _ ⟨g,rfl⟩)))
    exact (X.mem_selmerLevel p T i z).mpr ⟨c,hc,e.symm⟩
  · rintro ⟨c,hc,rfl⟩ _ ⟨g,rfl⟩
    exact X.atGerm_fixed _ _ _ _

lemma smooth_selmerTower : (X.selmerTower p T).Smooth := by
  intro z
  obtain ⟨l,hl⟩ := (X.mem_selmerTowerSpace p T z).mp z.property
  exact l.eventually_range.mono fun _ hg => Subtype.ext
    ((X.fixed_iff_mem_selmerLevel p T _ z.property).mpr hl _ hg)

/-- The tower restricted to K. -/
def selmerTower_res :
    ((X.selmerTower p T).along i.galMap.toMonoidHom).Equiv
      ((X.galRes i).selmerTower p (above i.base T)) :=
  let e := LinearEquiv.ofBijective _ (X.galResGerm_bijective i)
  .mk (e.ofSubmodules _ _ (by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩; exact (X.galResGerm_mem_selmerTowerSpace p T i w).mpr hw
      · obtain ⟨w,rfl⟩ := e.surjective z
        exact fun h => ⟨w, (X.galResGerm_mem_selmerTowerSpace p T i w).mp h, rfl⟩))
    (fun g => LinearMap.ext fun z => Subtype.ext
      (X.germRep_res i.galMap.toMonoidHom i.galMap.continuous g z.val).symm)

lemma selmerTower_res_apply (z) :
    (X.selmerTower_res p T i z).val = X.galResGerm i z := rfl

/-- Canonical identification with a fixed space of the tower. -/
def selmerFixedEquiv :
    (X.galRes i).selmerOver p (above i.base T) ≃ₗ[E] (X.selmerTower p T).fixed i.range :=
  let m := (X.galAtGerm i).restrict
    (p := (X.galRes i).selmerOver p (above i.base T)) (q := X.selmerTowerSpace p T)
    (fun z hz => X.selmerLevel_le p T i ⟨z,hz,rfl⟩)
  LinearEquiv.ofBijective
    (m.codRestrict ((X.selmerTower p T).fixed i.range) (fun z g => Subtype.ext
      ((X.fixed_iff_mem_selmerLevel p T i (m z).property).mpr ⟨z, z.property, rfl⟩ _ g.property)))
    (by
      have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
      constructor
      · exact fun _ _ e => Subtype.ext (X.atGerm_injective _ (i.isOpenEmbedding_galMap i.finite)
          (congrArg (fun w => w.val.val) e))
      · rintro ⟨z,hz⟩
        obtain ⟨c,hc,e⟩ := (X.fixed_iff_mem_selmerLevel p T i z.property).mp
          (fun g hg => congrArg Subtype.val (hz ⟨g,hg⟩))
        exact ⟨⟨c,hc⟩,Subtype.ext (Subtype.ext e)⟩)

lemma selmerFixedEquiv_apply (z) :
    (X.selmerFixedEquiv p T i z).val.val = X.galAtGerm i z := rfl

lemma admissible_selmerTower
    (h : ∀ l : NFLevel F, FiniteDimensional E
      ((X.galRes l.emb).selmerOver p (above l.emb.base T))) :
    (X.selmerTower p T).Admissible := by
  intro S hS
  obtain ⟨l,rfl⟩ := NFLevel.exists_level _ hS
  have := h l
  exact (X.selmerFixedEquiv p T l.emb).finiteDimensional

end OAI.NumberTheory.Langlands.FRep

/-!
## Corestriction and the Selmer tower
-/

namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F)) (T : Finset (FinPlace F)) (i : ClosureHom F K)

open FinPlace

/-- Corestriction from K to F. -/
def galCorH1 : (X.galRes i).H1 →ₗ[E] X.H1 :=
  X.corH1 _ (i.isOpenEmbedding_galMap i.finite)

omit [PeriodRings] [Fact p.Prime] [Algebra ℚ_[p] E] in
/-- In the common space, corestriction is trace (bk:transfer). -/
lemma germH1_galCor (z) :
    X.germH1 (X.galCorH1 i z) =
      ∑ᶠ r : AbsGal F ⧸ i.range, X.germRep r.out (X.galAtGerm i z) :=
  X.germH1_cor i.galMap.toMonoidHom (i.isOpenEmbedding_galMap i.finite) z

lemma galCorH1_mem_selmerOver {z} (hz : z ∈ (X.galRes i).selmerOver p (above i.base T)) :
    X.galCorH1 i z ∈ X.selmerOver p T := by
  let := Fintype.ofFinite (AbsGal F ⧸ i.range)
  rw [← germH1_mem_selmerTowerSpace, germH1_galCor, finsum_eq_sum_of_fintype]
  exact Submodule.sum_mem _ fun r _ => X.selmerLevel_le p T _
    (X.action_mem_selmerLevel p T i r.out ⟨z,hz,rfl⟩)

end OAI.NumberTheory.Langlands.FRep

/-!
## Transition maps under the common-space identification

This file makes explicit that the transition maps when presented
inside the common tower are indeed the usual restriction maps (up
to the canonical identification for a composite of field embeddings
with chosen lifts). And similarly that trace computes corestriction
also between higher levels.
-/

namespace OAI.NumberTheory.Langlands.FRep

variable {F K L : Type} [Field F] [Field K] [Field L]
    {E : Type} [Field E] (X : FRep E (AbsGal F))
    (i : ClosureHom F K) (j : ClosureHom K L)

/-- Canonical identification for composite restriction. -/
def galComposite : ((X.galRes i).galRes j).Equiv (X.galRes (j.comp i)) :=
  X.conjMapEquiv (i.galMap.toMonoidHom.comp j.galMap.toMonoidHom) _ 1 (fun g => by
    rw [one_mul, mul_one]; exact (j.comp_galMap_apply i g).symm)

lemma galComposite_apply (x) : (X.galComposite i j x : X) = x := by
  change X.ρ 1 x = x
  simp

variable [TopologicalSpace E] [IsTopologicalRing E]
    [NumberField F] [NumberField K] [NumberField L]

/-- At higher levels the common-space identification agrees across
`galResGerm`. This computes the embedding of a class from L in terms
of the tower over K. -/
lemma galAtGerm_comp (c : ((X.galRes i).galRes j).H1) :
    X.galResGerm i (X.galAtGerm (j.comp i) ((X.galComposite i j).congrH1 c)) =
      (X.galRes i).galAtGerm j c := by
  obtain ⟨z,hz⟩ := (X.galResGerm_bijective i).2 ((X.galRes i).galAtGerm j c)
  let a := i.galMap.toMonoidHom.comp j.galMap.toMonoidHom
  have ha : Continuous a := i.galMap.continuous.comp j.galMap.continuous
  have h : X.resGerm a ha z = (X.comp a).germH1 c :=
    (X.resGerm_comp i.galMap.toMonoidHom j.galMap.toMonoidHom i.galMap.continuous
      j.galMap.continuous z).trans
        ((congrArg ((X.galRes i).galResGerm j) hz).trans ((X.galRes i).galResGerm_at j c))
  have hs (g) : 1 * a g = (j.comp i).galMap g * 1 := by
    rw [one_mul, mul_one]; exact (j.comp_galMap_apply i g).symm
  have e := X.resGerm_rep_conjugate a (j.comp i).galMap.toMonoidHom ha
    (j.comp i).galMap.continuous 1 hs h
  rw [map_one, Module.End.one_apply] at e
  rw [← hz]
  congr 1
  apply (X.galResGerm_bijective (j.comp i)).1
  rw [galResGerm_at]
  exact e.symm

/-- Restriction is inclusion. -/
lemma galAtGerm_trans (z) :
    X.galAtGerm (j.comp i)
      ((X.galComposite i j).congrH1 ((X.galRes i).galResH1 j z)) = X.galAtGerm i z := by
  apply (X.galResGerm_bijective i).1
  rw [galAtGerm_comp, galAtGerm_res, galResGerm_at]

/-- Corestriction is trace. -/
lemma galAtGerm_cor (c) :
    X.galAtGerm i ((X.galRes i).galCorH1 j c) =
      ∑ᶠ r : AbsGal K ⧸ j.range, X.germRep (i.galMap r.out)
        (X.galAtGerm (j.comp i) ((X.galComposite i j).congrH1 c)) := by
  let := Fintype.ofFinite (AbsGal K ⧸ j.range)
  apply (X.galResGerm_bijective i).1
  rw [galResGerm_at, germH1_galCor, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun r _ => by
    rw [← X.galAtGerm_comp i j]
    exact X.germRep_res i.galMap.toMonoidHom i.galMap.continuous _ _

variable [PeriodRings] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] E]
    (T : Finset (FinPlace F))

open FinPlace

lemma galComposite_mem_selmerOver (c) :
    (X.galComposite i j).congrH1 c ∈
        (X.galRes (j.comp i)).selmerOver p (above (j.comp i).base T) ↔
      c ∈ ((X.galRes i).galRes j).selmerOver p (above j.base (above i.base T)) := by
  have e : above (j.comp i).base T = above j.base (above i.base T) := above_comp ..
  rw [e]
  exact (selmerOver_functorial p _).congr_mem_iff _ _

end OAI.NumberTheory.Langlands.FRep
