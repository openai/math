module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
import OAI.NumberTheory.BirchSwinnertonDyer.Classes

/-!
# Finite-table coefficients

The module `M.table χ` of functions from a discrete quotient group of G
to M. Unit embedding as constant functions. Cokernel `M.tableQ χ`
represented explicitly as functions pointed at 1, for good definitional
behavior in diagrams and on restriction.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section
namespace BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Function Topology
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {D E : Type} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    [Group E] [TopologicalSpace E] [DiscreteTopology E]
    (M : CRep R G) {N : CRep R G} (χ : G →ₜ* D) (ψ : G →ₜ* E)

abbrev table : CRep R G :=
  of (W := D → M) {
    toFun := fun g => {
      toFun := fun f d => M.ρ g (f (d * χ g))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp
    }
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp [mul_assoc]
  } (continuous_pi fun d => continuous_ρ continuous_fst
    (((show Continuous (fun x : (D → M) × D => x.1 x.2) from
        continuous_prod_of_discrete_right.mpr (fun _ => continuous_apply _)).comp (continuous_snd.prodMk
      ((continuous_of_discreteTopology (f := (d * ·))).comp
        (χ.continuous.comp continuous_fst))))))

lemma table_ρ (g : G) (x : M.table χ) (d : D) :
    (M.table χ).ρ g x d = M.ρ g (x (d * χ g)) := rfl

def tableUnit : M ⟶ M.table χ where
  hom := { toFun := fun x _ => x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  comm _ _ := rfl
  cont := continuous_pi fun _ => continuous_id

lemma tableUnit_apply (x : M) (d : D) : M.tableUnit χ x d = x := rfl

abbrev pointedTable : Submodule R (M.table χ) :=
  LinearMap.ker (LinearMap.proj 1)

lemma pointedTable_one (x : M.pointedTable χ) : x.1 1 = 0 := x.2

def toPointedTable : M.table χ →ₗ[R] M.pointedTable χ :=
  (LinearMap.id - (M.tableUnit χ).hom.comp (LinearMap.proj 1)).codRestrict _ (fun x => sub_self (x 1))

lemma continuous_toPointedTable : Continuous (M.toPointedTable χ) :=
  continuous_induced_rng.mpr (continuous_pi fun _ => (continuous_apply _).sub (continuous_apply _))

lemma toPointedTable_val (x : M.pointedTable χ) : M.toPointedTable χ x.1 = x := by
  exact Subtype.ext (funext fun d => show x.1 d - x.1 1 = x.1 d by rw [pointedTable_one, sub_zero])

lemma toPointedTable_ρ (g : G) (x : M.table χ) :
    M.toPointedTable χ ((M.table χ).ρ g (M.toPointedTable χ x).1) =
      M.toPointedTable χ ((M.table χ).ρ g x) := by
  apply Subtype.ext
  funext d
  change M.ρ g (x _ - x 1) - M.ρ g (x _ - x 1) = M.ρ g (x _) - M.ρ g (x _)
  simp

abbrev tableQ : CRep R G :=
  letI : ContinuousConstSMul R (M.pointedTable χ) :=
    ⟨fun r => continuous_induced_rng.mpr (continuous_subtype_val.const_smul r)⟩
  of (W := M.pointedTable χ) {
    toFun := fun g => (M.toPointedTable χ).comp
      (((M.table χ).ρ g).comp (M.pointedTable χ).subtype)
    map_one' := by
      apply LinearMap.ext
      intro x
      rw [map_one]
      exact M.toPointedTable_val χ x
    map_mul' := fun g h => LinearMap.ext fun x => by
      rw [map_mul]
      exact (M.toPointedTable_ρ χ g ((M.table χ).ρ h x.1)).symm
  } ((M.continuous_toPointedTable χ).comp
    (continuous_ρ continuous_fst (continuous_subtype_val.comp continuous_snd)))

def tableπ : M.table χ ⟶ M.tableQ χ :=
  ⟨M.toPointedTable χ, fun g x => (M.toPointedTable_ρ χ g x).symm, M.continuous_toPointedTable χ⟩

lemma tableπ_apply (x : M.table χ) (d : D) : (M.tableπ χ x).1 d = x d - x 1 := rfl

lemma tableSES : StrictSES (M.tableUnit χ) (M.tableπ χ) where
  injective _ _ h := congrFun h 1
  exact x := by
    constructor
    · intro h; exact ⟨x 1, funext fun d => (sub_eq_zero.mp (congrFun (congrArg Subtype.val h) d)).symm⟩
    · rintro ⟨y,rfl⟩; exact Subtype.ext (funext fun _ => sub_self y)
  inducing := .of_comp (M.tableUnit χ).cont (continuous_apply 1) .id
  split := ⟨⟨_,continuous_subtype_val⟩, M.toPointedTable_val χ⟩

section
variable {M} (u : M ⟶ N)
include u

def Hom.tableMap (α : E →* D) (hα : ∀ g, α (ψ g) = χ g) : M.table χ ⟶ N.table ψ where
  hom := LinearMap.pi fun e => u.hom.comp (LinearMap.proj (α e))
  comm g x := funext fun e => by
    change u (M.ρ g (x (α e * χ g))) = N.ρ g (u (x (α (e * ψ g))))
    rw [map_mul, hα, u.comm]
  cont := continuous_pi fun _ => u.cont.comp (continuous_apply _)

variable (α : E →* D) (hα : ∀ g, α (ψ g) = χ g)

lemma Hom.tableMap_apply (x : M.table χ) (e : E) : u.tableMap χ ψ α hα x e = u (x (α e)) := rfl

lemma tableUnit_map : M.tableUnit χ ≫ u.tableMap χ ψ α hα = u ≫ N.tableUnit ψ := rfl

def Hom.tableQMap : M.tableQ χ ⟶ N.tableQ ψ where
  hom := ((u.tableMap χ ψ α hα).hom.comp (M.pointedTable χ).subtype).codRestrict _ fun x => by
    change u (x.1 (α 1)) = 0
    rw [map_one, pointedTable_one, map_zero]
  comm g x := Subtype.ext (funext fun e => by
    change u (M.ρ g (x.1 _) - M.ρ g (x.1 _)) =
      N.ρ g (u (x.1 (α (e * ψ g)))) - N.ρ g (u (x.1 (α (1 * ψ g))))
    simp [hα, u.comm])
  cont := continuous_induced_rng.mpr ((u.tableMap χ ψ α hα).cont.comp continuous_subtype_val)

lemma Hom.tableQMap_apply (x : M.tableQ χ) (e : E) :
    (u.tableQMap χ ψ α hα x).1 e = u (x.1 (α e)) := rfl

lemma tableπ_map : M.tableπ χ ≫ u.tableQMap χ ψ α hα = u.tableMap χ ψ α hα ≫ N.tableπ ψ :=
  hom_ext fun x => Subtype.ext (funext fun e => by
    change u (x _ - x 1) = u (x _) - u (x (α 1))
    rw [map_one, map_sub])

abbrev Hom.table : M.table χ ⟶ N.table χ :=
  u.tableMap χ χ (.id _) (fun _ => rfl)

abbrev Hom.tableQ : M.tableQ χ ⟶ N.tableQ χ :=
  u.tableQMap χ χ (.id _) (fun _ => rfl)

end

variable {n : ℕ} {S : Finset Nat.Primes}

lemma killedBy_table (h : KilledBy n M) : KilledBy n (M.table χ) :=
  fun x => funext fun d => h (x d)
lemma killedBy_tableQ (h : KilledBy n M) : KilledBy n (M.tableQ χ) :=
  (M.killedBy_table χ h).of_surjective _ (M.tableSES χ).surjective

lemma admissible_table [Finite D] (h : Admissible S M) : Admissible S (M.table χ) :=
  h.fun_space
lemma admissible_tableQ [Finite D] (h : Admissible S M) : Admissible S (M.tableQ χ) :=
  (M.admissible_table χ h).of_surjective _ (M.tableSES χ).surjective

example [Finite D] [Finite M] : Finite (M.tableQ χ) := inferInstance
example [Finite D] [DiscreteTopology M] : DiscreteTopology (M.tableQ χ) := inferInstance

def tableSwap : (M.table χ).table ψ ⟶ (M.table ψ).table χ where
  hom := { toFun := fun x d e => x e d, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  comm _ _ := rfl
  cont := continuous_pi fun d => continuous_pi fun e => by
    change Continuous (fun x : E → D → M => x e d)
    exact (continuous_apply d).comp (continuous_apply e)

def tableSwapIso : (M.table χ).table ψ ≅ (M.table ψ).table χ :=
  ⟨M.tableSwap χ ψ, M.tableSwap ψ χ, rfl, rfl⟩

/-! ### The two-term periodic resolution -/

def tableShift (a : D) : M.table χ ⟶ M.table χ where
  hom := LinearMap.pi fun d => LinearMap.proj (a * d)
  comm g x := funext fun d => by
    change M.ρ g (x (a*d*_)) = M.ρ g (x (a*(d*_)))
    rw [mul_assoc]
  cont := continuous_pi fun _ => continuous_apply _

/-- For doubles, differential of constants resolution (first of period 2). -/
def tableMinus (a : D) : M.table χ ⟶ M.table χ := 𝟙 _ - M.tableShift χ a

def tablePlus (a : D) : M.table χ ⟶ M.table χ := 𝟙 _ + M.tableShift χ a

def tableDiff (a : D) : M.tableQ χ ⟶ M.table χ where
  hom := (M.tableMinus χ a).hom.comp (M.pointedTable χ).subtype
  comm g x := funext fun d => by
    change (M.ρ g (x.1 _) - M.ρ g (x.1 _)) - (M.ρ g (x.1 (a*d*_)) - M.ρ g (x.1 _)) =
      M.ρ g (x.1 _ - x.1 (a*(d*_)))
    simp [mul_assoc]
  cont := (M.tableMinus χ a).cont.comp continuous_subtype_val

lemma tableπ_diff (a : D) : M.tableπ χ ≫ M.tableDiff χ a = M.tableMinus χ a :=
  hom_ext fun x => funext fun d => sub_sub_sub_cancel_right (x d) (x (a*d)) (x 1)

structure Double {D : Type} [Group D] (a : D) : Prop where
  ne : a ≠ 1
  cases (d : D) : d = 1 ∨ d = a

omit [TopologicalSpace D] [DiscreteTopology D] in
lemma Double.sq {a : D} (h : Double a) : a * a = 1 :=
  (h.cases _).resolve_right (fun e => h.ne (mul_right_cancel (e.trans (one_mul a).symm)))

variable {a : D} (h : Double a)

def tableSum : M.table χ ⟶ M where
  hom := (LinearMap.proj 1 : (D → M) →ₗ[R] M) + LinearMap.proj a
  comm g x := by
    change M.ρ g (x (1 * χ g)) + M.ρ g (x (a * χ g)) = M.ρ g (x 1 + x a)
    rcases h.cases (χ g) with e|e <;> simp [e,h.sq,add_comm]
  cont := by
    change Continuous (fun x : D → M => x 1 + x a); fun_prop

lemma tableSum_unit : M.tableSum χ h ≫ M.tableUnit χ = M.tablePlus χ a :=
  hom_ext fun x => funext fun d => by
    change x 1 + x a = x d + x (a * d)
    rcases h.cases d with rfl|e
    · rw [mul_one]
    · rw [e, h.sq, add_comm]

lemma tablePeriodSES : StrictSES (M.tableDiff χ a) (M.tableSum χ h) := by
  classical
  let p : C(M.table χ, M.tableQ χ) := {
    toFun := fun x => ⟨(fun d => if d = 1 then 0 else x d), _root_.ite_eq_left rfl⟩
    continuous_toFun := continuous_induced_rng.mpr (continuous_pi fun d => by
      change Continuous (fun x : D → M => if d = 1 then 0 else x d)
      split
      · exact continuous_const
      · exact continuous_apply _)
  }
  have hp : LeftInverse p (M.tableDiff χ a) := fun x => Subtype.ext (funext fun d => by
    change (if d = 1 then 0 else x.1 d - x.1 (a * d)) = x.1 d
    rcases h.cases d with e|e <;> simp [e,h.ne,h.sq,pointedTable_one])
  refine ⟨hp.injective,fun x => ?_, .of_comp (M.tableDiff χ a).cont p.continuous ?_,?_⟩
  · constructor
    · intro hx
      change x 1 + x a = 0 at hx
      refine ⟨p x, funext fun d => ?_⟩
      change (if d = 1 then 0 else x d) - (if a*d = 1 then 0 else x (a*d)) = x d
      rcases h.cases d with e|e <;> simp [e,h.ne,h.sq]
      exact (eq_neg_of_add_eq_zero_left hx).symm
    · rintro ⟨y,rfl⟩

      change (y.1 1 - y.1 (a*1)) + (y.1 a - y.1 (a*a)) = 0
      simp [h.sq,pointedTable_one]
  · rw [hp.id]
    exact .id
  · refine ⟨⟨(fun x d => if d = 1 then x else 0), ?_⟩,fun x => ?_⟩
    · apply continuous_pi; intro d; split
      · exact continuous_id
      · exact continuous_const
    · change (if (1 : D) = 1 then x else 0) + (if a = 1 then x else 0) = x
      simp [h.ne]

variable {M}

lemma tableDiff_map (u : M ⟶ N) (a : D) :
    M.tableDiff χ a ≫ u.table χ = u.tableQ χ ≫ N.tableDiff χ a :=
  hom_ext fun x => funext fun d => u.hom.map_sub (x.1 d) (x.1 (a*d))

lemma tableSum_map (u : M ⟶ N) : M.tableSum χ h ≫ u = u.table χ ≫ N.tableSum χ h :=
  hom_ext fun x => u.hom.map_add (x 1) (x a)

end BSD.Common.CRep

end
end

/-!
# Effacing Galois cohomology with finite coefficients

A positive-degree cocycle of a profinite group with discrete coefficients
becomes a boundary upon embedding by `tableUnit` at any sufficiently fine
discrete quotient. In homogeneous cochains this just lets us choose a first
vertex. Also implies effacement on restriction to small subgroups.
-/

public section
namespace BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Simplex Filter Function Topology

private lemma anchor {G D : Type} [Group G] [Group D] (χ : G →* D) :
    ∃ s : D → G, ∀ d g, χ (s (d * χ g)) = χ (s d * g) := by
  have (d : D) : ∃ g, χ g = (Quotient.out (d : D ⧸ χ.range))⁻¹ * d :=
    QuotientGroup.eq.mp (Quotient.out_eq (d : D ⧸ χ.range))
  choose s hs using this
  refine ⟨s, fun d g => ?_⟩
  have h : (↑(d * χ g) : D ⧸ χ.range) = d :=
    (QuotientGroup.eq.mpr (show d⁻¹ * (d * χ g) ∈ χ.range from ⟨g,by simp⟩)).symm
  rw [hs,h,map_mul,hs,mul_assoc]

variable {R G D : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group D] [TopologicalSpace D] [DiscreteTopology D]
  (M : CRep R G) {i : ℤ}

private lemma table_boundary (χ : G →ₜ* D) {n : ℕ} (f : M.Amb (.id G) (n+1))
    (df : M.ambD _ _ f = 0) (hf : ∀ x y, (∀ i, χ (x i) = χ (y i)) → f.1 x = f.1 y) :
    ∃ b : (M.table χ).Amb (.id G) n, ∀ x d, ((M.table χ).ambD _ _ b).1 x d = f.1 x := by
  obtain ⟨s,hs⟩ := anchor χ.toMonoidHom
  let b : (M.table χ).Amb (.id G) n := ⟨⟨fun x d => f.1 (Fin.cons (s d) x), by
    refine continuous_pi fun d => f.1.continuous.comp (continuous_pi fun i => ?_)
    cases i using Fin.cases <;> simp <;> fun_prop⟩, by
    intro x g
    funext d
    change f.1 (Fin.cons (s d) _) = M.ρ g⁻¹ (f.1 (Fin.cons (s (d * χ g⁻¹)) x))
    rw [← f.equivariance]
    apply hf; intro i
    cases i using Fin.cases
    · have h : χ (s ((d * χ g⁻¹) * χ g)) = χ (s (d * χ g⁻¹) * g) := hs ..
      simpa using h
    · simp⟩
  refine ⟨b, fun x d => ?_⟩
  have h : δ f.1 (Fin.cons (s d) x) = 0 := by rw [← ambD_apply, df]; rfl
  rw [δ_cons] at h
  rw [ambD_apply,sub_eq_zero.mp h]
  exact (δ_map (LinearMap.proj d : (D → M) →ₗ[R] M) b.1 x).symm

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

lemma eventually_efface [DiscreteTopology M] (hi : 0 < i) (x : M.H i) :
    ∀ᶠ (N : OpenNormalSubgroup G) in atBot,
      ∀ {D : Type} [Group D] [TopologicalSpace D] [DiscreteTopology D] (χ : G →ₜ* D),
        χ.toMonoidHom.ker ≤ N.toSubgroup → (M.tableUnit χ).H i x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ↑(n+1) := ⟨(i-1).toNat, by omega⟩
  obtain ⟨f,df,rfl⟩ := M.cochains.exists_cls _ x
  have df₁ : M.cochains.d ↑(n+1) ↑(n+1+1) f = 0 := df
  rw [cochains_d] at df₁
  have df₂ : M.ambD _ _ (M.homogenize (n+1) f) = 0 := by
    rw [← homogenize_d, show M.d (n+1) f = 0 from df₁,map_zero]
  filter_upwards [OpenNormalSubgroup.eventually_tuple
    (M.homogenize (n+1) f).1.continuous] with N hN
  intro D _ _ _ χ hχ
  obtain ⟨b,hb⟩ := table_boundary M χ _ df₂ fun x y hxy => hN x y fun j =>
    N.quotient_eq.mpr (hχ (show χ ((x j)⁻¹ * y j) = 1 by simp [hxy]))
  unfold Hom.H
  rw [CochainComplex.homologyMap_cls,CochainComplex.cls_eq_zero_iff' _ _ (n : ℤ) (by omega)]

  refine ⟨((M.table χ).homogenize n).symm b,?_⟩
  rw [cochains_d]
  change (M.table χ).d n _ = mapCochain (.id G) (M := M) (M.tableUnit χ) _ f
  apply ((M.table χ).homogenize (n+1)).injective
  rw [homogenize_d,LinearEquiv.apply_symm_apply,homogenize_map]
  ext x d
  exact hb x d

variable [DiscreteTopology M]

lemma eventually_efface_quotient (hi : 0 < i) (x : M.H i) :
    ∀ᶠ (N : OpenNormalSubgroup G) in atBot, (M.tableUnit N.quotient).H i x = 0 := by
  filter_upwards [M.eventually_efface hi x] with N hN
  exact hN N.quotient (fun g hg => (QuotientGroup.eq_one_iff g).mp hg)

lemma eventually_H_tableUnit_eq_zero [Finite (M.H i)] (hi : 0 < i) :
    ∀ᶠ (N : OpenNormalSubgroup G) in atBot, (M.tableUnit N.quotient).H i = 0 := by
  filter_upwards [eventually_all.mpr (M.eventually_efface_quotient hi)] with N hN
  ext x
  exact hN x

lemma eventually_H_tableUnit_comp_eq_zero [Finite (M.H i)] (hi : 0 < i) {L : Type}
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
    [TotallyDisconnectedSpace L] (φ : G →ₜ* L) (hφ : Injective φ) :
    ∀ᶠ (N : OpenNormalSubgroup L) in atBot, (M.tableUnit (N.quotient.comp φ)).H i = 0 := by
  have h := OpenNormalSubgroup.tendsto_pull φ (φ.continuous.isClosedEmbedding hφ).isInducing
  have h' := eventually_all.mpr (M.eventually_efface hi)
  filter_upwards [h.eventually h'] with N hN
  ext x
  exact hN x _ (fun g hg => (QuotientGroup.eq_one_iff (φ g)).mp hg)

lemma eventually_restH_zero (hi : 0 < i) (x : M.H i) :
    ∀ᶠ (N : OpenNormalSubgroup G) in atBot,
      ∀ {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] (φ : L →ₜ* G),
        φ.range ≤ N.toSubgroup → M.restH φ i x = 0 := by
  filter_upwards [M.eventually_efface_quotient hi x] with N hN
  intro L _ _ _ φ hφ
  have h₁ (g) : N.quotient (φ g) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hφ ⟨_,rfl⟩)
  let p : (M.table N.quotient).res φ ⟶ M.res φ := {
    hom := LinearMap.proj 1
    comm := fun g f => by
      change M.ρ _ (f (1 * N.quotient (φ g))) = M.ρ _ (f 1)
      rw [h₁, mul_one]
    cont := continuous_apply _
  }
  have h : (M.tableUnit N.quotient).res φ ≫ p = 𝟙 _ := rfl
  rw [← Category.comp_id (M.restH φ i),← Hom.H_id,← h,Hom.H_comp,
    ← Category.assoc,restH_naturality,Category.assoc,ConcreteCategory.comp_apply,hN,map_zero]

lemma subsingleton_H_table [Finite D] (χ : G →ₜ* D) (hχ : Injective χ)
    (hi : 0 < i) : Subsingleton ((M.table χ).H i) := by
  suffices ∀ x : (M.table χ).H i, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨N,hN⟩ := ((M.table χ).eventually_efface hi x).exists
  have hx := hN χ (by
    intro g hg
    have : g = 1 := hχ (by rw [map_one]; exact hg)
    exact this ▸ N.one_mem)
  let p : (M.table χ).table χ ⟶ M.table χ := {
    hom := {
      toFun := fun f d => f d d
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
    }
    comm := fun _ _ => rfl
    cont := continuous_of_discreteTopology
  }
  have h : (M.table χ).tableUnit χ ≫ p = 𝟙 _ := rfl
  rw [← ConcreteCategory.id_apply x,← Hom.H_id,← h,Hom.H_comp,ConcreteCategory.comp_apply,hx,map_zero]

lemma subsingleton_H_of_subsingleton [Subsingleton G] (hi : 0 < i) :
    Subsingleton (M.H i) := by
  suffices ∀ x : M.H i, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨N,hN⟩ := (M.eventually_restH_zero hi x).exists
  rw [← ConcreteCategory.id_apply x, ← Hom.H_id]
  exact hN (.id G) (fun g _ => Subsingleton.elim 1 g ▸ N.one_mem)

end BSD.Common.CRep

end
end OAI.NumberTheory.BirchSwinnertonDyer
