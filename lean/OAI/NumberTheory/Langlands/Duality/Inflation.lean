module

public import OAI.NumberTheory.Langlands.Duality.RationalGlobal
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.SelmerGlobal
import OAI.GroupTheory.Langlands.GS.GSInflation
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Inflation to the absolute group
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open ArithmeticGeometry.Langlands GroupTheory.Langlands Langlands

open Filter Function

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {S : Finset (Place F)}
variable (X : FRep ℚ_[p] (GS S))

abbrev inflate := X.comp (GS.pi S).toMonoidHom

theorem h0_inflate : (inflate X).h0 = X.h0 :=
  (1 : FRep ℚ_[p] (GS S)).homDim_comp X (GS.surjective S)

/-- Inflation map. -/
def inflation : X.H1 →ₗ[ℚ_[p]] (inflate X).H1 :=
  X.resH1 _ (map_continuous (GS.pi S))

theorem inflation_injective (hX : X.IsContinuous) : Injective (inflation X) := by
  intro x y h
  apply (toOne_bijective hX).1
  apply (QMod hX).resH_injective_one _ (GS.surjective S)
  rw [toOne_res, toOne_res]
  exact congrArg _ h

open scoped Space in
private theorem separated {G : Type} [Group G] [TopologicalSpace G]
    {V : FRep ℚ_[p] G} (h : V.IsContinuous) : T1Space (QMod h) := by
  let e := (Module.finBasis ℚ_[p] V).equivFun
  have : T2Space V := .of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  exact inferInstanceAs (T1Space V)

theorem inflation_range (hX : X.IsContinuous) (y) :
    y ∈ (inflation X).range ↔
      ∀ v : FinPlace F, v.toPlace ∉ S →
        (inflate X).locH1 v y ∈ ((inflate X).loc v).unramH1 (AbsGal.inertia v.Comp) := by
  have hi : (inflate X).IsContinuous := hX.comp _ (map_continuous (GS.pi S))
  have := separated hX
  have iff : y ∈ (inflation X).range ↔ toOne hi y ∈ ((QMod hX).resH (GS.pi S) 1).range := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,toOne_res hX _ x⟩
    · rintro ⟨x,hx⟩
      obtain ⟨x,rfl⟩ := (toOne_bijective hX).2 x
      rw [toOne_res] at hx
      exact ⟨x,(toOne_bijective hi).1 hx⟩
  rw [iff,GS.mem_range_resH_one]
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  let r := v.loc.galMap.comp (AbsGal.inertia v.Comp).subtypeₜ
  change (QMod hi).resH r 1 (toOne hi y) = _ ↔ _
  rw [toOne_res, map_eq_zero_iff _ (toOne_bijective _).1]
  obtain ⟨z,rfl⟩ := (inflate X).mkH1_surjective y
  rfl

theorem loc_inflation (x) (v : FinPlace F) (hv : v.toPlace ∈ S) :
    (inflate X).locH1 v (inflation X x) =
      locOne (GS.locs S) X x ⟨v,hv⟩ := by
  obtain ⟨z,rfl⟩ := X.mkH1_surjective x
  rfl

section

variable [PeriodRings] (b : FinPlace F → BK)

/-- Extend label conditions by unrestricted at infinity. -/
def condition (V : FRep ℚ_[p] (AbsGal F)) :
    (v : Place F) → Submodule ℚ_[p] (V.galRes v.loc).H1
  | .finite v => (V.loc v).localCondition p (b v)
  | .infinite _ => ⊤

def family : Family (GS.locs S) X :=
  fun v => condition b (inflate X) v.val

theorem selmer_inflation (hX : X.IsContinuous)
    (h : ∀ v : FinPlace F, v.toPlace ∉ S →
      (resChar v.Comp).val ≠ p ∧ b v = .f) :
    Nonempty ((sel (GS.locs S) X (family X b)) ≃ₗ[ℚ_[p]] (inflate X).selmerBy p b) := by
  have rg (y) : y ∈ (inflation X).range ↔
      ∀ v : FinPlace F, v.toPlace ∉ S →
        (inflate X).locH1 v y ∈ ((inflate X).loc v).localCondition p (b v) := by
    rw [inflation_range X hX]
    refine forall_congr' fun v => forall_congr' fun hv => ?_
    rw [(h v hv).2,FRep.localCondition_away _ (h v hv).1]; rfl
  have iff (x) :
      x ∈ sel (GS.locs S) X (family X b) ↔ inflation X x ∈ (inflate X).selmerBy p b := by
    rw [mem_sel,FRep.mem_selmerBy]
    constructor
    · intro hx v
      by_cases hv : v.toPlace ∈ S
      · rw [loc_inflation X x v hv]
        exact hx ⟨v,hv⟩
      · exact (rg _).mp ⟨_,rfl⟩ _ hv
    · rintro hx ⟨v,hv⟩
      cases v with
      | infinite => trivial
      | finite v =>
        specialize hx v
        rw [loc_inflation X x v hv] at hx
        exact hx
  refine ⟨.ofBijective ((inflation X).restrict fun x => (iff x).mp) ⟨?_,?_⟩⟩
  · intro x x' e
    exact Subtype.ext (inflation_injective X hX (congrArg Subtype.val e :))
  · rintro ⟨y,hy⟩
    have : y ∈ (inflation X).range :=
      (rg _).mpr fun v _ => (FRep.mem_selmerBy ..).mp hy v
    obtain ⟨x,rfl⟩ := this
    exact ⟨⟨_,(iff _).mpr hy⟩,rfl⟩

end

theorem cofinite_places {P : FinPlace F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ S : Finset (Place F) in atTop, ∀ v : FinPlace F, v.toPlace ∉ S → P v := by
  have h : {v | ¬ P v}.Finite := h
  filter_upwards [(eventually_all_finite h).mpr
    (fun v _ => eventually_finset_mem_atTop v.toPlace)] with S hS v hv
  by_contra hn
  exact hv (hS v hn)

/-- A continuous, finitely ramified representation descends. -/
theorem descends {V : FRep ℚ_[p] (AbsGal F)}
    (hc : V.IsContinuous) (hr : V.FinitelyRamified) :
    ∀ᶠ S : Finset (Place F) in atTop,
      ∃ X : FRep ℚ_[p] (GS S), X.IsContinuous ∧ inflate X = V := by
  let b := Module.finBasis ℚ_[p] V
  let : TopologicalSpace (Module.End ℚ_[p] V) := .induced (LinearMap.toMatrix b b) inferInstance
  have : T2Space (Module.End ℚ_[p] V) :=
    (Topology.IsEmbedding.induced (LinearMap.toMatrix b b).injective).t2Space
  let f : AbsGal F →ₜ* Module.End ℚ_[p] V :=
    ⟨V.ρ,continuous_induced_rng.mpr ((FRep.isContinuous_iff_matrix b).mp hc)⟩
  filter_upwards [cofinite_places hr] with S hS
  let f' := GS.lift S f hS
  refine ⟨.of f'.toMonoidHom, ?_, ?_⟩
  · rw [FRep.isContinuous_iff_matrix (X := .of f'.toMonoidHom) b]
    exact continuous_induced_rng.mp (map_continuous f')
  · exact congrArg FRep.of (MonoidHom.ext (GS.lift_pi S f hS))

theorem descends_cyclo (d : GS.Descends S (GC.roots F p)) :
    ∃ χ : GS S →ₜ* ℚ_[p], ∀ g, χ (GS.pi S g) = cycloQ F p g := by
  obtain ⟨w⟩ := exists_phase p (K := F)
  suffices h : ∀ v : FinPlace F, v.toPlace ∉ S →
      ∀ τ ∈ AbsGal.inertia v.Comp, cycloQ F p (v.loc.galMap τ) = 1 from
    ⟨_,GS.lift_pi S (cycloQ F p) h⟩
  intro v hv τ hτ
  let g := v.loc.galMap τ
  have hg := d g (GS.loc_inertia S v hv hτ)
  by_contra hn
  obtain ⟨x,hx⟩ := NormedField.exists_lt_norm ℚ_[p] 1
  apply hx.not_ge
  let y := x / (cycloQ F p g - 1)
  have : (cycloQ F p g - 1) * y = x :=
    mul_div_cancel₀ x (sub_ne_zero.mpr hn)
  rw [← w.ker, ← this, sub_mul, one_mul, map_sub, w.equiv, hg, sub_self]

theorem phase_down (d : GS.Descends S (GC.roots F p))
    (χ : GS S → ℚ_[p]) (hχ : ∀ g, χ (GS.pi S g) = cycloQ F p g) :
    Nonempty (Phase χ d.down) := by
  obtain ⟨w⟩ := exists_phase p (K := F)
  refine ⟨⟨w.f, fun g x => ?_, w.ker⟩⟩
  obtain ⟨g,rfl⟩ := GS.surjective S g
  rw [hχ, w.equiv, d.down_act]

variable {V W : FRep ℚ_[p] (AbsGal F)}

/-- A setup for applying GW to the descended pair. -/
def Prepared (S : Finset (Place F)) (V W : FRep ℚ_[p] (AbsGal F)) : Prop :=
  ∃ N, Nonempty (GC.GlobalTheory p N S) ∧
    ∃ (χ : GS S → ℚ_[p]) (X Y : FRep ℚ_[p] (GS S)),
      (∀ g, χ (GS.pi S g) = cycloQ F p g) ∧ inflate X = V ∧ inflate Y = W ∧
        ∃ (P : Form χ X Y) (I : Type) (_ : Finite I) (L : Lat X I) (M : Lat Y I),
          P.Dual L M ∧ Split N L ∧ Split N M

theorem inflate_restrict {T} (h : S ⊆ T) :
    inflate (X.comp (GS.restrict h).toMonoidHom) = inflate X := by
  have e : (GS.restrict h).toMonoidHom.comp (GS.pi T).toMonoidHom =
      (GS.pi S).toMonoidHom := MonoidHom.ext (GS.restrict_pi h)
  exact (X.comp_comp _ _).trans (congrArg X.comp e)

theorem dagger_eq {K : Type} [Field K] (V : FRep ℚ_[p] (AbsGal K)) :
    V.daggerOver p = V.dual.twist (cycloQ K p).toMonoidHom := by
  rw [FRep.daggerOver]
  congr 1
  apply MonoidHom.ext
  intro g
  rw [cycloPowOver_apply,zpow_one]; rfl

theorem eventually_prepared [GC.GlobalPT]
    (hc : V.IsContinuous) (hr : V.FinitelyRamified) :
    ∀ᶠ S in atTop, Prepared S V (V.daggerOver p) := by
  classical
  let N₀ : OpenNormalSubgroup (AbsGal F) := ⟨⊤, inferInstanceAs (⊤ : Subgroup (AbsGal F)).Normal⟩
  obtain ⟨S,⟨X,hX,rfl⟩,⟨t⟩⟩ := ((descends hc hr).and (GC.GlobalPT.eventually_theory p N₀)).exists
  obtain ⟨χ,hχ⟩ := descends_cyclo t.d
  let Y := X.dual.twist χ.toMonoidHom
  have eq : inflate Y = (inflate X).daggerOver p := by
    have he : χ.toMonoidHom.comp (GS.pi S).toMonoidHom = (cycloQ F p).toMonoidHom :=
      MonoidHom.ext hχ
    unfold inflate Y
    rw [dagger_eq, FRep.comp_twist, FRep.comp_dual, he]
  have unit (g) : ‖χ g‖ ≤ 1 := by
    obtain ⟨g,rfl⟩ := GS.surjective S g
    rw [hχ]
    exact (cyclo F p g).val.prop
  obtain ⟨L⟩ := Lat.exists_lat hX
  obtain ⟨M,H⟩ := Form.exists_dual _ (evaluation_bijective χ.toMonoidHom X)
    unit L (hX.dual.twist _ χ.continuous)
  obtain ⟨N,hN⟩ := L.exists_split
  obtain ⟨N',hN'⟩ := M.exists_split
  filter_upwards [eventually_ge_atTop S,GC.GlobalPT.eventually_theory p (N ⊓ N')] with T h t
  refine ⟨_,t,_,_,_,?_,inflate_restrict X h,(inflate_restrict Y h).trans eq,
    _,_,_,_,_,H.restrict _,(hN.mono inf_le_left).restrict h,(hN'.mono inf_le_right).restrict h⟩
  intro g
  rw [comp_apply,GS.restrict_pi]; exact hχ g

end OAI.NumberTheory.Langlands.Duality
