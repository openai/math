module

public import OAI.NumberTheory.Langlands.DualityAPI
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.BlochKato.Mixed.Lift
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.BlochKato.MixedClosure
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.Period.Canonical.DualityClosure
import OAI.NumberTheory.Langlands.GeoProof
import OAI.NumberTheory.Langlands.WD.FssBasic

/-!
# Realizing simultaneous local classes modulo finite

The numerical increment already says `dim Sel(g at T) − dim Sel(f) =
∑ dim (g/f)` for a geometric coefficient. Spell out the surjectivity,
cf. the last part of the proof of mx:residue.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open Module

private theorem surj
    {k J H : Type} [Field k] [Fintype J] [AddCommGroup H] [Module k H]
    (S L : Submodule k H) [FiniteDimensional k S] [FiniteDimensional k L]
    {V : J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    [∀ j, FiniteDimensional k (V j)]
    (r : (j : J) → H →ₗ[k] V j)
    (f g : (j : J) → Submodule k (V j))
    (le : ∀ j, f j ≤ g j)
    (maps : ∀ j, ∀ x ∈ S, r j x ∈ g j)
    (ker : ∀ x ∈ S, (∀ j, r j x ∈ f j) → x ∈ L)
    (count : finrank k S + ∑ j, finrank k (f j) =
      finrank k L + ∑ j, finrank k (g j))
    (z : (j : J) → V j) (hz : ∀ j, z j ∈ g j) :
    ∃ x ∈ S, ∀ j, r j x - z j ∈ f j := by
  let src := S × ((j : J) → f j)
  let fst : src →ₗ[k] S := LinearMap.fst k _ _
  let snd : src →ₗ[k] ((j : J) → f j) := LinearMap.snd k _ _
  let F : src →ₗ[k] ((j : J) → g j) := LinearMap.pi fun j =>
    ((r j ∘ₗ S.subtype).codRestrict _ (fun x => maps j _ x.prop)) ∘ₗ fst -
      Submodule.inclusion (le j) ∘ₗ LinearMap.proj j ∘ₗ snd
  have hk (x : F.ker) (j : J) : r j x.val.1.val = (x.val.2 j).val :=
    sub_eq_zero.mp (congrArg Subtype.val (congrFun x.prop j))
  let u : F.ker →ₗ[k] L :=
    (S.subtype ∘ₗ fst ∘ₗ F.ker.subtype).codRestrict _ (fun x =>
      ker _ x.val.1.prop fun j => (hk x j).symm ▸ (x.val.2 j).prop)
  have inj : Function.Injective u := by
    intro x y h
    have e : x.val.1.val = y.val.1.val := congrArg (Subtype.val : L → H) h
    exact Subtype.ext (Prod.ext (Subtype.ext e) (funext fun j => Subtype.ext (by
      rw [← hk, ← hk, e])))
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  have nul := F.finrank_range_add_finrank_ker
  rw [show finrank k src = _ from finrank_prod, finrank_pi_fintype] at nul
  have hs : Function.Surjective F := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm F.range.finrank_le ?_
    rw [finrank_pi_fintype]
    omega
  obtain ⟨x,hx⟩ := hs fun j => ⟨z j, hz j⟩
  refine ⟨x.1,x.1.prop, fun j => ?_⟩
  have e : r j x.1.val - (x.2 j).val = z j :=
    congrArg Subtype.val (congrFun hx j)
  rw [← e, sub_sub_cancel]
  exact (x.2 j).prop

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance] geoAPI

/-- Prescribe local geometric classes simultaneously up to the finite condition. -/
public theorem prescribe
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (h : X.Geometric)
    (T : Finset (FinPlace F)) (z : (v : T) → (X.loc v).H1)
    (hz : ∀ v : T, z v ∈ (X.loc v).localCondition p .g) :
    ∃ x ∈ X.selmer T, ∀ v : T, X.locH1 v x - z v ∈ (X.loc v).localCondition p .f := by
  have := h.finite_selmer T
  have := h.finite_selmer ∅
  have (v : T) := LocalBK.finite_H1 (h.loc v)
  refine surj (X.selmer T) (X.selmer ∅) (fun v : T => X.locH1 v)
    (fun v => (X.loc v).localCondition p .f)
    (fun v => (X.loc v).localCondition p .g) ?_ ?_ ?_ ?_ z hz
  · exact fun v => (X.loc v).localCondition_mono p (by decide : BK.f ≤ .g)
  · intro v x hx
    have := (X.mem_selmer T x).mp hx v
    rwa [BK.gOn_mem v.prop] at this
  · intro x hx hxT
    rw [X.mem_selmer_empty]
    intro v
    by_cases hv : v ∈ T
    · exact hxT ⟨v,hv⟩
    · rw [← BK.gOn_notMem hv]
      exact (X.mem_selmer _ _).mp hx v
  · have d : X.dagger.Geometric := h.dual.tate 1
    have : Fss := ⟨fun h v => (WD.fss_iff_semisimple _).mpr (mx_weil h v)⟩
    rw [h.selmer_increment T (fun v _ => upgrade_loc d v),
      ← T.sum_attach, show T.attach = Finset.univ from rfl,
      add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have : X.dagger.loc v = (X.loc v).dagger := X.galRes_dagger _
    rw [this, add_comm]
    exact (LocalBK.dim_g (h.loc v)).symm

end OAI.NumberTheory.Langlands.BlochKato.Mixed
