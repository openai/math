module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EuchreLower
public import OAI.NumberTheory.Langlands.ModelsAPI
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
import OAI.NumberTheory.Langlands.BlochKato.TP.ModelExport
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.Newton
import OAI.NumberTheory.Langlands.RootsBasic
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Squadron supply from the companions and common field theorems
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Extensions

open FRep Filter GaloisReciprocity

private lemma rational {k : Type} [Field k] [IsAlgClosed k]
    (R : Subring k) {P : Polynomial k} (m : P.Monic) (h : ∀ n, P.coeff n ∈ R) (n : ℕ) :
    P.roots.powerSum n ∈ R := by
  have u := R.neg_mem R.one_mem
  have s i : P.roots.esymm i ∈ R := by
    by_cases hi : i ≤ P.natDegree
    · specialize h (P.natDegree - i)
      rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P)
        (Nat.sub_le ..), Nat.sub_sub_self hi, m.leadingCoeff, one_mul] at h
      simpa [← mul_assoc, ← mul_pow] using (R.mul_mem (R.pow_mem u i) h)
    · rw [Multiset.esymm_of_card_lt _ (lt_of_le_of_lt (Polynomial.card_roots' _) (not_le.mp hi))]
      exact R.zero_mem
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | hn := n.eq_zero_or_pos
    · rw [Multiset.powerSum_zero]
      exact natCast_mem R _
    rw [Multiset.powerSum_eq_mul_esymm_sub_sum _ n hn]
    refine R.sub_mem (R.mul_mem (R.mul_mem (R.pow_mem u _) (natCast_mem R _)) (s _))
      (R.sum_mem fun a ha => R.mul_mem (R.mul_mem (R.pow_mem u _) (s _)) (ih a.2 ?_))
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
    omega

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal ℚ)} {j j' : AlgClosure ℚ →+* QpBar p}

private lemma weight [GeoWeightPurity]
    {ι : QpBar p ≃+* ℂ} (hw : X.HasWeight ι (-1))
    (h : X.Companions j Y j') : Y.HasWeight ι (-1) := by
  obtain ⟨κ,hκ⟩ := exists_padic_complex_comparison j (ι.toRingHom.comp j')
  rw [h.left.hasWeight_iff, ← h.left.hasWeight_iff κ, hasWeight_iff_arithmetic] at hw
  rw [hasWeight_iff_arithmetic]
  filter_upwards [hw, h.roots] with v hv same y hy
  obtain ⟨u,hx,hy'⟩ := same
  obtain ⟨x,xm,rfl⟩ := Multiset.mem_map.mp (hy'.symm ▸ hy)
  have : κ (j x) = ι (j' x) := hκ x
  rw [← this]
  exact hv _ (hx ▸ Multiset.mem_map.mpr ⟨_,xm,rfl⟩)

variable {E : IntermediateField ℚ (AlgClosure ℚ)}

omit [PeriodRings] in
private lemma extend (j : AlgClosure ℚ →+* QpBar p) (s : E →ₐ[ℚ] QpBar p) :
    ∃ k : AlgClosure ℚ →+* QpBar p, (∀ x : E, s x = k x) ∧
      (s = j.toRatAlgHom.comp E.val → k = j) := by
  by_cases e : s = j.toRatAlgHom.comp E.val
  · subst s; exact ⟨j,fun _ => rfl, fun _ => rfl⟩
  let := s.toRingHom.toAlgebra
  let f : AlgClosure ℚ →ₐ[E] QpBar p := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => (f.commutes x).symm, fun h => (e h).elim⟩

private lemma common [NumberField E] [LocalWDData]
    (M : X.Modeled j E) (hg : X.Geometric)
    (k : (E →ₐ[ℚ] QpBar p) → AlgClosure ℚ →+* QpBar p)
    (he : ∀ s (x : E), s x = k s x)
    (A : (E →ₐ[ℚ] QpBar p) → FRep (QpBar p) (AbsGal ℚ))
    (hc : ∀ s, X.Companions j (A s) (k s)) :
    ∀ᶠ v : FinPlace ℚ in cofinite, ∀ n : ℕ, ∃ t : E, ∀ s, (A s).char (v.aFrob ^ n) = s t := by
  filter_upwards [hg.eventually_good, eventually_all.mpr (fun s => (hc s).roots)] with v hv hu n
  let f := j.comp E.val.toRingHom
  have h i : (X.charpoly v.aFrob).coeff i ∈ f.range :=
    let ⟨x,a,b⟩ := M.polynomials.good v hv i
    ⟨⟨x,a⟩,b⟩
  obtain ⟨t,ht⟩ := rational f.range (X.charpoly_monic _) h n
  refine ⟨t, fun s => ?_⟩
  obtain ⟨u,x,y⟩ := hu s
  have H : ↑t = u.powerSum n :=
    j.injective (by rw [← u.powerSum_map, x]; exact ht)
  rw [he, H, ← u.powerSum_map, y]
  exact ((A s).powerSum_roots _ _).symm

public theorem squadron_supply [LocalWDData] [CommonModelsTheorem] [CompanionsTheorem]
    [GeoWeightPurity] : SquadronSupply := by
  intro p _ ι X hg hs hw
  let j : AlgClosure ℚ →+* QpBar p :=
    (IsAlgClosed.lift : AlgClosure ℚ →ₐ[ℚ] QpBar p).toRingHom
  obtain ⟨E,_,_,_,M⟩ := CommonModelsTheorem.single j hg hs.semisimple
  obtain ⟨m⟩ := M.models
  choose k he hj using extend (E := E) j
  obtain ⟨A,hc,cont,int⟩ := model_export m (fun s => s.toRingHom) k he
  let s := j.toRatAlgHom.comp E.val
  refine ⟨E,_,_,_,_,Fintype.ofFinite _,_,_,Fin.pos_iff_nonempty.mp hs.dim_pos,
    .refl _, A, s, ⟨cont, int, fun i => (hc i).right, fun i => (hc i).simple.mp hs,
      fun i => weight hw (hc i), common M hg k he _ hc⟩, ?_⟩
  apply (Companions.refl hg hs.semisimple j).unique
  exact hj s rfl ▸ hc s

end OAI.NumberTheory.Langlands.BlochKato.TP
