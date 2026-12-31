module

public import OAI.NumberTheory.Langlands.LMS.ArithSetup.Protects
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.GenericLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarPatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.OldTilts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.Degree.Prox
import OAI.NumberTheory.Langlands.ProxTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor

/-!
# Survival in strong extensions

For the minimization theorem. As with tensor products, we use that extension
commutes with patch and generic prox.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open Geometry.Langlands

open LMS Set _root_.Filter _root_.Topology

variable {R S : Arith} [Ambient R] [Ambient S] (m : Map R S) (hm : m.Strong)

section Bare

variable (A : R.Bundle) (ha : A.BoundedSlopes)

omit [Ambient S] in
private theorem hn (h : A.BoundedSlopes) : A.degree.hn.L2 :=
  ((A.boundedSlopes_iff_bounded).mp h).l2

include hm ha

omit [Ambient R] in
private theorem hn' : (m.bundle A).degree.hn.L2 :=
  hn _ ((hm.boundedSlopes_iff A).mpr ha)

private theorem prox_map (x : Score2 A.Cut) {t} (ht : 0 < t) :
    (m.bundle A).degree.proxAt t ((m.cutRank A).mapScore2 x) =
      (m.cutRank A).mapScore2 (A.degree.proxAt t x) := by
  have sc (x : Score2 A.Cut) (a) : (m.cutRank A).mapScore2 (x.scale a) =
      ((m.cutRank A).mapScore2 x).scale a :=
    Score2.toScore_injective ((m.cutRank A).mapScore_scale ..)
  have h' := hn' m hm A ha
  have h := hn A ha
  rw [Degree.proxAt_from_one _ h' ht, Degree.proxAt_from_one _ h ht, ← sc, sc _ t]
  apply congrArg (fun u : Score2 (m.bundle A).Cut => u.scale t)
  have hf := (m.cutRank A).continuous_mapScore2
  refine closure_minimal ?_ (isClosed_eq (((m.bundle A).degree.lipschitz_proxAt
    h' one_pos).continuous.comp hf) (hf.comp (A.degree.lipschitz_proxAt h one_pos).continuous))
    (Score2.dense_finiteStep (x.scale t⁻¹))
  intro y hy
  refine Score2.toScore_injective ?_
  rw [Function.comp_apply, Function.comp_apply, Degree.toScore_proxAt_one _ h',
    RankHom.toScore_mapScore2, RankHom.toScore_mapScore2, Degree.toScore_proxAt_one _ h]
  have e := hm.hn_tilt A (fs := [y.toScore]) (by simpa using hy)
  rw [List.map_singleton, Bundle.tilt_cons, Bundle.tilt_nil, Bundle.tilt_cons, Bundle.tilt_nil] at e
  exact e

private theorem pullCost (x : Score2 A.Cut) :
    (m.bundle A).degree.cost ((m.cutRank A).mapScore2 x) = A.degree.cost x := by
  have norm (y : Score2 A.Cut) : dist ((m.cutRank A).mapScore2 y) 0 = dist y 0 := by
    have hz : (m.cutRank A).mapScore2 0 = 0 :=
      Score2.toScore_injective (m.cutRank A).mapScore_zero
    rw [← hz, RankHom.dist_mapScore2, show (m.cutRank A).scale = 1 from rfl,
      Real.sqrt_one, one_mul]
  refine tendsto_nhds_unique
    ((m.bundle A).degree.tendsto_proxDrop (hn' m hm A ha) _)
    ((A.degree.tendsto_proxDrop (hn A ha) x).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [prox_map m hm A ha _ ht, proxDrop, proxDrop, norm, norm]

private theorem projectCost (x y : Score2 (m.bundle A).Cut)
    (hy : IsGeoProj (range (m.cutRank A).mapScore2) x y) :
    (m.bundle A).degree.cost y ≤ (m.bundle A).degree.cost x := by
  have h := hn' m hm A ha
  apply le_of_tendsto ((m.bundle A).degree.tendsto_proxDrop h y)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let z := (m.bundle A).degree.proxAt t y
  have hz : dist y x ≤ dist z x := by
    rw [dist_comm y x, dist_comm z x]
    apply hy.min
    obtain ⟨a,rfl⟩ := hy.mem
    exact ⟨_, (prox_map m hm A ha a ht).symm⟩
  have k := ((m.bundle A).degree.isProxSupport h ht y).bound x
  rw [EReal.coe_add] at k
  refine (EReal.addLECancellable_coe _).add_le_add_iff_right.mp ((add_le_add le_rfl ?_).trans k)
  exact EReal.coe_le_coe_iff.mpr <| div_le_div_of_nonneg_right
    (pow_le_pow_left₀ dist_nonneg hz _) (by positivity)

end Bare

variable [CompletionTheory.{0}] {V : Type} {p : V → R.Place}
  (hp : Pairwise fun i j => (p i).Coprime (p j))

omit [Ambient R] [Ambient S] [CompletionTheory.{0}] in
include hp in
private theorem qc : Pairwise fun i j => (m.place (p i)).Coprime (m.place (p j)) :=
  fun _ _ h => (m.coprime_iff rfl rfl).mpr (hp h)

omit [Ambient R] [Ambient S] [CompletionTheory.{0}] in
include hp in
private theorem patch_map (A : R.Bundle) (x : ∀ i, (p i).Lat A) (F : Finset V) :
    (m.bundle A).patch (fun i => m.place (p i))
      (fun i => m.lat rfl (x i)) F =
        (m.bundle (A.patch p x F).rep).form :=
  (m.bundle A).patch_eq ((qc m hp).set_pairwise _)
    (Y := fun T => m.form (A.patch p x T))
    (fun T i => m.near rfl (A.patch_edges p x T i))
    (by rw [Bundle.patch_empty, AddMap.form_bundle])
    (fun _ _ => by rw [Bundle.patch_singleton]; rfl)

variable (s : ∀ i, Specialization (p i)) [∀ i, (s i).Good]
  (u : ∀ i, Specialization (m.place (p i))) [∀ i, (u i).Good]
  (A : Row R.B)

/-- Images of refs at each site. -/
@[expose] public def liftRef : ∀ i,
    (minSetup s).system i A → (minSetup u).system i (m.bundleR.row A)
  | .gen, x => m.generic x
  | .loc i, x => m.loc (v := p i) rfl x

include hp in
private theorem base_eq [JTheory.{0}] (F : Finset V) (x : ∀ i, (p i).Lat A.bdl)
    (y : R.generic A) :
    (minSetup s).base F (fun i => (x i).pt) y =
      ↑(A.dim⁻¹) * (A.bdl.patch p x F).rep.degree.cost (A.toScore y) := by
  rw [Bundle.cost_patch_solar s A x (hp.set_pairwise _)]
  simp only [LMS.ArithSetup.base, EN.baseCost, (minSetup s).sunMap_J_eq]
  rfl

include hp in
omit [Ambient R] in
private theorem new_eq [JTheory.{0}] (F : Finset V) (x : ∀ i, (p i).Lat A.bdl)
    (y : S.generic (m.bundleR.row A)) :
    (minSetup u).base F (fun i => m.loc rfl (x i).pt) y =
      ↑(A.dim⁻¹) * (m.bundle (A.bdl.patch p x F).rep).degree.cost
        ((m.bundleR.row A).toScore y) := by
  simp only [Map.loc_pt]
  rw [base_eq (qc m hp)]
  rw [show (m.bundleR.row A).dim = A.dim from m.bundleR.dim A]
  let B := m.bundle (A.bdl.patch p x F).rep
  have hd : B.form.rep.degree = B.degree := Degree.ext B.d_form
  erw [patch_map m hp A.bdl x F, hd]

omit [CompletionTheory.{0}] in
private theorem projection {x y : S.generic (m.bundleR.row A)}
    (hy : IsGeoProj (range (fun z : R.generic A => m.generic z)) x y) :
    IsGeoProj (range (m.cutRank A.bdl).mapScore2)
      ((m.bundleR.row A).toScore x) ((m.bundleR.row A).toScore y) := by
  have e t : (m.bundleR.row A).toScore (m.generic t) =
      (m.cutRank A.bdl).mapScore2 (A.toScore t) :=
    Score2.toScore_injective (m.generic_toScore t)
  constructor
  · obtain ⟨z,rfl⟩ := hy.mem
    exact ⟨_,(e z).symm⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨t,rfl⟩ := A.toScore.surjective v
  rw [← e]
  erw [Row.dist_toScore_sq, Row.dist_toScore_sq, Row.dist_toScore_sq, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hy.obtuse _ ⟨t,rfl⟩) (m.bundleR.row A).dim_pos.le

include hp hm

public theorem survival (ha : A.bdl.Neutral) :
    (Pairwise fun i j => (m.place (p i)).Coprime (m.place (p j))) ∧
    (m.bundleR.row A).bdl.Neutral ∧
    (minSetup s).Protects (minSetup u) (m.liftRef s u A) := by
  have hb := (hm.neutral_iff A.bdl).mpr ha
  let := jTheory.{0}
  let L := ∀ i, (p i).system A
  let f i := (m.loc (v := p i) rfl).toFun (A := A)
  have hdense := DenseRange.piMap (fun i => (p i).denseRange_pt A)
  have ct F y : Continuous (fun z : L => (minSetup u).base F (fun i => f i (z i)) y) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (minSetup u).tendsto_base F (r := fun z : L => fun i => f i (z i))
        (fun i => (((m.loc rfl).isometry A).continuous.comp (continuous_apply i)).tendsto _) y
  have bs (F : Finset V) z := ha.boundedSlopes.patch_form p z F
  refine ⟨qc m hp, hb, (minSetup s).protects _ _
    (MinBridge.strong s hp minBridge).toGood
    (MinBridge.strong u (qc m hp) minBridge).toGood
    ha hb rfl ?_ (m.generic.map_zero A) (fun i => (p i).weight_pos) ?_ ?_⟩
  · rintro (_|i)
    · exact m.generic.isometry A
    · exact (m.loc (v := p i) rfl).isometry A
  · intro F z x
    have cs : Continuous (fun z : L => (minSetup s).base F z x) :=
      continuous_iff_continuousAt.mpr fun z => (minSetup s).tendsto_base F (z := z) (l := 𝓝 z)
        (r := fun z : L => z) (fun i => (continuous_apply i).tendsto z) x
    refine hdense.induction_on (p := fun z => (minSetup u).base F (fun i => f i (z i))
      (m.generic x) = (minSetup s).base F z x) z (isClosed_eq (ct F (m.generic x)) cs) ?_
    intro w
    refine (new_eq m hp u A F w (m.generic x)).trans (Eq.trans ?_ (base_eq hp s A F w x).symm)
    have e : (m.bundleR.row A).toScore (m.generic x) =
        (m.cutRank (A.bdl.patch p w F).rep).mapScore2 (A.toScore x) :=
      Score2.toScore_injective (m.generic_toScore x)
    rw [e, pullCost m hm _ (bs F w)]
  · intro F z x y hy
    refine hdense.induction_on
      (p := fun z => (minSetup u).base F (fun i => f i (z i)) y ≤
        (minSetup u).base F (fun i => f i (z i)) x) z (isClosed_le (ct F y) (ct F x)) ?_
    intro w
    simp only [Pi.map, f]
    rw [new_eq m hp, new_eq m hp]
    exact mul_le_mul_of_nonneg_left (projectCost m hm _ (bs F w) _ _ (projection m A hy))
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr A.dim_pos.le))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
