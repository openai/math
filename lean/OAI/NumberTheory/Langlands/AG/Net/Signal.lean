module

public import OAI.NumberTheory.Langlands.AG.WK.Tower
public import OAI.NumberTheory.Langlands.AG.Net
import OAI.NumberTheory.Langlands.AG.MeshSupport
import OAI.NumberTheory.Langlands.AG.StalkDefs
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.AG.Net.Fleet
import OAI.NumberTheory.Langlands.AG.GD.Geometry
import OAI.NumberTheory.Langlands.AG.WBridge
import OAI.NumberTheory.Langlands.AG.Net.K.Thread
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Continuity with support

At a given stage, the support condition is equivalent to vanishing on a
single token: take in a surjective affine atlas the complement of the
support, a qc open of an affine, then take its affine atlas. Such tokens
propagate in towers. Vanishing reflects by continuity for coils.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Space GD Net.K

namespace Net

open Langlands

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]
  {X : Space k} {G : GD X} {S : InvSystem k ι} {π : ∀ i, X ⟶ S.obj i}
  {T : G.Tower π} {i : ι}

open scoped InvSystem

variable {A : CommAlgCat.{0} k}

def Signal (x : X A) (s : Set X.Pt) :=
  Set.range (ptMap (ofPoint x)) = sᶜ

set_option backward.isDefEq.respectTransparency.types false in
lemma has_signal (g : G.GoodNet) {s : Set X.Pt} (hc : IsClosed s)
    (hk : ∀ ⦃A⦄ (x : X A), IsCompact (point x ⁻¹' sᶜ)) :
    ∃ A, ∃ x : X A, Signal x s := by
  obtain ⟨A, x, -, h⟩ := g.atlas
  let U := ptMap (ofPoint x) ⁻¹' sᶜ
  have ho : IsOpen U := hc.isOpen_compl.preimage (continuous_ptMap _)
  have hu : IsCompact U := by
    apply (ptSpec A).symm.isCompact_preimage.mp
    have e : point x = ptMap (ofPoint x) ∘ (ptSpec A).symm := by
      funext p; simp [ptSpec_symm_apply]
    have v := hk x; rw [e] at v; exact v
  have := (IsAffine.spec A).qcqs
  have := qcqs_onSet ho hu
  obtain ⟨B, y, -, ky⟩ := GD.hasAtlas ((Spec A).onSet U).space
  refine ⟨B, (ofPoint y ≫ ((Spec A).onSet U).ι ≫ ofPoint x).app (𝟙 _), ?_⟩
  unfold Signal
  have l {U V W : Space k} (a : U ⟶ V) (b : V ⟶ W) :
      ptMap (a ≫ b) = ptMap b ∘ ptMap a := funext (ptMap_comp a b)
  rw [ofPoint_app_id, l, l, Set.range_comp, ky.pt.range_eq,
    Set.image_univ, Set.range_comp, range_ptMap_onSet]
  exact Set.image_preimage_eq _ h.pt

lemma Signal.base {s : Set X.Pt} {x : X A} (e : Signal x s)
    {Y : Space k} {f : Y ⟶ X} {B} {y : Y B} {φ : A ⟶ B}
    (p : BaseToken f x φ y) : Signal y (ptMap f ⁻¹' s) := by
  unfold Signal
  rw [p.flip.range_ptMap, e]
  rfl

def TestLaw (k : Type) [CommRing k] : Prop :=
  ∀ {X : Space k} {G : GD X} {A s} {x : X A}, Signal x s →
    ∀ P : WPerf X G.steps, P.Supp s ↔ (P.obj x).IsZero

variable [IsDirectedOrder ι]

lemma detect_one (law : TestLaw k) (h : T.IsAffineLimit)
    {x : S.obj i A} {s} (e : Signal x s) (P : Win T i)
    (hp : (lim P).Supp (endSet π s)) :
    ∃ j : Set.Ici i, (rise j.property P).Supp (wake S s j) := by
  obtain ⟨p⟩ := Pier.get h x
  have z := (law (e.base p.pbTop) (lim P)).mp hp
  obtain ⟨j, hj⟩ := ((p.coil P.whole).zero z).exists
  exact ⟨j, (law (e.base (p.pb j)) _).mpr hj⟩

lemma detect (law : TestLaw k) (h : T.IsAffineLimit)
    {x : S.obj i A} {s} (e : Signal x s) : Detect T s := by
  intro j P hp
  obtain ⟨p⟩ := Pier.get h x
  have t : (lim P).Supp (endSet π (wake S s j)) := by
    unfold endSet
    rwa [end_wake h]
  obtain ⟨l, hl⟩ := detect_one law h (e.base (p.pb j)) P t
  let m : Set.Ici i := ⟨l.val, le_trans j.property l.property⟩
  refine ⟨m, l.property, ?_⟩
  rw [← wake_rise (j := j) (l := m) l.property]
  exact hl

lemma result (law : TestLaw k) : WK.TowerAPI k where
  continuous h _ _ g hc hk := by
    obtain ⟨p, t, -⟩ := GD.exists_pad g
    obtain ⟨m⟩ := Dock.get h t
    obtain ⟨_, _, e⟩ := has_signal g hc hk
    exact continuity m (detect law h e)

open Mesh

set_option backward.isDefEq.respectTransparency.types false in
lemma testLaw [MeshFlatAPI k] : TestLaw k := by
  intro X G A s x h P
  have hx (p) : point x p ∉ s := by
    rw [← Set.mem_compl_iff, ← h]
    exact ⟨(ptSpec A).symm p, by simp [ptSpec_symm_apply]⟩
  constructor
  · intro hp
    refine (P.perf x).zero_of_acyclic fun n v => eq_zero_of_near fun p : PrimeSpectrum A => ?_
    have z := P.zero_local hp (X.map (toAt p) x) (by rw [point_map]; exact hx _)
    have fl : (ring (toAt p)).Flat := flat_toLoc _
    rw [← primeMap_toAt_closed p]
    exact (MeshFlatAPI.h_bc fl (P.cart (G.step (x := x) rfl)) n).nearZero fl
      (.of_eq_zero _ (z.acyclic n _))
  · intro hz B field y q hy
    rw [← Set.mem_compl_iff, ← h] at hy
    obtain ⟨w, hw⟩ := hy
    obtain ⟨p, rfl⟩ := (ptSpec A).symm.surjective w
    exact P.zero_field field (q := p) (by simpa [ptSpec_symm_apply] using hw.symm) hz

public lemma tower_aux (k : Type) [CommRing k] [MeshFlatAPI k] : WK.TowerAPI k :=
  result testLaw

end Net
end OAI.NumberTheory.Langlands.AG
