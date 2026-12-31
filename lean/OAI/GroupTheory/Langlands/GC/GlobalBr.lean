module

public import OAI.GroupTheory.Langlands.GC.LocalBr
public import OAI.NumberTheory.Langlands.CFT.BrauerAPI
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.LocalClosureEmbeddings
import OAI.NumberTheory.Langlands.LocalGalois

/-!
# Absolute Brauer reciprocity and detection
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology Filter Function

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem exists_global (U : OpenSubgroup (AbsGal K)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (r : ClosureHom K E), r.range = U := by
  obtain ⟨E,r,_,_,k⟩ := exists_subfield U
  exact ⟨E,_,NumberField.of_module_finite K E,r,k⟩

theorem Layer.global_small {S : Set (AbsGal K)} (h : S ∈ 𝓝 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Layer K L),
      (f.kernel : Set (AbsGal K)) ⊆ S := by
  obtain ⟨U,le⟩ := exists_small h
  obtain ⟨L,_,_,r,hr⟩ := exists_global U.toOpenSubgroup
  exact ⟨L,_,inferInstance,ofRange U r r.finite hr,fun _ (hx : _ ∈ r.range) ↦
    le (by rw [hr] at hx; exact hx)⟩

namespace Br

open CFT
variable [LocalFormation]

abbrev loc (v : Place K) : GC.Br K →+ QZ :=
  (invariant _).comp (Br.map v.loc)

private theorem localize (f : Layer K L) (v : Place K) :
    ∃ (w : Place L) (h : w.restrict f.base = v), ∀ x,
      Multiplicative.ofAdd (loc v (f.inflate x)) = localInv _ (brLoc f.gal h x) := by
  obtain ⟨w,j,hj,a⟩ := exists_extend_bar (v.loc.bar.comp f.emb)
  have b {u : Place K} (h : w.restrict f.base = u) (x : K) :
      j (Place.map f.base h (algebraMap K _ x)) =
      algebraMap v.Comp _ (algebraMap K v.Comp x) := by
    rw [Place.map_algebraMap,a,RingHom.comp_apply,f.emb_base,v.loc.commutes]; rfl
  have h : w.restrict f.base = v :=
    Place.eq_of_isometry (show Isometry (j.comp (Place.map f.base rfl)) from
      hj.comp (Place.isometry_map _ _)) (isometry_algebraMap _ _) (b rfl)
  refine ⟨w,h,fun x ↦ ?_⟩
  have b' := v.comp_ext (hj.continuous.comp (Place.continuous_map _ h))
    (isometry_algebraMap _ _).continuous (b h)
  have k := Place.continuous_map _ h
  let e : Layer v.Comp w.Comp := ⟨ClosureHom.ofEmb _ j b',
    (Place.map _ h).finite_of_continuous_local k,Place.isGalois_map f.gal h⟩
  have emb (x) : e.emb (algebraMap L _ x) = v.loc.bar (f.emb x) := by
    rw [show e.emb = j from ClosureHom.ofEmb_emb _ _ b' _]; exact a x
  rw [loc,AddMonoidHom.comp_apply,f.map_inflate e _ _ (placeSquare h) emb,
    e.invariant_inflate k]
  rfl

theorem loc_detect [BrauerInjection] (x : GC.Br K) (hx : ∀ v, loc v x = 0) :
    x = 0 := by
  obtain ⟨S,hS,k⟩ := Layer.descend x
  obtain ⟨L,_,_,f,le⟩ := Layer.global_small hS
  obtain ⟨a,rfl⟩ := k f le
  choose w h hw using localize f
  have : a = 1 := by
    apply BrauerInjection.eq_one f.gal w h
    intro v
    apply (LocalFormation.laws.isInvariant (Place.isGalois_map f.gal (h v))
      (Place.continuous_map ..)).injective
    rw [← hw,hx,map_one]
    rfl
  rw [this,f.inflate_one]

theorem loc_sum [BrauerSum] (x : GC.Br K) (S : Finset (Place K))
    (hx : ∀ v ∉ S, loc v x = 0) :
    ∑ v : S, loc v.val x = 0 := by
  have fin : ∏ᶠ v, Multiplicative.ofAdd (loc v x) = 1 := by
    obtain ⟨T,hT,k⟩ := Layer.descend x
    obtain ⟨L,_,_,f,le⟩ := Layer.global_small hT
    obtain ⟨a,rfl⟩ := k f le
    choose w h hw using localize f
    exact (finprod_congr (fun v ↦ hw v a)).trans (BrauerSum.eq_one f.gal w h a)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)] at fin
  · refine (Finset.sum_attach S (fun v ↦ loc v x)).trans ?_
    apply Multiplicative.ofAdd.injective
    rwa [ofAdd_sum]
  · exact fun v h ↦ by_contra fun hn ↦ h (congrArg _ (hx v hn))

end Br

end OAI.GroupTheory.Langlands.GC
