module

public import OAI.GroupTheory.Langlands.GC.Range
public import OAI.GroupTheory.Langlands.GC.Routes
public import OAI.GroupTheory.Langlands.GC.Kill.DescIncl
public import OAI.NumberTheory.Langlands.PlacesRestrict
import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.FinPlace.AlmostInertia
import OAI.NumberTheory.Langlands.OpenNumberField

/-!
# Extensions of Galois groups with ramification restricted
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open Topology Filter Function

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Transport

open NumberTheory.Langlands

variable (r : ClosureHom K L)

open Classical in
def above (S : Finset (Place K)) : Finset (Place L) :=
  S.biUnion fun v ↦ v.over r.base

variable {S : Finset (Place K)}

theorem mem {w} : w ∈ above r S ↔ w.restrict r.base ∈ S := by
  classical
  simp [above]

theorem tendsto : Tendsto (above r) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun W ↦
    (eventually_ge_atTop (W.image fun w ↦ w.restrict r.base)).mono fun _ h _ hw ↦
      (mem r).mpr (h (Finset.mem_image_of_mem _ hw))

private def b {w : Place L} {v : Place K} (h : w.restrict r.base = v) :
    ClosureHom v.Comp w.Comp :=
  ClosureHom.of (Place.map r.base h)

private theorem cont {w : Place L} {v : Place K} (h : w.restrict r.base = v) :
    Continuous (b r h).base := Place.continuous_map _ _

private def rep (w : Place L) :=
  (Place.exists_isLocRep r _ w rfl (b r rfl) rfl).choose

private theorem isRep {w : Place L} {v : Place K} (h : w.restrict r.base = v) :
    r.IsLocRep v.loc w.loc (b r h) (rep r w) := by
  subst v
  exact (Place.exists_isLocRep r _ w rfl (b r rfl) rfl).choose_spec

private theorem span (v : Place K) (g : AbsGal K) :
    ∃ w : Place L, w.restrict r.base = v ∧
      ∃ x t, r.galMap x * (rep r w)⁻¹ * v.loc.galMap t = g := by
  let W := {w : Place L // w.restrict r.base = v}
  obtain ⟨w,t,x,e⟩ := (Place.mackey r v (Subtype.val : W → _) Subtype.val_injective
    (fun u h ↦ ⟨⟨u,h⟩,rfl⟩) (fun w ↦ b r w.prop) (fun w ↦ cont r w.prop)
    (fun w ↦ rep r w.val) (fun w ↦ isRep r w.prop)).surj g⁻¹
  change v.loc.galMap t * rep r w.val = g⁻¹ * r.galMap x at e
  refine ⟨w.val,w.prop,x,t⁻¹,?_⟩
  rw [map_inv,mul_assoc,← mul_inv_rev,e]
  group

theorem embeds :
    ∀ᶠ S : Finset (Place K) in atTop, ∃ j : GS (above r S) →ₜ* GS S,
      Injective j ∧ ∀ x, j (GS.pi _ x) = GS.pi S (r.galMap x) := by
  filter_upwards [away (FinPlace.eventually_map_inertia r.base)] with S h
  have f : ∀ x ∈ GS.gens (above r S), Kill.pi (GS.gens S) (r.galMap x) = 1 := by
    rintro _ ⟨w,hw,t,ht,rfl⟩
    let v := w.restrict r.base
    have hv : v.toPlace ∉ S := fun e ↦ hw ((mem r).mpr e)
    have i : w.toPlace.restrict r.base = v.toPlace := rfl
    have it : (b r i).galMap t ∈ AbsGal.inertia v.Comp := by
      rw [← h v hv w rfl (b r i) (cont r i)]
      exact ⟨t,ht,rfl⟩
    have e := congrArg (Kill.pi (GS.gens S)) ((isRep r i).comm t)
    rw [map_mul,map_mul,Kill.kill _ (show _ ∈ GS.gens S from ⟨v,hv,_,it,rfl⟩),one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  refine ⟨Kill.map _ _ _ f,
    Kill.injective_map _ _ _ _ (r.injective_galMap r.finite) ?_,Kill.map_pi _ _ _ f⟩
  rintro _ ⟨v,hv,t,ht,rfl⟩ g
  obtain ⟨w,i,x,a,rfl⟩ := span r v.toPlace g
  cases w with
  | infinite => cases i
  | finite w =>
    have hw : w.toPlace ∉ above r S := by rw [mem,i]; exact hv
    have ta : a*t*a⁻¹ ∈ AbsGal.inertia v.Comp :=
      (inferInstance : (AbsGal.inertia v.Comp).Normal).conj_mem _ ht _
    rw [← h v hv w (Place.finite.inj i) (b r i) (cont r i)] at ta
    obtain ⟨y,hy,ey⟩ := ta
    refine ⟨x*w.loc.galMap y*x⁻¹,?_,?_⟩
    · rw [map_mul,map_mul,map_inv,
        Kill.kill _ (show _ ∈ GS.gens (above r S) from ⟨w,hw,y,hy,rfl⟩),
        mul_one,mul_inv_cancel]
    · change (b r i).galMap y = _ at ey
      rw [map_mul,map_mul,map_inv,← inv_mul_eq_iff_eq_mul.mpr ((isRep r i).comm y),
        ey,map_mul,map_mul,map_inv]
      group

theorem routes (j : Incl (GS (above r S)) (GS S))
    (sq : ∀ x, j.r (GS.pi _ x) = GS.pi S (r.galMap x)) :
    Nonempty (Routes (GS.locs S) (GS.locs (above r S)) j) := by
  refine ⟨⟨fun w ↦ ⟨_,(mem r).mp w.prop⟩,fun w ↦ GS.pi S (rep r w.val)⁻¹,
    fun w ↦ ⟨(b r rfl).galMap,fun x ↦ ?_⟩, fun v a ↦ ?_⟩⟩
  · let v := w.val.restrict r.base
    change GS.pi S (rep r w.val)⁻¹ * GS.pi S (v.loc.galMap ((b r rfl).galMap x)) =
      j.r (GS.pi _ (w.val.loc.galMap x)) * GS.pi S (rep r w.val)⁻¹
    rw [sq,← map_mul,← map_mul]
    apply congrArg
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← (isRep r (w := w.val) rfl).comm]
    rw [mul_inv_cancel_right]
  · obtain ⟨g,rfl⟩ := GS.surjective S a
    obtain ⟨w,i,x,t,rfl⟩ := span r v.val g
    have hw : w ∈ above r S := by rw [mem,i]; exact v.prop
    refine ⟨⟨w,hw⟩,GS.pi _ x,t,Subtype.ext i,?_⟩
    rw [sq,map_mul,map_mul]
    rfl

end Transport

end OAI.GroupTheory.Langlands.GC
