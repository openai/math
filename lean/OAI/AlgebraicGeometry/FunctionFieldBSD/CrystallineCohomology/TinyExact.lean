module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Tiny
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.MilnorPt
/-!
# Exactness of square-zero Taylor

We use closed patching to compute points of G reducing to zero modulo
a principal square-zero ideal: they are given by tangent vectors.
This works assuming a tangent trivialization, and over any test ring.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open Function (Surjective)

namespace OAI.NumberTheory.Transcendence.AGp

open DualNumber

variable {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
  {G : AGp (Sp K)} {ι : Type} (b : G.TanBasis ι)
  {s : K →+* R} {t : K →+* S}

/-- Vanishing modulo a principal ideal, tested by any ring map killing the
element. -/
def Faint (a : R) (x : G.atPt s) : Prop :=
  ∀ ⦃C : Type⦄ [CommRing C] ⦃t : K →+* C⦄ (φ : R →+* C) (e : φ.comp s = t),
    φ a = 0 → G.mapPt φ e x = 0

lemma faint_zero (a : R) : Faint a (0 : G.atPt s) := by
  intro _ _ _ _ _ _
  exact map_zero _

namespace TanBasis

open RingHom

private lemma exists_ann (a : R) :
    ∃ (S : Type) (_ : CommRing S) (π : R →+* S),
      Surjective π ∧ ∀ x, π x = 0 ↔ a * x = 0 :=
  let I := LinearMap.ker (LinearMap.mulLeft R a)
  ⟨R ⧸ I, _, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective,
    fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

variable (a : R) (ha : a ^ 2 = 0)

private lemma ann_leg (π : R →+* S) (sur : Surjective π)
    (ann : ∀ x, π x = 0 ↔ a * x = 0)
    {P : Type} [CommRing P] (q : R[ε] →+* P) (hq : Surjective q)
    {f g : P →+* R} (e : f.comp q = red R) (e' : g.comp q = evalTiny a ha)
    (h : ker f ⊓ ker g = ⊥) :
    ∃ j : P →+* S[ε], Surjective j ∧ j.comp q = mapCoeff π ∧
      (red S).comp j = π.comp f ∧ ker f ⊓ ker j = ⊥ := by
  have criterion (x : R[ε]) (h0 : f (q x) = 0) :
      g (q x) = 0 ↔ mapCoeff π x = 0 := by
    have hx : x.fst = 0 := by
      rwa [← comp_apply,e] at h0
    rw [← comp_apply,e',evalTiny_apply,hx,zero_add,mul_comm,← ann]
    exact ⟨fun hh => TrivSqZeroExt.ext (by simp [hx]) hh, fun hh => congrArg TrivSqZeroExt.snd hh⟩
  have le : ker q ≤ ker (mapCoeff π) := by
    intro x hx
    rw [mem_ker] at hx
    rw [mem_ker, ← criterion, hx, map_zero]
    rw [hx,map_zero]
  obtain ⟨j,hj⟩ : ∃ j : P →+* S[ε], j.comp q = mapCoeff π :=
    ⟨q.liftOfSurjective hq ⟨_,le⟩, RingHom.ext fun _ => by
      rw [comp_apply,liftOfSurjective_comp_apply]⟩
  refine ⟨j,?_,hj,?_,?_⟩
  · intro y
    obtain ⟨x₀,h₀⟩ := sur y.fst
    obtain ⟨x₁,h₁⟩ := sur y.snd
    let x : R[ε] := ⟨x₀, x₁⟩
    exact ⟨q x, (DFunLike.congr_fun hj x).trans (TrivSqZeroExt.ext h₀ h₁)⟩
  · rw [← cancel_right hq,comp_assoc,comp_assoc,e,hj]
    rfl
  · refine bot_unique (le_trans ?_ h.le)
    intro p hp
    obtain ⟨x,rfl⟩ := hq p
    refine ⟨hp.1,(criterion x hp.1).mpr ?_⟩
    rw [← hj]; exact hp.2

private lemma faint_preimage {x : G.atPt s} (hx : Faint a x) :
    ∃ w, ∀ v, b.tiny s a ha v = x ↔ a • v = a • w := by
  obtain ⟨P,_,q,f,g,hq,ef,eg,hf,hg,hfg⟩ := exists_joint_quotient
    (f := red R) (g := evalTiny a ha)
    (fun r => ⟨algebraMap R R[ε] r,rfl⟩)
    (fun r => ⟨algebraMap R R[ε] r, by simp [evalTiny_apply]⟩)
  let r := q.comp (thickOver s)
  have fs : f.comp r = s := by rw [← comp_assoc,ef]; rfl
  have gs : g.comp r = s := by rw [← comp_assoc,eg,evalTiny_thickOver]
  obtain ⟨z,zf,zg⟩ := glue_closed hf hg hfg fs gs 0 x (by
    intro C _ c i k e _ _
    have ee := DFunLike.congr_fun e (q ε)
    rw [comp_apply,comp_apply, ← f.comp_apply, ← g.comp_apply, ef, eg] at ee
    rw [hx, map_zero]
    simpa [evalTiny_apply, show red R ε = 0 from rfl] using ee.symm)
  obtain ⟨S,_,π,hπ,ann⟩ := exists_ann a
  obtain ⟨j,hj,ej,redj,hfj⟩ := ann_leg a ha π hπ ann q hq ef eg hfg
  have js : j.comp r = thickOver (π.comp s) := by
    rw [← comp_assoc,ej,mapCoeff_thickOver π rfl]
  obtain ⟨w',hw'⟩ := b.exists_jet (G.mapPt j js z) (by
    rw [mapPt_mapPt]
    have : G.mapPt π rfl (G.mapPt f fs z) = 0 := by rw [zf,map_zero]
    rw [mapPt_mapPt] at this
    exact (DFunLike.congr_fun (G.mapPt_congr redj) z).trans this)
  choose w hw using fun i => hπ (w' i)
  refine ⟨w,fun v => ?_⟩
  let z' : G.atPt r := G.mapPt q rfl (b.jet s v)
  have uf : G.mapPt f fs z' = G.mapPt f fs z := by
    rw [zf, mapPt_mapPt]
    exact (DFunLike.congr_fun (G.mapPt_congr ef) _).trans (red_jet ..)
  have ug : G.mapPt g gs z' = b.tiny s a ha v := by
    rw [mapPt_mapPt,tiny_eq]
    exact DFunLike.congr_fun (G.mapPt_congr eg) _
  have uj : G.mapPt j js z' = b.jet _ (π ∘ v) := by
    rw [mapPt_mapPt, ← mapCoeff_jet b π rfl]
    exact DFunLike.congr_fun (G.mapPt_congr ej) _
  rw [← ug, ← zg]
  calc
    _ ↔ z' = z := ⟨at_ext_closed hf hg hfg fs gs uf, congrArg _⟩
    _ ↔ G.mapPt j js z' = G.mapPt j js z :=
      ⟨congrArg _, at_ext_closed hf hj hfj fs js uf⟩
    _ ↔ π ∘ v = w' := by rw [uj,← hw',(jet_injective ..).eq_iff]
    _ ↔ a • v = a • w := by
      rw [funext_iff,funext_iff]
      refine forall_congr' fun i => ?_
      rw [Function.comp_apply,← hw,← sub_eq_zero,← map_sub,ann,mul_sub,sub_eq_zero]
      rfl

lemma faint_tiny (s : K →+* R) (v : ι → R) :
    Faint a (b.tiny s a ha v) := by
  intro C _ t φ h e
  exact b.mapPt_tiny_kill a ha φ h e v

lemma exists_tiny {x : G.atPt s} (hx : Faint a x) :
    ∃ v, b.tiny s a ha v = x := by
  obtain ⟨w,hw⟩ := b.faint_preimage a ha hx
  exact ⟨w,(hw w).mpr rfl⟩

lemma tiny_eq_iff (s : K →+* R) (v w : ι → R) :
    b.tiny s a ha v = b.tiny s a ha w ↔ a • v = a • w := by
  obtain ⟨_,hw⟩ := b.faint_preimage a ha (b.faint_tiny a ha s w)
  rw [hw, (hw w).mp rfl]

lemma tiny_eq_zero (s : K →+* R) (v : ι → R) :
    b.tiny s a ha v = 0 ↔ a • v = 0 := by
  simpa using b.tiny_eq_iff a ha s v 0

end TanBasis
end OAI.NumberTheory.Transcendence.AGp
