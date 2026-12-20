module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Neron
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.BC
public import OAI.NumberTheory.Transcendence.ToposInterop.SheafCohomology
public import OAI.NumberTheory.Transcendence.TopSite.Coverage


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open OAI.ArithmeticGeometry.FunctionField

open scoped ToposInterop

abbrev zar {X : Scheme.{0}} (M : X.Mod) : Zar X :=
  M.toAbSh.toSheaf (TopSite.topology_eq X)

def isoZar {X : Scheme.{0}} (M : X.Mod) (i : ℕ) : M.H (i : ℤ) ≃+ HZar (zar M) i :=
  M.toAbSh.toSheafH (TopSite.topology_eq X) i

lemma high {B : Base} (M : B.X.Mod) (f : BSD.FiniteCoh B M) (i : ℕ) (h : 1 < i) :
    M.h B.π i = 0 := by
  let := M.scalar B.π.spSections
  have := f.2 i h
  exact Module.finrank_zero_of_subsingleton

lemma card {B : Base} (M : B.X.Mod) (f : BSD.FiniteCoh B M) (i : ℕ) :
    Nat.card (HZar (zar M) i) = B.q ^ M.h B.π i := by
  rw [← Nat.card_congr (isoZar M i).toEquiv]
  let := M.scalar B.π.spSections
  have := f.1 i
  exact Module.natCard_eq_pow_finrank (K := B.k)

lemma euler {B : Base} (M : B.X.Mod) (f : BSD.FiniteCoh B M) :
    M.euler B.π = M.h B.π 0 - M.h B.π 1 := by
  unfold ModSh.euler
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, sub_eq_add_neg]
  · intro i h
    rw [Finset.mem_coe, Finset.mem_range]
    contrapose! h
    simp [high M f i h]

namespace Lie

open MonObj

variable {X : Scheme.{0}} (G : AGp X) [Smooth G.alg.π] {U V : X.Opens}

def pt (h : IsAffineOpen U) : X.pt Γ(X, U) := ⟨h.fromSpec⟩

lemma lands (h : IsAffineOpen U) : (pt h).Lands U := by
  intro y _
  exact (le_of_eq h.opensRange_fromSpec) (show h.fromSpec y ∈ _ from ⟨_,rfl⟩)

def tan (h : IsAffineOpen U) :
    G.lieBundle.Sec U →+ G.Tan (pt h) :=
  (G.tanEquiv _).symm.toLinearMap.toAddMonoidHom.comp
    (G.lieBundle.secPt _ (lands h)).toAddMonoidHom

lemma bijective (h : IsAffineOpen U) : Function.Bijective (tan G h) := by
  have : IsOpenImmersion (pt h).hom := inferInstanceAs (IsOpenImmersion h.fromSpec)
  exact (G.tanEquiv _).symm.bijective.comp
    (G.vb_lieBundle.fp.qc.bijective_secPt _ (lands h) h.opensRange_fromSpec)

lemma tan_res (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (i : U ⟶ V)
    (e : (pt hV).map (X.presheaf.map i.op).hom = pt hU) (s) :
    tan G hU (G.lieBundle.res i s) =
      G.tanMap _ e (tan G hV s) := by
  apply (G.tanEquiv (pt hU)).injective
  simp only [tan, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, AGp.tanEquiv_tanMap]
  rw [ModSh.ptMap_secPt, ModSh.secPt_res]

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

def overThick (h : IsAffineOpen U) :
    G.pt (AGp.thick (pt h)) ≃+ Additive (thick h ⟶ G.over) :=
  Sec.ofPt.trans Sec.pushOver

def tangent (h : IsAffineOpen U) :
    G.lieBundle.Sec U →+ Additive (thick h ⟶ G.over) :=
  (overThick G h).toAddMonoidHom.comp ((AGp.Tan.ptHom G (pt h)).comp (tan G h))

lemma inj (h : IsAffineOpen U) : Function.Injective (tangent G h) :=
  fun _ _ e => (bijective G h).1 (AGp.Tan.ext ((overThick G h).injective e))

lemma tangent_apply (h : IsAffineOpen U) (s) :
    tangent G h s = overThick G h (tan G h s).pt := rfl

lemma image (h : IsAffineOpen U) (p : Additive (thick h ⟶ G.over)) :
    p ∈ Set.range (tangent G h) ↔
      thin _ ≫ p.toMul.left = h.fromSpec ≫ η[G.over].left := by
  have ez : h.fromSpec ≫ η[G.over].left = (0 : G.pt (pt h)).val.hom :=
    congrArg Scheme.pt.hom (AGp.zeroHom_val (pt h))
  rw [ez]
  constructor
  · rintro ⟨s,rfl⟩
    exact congrArg (fun x => x.val.hom) (tan G h s).red_pt
  · obtain ⟨x,rfl⟩ := (overThick G h).surjective p
    intro e
    have r : G.redDual _ x = 0 := AGp.pt.ext (Scheme.pt.ext e)
    obtain ⟨s,es⟩ := (bijective G h).2 (.mk x r)
    refine ⟨s, ?_⟩
    rw [tangent_apply, es]; rfl

def bundle : OAI.ArithmeticGeometry.FunctionField.LieBundle G.over where
  sheaf := zar G.lieBundle
  tangent := tangent G
  inj := inj G
  image h p := image G h _
  restriction hU hV i := by
    refine ⟨DualNumber.mapCoeff (X.presheaf.map i.op).hom, fun _ => ⟨rfl,rfl⟩, fun s => ?_⟩
    change (tan G hU (G.lieBundle.res i s)).pt.val.hom = _
    have e : (pt hV).map (X.presheaf.map i.op).hom = pt hU :=
      Scheme.pt.ext (hV.map_fromSpec hU i.op)
    rw [tan_res G hU hV i e, AGp.pt_tanMap]
    rfl

end Lie

variable {B : Base} {G : AGp (Sp B.K)} (hG : G.AbVar)

def volume (m : NeronModel B.η.hom G) (f : BSD.Finiteness B G m) :
    VolumeData (neron hG m) where
  lie := Lie.bundle m.G
  dim i := m.G.lieBundle.h B.π i
  card := card _ f.lie
  high := high _ f.lie
  components v := by rw [component_eq]; exact f.components _
  support := by
    simp only [component_eq]
    exact f.support.preimage (places B).injective.injOn

lemma exists_volume (c : BSD.Claim B G)
    (M : OAI.ArithmeticGeometry.FunctionField.Neron (B := curve B) (av hG)) :
    ∃ (V : VolumeData M) (m : NeronModel B.η.hom G),
      V.χ = B.lieEuler m.G ∧
      ∏ᶠ v : (curve B).Place, (M.c v : ℝ) =
        ∏ᶠ v : B.V, (componentNumber m.G v.x : ℝ) := by
  obtain ⟨m,rfl⟩ := neron_surjective hG M
  refine ⟨volume hG m (c.finiteness m), m, ?_, ?_⟩
  · symm
    simpa only [Base.lieEuler, VolumeData.χ, volume, Nat.cast_zero, Nat.cast_one] using
      euler _ (c.finiteness m).lie
  · simp only [component_eq]
    exact finprod_comp_equiv (places B) (f := fun v => (componentNumber m.G v.x : ℝ))

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
