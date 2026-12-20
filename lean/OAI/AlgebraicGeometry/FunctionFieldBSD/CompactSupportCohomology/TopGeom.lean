module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.TopCurve
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bounds
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bridge
import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.Access
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Standard
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Tame
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.WitnessPerm
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.WitnessAPI
import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.MonodromyTheory

/-!
# Duality for geometric top compact cohomology

Use the bridge for a transitive permutation system to evaluate top
cohomology. The monodromy duality criterion then applies. For roots
of unity, also compute the action via the bridge to the compactification.
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.GeoTop
open La Sel Sea

variable {p ℓ : ℕ} [Fact p.Prime]

private lemma torsion_iso {S : Site} {A B : AbSh S}
    (f : A.Hom B) (hf : ∀ x, Bijective (f.app x)) (x : S.pt) :
    Bijective ((f.torsion ℓ).app x) := by
  refine bijective_iff_has_inverse.mpr
    ⟨((f.binv hf).torsion ℓ).app x,
      fun _ => Subtype.ext (f.binv_app hf _ _),
      fun _ => Subtype.ext (f.app_binv hf _ _)⟩

private lemma gm_mu :
    ∃ a : (unity p ℓ).Hom (Mu.mu ℓ (Sp (G p))), ∀ x, Bijective (a.app x) :=
  ⟨(AGp.gmEt (𝟙 _)).torsion ℓ, torsion_iso _ (AGp.gmEt_bijective _)⟩

variable [Fact ℓ.Prime] (ne : ℓ ≠ p)
include ne

private lemma nz (K : Type) [Field K] [CharP K p] : (ℓ : K) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out Fact.out]
  exact ne.symm

private lemma mu_iso (σ : k p ≃+* k p) :
    ∃ a : (base (unity p ℓ)).Hom (Mu.mu ℓ (Sp (Gg p))),
      (∀ x, Bijective (a.app x)) ∧
      a.arrow.comp (actBase σ (unity p ℓ)) =
        (Mu.muMap ℓ (sweep σ.toRingHom).main).comp a.arrow := by
  obtain ⟨i,hi⟩ := gm_mu (p := p) (ℓ := ℓ)
  have good : Mu.Good ℓ (Sp (G p)) :=
    .of_field (line (ZMod p)).base (nz ne _)
  have h : (unit (unity p ℓ)).IsPull := (down p).isPull_pullAbArrow _
  have t : (Mu.muMap ℓ (Sp.map (cG p))).IsPull := Mu.muMap_bijective good _
  refine ⟨_, h.verticalFactor_bijective
    (k := (Mu.muMap ℓ (Sp.map (cG p))).comp i.arrow) (t.comp hi)
    (Geom.id_comp _),
    h.cancel ((Geom.comp_id _).trans (Geom.id_comp _).symm) ?_⟩
  rw [AbSh.Arrow.comp_assoc, AbSh.Arrow.comp_assoc, act_unit, h.verticalFactor_comp,
    ← AbSh.Arrow.comp_assoc, ← Mu.muMap_comp, over_base]

variable [Mu.Curves] [BridgeTheory]

private lemma card_of_witness {V : Scheme} {g : V ⟶ Sp (Gg p)} [IsFinite g] [Etale g]
    [ConnectedSpace V] {A} (w : Witness g A (ZMod ℓ)) :
    Nat.card (((C p).hc 2).obj A) = ℓ := by
  obtain ⟨M⟩ := (C p).model g
  have := M.projective (line_projective _)
  have := M.dim
  have := M.connected
  have bij := M.project_bijective w (show 1 < 2 by decide)
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).trans (TopCurve.card M.base (nz ne _))

private lemma duality (bounds : Bounds p ℓ) {A} (ha : LisseMod ℓ A) :
    Bijective (((C p).hc 2).map (A := A) (B := AbSh.const _ (ZMod ℓ))) := by
  have conn : ConnectedSpace (Sp (Gg p)) := (C p).connected
  obtain ⟨x,-⟩ := OverPoint.center_surjective (Classical.ofNonempty : Sp (Gg p))
  refine ((C p).hc 2).duality (EtSite.preconnected _) x bounds.right
    (card_of_witness ne (Witness.trivialize (.id _) (fun _ => bijective_id))) ?_ ha
  intro G _ _ m
  obtain ⟨V,g,_,_,_,⟨w⟩⟩ := m.witness_perm G ℓ
  exact card_of_witness ne w

public theorem unity_action (σ : k p ≃+* k p) :
    (∃ a : (base (unity p ℓ)).Hom (AbSh.const _ (ZMod ℓ)), ∀ x, Bijective (a.app x)) ∧
    ∀ x, (act σ (unity p ℓ)).C.H 2 x = x := by
  have := line_projective (k p)
  have := (C p).dim
  let m := sweep σ.toRingHom
  have sq : IsPullback m.total (C p).π (C p).π (Sp.map σ.toRingHom) :=
    ProjectiveLine.isPullback_map _
  obtain ⟨a,ψ,ha,hw,hH⟩ := TopCurve.twist (C p).π (nz ne _) sq
  obtain ⟨b,hb,eb⟩ := TopCurve.restrict_twist
    (.of_field (C p).π (nz ne _)) _ m.sq a ψ ha hw
  obtain ⟨r,hr,er⟩ := mu_iso ne σ
  let c := b.comp r
  have hc (x) : Bijective (c.app x) := (hb x).comp (hr x)
  refine ⟨⟨c,hc⟩, fun x => ?_⟩
  let w := Witness.trivialize c hc
  have align : w.Align w (act σ (unity p ℓ)).U m.sail.main ψ := by
    change (b.comp r).arrow.comp (actBase σ (unity p ℓ)) =
      (AbSh.Arrow.const (EtSite.map m.main) ψ).comp (b.comp r).arrow
    rw [AbSh.Hom.comp_arrow, AbSh.Arrow.comp_assoc, er,
      ← AbSh.Arrow.comp_assoc, eb, AbSh.Arrow.comp_assoc]
  let M := (C p).plain
  apply (M.project_bijective w (show 1 < 2 by decide)).1
  exact (M.project_sail w w ψ m.sail (act σ (unity p ℓ))
    (act_rim _ _) align 2 x).trans (hH _)

/-- Top functor behavior for the roots-of-unity sheaf. -/
public theorem facts (bounds : Bounds p ℓ)
    {R : SystemCoeff p} (h : R = unity p ℓ) :
    Nat.card ((sea R).C.H 2) = ℓ ∧
    (∀ x, (act (φk p) R).C.H 2 x = x) ∧
    ∀ {A}, LisseMod ℓ A →
      Bijective (((C p).hc 2).map (A := A) (B := base R)) := by
  subst R
  obtain ⟨⟨a,ha⟩,fix⟩ := unity_action ne (φk p)
  have : ConnectedSpace (Sp (Gg p)) := (C p).connected
  refine ⟨card_of_witness ne (Witness.trivialize a ha), fix, fun {A} h =>
    ((C p).hc 2).full_iso (.id _) (fun _ => bijective_id) (a.binv ha) ?_
      (duality ne bounds h)⟩
  exact fun x => (AddEquiv.ofBijective _ (ha x)).symm.bijective

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.GeoTop
