module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Gauge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Vertical

/-!
# Derivative comparison

Given `i,j : U → S×X` over `S`, suppose `i` is an open immersion,
and `j` is related to it by translation. At a vertical point where the
input order is minimal, `j` is smooth.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open SFT Scheme.Hom DualNumber

variable {B : Base} {A : AGp (Sp B.K)} {S X U : SFT B.X}
variable {R : Type} [CommRing R] [IsLocalRing R] {s : B.X.pt R}

namespace Model

local notation "W" => S.prod X
local notation "p" => fst S X
local notation "q" => snd S X

variable (r : U ⟶ S)

omit [IsLocalRing R] in
private lemma pv {Y Z : SFT B.X} (i : Y ⟶ Z) (z : Y.pt s) :
    i.hom.pt z.val = (i.pt z).val := rfl

private def D (i : U ⟶ W) (e : i ≫ p = r) (z : U.pt s) :
    r.hom.Tangent z.val →ₗ[R] Tan ((q).pt (i.pt z)) :=
  let de : r.hom.Tangent z.val →ₗ[R] (p).hom.Tangent (i.pt z).val :=
    i.hom.relD (by rw [← SFT.comp_hom, e]) (pv i z)
  ((q).hom.dPt _ (prod_pb S X).flip.w (pv q (i.pt z))).comp de

private lemma D_dualPt (i : U ⟶ W) (e : i ≫ p = r) (z : U.pt s)
    (v : r.hom.Tangent z.val) :
    (D r i e z v).dualPt = (q).hom.pt (i.hom.pt v.dualPt) := by
  rw [D, LinearMap.comp_apply, dPt_dualPt, relD_dualPt]

private lemma D_bijective_iff [Smooth r.hom] [Smooth X.π]
    (i : U ⟶ W) (e : i ≫ p = r) (z : U.pt s) :
    Function.Bijective (D r i e z) ↔ i.hom.EtaleAt (loc z) := by
  have e' : i.hom ≫ (p).hom = r.hom := by rw [← SFT.comp_hom,e]
  rw [loc, etaleAt_iff_bijective_relD e' (pv i z)
    (r.hom.smoothAt _) ((p).hom.smoothAt _)]
  exact (bijective_dPt_of_isPullback (prod_pb S X).flip
    (pv q (i.pt z))).of_comp_iff' (i.hom.relD e' (pv i z))

theorem translate_etale [Smooth X.π] (m : Model A X) (f : AH S A)
    (i j : U ⟶ W) [IsOpenImmersion i.hom]
    (ei : i ≫ p = r) (ej : j ≫ p = r)
    [IsDomain R] {v : B.V} (hs : Over v s) (d : HDense s)
    (z : U.pt s)
    (tr : ∀ {T : Type} [CommRing T] [IsLocalRing T] {t : B.X.pt T}
      (a : U.pt t), loc a = loc z →
        (m.translate f).Match (i.pt a) ((q).pt (j.pt a)))
    {k l : ℤ}
    (hi : m.HasOrder hs ((q).pt (i.pt z)) k)
    (hj : m.HasOrder hs ((q).pt (j.pt z)) l)
    (min : k ≤ l) :
    j.hom.EtaleAt (loc z) := by
  have : Smooth r.hom := by rw [← ei,SFT.comp_hom]; infer_instance
  let e := LinearEquiv.ofBijective _ ((D_bijective_iff r i ei z).mpr (i.hom.etaleAt _))
  let L := D r j ej z ∘ₗ e.symm.toLinearMap
  rw [← D_bijective_iff r j ej z]
  suffices Function.Bijective L by exact (e.symm.bijective.of_comp_iff _).mp this
  refine (HasOrder.compare d hi hj L ?_).2 min
  intro T _ _ t φ h u w
  obtain ⟨g,rfl⟩ := e.surjective w
  dsimp only [L,LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [e.symm_apply_apply]
  rw [show e g = D r i ei z g from rfl]
  let a : U.pt (AGp.thick s) := ⟨g.dualPt, by
    nth_rw 1 [← r.over]
    rw [Scheme.pt.pt_comp, g.pt_dualPt, Scheme.pt.pt_map,
      ← Scheme.pt.pt_comp, r.over, z.property]⟩
  have thick : (r.pt a).val = (r.pt z).val.map (algebraMap R R[ε]) := g.pt_dualPt
  have hd := AGp.thick_map φ h
  refine m.hlog_translate f φ h u _ _ (u.map _) (mv _ hd (i.pt a)) (mv φ h (r.pt z)) ?_ ?_ ?_
  · rw [pt_mv, ← SFT.pt_comp, ei, mv_val, thick, mv_val, Scheme.pt.map_map,
      mapCoeff_comp_algebraMap, Scheme.pt.map_map]
  · rw [pt_mv, mv_val, D_dualPt]
    rfl
  · rw [tr a g.support_dualPt _ hd, mv_val, D_dualPt]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Model
