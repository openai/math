module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.CompactPrincipal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Homology


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (J : Finset ℝ) (M : FRep (GalS ℚ S))

abbrev PlacesOf := SPlace ℚ

/-! ## The two complexes -/

abbrev Mer := (rational S).mero D J M
abbrev Laur := (rational S).laurent D J M
abbrev Glob := M.obj.homogeneous
abbrev RoomAt (v : Place ℚ) :=
  (M.obj.loc (rational S).ref v).ambient ((rational S).ref.loc v)

abbrev arLoc := M.obj.ambientLocMap (rational S).ref
abbrev Table := M.obj.ambientLocal (rational S).ref
abbrev Listens := (rational S).ambientParts M
abbrev arLocAt := M.obj.ambientLocAt (rational S).ref

lemma arLoc_π (v : SPlace ℚ S) :
    arLoc M ≫ (Listens M).π v = arLocAt M v :=
  piComplex.lift_π ..

lemma arLocAt_mono (v : Place ℚ) : Mono (arLocAt M v) := by
  refine mono_of_mono_f _ fun i => ?_
  by_cases h : i < 0
  · exact (CRep.ambient_isZero_neg h).mono _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
  apply (ModuleCat.mono_iff_injective _).mpr
  intro f g e
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  choose q hq using fun i => GalRam.proj_surjective ℚ S (p i)
  rw [← funext hq]
  exact congrArg (fun a => a.val q) e

abbrev PA := cokernel (arLoc M)
abbrev aq := cokernel.π (arLoc M)

theorem arSES : IsSES (arLoc M) (aq M) := by
  let v := SPlace.ratEquiv S none
  have : Mono (arLoc M ≫ (Listens M).π v) := arLoc_π M v ▸ arLocAt_mono M v
  have := mono_of_mono (arLoc M) ((Listens M).π v)
  exact .cokernel _

abbrev Pad := D.CW.obj (PA M)
abbrev wq := D.CW.map (aq M)
abbrev wLoc := D.CW.map (arLoc M)

theorem padSES : IsSES (wLoc D M) (wq D M) := (arSES M).map _

abbrev Pack := (rational S).principal D J M
abbrev loc := (rational S).loc D J M
abbrev quot := (rational_partitions S).quot D J M
abbrev Seats := (rational S).placesParts D J M
abbrev plays := (rational S).placesEval D J M
abbrev Host := (rational S).places D J M

theorem packSES : IsSES (loc D J M) (quot D J M) :=
  (rational_partitions S).principalSES D J M

def peek : Pad D M ⟶ Pack D J M :=
  (padSES D M).desc (plays D J M ≫ quot D J M) (by
    rw [plays, wLoc, ← Atlas.meroEval_loc_assoc]
    exact (by rw [(packSES D J M).zero, Limits.comp_zero]))

lemma plays_quot : plays D J M ≫ quot D J M = wq D M ≫ peek D J M := by
  rw [peek,IsSES.g_desc]

open _root_.CochainComplex CochainComplex

lemma mono_peek (i j) (e : i+1=j) :
    Mono ((rational S).alpha D J M j) ↔ Mono (homologyMap (peek D J M) i) := by
  rw [Atlas.mono_alpha_iff, Atlas.eval, mappingFiber.mapOver, homologyMap_comp,
    mono_comp_iff_of_isIso,
    ← mono_comp_iff_of_mono _ (principalArrow (packSES D J M) i j e),
    principalArrow_natural (padSES D M) _ _ _ _ _ (plays_quot D J M),
    mono_comp_iff_of_isIso]

lemma epi_peek (i j) (e : i+1=j) :
    Epi ((rational S).alpha D J M j) ↔ Epi (homologyMap (peek D J M) i) := by
  rw [Atlas.epi_alpha_iff, Atlas.eval, mappingFiber.mapOver, homologyMap_comp,
    epi_comp_iff_of_epi,
    ← epi_comp_iff_of_isIso _ (principalArrow (packSES D J M) i j e),
    principalArrow_natural (padSES D M) _ _ _ _ _ (plays_quot D J M),
    epi_comp_iff_of_epi]

attribute [local instance] CRep.quasiIso_ambientCompactRes

/-- Reading compact arithmetic classes on principal cochains. -/
def filings (i) :
    M.obj.Hc (rational S).ref (i+1) ≅ (PA M).homology i :=
  (asIso (homologyMap (M.obj.ambientCompactRes (rational S).ref) (i+1))).symm ≪≫
    asIso (principalArrow (arSES M) i (i+1) rfl)

lemma file_local (i) :
    homologyMap (M.obj.ambientLocalRes (rational S).ref) i ≫
      M.obj.toCompact (rational S).ref i ≫ (filings M i).hom =
    homologyMap (aq M) i := by
  rw [CRep.toCompact, filings, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    mappingFiber.δ_natural_assoc _ _ _ _ (CRep.ambientRes_locMap _)]
  erw [IsIso.hom_inv_id_assoc (homologyMap (M.obj.ambientCompactRes (rational S).ref) (i+1))]
  exact δ_principalArrow _ _ _ _

/-! ## Some chasing conventions -/

section
variable {A : Type*} [Category* A] [Abelian A]

lemma no_boundary {X : CochainComplex A ℤ} (h : IsZero (X.X (-1))) {x}
    (k : IsBoundary X 0 x) : x = 0 := by
  obtain ⟨t,rfl⟩ := (isBoundary_iff X (-1) 0 (by simp) _).mp k
  rw [h.eq_of_src (X.d _ _) 0, ap_zero]

lemma exact_el {X Y P : A} {f : X ⟶ Y} {g : Y ⟶ P} (e : IsSES f g) {x} :
    ap g x = 0 ↔ ∃ y, ap f y = x :=
  (exact_iff_function_exact _).mp e.shortExact.exact x

variable {X Y P : CochainComplex A ℤ} {f : X ⟶ Y} {g : Y ⟶ P} (e : IsSES f g)

omit e in
def Solves (g : Y ⟶ P) (c : El (Y.X 1)) (x : El (P.X 0)) :=
  ap (g.f 1) c + ap (P.d 0 1) x = 0

omit e in
lemma solves_zero {x} : Solves g 0 x ↔ IsCycle P 0 x := by
  rw [isCycle_iff P 0 1 (by simp), Solves, map_zero, zero_add]

omit e in
lemma solves_iff {c} : (∃ x, Solves g c x) ↔ IsBoundary P 1 (ap (g.f 1) c) := by
  rw [isBoundary_iff P 0 1 (by simp)]
  simp only [Solves, ← neg_eq_iff_add_eq_zero]
  exact ⟨fun ⟨x,h⟩ => ⟨-x, by simp [←h]⟩, fun ⟨x,h⟩ => ⟨-x, by simp [h]⟩⟩

include e

lemma solves_local {c y} : Solves g c (ap (g.f 0) y) ↔
    ∃ r, ap (f.f 1) r = c + ap (Y.d 0 1) y := by
  rw [Solves, ap_comm, ← map_add, exact_el (e.f 1)]

lemma local_cycle {c y r} (hc : IsCycle Y 1 c)
    (hr : ap (f.f 1) r = c + ap (Y.d 0 1) y) :
    IsCycle X 1 r := by
  intro j
  have := (e.f j).mono
  apply injective_ap (f.f j)
  rw [map_zero, ← ap_comm, hr, map_add, hc j, ap_d_d, add_zero]

end

lemma ap_square {A : Type*} [Category* A] [Abelian A]
    {X Y Z T : CochainComplex A ℤ}
    {f : X ⟶ Y} {g : Y ⟶ T} {a : X ⟶ Z} {b : Z ⟶ T}
    (w : f ≫ g = a ≫ b) (i : ℤ) (x) :
    ap (g.f i) (ap (f.f i) x) = ap (b.f i) (ap (a.f i) x) := by
  rw [← ap_comp, ← ap_comp, ← comp_f, ← comp_f, w]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
