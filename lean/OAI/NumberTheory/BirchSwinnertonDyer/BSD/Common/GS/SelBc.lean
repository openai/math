module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EmpyreanKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Semilinear

/-!
# Base change for Selmer groups

As for Sha in Semilinear.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

-- Improves defeq performance for identity field extension
attribute [local irreducible] galPts

open CategoryTheory Function CRep

variable {K L M : Type} [Field K] [Field L] [Field M] (G : GS K)
  (D : Slice) {i : K →+* L}

section
variable [G.LocallyFiniteType]

/-- Restriction with coefficient inclusion. -/
def liftSlice (j : GalLift i) :
    (D.rep G.galPts).res j.restrict ⟶ D.rep (G.bc i).galPts :=
  D.repMap (G.galLift j)

lemma mapH1_liftSlice_indep (j j' : GalLift i) :
    mapH1 _ (G.liftSlice D j) = mapH1 _ (G.liftSlice D j') := by
  obtain ⟨g,h⟩ := j.exists_conj j'
  exact mapH1_conjugate _ _ g (j.restrict_conj j' g h) _ _
    fun x => Subtype.ext (G.galLift_conj j j' g h x)

/-- Restriction on classes. -/
def bcSlice (i : K →+* L) :
    (D.rep G.galPts).H1 →+ (D.rep (G.bc i).galPts).H1 :=
  (mapH1 _ (G.liftSlice D (.lift i))).toAddMonoidHom

lemma bcSlice_apply (j : GalLift i) (x : (D.rep G.galPts).H1) :
    G.bcSlice D i x = mapH1 _ (G.liftSlice D j) x :=
  DFunLike.congr_fun (G.mapH1_liftSlice_indep D _ j) x

variable (i) {H : GS K} [H.LocallyFiniteType]

lemma incl_bcSlice (x : (D.rep G.galPts).H1) :
    (D.incl (G.bc i).galPts).H1 (G.bcSlice D i x) =
      G.galBcH1 i ((D.incl G.galPts).H1 x) := by cases x; rfl

lemma bcSlice_id (x : (D.rep G.galPts).H1) : G.bcSlice D (.id K) x = x := by
  rw [G.bcSlice_apply D (.id K),liftSlice,galLift_id]
  cases x; rfl

lemma bcSlice_comp (k : L →+* M) (x : (D.rep G.galPts).H1) :
    G.bcSlice D (k.comp i) x = (G.bc i).bcSlice D k (G.bcSlice D i x) := by
  rw [G.bcSlice_apply D ((GalLift.lift k).comp (.lift i)),liftSlice,galLift_comp]
  cases x; rfl

lemma bcSlice_natural (u : G ⟶ H) (x : (D.rep G.galPts).H1) :
    H.bcSlice D i ((D.repMap u.onGalPts).H1 x) =
      (D.repMap (u.bc i).onGalPts).H1 (G.bcSlice D i x) := by
  let j := GalLift.lift i
  exact DFunLike.congr_fun (mapH1_square j.restrict
    (D.repMap u.onGalPts) (D.repMap (u.bc i).onGalPts)
    (G.liftSlice D j) (H.liftSlice D j)
    (congrArg (D.repMap) (G.galLift_natural j u))) x

lemma bcSlice_raise {D D' : Slice} (h : D ≤ D') (x : (D.rep G.galPts).H1) :
    G.bcSlice D' i ((Slice.raise _ h).H1 x) =
      (Slice.raise _ h).H1 (G.bcSlice D i x) := by cases x; rfl

variable [NumberField K] [Places K] [NumberField L] [Places L]

lemma maps_bcSlice {x : (D.rep G.galPts).H1} (hx : x ∈ G.selSlice D) :
    G.bcSlice D i x ∈ (G.bc i).selSlice D := by
  rw [mem_selSlice,incl_bcSlice]
  exact G.galBcH1_mem_sha i hx

/-- Base change on Selmer groups. -/
def selBc : G.SelSlice D →+ (G.bc i).SelSlice D :=
  ((G.bcSlice D i).comp (G.selSlice D).subtype).codRestrict ((G.bc i).selSlice D)
    fun x => G.maps_bcSlice D i x.property

lemma val_selBc (x : G.SelSlice D) : (G.selBc D i x).val = G.bcSlice D i x.val := rfl

lemma selObs_selBc (x : G.SelSlice D) :
    (G.bc i).selObsSlice D (G.selBc D i x) = G.shaBc i (G.selObsSlice D x) :=
  Subtype.ext (G.incl_bcSlice ..)

lemma selBc_id : G.selBc D (.id K) = .id _ :=
  DFunLike.ext _ _ fun x => Subtype.ext (G.bcSlice_id D x.val)

lemma selBc_comp [NumberField M] [Places M] (k : L →+* M) (x : G.SelSlice D) :
    G.selBc D (k.comp i) x = (G.bc i).selBc D k (G.selBc D i x) :=
  Subtype.ext (G.bcSlice_comp D i k x.val)

lemma selBc_natural (u : G ⟶ H) (x : G.SelSlice D) :
    H.selBc D i (u.onSel D x) = (u.bc i).onSel D (G.selBc D i x) :=
  Subtype.ext (G.bcSlice_natural D i u x.val)

lemma selBc_raise {D D' : Slice} (h : D ≤ D') (x : G.SelSlice D) :
    G.selBc D' i (G.selRaise h x) = (G.bc i).selRaise h (G.selBc D i x) :=
  Subtype.ext (G.bcSlice_raise i h x.val)

end

variable [NumberField K] [Places K] [NumberField L] [Places L] (i)
  [G.FiniteType] [G.IsSmooth] [G.GeomConnected]

lemma selBc_selKummer (n : ℕ) [NeZero n] (x : G.pts K) :
    G.selBc (.lev n) i (G.selKummer n x) =
      (G.bc i).selKummer n (G.map i (g := i) rfl x) := by
  let j := GalLift.lift i
  obtain ⟨z,hz⟩ := H1.mk_surjective (G.selKummer n x).val
  obtain ⟨t,ht,h⟩ := (G.selKummer_eq_mk_iff n x z).mp hz.symm
  symm
  apply Subtype.ext
  rw [val_selBc, G.bcSlice_apply _ j, ← hz,mapH1_mk,selKummer_eq_mk_iff]
  refine ⟨G.galLift j t,?_,?_⟩
  · rw [← G.galLift_galPoint j]
    exact ((map_nsmul (G.galLift j).hom n (show G.galPts.res j.restrict from t)).symm).trans
      (congrArg (G.galLift j) ht)
  · exact (congrArg (mapZ1 _ (G.galLift j)) h).trans (mapZ1_coboundary ..)

lemma selBc_kPri {p : Nat.Primes} {n : ℕ} [NeZero n] (h : Slice.lev n ≤ .pri p)
    (x : G.pts K) :
    G.selBc (.pri p) i (G.kPri h x) = (G.bc i).kPri h (G.map i (g := i) rfl x) := by
  rw [kPri_eq,kPri_eq,selBc_raise,selBc_selKummer]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
