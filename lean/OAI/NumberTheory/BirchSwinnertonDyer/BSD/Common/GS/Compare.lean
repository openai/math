module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelBc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.Sel

/-!
# Comparing coefficient slices to the Sel spec

Wrappers for `Sel.Match.equiv`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open CategoryTheory Function CRep BSDSpec.Abelian

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L]
    (G : GS K) (D : Slice) (C : Completions K)

abbrev SelSpec := Sel G.spec C (D.cut G.spec.geom)

section
variable [G.LocallyFiniteType]

omit [NumberField K] [Places K] in
lemma match_slice : Sel.Match (D.cut G.spec.geom) (D.incl G.galPts) where
  injective _ _ h := Subtype.ext h
  mem_iff x := ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨⟨y,hy⟩,rfl⟩; exact hy⟩

def specSel : G.SelSpec D C ≃+ G.SelSlice D :=
  (G.match_slice D).equiv C

abbrev specSelLev (n : ℕ) :
    Sel G.spec C (G.spec.ntors n) ≃+ G.SelLev n := G.specSel (.lev n) C

abbrev specSelPri (p : Nat.Primes) :
    Sel G.spec C (G.spec.primary p) ≃+ G.SelPri p := G.specSel (.pri p) C

variable {C} {C' : Completions K}

lemma specSel_eq_mk_iff (x : G.SelSpec D C) (z : (D.rep G.galPts).Z1) :
    (G.specSel D C x).val = H1.mk z ↔
      ∃ hz hm, x = Sel.cl _ (fun σ => G.galPtsEquiv (z σ)) hz hm :=
  (G.match_slice D).equiv_eq_iff C x z

lemma maps_slice_iff {H : GS L} [H.LocallyFiniteType] {C' : Completions L}
    (i : K →+* L) (f : G.bc i ⟶ H) (u : G.SelSpec D C → H.SelSpec D C') :
    Sel.Maps i f.spec u ↔
      ∀ x, H.specSel D C' (u x) = f.onSel D (G.selBc D i (G.specSel D C x)) := by
  let j := GalLift.lift i
  refine ((G.match_slice D).maps_iff_at (H.match_slice D) i f j
    (G.liftSlice D j ≫ D.repMap f.onGalPts) rfl u).trans ?_
  refine forall_congr' fun x => ?_
  rw [Subtype.ext_iff,val_onSel,val_selBc,G.bcSlice_apply D j,mapH1_eq,
    Hom.H1_comp,mapH1_eq]
  rfl

lemma mapsBase_slice_iff {H : GS K} [H.LocallyFiniteType]
    (f : G ⟶ H) (u : G.SelSpec D C → H.SelSpec D C') :
    Sel.MapsBase f.spec u ↔
      ∀ x, H.specSel D C' (u x) = f.onSel D (G.specSel D C x) := by
  refine (G.maps_slice_iff D (.id K) f u).trans ?_
  rw [G.selBc_id]
  rfl

lemma mapsBase_obs_iff (u : G.SelSpec D C → Sel G.spec C' ⊤) :
    Sel.MapsBase (𝟙 G.spec) u ↔
      ∀ x, Sel.toSha G C' (u x) = G.selObsSlice D (G.specSel D C x) := by
  refine ((G.match_slice D).mapsBase_iff (Sel.topMatch G) (𝟙 G) (D.incl _)
    (by rw [onGalPts_id]) u).trans ?_
  refine forall_congr' fun _ => ?_
  symm
  exact Subtype.ext_iff

lemma mapsBase_raise_iff {D' : Slice} (h : D ≤ D') (u : G.SelSpec D C → G.SelSpec D' C') :
    Sel.MapsBase (𝟙 G.spec) u ↔
      ∀ x, G.specSel D' C' (u x) = G.selRaise h (G.specSel D C x) := by
  refine ((G.match_slice D).mapsBase_iff (G.match_slice D') (𝟙 G) (Slice.raise _ h)
    (by rw [onGalPts_id]; rfl) u).trans ?_
  refine forall_congr' fun _ => ?_
  symm
  exact Subtype.ext_iff

end

variable [G.FiniteType] [G.IsSmooth] [G.GeomConnected] {C}
  (n : ℕ) [NeZero n]

lemma specSel_raised_kummer_iff (h : Slice.lev n ≤ D) (x : G.pts K) (c : G.SelSpec D C) :
    (∃ t : G.spec.geom, n • t = G.galPtsEquiv (G.galPoint x) ∧
      ∃ hz hm, c = Sel.cl _ (fun σ => G.spec.act σ t - t) hz hm) ↔
      G.specSel D C c = G.selRaise h (G.selKummer n x) := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (G.selKummer n x).val
  obtain ⟨t,ht,ht'⟩ := (G.selKummer_eq_mk_iff n x z).mp hz.symm
  let u : G.spec.geom := G.galPtsEquiv t
  have hu : n • u = G.galPtsEquiv (G.galPoint x) :=
    (map_nsmul _ _ _).symm.trans (congrArg G.galPtsEquiv ht)
  let w := (Slice.raise _ h).Z1 z
  have hw : (fun σ => G.galPtsEquiv (w σ)) = (fun σ => G.spec.act σ u - u) :=
    funext fun σ => congrArg G.galPtsEquiv (DFunLike.congr_fun ht' σ)
  obtain ⟨c',e⟩ := (G.specSel D C).surjective (G.selRaise h (G.selKummer n x))
  rw [← e,(G.specSel D C).injective.eq_iff]
  rw [Subtype.ext_iff,val_selRaise, ← hz, Hom.H1_mk] at e
  obtain ⟨_,_,rfl⟩ := ((G.match_slice D).equiv_eq_iff_of_eq C c' w _ hw).mp e
  refine ⟨?_,fun he => ⟨u,hu,_,_,he⟩⟩
  rintro ⟨v,hv,_,_,rfl⟩
  rw [Sel.cl_eq_iff]
  refine ⟨v-u,h _ ?_,fun σ => ?_⟩
  · change n • (v-u) = 0
    rw [smul_sub,hu,hv,sub_self]
  rw [map_sub,sub_sub_sub_comm]

lemma specSel_kummer_iff (x : G.pts K) (c : Sel G.spec C (G.spec.ntors n)) :
    (∃ t : G.spec.geom, n • t = G.galPtsEquiv (G.galPoint x) ∧
      ∃ hz hm, c = Sel.cl _ (fun σ => G.spec.act σ t - t) hz hm) ↔
      G.specSelLev C n c = G.selKummer n x := by
  refine (G.specSel_raised_kummer_iff (.lev n) n le_rfl x c).trans ?_
  have (y : G.SelLev n) : G.selRaise le_rfl y = y :=
    Subtype.ext (congr($(Hom.H1_id (M := (Slice.lev n).rep G.galPts)) y.val))
  rw [this]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
