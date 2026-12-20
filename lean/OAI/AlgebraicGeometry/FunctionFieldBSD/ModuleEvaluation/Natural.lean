module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ModuleEvaluation.Stalk
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push

/-!
# Assembling a module map from pointwise maps
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

namespace AlgebraicGeometry.Scheme.pt

structure IsAffineChart (x : X.pt R) (U : X.Opens) : Prop where
  imm : IsOpenImmersion x.hom
  opens : letI := imm
          x.hom.opensRange = U

lemma affineChart {U : X.Opens} (hu : IsAffineOpen U) :
    ∃ (R : Type) (_ : CommRing R) (x : X.pt R), x.IsAffineChart U :=
  ⟨_,_,⟨hu.fromSpec⟩, inferInstanceAs (IsOpenImmersion hu.fromSpec), hu.opensRange_fromSpec⟩

namespace IsAffineChart

variable {U : X.Opens} {x : X.pt R} {z : X.pt S}

lemma range (h : x.IsAffineChart U) : Set.range x.hom = (U : Set X) :=
  congrArg (fun V : X.Opens => (V : Set X)) h.opens

lemma lands (h : x.IsAffineChart U) : x.Lands U :=
  fun p _ => h.range.le ⟨p,rfl⟩

lemma lift (h : x.IsAffineChart U) (hz : z.Lands U) :
    ∃ φ, x.map φ = z := by
  have := h.imm
  have le : Set.range z.hom ⊆ Set.range x.hom := by
    rintro _ ⟨p,rfl⟩
    exact h.range.ge (hz.mem p)
  refine ⟨Sp.pre (IsOpenImmersion.lift _ _ le), pt.ext ?_⟩
  change Sp.map _ ≫ x.hom = _
  rw [Sp.map_pre, IsOpenImmersion.lift_fac]


lemma map_inj (h : x.IsAffineChart U) :
    Injective (x.map : (R →+* S) → _) := by
  have := h.imm
  intro a b e
  have : Sp.map a = Sp.map b := (cancel_mono x.hom).mp (congrArg pt.hom e)
  exact Function.LeftInverse.injective Sp.pre_map this

lemma over (h : x.IsAffineChart U) (f : Y ⟶ X)
    {y : Y.pt S} (hy : y.Lands (f ⁻¹ᵁ U)) :
    ∃ φ, x.map φ = f.pt y :=
  h.lift hy

lemma cart (h : x.IsAffineChart U) (f : Y ⟶ X)
    {y : Y.pt S} (hy : y.IsAffineChart (f ⁻¹ᵁ U)) {φ} (e : x.map φ = f.pt y) :
    IsPullback (Sp.map φ) y.hom x.hom f := by
  have := h.imm
  have := hy.imm
  exact IsOpenImmersion.isPullback _ _ _ _ (congrArg pt.hom e.symm) (by rw [h.opens,hy.opens])

lemma bij_sec (h : x.IsAffineChart U) {M : X.Mod} (hm : M.QC) :
    Bijective (M.secPt x h.lands) :=
  have := h.imm
  hm.bijective_secPt x h.lands h.opens

end IsAffineChart
end AlgebraicGeometry.Scheme.pt

namespace OAI.NumberTheory.Transcendence.ModSh

structure PtNat (f : Y ⟶ X) (M : X.Mod) (N : Y.Mod) where
  map {A B : Type} [CommRing A] [CommRing B] {x : X.pt A} {y : Y.pt B}
    (φ : A →+* B) (h : x.map φ = f.pt y) : M.pt x →ₛₗ[φ] N.pt y
  natural {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    {x : X.pt A} {y : Y.pt B} {x' : X.pt A'} {y' : Y.pt B'}
    {φ : A →+* B} {φ' : A' →+* B'} {a : A →+* A'} {b : B →+* B'}
    (h : x.map φ = f.pt y) (h' : x'.map φ' = f.pt y')
    (hx : x.map a = x') (hy : y.map b = y')
    (e : φ'.comp a = b.comp φ) (s : M.pt x) :
    map φ' h' (M.ptMap a hx s) = N.ptMap b hy (map φ h s)

namespace PtNat
variable {f : Y ⟶ X} {M : X.Mod} {N : Y.Mod} (P : PtNat f M N)
  (hm : M.QC) (hn : N.QC) {U : X.Opens} {V : Y.Opens}
  {x : X.pt R} {y : Y.pt S}

def stalk (z : Y) : M (f z) →ₛₗ[f.mapOs z] N z :=
  (hn.ptOsEquiv z).toLinearMap.comp
    ((P.map _ (Scheme.pt_ptOs f z).symm).comp (hm.ptOsEquiv (f z)).symm.toLinearMap)


lemma sections (le : V ≤ f ⁻¹ᵁ U) (hx : x.IsAffineChart U) (hy : y.IsAffineChart V)
    {φ} (e : x.map φ = f.pt y) (s : M.Sec U) :
    ∃ t : N.Sec V, P.map φ e (M.secPt x hx.lands s) = N.secPt y hy.lands t ∧
      ∀ z, ∀ hz : z ∈ V, P.stalk hm hn z (s (f z) ⟨le hz⟩) = t z ⟨hz⟩ := by
  obtain ⟨t,g⟩ := (hy.bij_sec hn).2 (P.map φ e (M.secPt x hx.lands s))
  refine ⟨t,g.symm,fun z hz => ?_⟩
  obtain ⟨a,ha⟩ := hx.lift (Scheme.ptOs_lands (show f z ∈ U from le hz))
  obtain ⟨b,hb⟩ := hy.lift (Scheme.ptOs_lands hz)
  have sq : (f.mapOs z).comp a = b.comp φ := by
    apply hx.map_inj
    rw [← x.map_map,← x.map_map,ha,e,← Scheme.pt.pt_map,hb,Scheme.pt_ptOs]
  have h := P.natural e (Scheme.pt_ptOs f z).symm ha hb sq (M.secPt x hx.lands s)
  rw [ptMap_secPt,← g,ptMap_secPt] at h
  have hzU : f z ∈ U := le hz
  change P.stalk hm hn z (s (f z) ⟨hzU⟩) = t z ⟨hz⟩
  rw [← hm.ptOsEquiv_secPt _ s,← hn.ptOsEquiv_secPt _ t]
  simp [stalk,h]

def assemble : Map f.map𝒪 M N where
  stalk := P.stalk hm hn
  good := by
    refine Sheets.map_pull_iff.mpr (fun z s hs => ?_)
    obtain ⟨U,hU,hu,g⟩ := exists_affine hs.eventually
    have reg : M.RegOn (U : Set X) s := fun _ hz => g hz
    obtain ⟨V,hV,hv,le⟩ := exists_isAffineOpen_mem_and_subset
      (show z ∈ f ⁻¹ᵁ U from hu)
    obtain ⟨R,_,x,hx⟩ := Scheme.pt.affineChart hU
    obtain ⟨S,_,y,hy⟩ := Scheme.pt.affineChart hV
    obtain ⟨φ,e⟩ := hx.over f (hy.lands.mono le)
    obtain ⟨t,-,eq⟩ := P.sections hm hn le hx hy e reg.sec
    exact (t.good.congr (fun z hz => (eq z hz.down).symm)).regOn hv

lemma assemble_sec (le : V ≤ f ⁻¹ᵁ U) (hx : x.IsAffineChart U) (hy : y.IsAffineChart V)
    {φ} (e : x.map φ = f.pt y) (s : M.Sec U) :
    P.map φ e (M.secPt x hx.lands s) =
      N.secPt y hy.lands ((P.assemble hm hn).appLE le s) := by
  obtain ⟨t,g,eq⟩ := P.sections hm hn le hx hy e s
  refine g.trans (congrArg _ ?_)
  ext z hz
  exact (eq z hz.down).symm

lemma isPush [IsAffineHom f]
    (h : ∀ {A B : Type} [CommRing A] [CommRing B] {x : X.pt A} {y : Y.pt B}
      {φ : A →+* B} (sq : IsPullback (Sp.map φ) y.hom x.hom f),
      Bijective (P.map φ (Scheme.pt.ext sq.w))) :
    (P.assemble hm hn).IsPush := by
  rw [Map.isPush_iff_app_affine]
  intro U hU
  obtain ⟨A,_,x,hx⟩ := Scheme.pt.affineChart hU
  obtain ⟨B,_,y,hy⟩ := Scheme.pt.affineChart (IsAffineHom.isAffine_preimage (f := f) U hU)
  obtain ⟨φ,e⟩ := hx.over f hy.lands
  have eq : N.secPt y hy.lands ∘ (P.assemble hm hn).app U =
      P.map φ e ∘ M.secPt x hx.lands :=
    funext fun s => (P.assemble_sec hm hn le_rfl hx hy e s).symm
  erw [← (hy.bij_sec hn).of_comp_iff', eq]
  exact (h (hx.cart f hy e)).comp (hx.bij_sec hm)

end PtNat
end OAI.NumberTheory.Transcendence.ModSh
