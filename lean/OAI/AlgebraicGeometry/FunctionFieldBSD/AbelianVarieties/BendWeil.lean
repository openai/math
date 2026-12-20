module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Pic
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.SkeinFrame
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Perfect
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.CartierCoord

/-!
# The Weil pairing in biextension coordinates

A bend for adjoint multiplications, evaluated at a pair
of torsion points, gives (up to sign) the Weil pairing:
pulling back a row along multiplication, the bend
constructs a lift to the extension whose frame
transforms by the descent character.
-/

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.SBend

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods Depot

variable {k : Type} [CommRing k] {D A K : AGp (Sp k)}
  {B : Biext D A} {n : ℕ}
  (σ : SBend B B (n • 𝟙 D) (n • 𝟙 A))

lemma unit_char [IsAffine K.alg.X] (c : K ⟶ GmGroup k) :
    ∃ u : Γ(K.alg.X, ⊤)ˣ, IsChar K u ∧
      ∀ {R : Type} [CommRing R] {s : (Sp k).pt R} (x : K.pt s),
        x.val.evalΓ u = (Ink.toric s (c.pt s x)).val := by
  obtain ⟨z,hz⟩ := (Covector.eval_bijective (X := K.alg.X)).surjective (RingHom.id _)
  let y : K.pt (K.alg.π.pt z) := ⟨z,rfl⟩
  let u := Ink.un (Ink.toric _ (c.pt _ y))
  have e {R : Type} [CommRing R] {s : (Sp k).pt R} (x : K.pt s) :
      x.val.evalΓ u = (Ink.toric s (c.pt s x)).val := by
    let φ := x.val.evalΓ
    have hz' : z.map φ = x.val := by
      apply Covector.eval_bijective.injective
      ext a; rw [Scheme.pt.evalΓ_map,hz]; rfl
    have h : (K.alg.π.pt z).map φ = s := by
      rw [← z.pt_map,hz',x.property]
    have eq : K.map φ h y = x := pt.ext hz'
    conv => rhs; rw [← eq, c.naturality, Ink.toric_map]
    rfl
  exact ⟨u, ⟨by intros; rw [e]; simp, by intros; rw [e,e,e]; simp⟩, e⟩

variable [IsLocallyNoetherian (Sp k)]

public lemma lift {y : D.ratPt} (hy : n • y = 0) (E : Skein B y) :
    ∃ l : A ⟶ E.G, l ≫ E.p = n • 𝟙 A ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x : A.pt s),
        E.ink (l.pt s x) = -σ.val (D.ratMap s y) x := by
  obtain ⟨F⟩ := skein_exists B 0
  obtain ⟨t,ht⟩ := F.exists_split rfl
  obtain ⟨b,hb⟩ := E.exists_back F σ hy
  refine ⟨t ≫ b, by rw [Category.assoc,hb.comm,← Category.assoc,ht.comm,Category.id_comp], ?_⟩
  intro R _ _ s x
  have e : F.p.pt s (t.pt s x) = x := congr_pt ht.comm x
  rw [comp_pt, AddMonoidHom.comp_apply, hb.ink, ht.ink, zero_sub, e]

open FrameEval

lemma pull_coeff {R : Type} [CommRing R] [IsLocalRing R]
    {X : Scheme} (x : X.pt R) (t : X.Rawˣ) :
    coeff (x.hom.rawUnitMap t) = shade x t := by
  rw [coeff, ← shade_pt, x.pt_hom_id]

variable [RigidTheory] {i : K ⟶ A}

lemma desc (a : A.AbVar) (hi : IsKernel i (n • 𝟙 A)) (y : D.ratPt) (hy : n • y = 0) :
    ∃ u : Γ(K.alg.X, ⊤)ˣ,
      DescChar i (n • 𝟙 A) (B.pic.swap.row (Sec.ofRat y)) u ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x : K.pt s),
        (-σ.val (D.ratMap s y) (i.pt s x)).val = x.val.evalΓ u := by
  obtain ⟨E⟩ := skein_exists B y
  obtain ⟨l,el,il⟩ := σ.lift hy E
  let t := l.alg.hom.rawUnitMap E.frame
  have ht : A.alg.X.principalLine t = (n • 𝟙 A).alg.hom.lineMap (cut B.L y) := by
    rw [← el, comp_alg, SFT.comp_hom, Scheme.Hom.comp_lineMap]
    exact (E.reg.pull l.alg.hom).eq_principalLine.symm
  obtain ⟨u,hu⟩ := DescChar.exists_translates a hi.comp ht
  refine ⟨u, ⟨_,t,?_,ht,hu⟩, ?_⟩
  · rw [Bi.row, Bi.eval_swap, ← B.pic_cut y _ _ (by rw [Sec.res_hom, Sec.ofRat_hom]),
      Sec.identity_hom, Scheme.Hom.id_picMap]; rfl
  intro R _ _ s x
  have e := hu 0 (Sec.ofPt x)
  rw [zero_add, div_eq_iff_eq_mul,
    ← (map_zero (Sec.ofPt (E := A) (q := s)))] at e
  have xi : (Sec.map i (Sec.ofPt x)).hom = (i.pt s x).val.hom :=
    congrArg Scheme.pt.hom (alg_val ..)
  rw [xi] at e
  have eq := congrArg coeff e
  change coeff ((i.pt s x).val.hom.rawUnitMap (l.alg.hom.rawUnitMap E.frame)) =
    coeff (x.val.hom.rawUnitMap _ * (0 : A.pt s).val.hom.rawUnitMap (l.alg.hom.rawUnitMap E.frame))
      at eq
  rw [coeff_mul, pull_coeff, pull_coeff, pull_coeff, ← shade_pt, ← shade_pt,
    alg_val, alg_val, E.shade_frame, E.shade_frame, map_zero, E.ink_zero, add_zero,
    il, shade, x.val.evalU_rawΓ] at eq
  exact congrArg Ink.val eq

public lemma weil [DualTheory] (h : DualPair A D B.pic.swap) (hn : n ≠ 0)
    (hi : IsKernel i (n • 𝟙 A)) (c : K ⟶ GmGroup k) :
    ∃! y : D.ratPt, n • y = 0 ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x : K.pt s),
        -σ.val (D.ratMap s y) (i.pt s x) = Ink.toric s (c.pt s x) := by
  let := DualExistence.of_full
  have : IsFinite K.alg.π :=
    MorphismProperty.of_isPullback hi.pb (DualTheory.mul h.left n hn).finite
  have := isAffine_of_isAffineHom K.alg.π
  obtain ⟨u,hu,eu⟩ := unit_char c
  obtain ⟨s, ⟨hs,d⟩, uniq⟩ := h.weil hn hi u hu
  obtain ⟨y,rfl⟩ := Sec.ofRat.surjective s
  have hy : n • y = 0 := Sec.ofRat.injective (by rw [map_zero,map_nsmul,hs])
  refine ⟨y, ⟨hy, ?_⟩, ?_⟩
  · obtain ⟨v,dv,ev⟩ := σ.desc h.left hi y hy
    obtain rfl := d.unique h.left hi.comp dv
    exact fun x => Ink.val_injective ((ev x).trans (eu x))
  · rintro z ⟨hz,ez⟩
    obtain ⟨v,dv,ev⟩ := σ.desc h.left hi z hz
    have e : v = u := by
      apply Units.ext
      apply Scheme.ext_evalΓ_local
      intro R _ _ t
      let x : K.pt (K.alg.π.pt t) := ⟨t,rfl⟩
      change x.val.evalΓ _ = x.val.evalΓ _
      rw [← ev, ez, eu]
    exact Sec.ofRat.injective (uniq _ ⟨by rw [← map_nsmul,hz,map_zero],e ▸ dv⟩)

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.SBend
