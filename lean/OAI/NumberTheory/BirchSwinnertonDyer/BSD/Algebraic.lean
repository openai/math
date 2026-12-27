module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.At
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup

/-!
# Algebraic centers for a Sha cocycle

Represent an n-torsion Sha class by an n-torsion cocycle. At each
finite place its localization is cohomologically trivial, hence
there is a local center. We may take the center algebraic: its
n-fold multiple is rational over the completion; change the center
by a rational-over-completion point to make the multiple algebraic.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common

open CategoryTheory

namespace Sch

open Limits AlgebraicGeometry

section

variable {K L : Type} [Field K] [Field L] [IsAlgClosed K]

lemma lqf_descend {S : Scheme.{0}} (f : S ⟶ Spec (.of K)) [Etale f]
    (x : Spec (.of L) ⟶ S) : ∃ y, y ≫ f = 𝟙 _ ∧ (x ≫ f) ≫ y = x := by
  have := Krull.lqf_unramified f
  have := IsLocallyArtinian.of_locallyQuasiFinite f
  let y := pointOfClosedPoint f (x (IsLocalRing.closedPoint L)) isClosed_singleton
  have h : y ≫ f = 𝟙 _ := pointOfClosedPoint_comp ..
  have := isClosedImmersion_of_comp_eq_id _ _ h
  obtain ⟨g,hg⟩ := lift_closed_scheme y x (by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint L)]
    exact ⟨IsLocalRing.closedPoint K, pointOfClosedPoint_apply ..⟩)
  exact ⟨y,h, by rw [← hg, Category.assoc g y f, h, Category.comp_id]⟩

lemma lqf_range {R : Type} [CommRing R] {X Y : Sch R} (u : X ⟶ Y)
    [Etale u.scheme.left] {f : R →+* K} {g : R →+* L}
    (i : K →+* L) (hi : i.comp f = g) (x : X.pt g)
    (hx : u.app g x ∈ Set.range (Y.map i hi)) : x ∈ Set.range (X.map i hi) := by
  obtain ⟨y, hy⟩ := hx
  have h : X.probe x ≫ u.scheme.left = spMap i ≫ Y.probe y := by
    rw [← probe_app, ← hy, probe_map]
  obtain ⟨z, h1, h2⟩ := lqf_descend (pullback.snd _ _) (pullback.lift _ _ h)
  have e : (z ≫ pullback.fst _ _) ≫ X.scheme.hom = spMap f := by
    rw [← Over.w u.scheme, Category.assoc, ← Category.assoc (pullback.fst _ _),
      pullback.condition, Category.assoc (pullback.snd _ _), ← Category.assoc, h1,
      Category.id_comp, probe_over]
  obtain ⟨w, hw⟩ := exists_probe_of_over _ e
  refine ⟨w, X.probe_injective ?_⟩
  rw [pullback.lift_snd] at h2
  rw [probe_map, hw, ← Category.assoc, h2, pullback.lift_fst]

end

open scoped Analytic

lemma approx {K F : Type} [Field K] [NontriviallyNormedField F] [CompleteSpace F]
    [Algebra K F] (hd : DenseRange (algebraMap K F))
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (X : Sch K) [Smooth X.scheme.hom]
    {U : Set (X.pts F)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ x ∈ U, X.extend F (AlgebraicClosure F) x ∈ Set.range (X.mapPts i) := by
  obtain ⟨x0,hx⟩ := hu
  obtain ⟨c,n,v,hc,het⟩ := X.exists_etale_chart x0
  let u := c.toAffine v
  let f := algebraMap K F
  let a := AffineSpace.homeo (Fin n) f
  have hU := a.isOpenMap _ ((u.isLocalHomeomorph_app f).isOpenMap _
    (ho.preimage (c.isOpenEmbedding f).continuous))
  have hden : DenseRange (fun z : Fin n → K => f ∘ z) :=
    DenseRange.piMap (f := fun _ : Fin n => (⇑f)) (fun _ => hd)
  obtain ⟨_, ⟨_, ⟨t,ht,rfl⟩,rfl⟩, b, hb⟩ := hden.inter_open_nonempty _ hU
    ⟨_,_,⟨_,(c.app_liftPt hc).symm ▸ hx,rfl⟩,rfl⟩
  let Y := affineSpace K (Fin n)
  have hb' : u.onPts F t = Y.extend K F b := hb.symm
  let C := spec c.a
  have ht' : u.onPts (AlgebraicClosure F) (C.extend _ _ t) ∈ Set.range (Y.mapPts i) := by
    refine ⟨Y.extend _ _ b, ?_⟩
    rw [mapPts_extend, u.onPts_mapPts, hb', mapPts_extend]
  obtain ⟨w,hw⟩ := lqf_range u _ _ _ ht'
  change C.mapPts i w = _ at hw
  refine ⟨c.hom.onPts F t, ht, c.hom.onPts _ w, ?_⟩
  rw [← c.hom.onPts_mapPts, hw, c.hom.onPts_mapPts]

end Sch

namespace GS

open scoped Analytic

variable {K : Type} [Field K] [CharZero K]
    (G : GS K) [G.IsSmooth]

section

variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [Algebra K F]

lemma approx_mod_n (hd : DenseRange (algebraMap K F))
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) {n : ℕ} (hn : n ≠ 0)
    (x : G.pts F) :
    ∃ y : G.pts F, G.extend F (AlgebraicClosure F) (x + n • y) ∈ Set.range (G.mapPts i) := by
  let u := (n • 𝟙 G).space
  have : AlgebraicGeometry.Etale u.scheme.left :=
    G.nsmul_etale n (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
  have ho : IsOpen (Set.range (fun y => x + n • y)) :=
    (isOpenMap_add_left x |>.comp (u.isLocalHomeomorph_app _).isOpenMap).isOpen_range
  obtain ⟨_,⟨y,rfl⟩,z,hz⟩ := Sch.approx hd i G.space ho (Set.range_nonempty _)
  exact ⟨y,z,hz⟩

variable [CharZero F]

lemma adjust (hd : DenseRange (algebraMap K F))
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) {n : ℕ} (hn : n ≠ 0)
    (x : (G.bc (algebraMap K F)).galPts)
    (hx : ∀ σ, (G.bc (algebraMap K F)).galPts.ρ σ (n • x) = n • x) :
    ∃ y z, G.galPtsRes i y = x + (G.bc (algebraMap K F)).galPoint z := by
  let H := G.bc (algebraMap K F)
  obtain ⟨a, ha⟩ := H.galPoint_surj _ hx
  obtain ⟨z,b,hz⟩ := G.approx_mod_n hd i hn a
  change _ = H.galPoint (a + n • (z : H.pts F)) at hz
  rw [map_add, ha, map_nsmul, ← smul_add] at hz
  let u := (n • 𝟙 G).space
  have : AlgebraicGeometry.Etale u.scheme.left :=
    G.nsmul_etale n (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
  let w : G.pts (AlgebraicClosure F) := x + H.galPoint z
  obtain ⟨y,hy⟩ := Sch.lqf_range u i.toRingHom (RingHom.ext i.commutes) w ⟨b,hz⟩
  exact ⟨y,z,hy⟩

lemma local_center (hd : DenseRange (algebraMap K F))
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) {n : ℕ} (hn : n ≠ 0)
    (c : G.galPts.Z1) (hc : n • c = 0)
    (hz : G.galResH1 i (CRep.H1.mk c) = 0) :
    ∃ y, ∀ σ, G.galPts.ρ (GalAbs.restrict i σ) y + c (GalAbs.restrict i σ) = y := by
  rw [galResH1_mk, CRep.H1.mk_eq_zero_iff] at hz
  obtain ⟨x,hx⟩ := hz
  have hx' := congrArg (n • ·) hx
  beta_reduce at hx'
  rw [← map_nsmul, ← map_nsmul, hc, map_zero] at hx'
  let H := G.bc (algebraMap K F)
  have he (σ : GalAbs F) : H.galPts.ρ σ (n • x) = n • x :=
    sub_eq_zero.mp (congrArg (fun c => c σ) hx')
  obtain ⟨y,z,hy⟩ := G.adjust hd i hn x he
  refine ⟨-y, fun σ => ?_⟩
  have hz := congrArg (fun c => c σ) hx
  change H.galPts.ρ σ x - x = G.galPtsRes i (c (GalAbs.restrict i σ)) at hz
  let M := G.galPts.res (GalAbs.restrict i)
  change M.ρ σ (-y) + (c (GalAbs.restrict i σ) : M) = -y
  apply G.galPtsRes_injective i
  rw [map_add, (G.galPtsRes i).comm, map_neg, hy, ← hz,
    map_neg, map_add, H.ρ_galPoint]
  abel

end

lemma torsion_cocycle [G.FiniteType] [G.GeomConnected] {n : ℕ} (hn : n ≠ 0)
    (c : G.galPts.H1) (hc : n • c = 0) :
    ∃ z, CRep.H1.mk z = c ∧ n • z = 0 := by
  have : NeZero (n : AlgebraicClosure K) := ⟨Nat.cast_ne_zero.mpr hn⟩
  obtain ⟨w, rfl⟩ := CRep.H1.mk_surjective c
  rw [← map_nsmul, CRep.H1.mk_eq_zero_iff] at hc
  obtain ⟨x,hx⟩ := hc
  have surj : Function.Surjective (fun y : G.galPts => n • y) :=
    G.surjective_nsmul (algebraMap K (AlgebraicClosure K)) n
  obtain ⟨y,rfl⟩ := surj x
  exact ⟨w - G.galPts.coboundary y, by simp, by rw [smul_sub, ← map_nsmul, hx, sub_self]⟩

end GS

/-- Algebraic centers. -/
public theorem GS.centered_cocycle {K : Type} [Field K] [NumberField K] [Places K]
    (G : GS K) [G.IsSmooth] [G.FiniteType] [G.GeomConnected]
    {n : ℕ} (hn : n ≠ 0) (c : G.Sha) (hc : n • c = 0) :
    ∃ z : G.galPts.Z1, CRep.H1.mk z = c.val ∧ n • z = 0 ∧
      ∀ v : FPlace K, ∃ y, ∀ σ ∈ v.decomp, G.galPts.ρ σ y + z σ = y := by
  obtain ⟨z,hz,hnz⟩ := G.torsion_cocycle hn c.val (congrArg Subtype.val hc)
  refine ⟨z,hz,hnz, fun v => ?_⟩
  obtain ⟨y,hy⟩ := G.local_center v.dense v.prolong hn z hnz
    (by rw [hz]; exact G.galLocH1_sha (.finite v) c)
  exact ⟨y, by rintro _ ⟨τ,rfl⟩; exact hy τ⟩

end BSD.Common

@[expose] public noncomputable section

namespace BSD.FullSha.Seed

open P2

structure Net (X : Surface) (n : ℕ) where
  c : Gal X.K → X.Pt
  mul (σ τ) : c (σ * τ) = X.act σ (c τ) + c σ
  tors (σ) : n • c σ = 0
  cont : IsLocallyConstant c
  center (q : Nat.Primes) (u : Above q) :
    ∃ y, ∀ σ : Gal X.K, σ.val ∈ u.decomp → X.act σ y + c σ = y
  order (a : ℤ) (y : X.Pt) : (∀ σ, X.act σ y - y = a • c σ) → n ∣ a.natAbs

variable {X : Surface}

open BSD.Common

abbrev Std (X : Surface) := GChart.standard X.K.toIntermediateField

def pushPt (X : Surface) : X.Pt →+ X.A.galPts := X.A.mapPts (Std X).toAlgHom

lemma pushPt_act (σ : Gal X.K) (x : X.Pt) :
    pushPt X (X.act σ x) = X.A.galPts.ρ ((Std X).gal σ) (pushPt X x) := by
  apply X.A.galPtsEquiv.injective
  rw [GS.galPtsEquiv_ρ, GS.smul_pts]
  let τ := X.K.toIntermediateField.fixingSubgroupEquiv σ
  change X.A.mapPts _ (X.A.mapPts τ.toAlgHom x) =
    X.A.mapPts _ (X.A.mapPts _ x)
  rw [GS.mapPts_mapPts, GS.mapPts_mapPts]
  congr 2
  exact AlgHom.ext (fun x => ((Std X).gal_apply σ x).symm)

lemma pushPt_bijective (X : Surface) : Function.Bijective (pushPt X) := by
  change Function.Bijective (X.A.mapPts (Std X).toAlgHom)
  refine ⟨X.A.mapPts_injective _, fun x => ⟨X.A.mapPts (Std X).symm.toAlgHom x, ?_⟩⟩
  rw [GS.mapPts_mapPts, show (Std X).toAlgHom.comp (Std X).symm.toAlgHom = AlgHom.id _ _ from
    AlgHom.ext fun y => (Std X).apply_symm_apply y, GS.mapPts_id]

lemma exists_net (X : Surface) {n : ℕ} (hn : n ≠ 0)
    (h : ∃ x : X.A.Sha, addOrderOf x = n) : Nonempty (Net X n) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz,ht,hc⟩ := X.A.centered_cocycle hn x (by rw [← hx, addOrderOf_nsmul_eq_zero])
  choose c he using (fun σ : Gal X.K =>
    (pushPt_bijective X).2 (z ((Std X).gal σ)))
  have inj := (pushPt_bijective X).1
  have hm (σ τ) : c (σ * τ) = X.act σ (c τ) + c σ := by
    apply inj
    rw [map_add, pushPt_act, he, he, he, map_mul, z.mul, add_comm]
  refine ⟨⟨c, hm, fun σ => ?_, ?_, fun q u => ?_, fun a y hy => ?_⟩⟩
  · apply inj
    rw [map_nsmul, he, ← CRep.Z1.nsmul_apply, ht, CRep.Z1.zero_apply, map_zero]
  · intro s
    have : c ⁻¹' s =
        (fun σ => z ((Std X).gal σ)) ⁻¹' (pushPt X '' s) := by
      ext σ
      rw [Set.mem_preimage, Set.mem_preimage, ← he, inj.mem_set_image]
    rw [this]
    exact (isOpen_discrete _).preimage (z.continuous.comp (Std X).continuous_gal)
  · let w := u.place X.K.toIntermediateField
    obtain ⟨v,hv⟩ := (Std X).exists_frames w (u.place_p _)
    obtain ⟨y,hy⟩ := hc w
    obtain ⟨b,rfl⟩ := (pushPt_bijective X).2 y
    obtain ⟨g,hg,eg⟩ := v.exists_smul_of_place X.K.toIntermediateField u hv.place
    let τ : Gal X.K := ⟨g,hg⟩
    refine ⟨X.act τ b + c τ, fun σ hs => ?_⟩
    have hd : (τ⁻¹ * σ * τ).val ∈ v.decomp :=
      v.mem_decomp_smul.mp (eg.symm ▸ hs)
    have hb : X.act (τ⁻¹ * σ * τ) b + c (τ⁻¹ * σ * τ) = b := by
      apply inj
      rw [map_add, pushPt_act, he, hy _ ((hv.decomp _).mp hd)]
    rw [map_add, add_assoc, ← hm, ← X.act_mul, show σ * τ = τ * (τ⁻¹ * σ * τ) by group,
      X.act_mul, hm τ, ← add_assoc, ← map_add, hb]
  · suffices (n : ℤ) ∣ a from by simpa using Int.natAbs_dvd_natAbs.mpr this
    rw [← hx, addOrderOf_dvd_iff_zsmul_eq_zero]
    apply Subtype.ext
    change a • x.val = 0
    rw [← hz, ← map_zsmul, CRep.H1.mk_eq_zero_iff]
    refine ⟨pushPt X y, CRep.Z1.ext (fun g => ?_)⟩
    obtain ⟨σ,rfl⟩ := (Std X).gal.surjective g
    rw [CRep.coboundary_apply, ← pushPt_act, ← map_sub, hy, map_zsmul, he,
      CRep.Z1.zsmul_apply]

namespace Net

variable {n : ℕ} (d : Net X n)

lemma one : d.c 1 = 0 := by simpa using d.mul 1 1

def shift (a : ℤ) (σ : Gal X.K) (x : X.Pt) := X.act σ x + a • d.c σ

lemma shift_mul (a σ τ x) : d.shift a (σ * τ) x = d.shift a σ (d.shift a τ x) := by
  rw [shift, shift, shift, X.act_mul, d.mul, smul_add, map_add, map_zsmul, add_assoc]

lemma shift_one (a x) : d.shift a 1 x = x := by simp [shift, d.one]

lemma equiv_center (q : Nat.Primes) :
    ∃ f : Above q → X.Pt, ∀ (σ : Gal X.K) u, f (σ.val • u) = X.act σ (f u) + d.c σ := by
  obtain ⟨f,_,hf⟩ := equivariant_choice (d.shift 1) (d.shift_mul 1)
    (fun (_ : Above q) _ => True) (by simp) (fun u => by
      obtain ⟨y,hy⟩ := d.center q u
      exact ⟨y,trivial,fun g h => by simpa [shift] using hy g h⟩)
  exact ⟨f, fun σ u => by simpa [shift] using! hf σ u⟩

lemma inertia {q : Nat.Primes} (g : X.Good q) (hn : ¬ q.val ∣ n)
    (u : Above q) (σ : Gal X.K) (hs : σ.val ∈ u.inertia) : d.c σ = 0 := by
  obtain ⟨y,hy⟩ := d.center q u
  have h := hy σ hs.1
  have he : X.act σ y = y := by
    apply g.inertia_fix hs hn
    simpa [map_nsmul, smul_add, d.tors] using congrArg (n • ·) h
  simpa [he] using h

/-- Sum a full finite orbit. Its cardinal clears the obstruction. -/
lemma clears (a : ℤ) (U : Set X.Pt) (hu : U.Finite)
    (h : ∀ σ, ∀ x ∈ U, d.shift a σ x ∈ U) :
    n ∣ U.ncard * a.natAbs := by
  let T := hu.toFinset
  have he (σ) : X.act σ (- ∑ x ∈ T, x) - (- ∑ x ∈ T, x)
      = ((T.card : ℤ)*a) • d.c σ := by
    have ht (τ) : ∀ x ∈ T, d.shift a τ x ∈ T := by simpa [T] using h τ
    have hh : ∑ x ∈ T, d.shift a σ x = ∑ x ∈ T, x :=
      Finset.sum_nbij' _ _ (ht σ) (ht σ⁻¹)
        (fun x _ => by rw [← shift_mul, inv_mul_cancel, shift_one])
        (fun x _ => by rw [← shift_mul, mul_inv_cancel, shift_one])
        (fun _ _ => rfl)
    simp only [shift, Finset.sum_add_distrib, Finset.sum_const] at hh
    rw [map_neg, map_sum, ← hh, mul_smul, natCast_zsmul]
    abel
  simpa [T, Int.natAbs_mul, Set.ncard_eq_toFinset_card U hu] using d.order _ _ he

lemma period (E : Level) (a : ℤ) (ha : a ≠ 0) (T : Set X.Pt)
    (ht : T.Finite) (hne : T.Nonempty)
    (h : ∀ σ : Gal X.K, σ.val ∈ Gal E →
      ∀ x ∈ T, X.act σ x + a • d.c σ ∈ T) :
    n ≤ E.degree * T.ncard * a.natAbs := by
  let U := {y | ∃ σ, ∃ x ∈ T, d.shift a σ x = y}
  have hu (τ) : ∀ y ∈ U, d.shift a τ y ∈ U := by
    rintro _ ⟨σ,x,hx,rfl⟩
    exact ⟨τ*σ,x,hx,d.shift_mul ..⟩
  let f := fun σ : Gal X.K => E.res σ.val
  let s := Function.invFun f
  let V := Set.univ (α := E.G) ×ˢ T
  have hV : V.Finite := (Set.finite_univ).prod ht
  have sub : U ⊆ (fun p => d.shift a (s p.1) p.2) '' V := by
    rintro _ ⟨σ,x,hx,rfl⟩
    have hm : ((s (f σ))⁻¹ * σ).val ∈ Gal E := by
      rw [mem_gal_iff, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      change (f (Function.invFun f (f σ)))⁻¹ * f σ = _
      rw [Function.invFun_eq (show ∃ y, f y = f σ from ⟨σ,rfl⟩), inv_mul_cancel]
    exact ⟨(f σ,d.shift a ((s (f σ))⁻¹ * σ) x), ⟨trivial,h _ hm _ hx⟩, by
      dsimp only; rw [← shift_mul, mul_inv_cancel_left]⟩
  have hfin := (hV.image _).subset sub
  have hle := (Set.ncard_le_ncard sub (hV.image _)).trans (Set.ncard_image_le hV)
  unfold V at hle
  rw [Set.ncard_prod, Set.ncard_univ, E.card_G] at hle
  obtain ⟨x,hx⟩ := hne
  have hp := (Set.ncard_pos hfin).mpr ⟨_, 1,x,hx,rfl⟩
  exact (Nat.le_of_dvd (by positivity) (d.clears a U hfin hu)).trans
    (Nat.mul_le_mul_right _ hle)

end Net
end BSD.FullSha.Seed

end
end OAI.NumberTheory.BirchSwinnertonDyer
