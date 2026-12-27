module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol.Polar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol

open BSD.Common CategoryTheory Sch

variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem bc_injective (A : AV K) (f : K →+* F) :
    Function.Injective (A.space.bcCls f) := by
  rw [injective_iff_map_eq_zero]
  intro l hl
  let Y := trivial K
  let p := (prodFst A.space Y).pullCls l
  have n : Normalized A.originConst p := by
    rw [Normalized, pullCls_pullCls]
    exact GS.zero_pullCls_local (G := A.toGS)
  obtain ⟨I, h⟩ := A.seeSaw.closed n (show Y.pt (.id K) from ())
  simp only [p, sliceCls_fst] at h
  exact (id_bcCls _).symm.trans ((h (.id K)).mpr (fun _ hr =>
    (map_eq_zero f).mp ((h f).mp hl hr)))

open scoped TensorProduct in
theorem fpqc [Algebra K F] : FpqcEpi (spec (algebraMap K F)).toTrivial := by
  intro R _ f y
  algebraize [f]
  exact ⟨R ⊗[K] F, _, algebraMap R _, by
    rw [RingHom.faithfullyFlat_algebraMap_iff]; infer_instance,
    ⟨Algebra.TensorProduct.includeRight.toRingHom,
      Algebra.TensorProduct.includeRight.comp_algebraMap.trans
        (IsScalarTower.algebraMap_eq ..)⟩, rfl⟩

variable [Algebra K F] {A B : AV K}

theorem descend {Y : Sch K} (hy : FpqcEpi Y.toTrivial)
    {l : (B.space.prod Y).Pics} (hn : Normalized B.originConst l)
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] {a : K →+* R}
      (y z : Y.pt a), B.space.sliceCls y l = B.space.sliceCls z l)
    {a : K →+* R} (y : Y.pt a) :
    ∃ m : B.space.Pics, B.space.bcCls a m = B.space.sliceCls y l := by
  obtain ⟨q, _, hq⟩ := hn.descend (fun {S} _ {_} => B.seeSaw.scalars.bc _) hy (by
    intro S _ f y z _
    obtain ⟨I, hI⟩ := B.seeSaw.closed_eq_pull hn hn (prodFst Y Y) (prodSnd Y Y)
      (f := f) (y, z)
    dsimp only at hI
    have hi := hI (.id S)
    erw [(Y.prod Y).map_id] at hi
    refine hi.mpr (fun x hx => eq_zero_of_localization x fun J _ =>
      (hI (algebraMap S (Localization.AtPrime J))).mp (h _ _) hx))
  let u := prodLift (𝟙 B.space) B.space.toTrivial
  refine ⟨u.pullCls q, ?_⟩
  rw [← sliceCls_fst _ y, pullCls_pullCls]
  exact congrArg _ hq

variable (p : SymPol A) (e : B.toGS.HomOver A.toGS F)

def family : B.space.prod (spec (algebraMap K F)) ⟶ A.space where
  app _ x := (e.bcMap x.2.val x.2.property).onBase x.1
  naturality i h x := by
    have := (e.bcMap x.2.val x.2.property).bcMap_naturality i h x.1
    rw [GS.NatHom.bcMap_bcMap] at this
    exact this

theorem normalized : Normalized B.originConst ((family e).pullCls p.L.cl) := by
  rw [Normalized, pullCls_pullCls]
  have z : B.originConst.left _ ≫ family e =
      (0 : A.toGS.Var (spec (algebraMap K F))).mor := by
    ext R _ f x
    exact map_zero (e.bcMap x.val x.property).onBase
  rw [z]
  exact GS.zero_pullCls_local (G := A.toGS)

theorem slice {a : K →+* R} (x : (spec (algebraMap K F)).pt a) :
    B.space.sliceCls x ((family e).pullCls p.L.cl) =
    (e.bcMap x.val x.property).space.pullCls (A.space.bcCls a p.L.cl) := by
  erw [sliceCls, AddMonoidHom.comp_apply, bcCls_pullCls, pullCls_pullCls]
  congr 2
  ext S _ i y
  have hy := congrArg (fun u => u.onBase y) (e.bcMap_bcMap _ x.property i rfl)
  exact hy.symm

theorem neg (a : K →+* R) (v : B.toGS.bc a ⟶ A.toGS.bc a) :
    (-v).space.pullCls (A.space.bcCls a p.L.cl) =
    v.space.pullCls (A.space.bcCls a p.L.cl) := by
  conv => rhs; erw [← p.symmetric, bcCls_pullCls, pullCls_pullCls]
  rfl

variable [IsGalois K F]

theorem invariant (he : ∀ σ : Gal(F/K), e.gal σ = e ∨ e.gal σ = -e)
    [IsLocalRing R] {a : K →+* R} (x y : (spec (algebraMap K F)).pt a) :
    B.space.sliceCls x ((family e).pullCls p.L.cl) =
    B.space.sliceCls y ((family e).pullCls p.L.cl) := by
  rw [slice, slice]
  -- As in HomDescent.
  algebraize [a]
  let i : F →ₐ[K] R := ⟨x.val, DFunLike.congr_fun x.property⟩
  let j : F →ₐ[K] R := ⟨y.val, DFunLike.congr_fun y.property⟩
  obtain ⟨σ, h⟩ := gal_transitive i j
  change (e.mapOver i).space.pullCls _ = (e.mapOver j).space.pullCls _
  rw [← h, ← GS.NatHom.mapOver_mapOver]
  change _ = ((e.gal σ).mapOver i).space.pullCls _
  rcases he σ with h | h
  · rw [h]
  · rw [h, GS.NatHom.neg_mapOver]
    exact (p.neg a (B := B) (e.mapOver i)).symm

theorem exists_twist [IsIso e]
    (he : ∀ σ : Gal(F/K), e.gal σ = e ∨ e.gal σ = -e) :
    ∃ q : SymPol B, (q.L.bc (algebraMap K F)).cl =
      e.space.pullCls (p.L.bc (algebraMap K F)).cl := by
  let f := algebraMap K F
  obtain ⟨m, hm⟩ := descend fpqc (p.normalized e)
    (fun _ _ => p.invariant e he _ _) (specId f)
  rw [slice] at hm
  change B.space.bcCls f m = e.space.pullCls (A.space.bcCls f p.L.cl) at hm
  have symm : (-𝟙 B.toGS).space.pullCls m = m := by
    apply bc_injective _ f
    have he' : (-𝟙 B.toGS).space.bc f ≫ e.space = (-e).space := by
      ext S _ i x
      change (B.toGS.bc f).pt i at x
      exact map_neg (e.app i) x
    erw [bcCls_pullCls, hm, pullCls_pullCls, he']
    exact p.neg f e
  induction m using Pics.induction with
  | _ M =>
  have ample : M.IsAmpleClosed := by
    apply LineBundle.IsAmpleClosed.of_bc f
    have : IsIso e.space := inferInstanceAs (IsIso ((GS.forgetSpace F).map e))
    exact ((p.ample.bc f).pull_iso e.space).of_cl_eq hm.symm
  obtain ⟨q, rfl⟩ := of_line M ample symm
  exact ⟨q, hm⟩

theorem twist_impl [CharZero K]
    (d : B.toGS.bc (algebraMap K F) ≅ A.toGS.bc (algebraMap K F))
    (h : ∀ σ : Gal(F/K), d.hom.gal σ = d.hom ∨ d.hom.gal σ = -d.hom) :
    ∃ q : SymPol B, q.degree = p.degree ∧ (IsIso p.φ → IsIso q.φ) ∧
      (B.poincare.bc (algebraMap K F)).IsAdjoint (A.poincare.bc (algebraMap K F)).flip
        (d.hom ≫ p.φ.bc (algebraMap K F)) (d.inv ≫ q.φ.bc (algebraMap K F)) ∧
      (q.L.bc (algebraMap K F)).cl = d.hom.space.pullCls (p.L.bc (algebraMap K F)).cl := by
  obtain ⟨q, hq⟩ := p.exists_twist d.hom h
  have hd := p.iso_degree _ q d hq
  exact ⟨q, hd, by rw [iso_iff, iso_iff, hd]; exact id, p.iso_adjoint _ q d hq, hq⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol
