module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol

open BSD.Common CategoryTheory GS GS.Var

variable {K F : Type} [Field K] [Field F] {A : AV K}

theorem of_line (L : LineBundle A.space) (h : L.IsAmpleClosed)
    (hs : (-𝟙 A.toGS).space.pullCls L.cl = L.cl) : ∃ p : SymPol A, p.L = L := by
  -- As in DualExistsImpl.exists_phi_polarization_impl; record the cross-effect too.
  obtain ⟨Q, hQ⟩ := AV.exists_cross L
  obtain ⟨f, hf, _⟩ := A.poincare_complete.lift Q (𝟙 _)
  refine ⟨⟨f, L, ⟨hf.trans (hQ.symmetric.trans hf.flip), ?_⟩, h, hs, ?_⟩, rfl⟩
  · exact (AV.ample_symmetrization h).of_cl_eq (hf.diagonal.trans hQ.diagonal).symm
  · exact (hf.pair_eq (fst A.toGS _) (snd _ A.toGS)).trans
      ((pairCls_fst_snd _).trans hQ) |>.symm

variable (p : SymPol A) (f : K →+* F)

theorem adjoint {Q : Biext A.toGS A.toGS} (hQ : AV.Cross p.L Q) :
    A.poincare.IsAdjoint Q (𝟙 _) p.φ :=
  Biext.isAdjoint_iff.mpr ((pairCls_fst_snd _).trans (hQ.trans p.cross)).symm

theorem kernel (x : A.pt f) :
    p.φ.app f x = 0 ↔
    ((A.toGS.bc f).translate x).pullCls (p.L.bc f).cl = (p.L.bc f).cl := by
  obtain ⟨Q, hQ⟩ := AV.exists_cross p.L
  rw [← (A.poincare_complete.faithful.inj f).eq_iff, map_zero, (p.adjoint hQ).clPt_id,
    ← sub_eq_zero (b := (p.L.bc f).cl)]
  exact eq_iff_eq_cancel_right.mpr ((hQ.bc f).pointClass x)

theorem crossVar {X : Sch F} (x y : (A.toGS.bc f).Var X) :
    pairCls x (push (p.φ.bc f) y) (A.poincare.bc f).line.cl =
      pairCls x y ((A.toGS.bc f).crossCls (p.L.bc f).cl) := by
  obtain ⟨Q, hQ⟩ := AV.exists_cross p.L
  exact (((p.adjoint hQ).bc f).pair_eq x y).trans
    (congrArg (pairCls x y) (hQ.bc f))

attribute [local instance] integral_of_smooth_conn

theorem iso_iff [CharZero K] : IsIso p.φ ↔ p.degree = 1 := by
  have h := p.polarization.finiteIsogeny
  obtain ⟨n, e⟩ := h.card_ker_mul (algebraMap K (AlgebraicClosure K)) 1
  rw [h.isIso_iff, ← e, one_pow, mul_one]
  rfl

section

variable {B : AV K} (q : SymPol B)
variable (e : B.toGS.bc f ≅ A.toGS.bc f)
variable (h : (q.L.bc f).cl = e.hom.space.pullCls (p.L.bc f).cl)

theorem pull_pair {X : Sch F} {G H : GS F} (u : G ⟶ H) (a b : G.Var X) (L) :
    pairCls a b (G.crossCls (u.space.pullCls L)) =
    pairCls (push u a) (push u b) (H.crossCls L) := by
  rw [pair_cross, pair_cross, ← push_pullCls, ← push_pullCls,
    ← push_pullCls, ← push_pullCls, map_add, map_zero]

include h

theorem iso_adjoint :
    (B.poincare.bc f).IsAdjoint (A.poincare.bc f).flip
      (e.hom ≫ p.φ.bc f) (e.inv ≫ q.φ.bc f) := by
  let x := fst (B.toGS.bc f) (A.toGS.bc f).space
  let y := snd (B.toGS.bc f).space (A.toGS.bc f)
  have ey : push e.hom (push e.inv y) = y := by
    change push (e.inv ≫ e.hom) y = y
    rw [e.inv_hom_id]; rfl
  apply Biext.isAdjoint_iff.mpr
  refine (q.crossVar f x (push e.inv y)).trans ?_
  rw [h, pull_pair, ey, ← p.crossVar f]
  exact (p.polarization.symmetric.bc f).pair_eq _ _

theorem iso_kernel (x : B.pt f) :
    q.φ.app f x = 0 ↔ p.φ.app f (isoPt e (.id F) x) = 0 := by
  have inj : Function.Injective e.hom.space.pullCls := by
    intro a b hab
    have := congrArg e.inv.space.pullCls hab
    have ee : e.inv.space ≫ e.hom.space = 𝟙 _ :=
      congrArg NatHom.space e.inv_hom_id
    simpa [ee] using this
  rw [q.kernel, p.kernel, h, Sch.pullCls_pullCls, translate_comp, ← Sch.pullCls_pullCls, inj.eq_iff]
  rfl

omit h in
theorem degree_eq [CharZero K] [IsAlgClosed F] :
    p.degree = Nat.card (p.φ.app f).ker := by
  have fin := p.polarization.finiteIsogeny
  obtain ⟨n, e⟩ := fin.card_ker_mul (algebraMap K (AlgebraicClosure K)) 1
  obtain ⟨m, e'⟩ := fin.card_ker_mul f 1
  rw [one_pow, mul_one] at e e'
  exact e.trans e'.symm

theorem iso_degree [CharZero K] : q.degree = p.degree := by
  let i := algebraMap F (AlgebraicClosure F)
  let d : B.toGS.bc (i.comp f) ≅ A.toGS.bc (i.comp f) :=
    (GS.baseChange i).mapIso e
  have h' : (q.L.bc (i.comp f)).cl = d.hom.space.pullCls (p.L.bc (i.comp f)).cl :=
    (congrArg ((B.space.bc f).bcCls i) h).trans (Sch.bcCls_pullCls e.hom.space i _)
  rw [degree_eq q (i.comp f), degree_eq p (i.comp f)]
  exact Nat.card_congr ((isoPt d (.id _)).toEquiv.subtypeEquiv (p.iso_kernel _ q d h'))

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol
