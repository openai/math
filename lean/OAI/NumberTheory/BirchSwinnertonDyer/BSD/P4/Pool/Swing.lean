module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.J
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.LieHomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarMatrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteIce


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Common _root_.CategoryTheory CategoryTheory Log Lambda
open GS Module Proj.Hom
variable {C : Context} (P : Pool C)

variable {X Y Z : GS ℚ} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]

local notation "Ω" => AlgebraicClosure ℚ

/-- Action of geometric maps on J over AQ. -/
def lieArrow :
    X.HomOver Y Ω →+ ((P.J X.primary).rational ⟶ (P.J Y.primary).rational) :=
  AddMonoidHom.mk' (fun f => (P.jmap X.primary Y.primary f.geoCof).rational)
    (fun f g => by
      rw [NatHom.add_geoCof,map_add]
      exact Functor.map_add ..)

lemma lieArrow_apply (f : X.HomOver Y Ω) :
    P.lieArrow f = (P.jmap X.primary Y.primary f.geoCof).rational := rfl

lemma lieArrow_comp (f : X.HomOver Y Ω) (g : Y.HomOver Z Ω) :
    P.lieArrow (f ≫ g) = P.lieArrow f ≫ P.lieArrow g := by
  rw [lieArrow_apply,lieArrow_apply,lieArrow_apply]
  rw [NatHom.comp_geoCof,P.jmap_comp _ Y.primary]
  exact Functor.map_comp ..

lemma lieArrow_id : P.lieArrow (𝟙 _ : X.HomOver X Ω) = 𝟙 _ := by
  rw [lieArrow_apply]
  erw [NatHom.id_geoCof,P.jmap_id X.primary]
  exact CategoryTheory.Functor.map_id ..

private lemma lieArrow_cancel {n : ℕ} (hn : 0 < n)
    (f : X.HomOver Y Ω) (g : Y.HomOver X Ω) (h : f ≫ g = n • 𝟙 _) :
    (n:ℚ)⁻¹ • (P.lieArrow f ≫ P.lieArrow g) = 𝟙 _ := by
  rw [← lieArrow_comp,h,map_nsmul,lieArrow_id,← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

lemma iso_project_lieArrow {f : X.HomOver Y Ω} (hf : f.IsIsogeny) :
    IsIso (projectQ (P.lieArrow f)) := by
  obtain ⟨n,hn,g,h,h'⟩ := hf
  refine ⟨⟨projectQ ((n:ℚ)⁻¹ • P.lieArrow g), ?_, ?_⟩⟩
  · rw [← projectQ_comp, Linear.comp_smul, P.lieArrow_cancel hn f g h, projectQ_id]
  · rw [← projectQ_comp, Linear.smul_comp, P.lieArrow_cancel hn g f h', projectQ_id]

open P3.Vol SharedCat Graph

/-! ## Algebraic scalars and shifts -/

/-- Stronger than needed for repetition: our scalar comparisons come even
from a single arithmetic action. -/
def alphaQ : Scalars Ω (tile C.R).toQ where
  toFun x := projectQ (P.alphaHom x)
  zero' := by
    have h : P.alphaHom 0 = 0 := map_zero P.alphaMap
    rw [h, projectQ_zero]
  one' := by rw [alphaHom_one, projectQ_id]
  add' _ _ := by rw [alphaHom_add, projectQ_add]
  mul' _ _ := by rw [alphaHom_mul, projectQ_comp]

def alphaLocal (v : Place ℚ) : Scalars Ω ((tile C.R).toQ.realize v) :=
  P.alphaQ.map (QForm.realizeFunctor _ v)

lemma alphaLocal_apply (v) (x) :
    P.alphaLocal v x = QForm.realizeMap v (P.alphaQ x) := rfl

def alphaShift (x : Ω) (v : Place ℚ) : ℝ :=
  logDet (P.alphaLocal v x)

lemma alphaShift_one : P.alphaShift 1 = 0 := by
  funext v
  rw [alphaShift, Scalars.one, (QForm.lc_realize ..).logDet_id]
  rfl

lemma alphaShift_mul {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.alphaShift (x * y) = P.alphaShift x + P.alphaShift y := by
  funext v
  have := (P.alphaLocal v).isIso hx.isUnit
  have := (P.alphaLocal v).isIso hy.isUnit
  rw [alphaShift, Scalars.mul, (QForm.lc_realize ..).logDet_comp, add_comm]
  rfl

lemma alphaShift_prod {τ : Type*} (s : Finset τ) {d : τ → Ω} (hd : ∀ i, d i ≠ 0) :
    P.alphaShift (∏ i ∈ s, d i) = ∑ i ∈ s, P.alphaShift (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, alphaShift_one]
  | insert i s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, alphaShift_mul _ (hd i), ih]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hd j

lemma alphaShift_pow {x : Ω} (hx : x ≠ 0) (m : ℕ) :
    P.alphaShift (x^m) = m • P.alphaShift x := by
  simpa using P.alphaShift_prod (Finset.range m) (d := fun _ => x) (fun _ => hx)

/-- Vector of rational log sizes. -/
def logVector (q : ℚ) (v : Place ℚ) : ℝ :=
  Real.log ‖algebraMap ℚ v.Completion q‖

private lemma logDet_one_dimensional {q : ℚ} (hq : q ≠ 0) {T : QForm C.R.sat}
    (h : QForm.rank T = 1) (v) :
    logDet (QForm.realizeMap v (q • 𝟙 T)) = logVector q v := by
  rw [QForm.realizeMap_smul, QForm.realizeMap_id, Category.id_comp,
    QForm.logDet_scalar, h, one_mul]
  · rfl
  exact (map_ne_zero _).mpr hq

lemma alphaShift_rat {q : ℚ} (hq : q ≠ 0) :
    P.alphaShift (algebraMap ℚ Ω q) = logVector q := by
  have h : P.alphaQ (algebraMap ℚ Ω q) = q • 𝟙 _ := by
    rw [Algebra.algebraMap_eq_smul_one, ← P.alphaQ.one]
    exact map_rat_smul P.alphaQ.additive ..
  funext v
  rw [alphaShift, alphaLocal_apply, h]
  apply logDet_one_dimensional hq
  exact (QForm.rank.iso' ((Lat.toQFunctor _).mapIso (tileIso C.R))).trans C.R.W_dim

private lemma entry_eq_zero {T : QForm C.R.sat} (f : T ⟶ T) [IsIso f]
    {a : Place ℚ → ℝ} (h : ∀ v, logDet (QForm.realizeMap v f) = a v) :
    Key.entry (P := C.R.sat) a = 0 := by
  simpa only [QForm.haar_iso, add_sub_cancel_right, h, sub_self, zero_add] using Key.rel_iso f

variable (C) in
/-- The arithmetic correction. Use a single W coordinate. -/
lemma entry_logVector {q : ℚ} (hq : q ≠ 0) :
    Key.entry (P := C.R.sat) (logVector q) = 0 := by
  have : IsIso (q • 𝟙 C.R.W.toQ) :=
    ⟨⟨q⁻¹ • 𝟙 _, by simp [smul_smul,hq], by simp [smul_smul,hq]⟩⟩
  exact entry_eq_zero (q • 𝟙 C.R.W.toQ) (logDet_one_dimensional hq (T := C.R.W.toQ) C.R.W_dim)

lemma entry_alphaShift {x : Ω} (hx : x ≠ 0) :
    Key.entry (P := C.R.sat) (P.alphaShift x) = 0 := by
  have := P.alphaQ.isIso hx.isUnit
  exact entry_eq_zero (P.alphaQ x) (fun _ => rfl)

/-! ## Differential -/

section
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ X.Lie) (d : Basis ι ℚ Y.Lie)
variable {U : QForm C.R.sat} (u : Fixture ι (tile C.R).toQ U)

/-- Three sides of a square. Go out along the frame path, across
by an arithmetic arrow, back along the frame path. -/
def swing {f : X.HomOver Y Ω} (hf : f.IsIsogeny) : Lambda.Path U U :=
  have := P.iso_project_lieArrow hf
  ((P.lieFrame X b).via u).trans <|
    (Path.ofIso (asIso (projectQ (P.lieArrow f)))).trans ((P.lieFrame Y d).via u).symm

lemma entry_swing {f : X.HomOver Y Ω} (hf : f.IsIsogeny) :
    Key.entry (P.swing b d u hf).shift = P.stamp X - P.stamp Y := by
  have : (P.swing b d u hf).key = P.stamp X - P.stamp Y := by
    rw [swing, Path.key_trans, Frame.via_key, Path.key_trans,
      Path.key_ofIso, Path.key_symm, Frame.via_key,
      lieFrame_key, lieFrame_key, zero_add, sub_eq_add_neg]
  rwa [Path.key, sub_self, zero_add] at this

variable [DecidableEq ι]

def differential (f : X.HomOver Y Ω) : Matrix ι ι Ω :=
  LinearMap.toMatrix (X.lieBasisOver Ω b) (Y.lieBasisOver Ω d) f.lie

lemma differential_apply (f : X.HomOver Y Ω) (i j) :
    differential b d f i j =
      Y.lieDualOver Ω (d.coord i) (f.lie (X.lieExtend Ω (b j))) := by
  rw [differential, LinearMap.toMatrix_apply, lieBasisOver_apply]
  exact DFunLike.congr_fun (Y.lieBasisBC_coord _ d i) _

lemma det_differential_baseChange (f : X ⟶ Y) :
    (differential b d (f.baseChange Ω)).det =
      algebraMap ℚ Ω (LinearMap.toMatrix b d f.lie).det := by
  rw [differential, NatHom.baseChange_lie, NatHom.toMatrix_lieOver]
  exact ((algebraMap ℚ Ω).map_det _).symm

lemma det_differential_gal (f : X.HomOver Y Ω) (σ : Ω ≃ₐ[ℚ] Ω) :
    (differential b d (f.gal σ)).det = σ (differential b d f).det := by
  rw [differential, NatHom.gal_lie_matrix]
  exact (σ.map_det _).symm

lemma swing_matrix {f : X.HomOver Y Ω} (hf : f.IsIsogeny) (v) (i j) :
    QForm.realizeMap v (u.col j) ≫ (P.swing b d u hf v).hom ≫ QForm.realizeMap v (u.row i) =
    P.alphaLocal v (differential b d f i j) := by
  rw [swing, Path.trans_hom_assoc, Frame.via_col_assoc, Path.trans_hom_assoc,
    Path.symm_hom, ← Frame.via_row (P.lieFrame Y d) u, Iso.inv_hom_id_assoc,
    Path.ofIso_hom, asIso_hom, realizeMap_projectQ,
    differential_apply, alphaLocal_apply]
  change _ = QForm.realizeMap v (projectQ (P.alphaHom _))
  rw [realizeMap_projectQ]
  simp only [Frame.see, ← run_comp]
  exact run_congr _ (P.archLie_geo_empty f (b j) (d.coord i))
    (fun p => P.finLie_geo p f (b j) (d.coord i))

variable {f : X.HomOver Y Ω} (hf : f.IsIsogeny)

omit [X.IsSplitSemiAV] [Y.IsSplitSemiAV] in
private lemma lie_bijective : f.IsIsogeny → Function.Bijective f.lie := by
  rintro ⟨n,hn,g,h,h'⟩
  have hn' : (n : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun x y e => smul_right_injective _ hn' ?_, fun y => ?_⟩
  · simpa only [← LinearMap.comp_apply, ← comp_lie, h, nsmul_lie, id_lie,
      ← Nat.cast_smul_eq_nsmul Ω, LinearMap.smul_apply, LinearMap.id_apply]
      using congrArg g.lie e
  · exact ⟨(n:Ω)⁻¹ • g.lie y, by
      rw [map_smul, ← LinearMap.comp_apply, ← comp_lie, h', nsmul_lie, id_lie,
        ← Nat.cast_smul_eq_nsmul Ω, LinearMap.smul_apply, inv_smul_smul₀ hn']
      rfl⟩

include hf in
private lemma lie_rank : finrank ℚ X.Lie = finrank ℚ Y.Lie := by
  simpa only [finrank_lie_bc] using
    (LinearEquiv.ofBijective f.lie (lie_bijective hf)).finrank_eq

include hf in
lemma det_differential_ne : (differential b d f).det ≠ 0 :=
  ((LinearEquiv.ofBijective f.lie (lie_bijective hf)).isUnit_det _ _).ne_zero

/-- Local shift via the scalar determinant rule (shears). -/
theorem swing_shift :
    (P.swing b d u hf).shift = P.alphaShift (differential b d f).det := by
  funext v
  let m : Parts (fun _ : ι => (tile C.R).toQ) U :=
    ⟨u.col,u.row,u.col_row_self,u.col_row_ne,_,u.total⟩
  let t := m.map (QForm.realizeFunctor _ v)
  have : (P.swing b d u hf v).hom =
      t.scalarMatrix (P.alphaLocal v) (differential b d f) := by
    refine t.ι_ext fun j => t.π_ext fun i => ?_
    rw [Category.assoc, Category.assoc, t.ι_scalarMatrix_π]
    exact P.swing_matrix b d u hf v i j
  rw [Path.shift, add_sub_cancel_right, this]
  exact (haarDet _).iso_scalarMatrix t (P.alphaLocal v)
    (QForm.lc_realize ..) (U.lc_realize v) _ (det_differential_ne b d hf)

theorem swing_pow {m : ℕ} {q : ℚ}
    (h : (differential b d f).det ^ m = algebraMap ℚ Ω q) :
    m • (P.swing b d u hf).shift = logVector q := by
  rw [swing_shift, ← alphaShift_pow _ (det_differential_ne b d hf), h]
  apply P.alphaShift_rat
  exact (map_ne_zero _).mp (h ▸ pow_ne_zero _ (det_differential_ne b d hf))

theorem swing_rational {q : ℚ}
    (h : (differential b d f).det = algebraMap ℚ Ω q) :
    (P.swing b d u hf).shift = logVector q := by
  simpa only [one_smul] using
    P.swing_pow b d u hf (m := 1) ((pow_one _).trans h)

end

/-! ## Repetition -/

theorem stamp_rational {f : X ⟶ Y} (hf : f.IsIsogeny) :
    P.stamp X = P.stamp Y := by
  let b := finBasis ℚ X.Lie
  have h : (f.baseChange Ω).IsIsogeny := hf.bc _
  let d := (finBasis ℚ Y.Lie).reindex (finCongr (lie_rank h).symm)
  have hd := det_differential_baseChange b d f
  rw [← sub_eq_zero, ← P.entry_swing b d (Frame.base _ _) h, P.swing_rational _ _ _ _ hd]
  apply entry_logVector
  exact (map_ne_zero _).mp (hd ▸ det_differential_ne b d h)

omit [X.IsSplitSemiAV] [Y.IsSplitSemiAV] in
private lemma gal_isogeny {f : X.HomOver Y Ω} (hf : f.IsIsogeny) (σ : Ω ≃ₐ[ℚ] Ω) :
    (f.gal σ).IsIsogeny := by
  obtain ⟨n,hn,g,h,h'⟩ := hf
  exact ⟨n,hn,g.gal σ, by rw [← NatHom.comp_gal,h,NatHom.nsmul_gal,NatHom.id_gal],
    by rw [← NatHom.comp_gal,h',NatHom.nsmul_gal,NatHom.id_gal]⟩

private lemma norm_repetition (x : Ω) :
    ∃ (τ : Type) (_ : Fintype τ) (_ : Nonempty τ) (a : τ → (Ω ≃ₐ[ℚ] Ω)) (q : ℚ),
      ∏ i, a i x = algebraMap ℚ Ω q := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ {x}
  let : IsGalois ℚ L := L.isGalois
  let y : L := ⟨x, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_rfl⟩
  refine ⟨L ≃ₐ[ℚ] L, inferInstance, inferInstance,
    fun i => i.liftNormal Ω, Algebra.norm ℚ y, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℚ L Ω, Algebra.norm_eq_prod_automorphisms _ y, map_prod]
  exact Finset.prod_congr rfl fun i _ => i.liftNormal_commutes Ω y

/-- Repeat by the Galois conjugates of a geometric isogeny, so that
the determinant of the differential is replaced by its norm. We need
only a finite Galois extension containing the determinant (take any
lifts to the absolute Galois group). -/
theorem stamp_repetition (h : X.GeomIsogenous Y) :
    ∃ m : ℕ, 0 < m ∧ m • (P.stamp X - P.stamp Y) = 0 := by
  obtain ⟨f,hf⟩ := h
  let b := finBasis ℚ X.Lie
  let d := (finBasis ℚ Y.Lie).reindex (finCongr (lie_rank hf).symm)
  obtain ⟨τ,_,_,a,q,hprod⟩ := norm_repetition (differential b d f).det
  simp_rw [← det_differential_gal] at hprod
  have hne i := det_differential_ne b d (gal_isogeny hf (a i))
  have hq : q ≠ 0 := by
    rw [← map_ne_zero (algebraMap ℚ Ω), ← hprod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hne i
  have hshift :
      ∑ i, (P.swing b d (Frame.base _ _) (gal_isogeny hf (a i))).shift =
        logVector q := by
    simp_rw [swing_shift]
    rw [← alphaShift_prod _ _ hne, hprod, alphaShift_rat _ hq]
  refine ⟨Fintype.card τ, Fintype.card_pos, ?_⟩
  have hkey := entry_logVector C hq
  rw [← hshift, map_sum] at hkey
  simpa only [entry_swing, Finset.sum_const, Finset.card_univ] using hkey

lemma class_cancel {m : ℕ} (hm : 0 < m) {z : Lambda.Class} (h : m • z = 0) : z = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by positivity)

theorem charge_geom (h : X.GeomIsogenous Y) :
    P.charge X = P.charge Y := by
  obtain ⟨m,hm,e⟩ := P.stamp_repetition h
  have h' := congrArg reduce e
  rw [map_nsmul, map_sub, map_zero] at h'
  rw [charge_eq_reduce, charge_eq_reduce, ← sub_eq_zero]
  exact class_cancel hm h'

/-- Bonus in our setting: the scalar action on a single determinant
already gives an arithmetic correction. -/
theorem stamp_geom (h : X.GeomIsogenous Y) : P.stamp X = P.stamp Y := by
  obtain ⟨f,hf⟩ := h
  let b := finBasis ℚ X.Lie
  let d := (finBasis ℚ Y.Lie).reindex (finCongr (lie_rank hf).symm)
  rw [← sub_eq_zero, ← P.entry_swing b d (Frame.base _ _) hf, swing_shift]
  exact P.entry_alphaShift (det_differential_ne b d hf)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
