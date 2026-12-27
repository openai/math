module
public import OAI.NumberTheory.BirchSwinnertonDyer.RegularResult
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BiHeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open CategoryTheory Function Common BSDSpec.Abelian BSDSpec.P8.VII

variable {K F : Type} [Field K] [Field F] {A : AV K}


structure GramPol (A : AV K) where
  P : Biext A.toGS A.toGS
  dual : P.IsDuality
  L : LineBundle A.space
  ample : L.IsAmpleClosed
  sym : (-𝟙 A.toGS).space.pullCls L.cl = L.cl
  cross : P.line.cl = A.crossCls L.cl

-- Recover a package from symmetric principal polarization data.
lemma SymPol.toGramPol (p : SymPol A) [IsIso p.φ] : ∃ s : GramPol A, s.L = p.L := by
  obtain ⟨P, r⟩ := Biext.linear_surjective A A p.φ
  have dual : P.IsDuality := by rw [P.isDuality_iff, r]; infer_instance
  refine ⟨⟨P, dual, p.L, p.ample, p.symmetric, ?_⟩, rfl⟩
  exact (Biext.isAdjoint_iff.mp ((P.linear_eq_iff _).mp r)).symm.trans p.cross_eq

namespace GramPol

variable (s : GramPol A)

instance : IsIso s.P.linear := s.P.isDuality_iff.mp s.dual

lemma linear_cross : GS.prodPull (𝟙 _) s.P.linear A.poincare.line.cl = A.crossCls s.L.cl :=
  Eq.trans (Biext.isAdjoint_iff.mp s.P.linear_isAdjoint) s.cross

def pol : SymPol A :=
  ⟨_, _, Translate.polar _ s.ample _ s.linear_cross, s.ample, s.sym, s.linear_cross.symm⟩

instance : IsIso s.pol.φ := inferInstanceAs (IsIso s.P.linear)

include s in
lemma square [NumberField K] [Places K] : IsSquare (Nat.card A.Sha) := s.pol.square

lemma principal : Principal s.P.spec := by
  have m := s.L.models_spec
  refine ⟨s.P.spec_isDuality.mpr s.dual, _, m.symmetric.mpr s.sym, m.ample.mpr s.ample,
    (m.induced s.P (𝟙 _)).mpr s.cross⟩

lemma ample_bc (i : K →+* F) : (s.L.bc i).IsAmpleClosed := s.ample.bc i

def bc (i : K →+* F) : GramPol (A.bc i) where
  P := s.P.bc i
  dual := (s.P.isDuality_bc_iff i).mpr s.dual
  L := s.L.bc i
  ample := s.ample_bc i
  sym := Eq.trans (Sch.bcCls_pullCls (-𝟙 A.toGS).space i s.L.cl).symm (congrArg (A.space.bcCls i) s.sym)
  cross := (congrArg ((A.space.prod A.space).bcCls i) s.cross).trans (GS.bc_cross _ _)

open GS GS.Var in
lemma compatible {B : AV K} (t : GramPol B) (f : A.Hom B) (h : s.L.cl = f.space.pullCls t.L.cl) :
    Nonempty (s.P.Morphism t.P f f) := by
  rw [Biext.morphism_iff, s.cross, t.cross, ← pairCls_fst_snd (A.crossCls _), pair_cross,
    ← pairCls_fst_snd (prodPull f f _), pairCls_prodPull, pair_cross, h, ← map_add, ← map_zero (push f)]
  rfl

section

variable [NumberField K] [Places K]

local notation "k" => algebraMap K K

abbrev pairing (x y : A.pts K) := s.P.height k x y

lemma pair_eq (x y : A.pts K) : s.pairing x y = A.height k x (s.P.linear.app k y) :=
  (A.poincare.heightFacts k).adjoint s.P.linear_isAdjoint x y

open scoped TensorProduct in
lemma nonneg (x : A.pts K) : 0 ≤ s.pairing x x := by
  let f : A.Hom A.dual := s.P.linear
  have h : 0 ≤ A.heightPair k ℝ (1 ⊗ₜ x) ((f.app k).toIntLinearMap.baseChange ℝ (1 ⊗ₜ x)) := by
    by_cases h : (1 : ℝ) ⊗ₜ[ℤ] x = 0
    · rw [h, map_zero]; exact le_refl _
    exact (A.heightPair_pos k s.pol.polarization h).le
  rw [LinearMap.baseChange_tmul, A.heightPair_tmul_tmul, one_mul, one_mul] at h
  rw [pair_eq]; exact h

open GS GS.Var in
lemma map_pair {B : AV K} (t : GramPol B) (e : A.toGS ≅ B.toGS)
    (h : Nonempty (s.P.Morphism t.P e.hom e.hom)) (x y : A.pts K) :
    t.pairing (e.hom.app k x) (e.hom.app k y) = s.pairing x y := by
  have ha : s.P.IsAdjoint t.P e.hom e.inv := by
    rw [Biext.isAdjoint_iff, Biext.morphism_iff.mp h]
    let z := snd A.space B.toGS
    rw [pairCls_prodPull,
      show push e.hom (push e.inv z) = z from congr(push $(e.inv_hom_id) z)]
  rw [pairing, (s.P.heightFacts k).adjoint ha,
    show e.inv.app k (e.hom.app k y) = y from congr($(e.hom_inv_id).app k y)]

end

variable [Algebra K F] [NumberField K] [NumberField F] [IsGalois K F]
variable {χ ψ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ) (V : Form A ψ)

local notation "i₀" => algebraMap K F

lemma twist :
    ∃ t : GramPol T.B, Nonempty ((t.P.bc i₀).Morphism (s.P.bc i₀) T.φ.hom T.φ.hom) := by
  obtain ⟨q, h, -, iso⟩ := T.compatible s.pol
  have : IsIso q.φ := iso inferInstance
  obtain ⟨t, hL⟩ := q.toGramPol
  rw [Form.Compatible, ← hL] at h
  exact ⟨t, (t.bc i₀).compatible (s.bc i₀) T.φ.hom h⟩

variable [Places K] [Places F]

omit [IsGalois K F]
lemma diagonal {t : GramPol T.B}
    (h : Nonempty ((t.P.bc i₀).Morphism (s.P.bc i₀) T.φ.hom T.φ.hom))
    (x y : T.B.pts K) :
    (s.bc i₀).pairing (T.point x) (T.point y) = Module.finrank K F * t.pairing x y := by
  rw [T.point_eq, T.point_eq]
  refine ((t.bc i₀).map_pair (s.bc i₀) T.φ h (T.B.extend K F x) (T.B.extend K F y)).trans ?_
  rw [← nsmul_eq_mul]
  exact (t.P.heightFacts (algebraMap K K)).map (j := i₀) rfl x y

omit [Places K] [Places F] in
private lemma eigen_point (x) (g : Gal(F/K)) :
    conjug A g (T.point x) = (χ g : ℤ) • T.point x := by
  change conjug A g (ePts A F _) = (χ g : ℤ) • ePts A F _
  rw [← ePts_label, ← map_zsmul]
  exact congrArg _ (T.β_label_app (RingHom.id _) _ _)

omit [Places K] in
lemma orthogonal (h : χ ≠ ψ) (x y) :
    (s.bc i₀).pairing (T.point x) (V.point y) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ ψ g := not_forall.mp (h ∘ DFunLike.ext _ _)
  have e := s.P.height_ringEquiv i₀ g.toRingEquiv g.toAlgHom.comp_algebraMap (T.point x) (V.point y)
  let b := s.P.heightHom i₀
  change b (conjug A g _) (conjug A g _) = b (T.point x) (V.point y) at e
  rw [eigen_point, eigen_point, map_zsmul, map_zsmul, AddMonoidHom.smul_apply] at e
  change b (T.point x) (V.point y) = 0
  rcases Int.units_eq_one_or (χ g) with p|p <;>
    rcases Int.units_eq_one_or (ψ g) with q|q <;>
      simp [p, q] at hg e <;> linarith

end GramPol


abbrev Family (A : AV K) (F : Type) [Field F] [Algebra K F] :=
  ∀ χ : BSDSpec.P8.VII.Char Gal(F/K), Form A χ

structure Firm [NumberField K] [Places K] (A : AV K)
    (F : Type) [Field F] [NumberField F] [Places F] [Algebra K F] :
    Prop extends Woven A F, Room A F where
  free : IsAddTorsionFree ((upper A F).pts F)
  tame : ∀ v, A.tamagawa v = 1

namespace Firm

variable [Algebra K F] [NumberField K] [Places K] [NumberField F] [Places F] [IsGalois K F]
variable {χ : BSDSpec.P8.VII.Char Gal(F/K)}

local notation "G" => Gal(F/K)
local notation "U" => upper A F
local notation "d₀" => Module.finrank K F
local notation "i₀" => algebraMap K F

variable (r : Firm A F) (s : GramPol A)

include r

lemma tfForm (T : Form A χ) : IsAddTorsionFree (T.B.pts K) := by
  have := r.free
  exact Injective.isAddTorsionFree T.point ((ePts A F).injective.comp (T.β_injective (RingHom.id K)))

lemma tf : IsAddTorsionFree (A.pts K) := r.tfForm (trivialForm A)

lemma rank_one : A.rank = 1 := r.formRank (trivialForm A)

omit [IsGalois K F] in
lemma sharp : Sharp A := r.formSharp (trivialForm A)

end Firm

/-! ### Determinant and index -/

lemma inj_project {M : Type} [AddCommGroup M] [IsAddTorsionFree M] :
    Injective (project (M := M)) := by
  obtain ⟨l, h⟩ := through_project (.id M)
  intro x y e
  rw [← AddMonoidHom.id_apply _ x, ← AddMonoidHom.id_apply _ y, ← h]
  exact congrArg l e

namespace GramPol

open Module Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma index_matrix {M : Type} [AddCommGroup M] (b : Basis ι ℤ M) (v : ι → M)
    (h : LinearIndependent ℤ v) :
    (AddSubgroup.closure (Set.range v)).index = (b.toMatrix v).det.natAbs := by
  let S := Submodule.span ℤ (Set.range v)
  let c : Basis ι ℤ S.toAddSubgroup := Basis.span h
  have e : (fun i => (c i : M)) = v := funext fun i => congr(($(Basis.span_apply h i) : M))
  rw [← Submodule.span_int_eq_addSubgroupClosure, AddSubgroup.index_eq_natAbs_det b _ c, e,
    b.det_apply]

private lemma gram_change {X : Type} [AddCommGroup X] (h : X →+ X →+ ℝ)
    (u v : ι → X) (D : Matrix ι ι ℤ) (hv : ∀ j, ∑ i, D i j • u i = v j) :
    |(Matrix.of fun i j => h (v i) (v j)).det| =
      (D.det.natAbs : ℝ) ^ 2 * |(Matrix.of fun i j => h (u i) (u j)).det| := by
  let N := (Int.castRingHom ℝ).mapMatrix D
  have d : (D.det.natAbs : ℝ) = |N.det| := by
    rw [← show (D.det : ℝ) = N.det from (Int.castRingHom ℝ).map_det D]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have g : (Matrix.of fun i j => h (v i) (v j)) =
      Nᵀ * ((Matrix.of fun i j => h (u i) (u j)) * N) := by
    ext i j
    simp [← hv, mul_apply, Finset.mul_sum, N]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [g, det_mul, det_mul, det_transpose, abs_mul, abs_mul, d]
  ring

variable [NumberField K] [Places K] (s : GramPol A)

lemma reg_basis {u : ι → A.pts K} (hu : IsMWBasis u) :
    A.regulator = |(Matrix.of fun i j => s.pairing (u i) (u j)).det| := by
  simp_rw [pair_eq]
  exact A.regulator_eq hu (hu.map (GS.isoPt (asIso s.P.linear) _))

variable [IsAddTorsionFree (A.pts K)]

lemma reg_index (rank : A.rank = Fintype.card ι) (v : ι → A.pts K)
    (li : LinearIndependent ℤ (project ∘ v)) :
    |(Matrix.of fun i j => s.pairing (v i) (v j)).det| =
      ((AddSubgroup.closure (Set.range (project ∘ v))).index : ℝ) ^ 2 * A.regulator := by
  obtain ⟨u, hu⟩ : ∃ u : ι → A.pts K, IsMWBasis u :=
    ⟨_, A.isMWBasis_mwP.comp_equiv (Fintype.equivFinOfCardEq rank.symm)⟩
  let b : Basis ι ℤ (Grid A) := hu.basis
  have hb i : project (u i) = b i := (hu.basis_apply i).symm
  rw [s.reg_basis hu, index_matrix b _ li]
  apply gram_change (s.P.heightHom _)
  intro j
  apply inj_project
  simp_rw [map_sum, map_zsmul, hb]
  exact b.sum_repr _

end GramPol

section

variable [NumberField K]

abbrev Leader (x : A.pts K) := AddSubgroup.zmultiples x = ⊤

open Module

lemma exists_leader [IsAddTorsionFree (A.pts K)] (rank : A.rank = 1) :
    ∃ x : A.pts K, Leader x := by
  have := A.fg (algebraMap K K)
  let b := finBasisOfFinrankEq ℤ (A.pts K) rank
  refine ⟨b 0, eq_top_iff.mpr fun y _ =>
    ⟨_, (Fin.sum_univ_one _).symm.trans (b.sum_repr y)⟩⟩

omit [NumberField K] in
lemma Leader.spans {x : A.pts K} (hx : Leader x) (y : Grid A) : ∃ n : ℤ, n • project x = y := by
  obtain ⟨y, rfl⟩ := onto_project y
  obtain ⟨n, rfl⟩ : y ∈ AddSubgroup.zmultiples x := hx.symm ▸ AddSubgroup.mem_top y
  exact ⟨_, (map_zsmul project n x).symm⟩

omit [NumberField K] in
lemma Leader.ne {x : A.pts K} (hx : Leader x) (rank : A.rank = 1) : project x ≠ 0 := by
  intro e
  have pos : 0 < finrank ℤ (Grid A) :=
    Nat.pos_of_ne_zero (((rank_project _).trans rank).trans_ne one_ne_zero)
  have := nontrivial_of_finrank_pos pos
  obtain ⟨y, hy⟩ := exists_ne (0 : Grid A)
  obtain ⟨n, rfl⟩ := hx.spans y
  exact hy (by rw [e, smul_zero])

lemma GramPol.reg_one [Places K] [IsAddTorsionFree (A.pts K)] (s : GramPol A)
    (rank : A.rank = 1) {x : A.pts K} (hx : Leader x) : s.pairing x x = A.regulator := by
  let v := fun _ : Fin 1 => x
  have top : AddSubgroup.closure (Set.range (project ∘ v)) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨n, rfl⟩ := hx.spans y
    apply zsmul_mem
    exact AddSubgroup.subset_closure ⟨0, rfl⟩
  have d := s.reg_index (by simp [rank]) v (linearIndependent_unique_iff.mpr (hx.ne rank))
  rw [top, Matrix.det_fin_one] at d
  simpa [v, abs_of_nonneg (s.nonneg x)] using d

end

namespace Firm

variable [Algebra K F] [NumberField K] [Places K] [NumberField F] [Places F] [IsGalois K F]
variable {χ : BSDSpec.P8.VII.Char Gal(F/K)}

local notation "G" => Gal(F/K)
local notation "U" => upper A F
local notation "d₀" => Module.finrank K F
local notation "i₀" => algebraMap K F

variable (r : Firm A F) (s : GramPol A)
include r

lemma diag (T : Form A χ) {x} (hx : Leader x) :
    (s.bc i₀).pairing (T.point x) (T.point x) = d₀ * T.B.regulator := by
  have := r.tfForm T
  obtain ⟨t, h⟩ := s.twist T
  rw [s.diagonal T h, t.reg_one (r.formRank T) hx]

include s in
lemma regulator (T : Family A F) : (U).regulator = ∏ χ, (T χ).B.regulator := by
  classical
  have := r.free
  have lead χ : ∃ x : (T χ).B.pts K, Leader x := by
    have := r.tfForm (T χ)
    exact exists_leader (r.formRank _)
  choose x hx using lead
  let v := fun χ => (T χ).point (x χ)
  have axes : Axes (move A) (project ∘ v) := by
    intro χ
    change AddSubgroup.zmultiples ((T χ).thread (project (x χ))) = _ ∧
      (T χ).thread (project (x χ)) ≠ 0
    rw [← (T χ).thread_range r.toWoven.toRay]
    constructor
    · apply le_antisymm
      · exact AddSubgroup.zmultiples_le.mpr ⟨_, rfl⟩
      rintro _ ⟨y, rfl⟩
      obtain ⟨m, rfl⟩ := (hx χ).spans y
      exact ⟨m, (map_zsmul _ _ _).symm⟩
    · exact (map_ne_zero_iff _ (T χ).thread_injective).mpr ((hx χ).ne (r.formRank _))

  have diagonal : (Matrix.of fun χ ψ => (s.bc i₀).pairing (v χ) (v ψ)) =
      Matrix.diagonal fun χ => d₀ * (T χ).B.regulator := by
    ext χ ψ
    by_cases h : χ = ψ
    · subst ψ; rw [Matrix.diagonal_apply_eq]; exact r.diag s _ (hx χ)
    rw [Matrix.diagonal_apply_ne _ h]
    exact s.orthogonal _ _ h _ _

  have card : Fintype.card (BSDSpec.P8.VII.Char G) = d₀ := by
    rw [← Nat.card_eq_fintype_card, r.b.card_char, IsGalois.card_aut_eq_finrank]
  have d := (s.bc i₀).reg_index (r.rank.trans card.symm) v (axes_li axes)
  rw [diagonal, Matrix.det_diagonal, ← axes_E axes, ← Nat.cast_pow, r.lattice.index,
    IsGalois.card_aut_eq_finrank, Nat.cast_pow, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, card] at d
  have p : (0 : ℝ) < d₀ ^ d₀ := pow_pos (Nat.cast_pos.mpr Module.finrank_pos) _
  rw [abs_of_pos (mul_pos p (Finset.prod_pos fun _ _ => AV.regulator_pos _))] at d
  exact mul_left_cancel₀ p.ne' d.symm

include s in
lemma regulator_trivial (T : Form A (1 : BSDSpec.P8.VII.Char G)) :
    T.B.regulator = A.regulator := by
  classical
  let ts : Family A F := fun ψ => (exists_form A ψ).some
  let x := ∏ ψ ∈ Finset.univ.erase 1, (ts ψ).B.regulator
  have hx : 0 < x := Finset.prod_pos fun _ _ => AV.regulator_pos _
  have eq (t : Form A (1 : BSDSpec.P8.VII.Char G)) : (U).regulator = t.B.regulator * x := by
    rw [r.regulator s (update ts 1 t), ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1),
      update_self]
    congr 1
    exact Finset.prod_congr rfl fun ψ h => by rw [update_of_ne (Finset.mem_erase.mp h).1]
  exact mul_right_cancel₀ hx.ne' ((eq T).symm.trans (eq (trivialForm A)))

end Firm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
