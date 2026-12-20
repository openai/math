module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.BC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Corner
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Path
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Panel

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


theorem _root_.IsPowFlat.regular_of_mod {R S : Type*} [CommRing R] [CommRing S]
    {x t : R} {j : ℕ} {f : R →+* S} (h : IsPowFlat R t j)
    (hf : ∀ a, f a = 0 ↔ t ∣ a) (hx : IsRegular (f x)) : IsRegular x := by
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right] at hx ⊢
  intro a ha
  suffices ∀ i ≤ j, t ^ i ∣ a by
    obtain ⟨b,rfl⟩ := this j le_rfl
    exact h.nil b
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    obtain ⟨b,rfl⟩ := ih (by omega)
    rw [mul_assoc] at ha
    obtain ⟨c,hc⟩ := (h (show (j-i)+i=j by omega) _).mp ha
    have : f b = 0 := hx _ (by
      rw [← map_mul, hf, ← hc]
      exact dvd_mul_of_dvd_left (dvd_pow_self t (by omega)) _)
    rw [hf] at this
    rw [pow_succ]
    exact mul_dvd_mul_left _ this

namespace Panel.Path

open BFlag

variable {k : Type} [Field k] {d m j : ℕ} {P : Panel k d} (R : P.Path)

attribute [instance] affine smooth proper

instance flat : Flat R.π := R.split.flat

theorem regular_t (p : R.X) : IsRegular (R.t p) :=
  R.π.regular_rawMap_of_flat R.regular_τ p

theorem hyp_jetι (j : ℕ) : (R.jetι j).IsHypersurface (R.t ^ j) := R.reg_t.thick _

abbrev jetT (j : ℕ) := (R.jetι j).rawMap R.t

theorem powFlat_jet (p : R.Jet j) : IsPowFlat ((R.Jet j).Os p) (R.jetT j p) j :=
  (R.hyp_jetι j).powFlat_scalar R.regular_t p


theorem hyp_closed (hj : 0 < j) : (R.closed hj).IsHypersurface (R.jetT j) :=
  R.hyp_i.factor (R.closed_jetι hj)

instance (hj : 0 < j) : IsClosedImmersion (R.closed hj) := (R.hyp_closed hj).closed

instance (hj : 0 < j) : Surjective (R.closed hj) :=
  (R.hyp_closed hj).surjective_of_powFlat R.powFlat_jet

@[reassoc]
theorem jetπ_baseι (j : ℕ) : R.jetπ j ≫ R.baseι j = R.jetι j ≫ R.π :=
  R.π.cutMap_ι _

theorem jetSq (j : ℕ) : IsPullback (R.jetι j) (R.jetπ j) R.π (R.baseι j) := by
  have h : (R.jetι j).IsHypersurface (R.π.rawMap (R.τ ^ j)) := by
    rw [map_pow]
    exact R.hyp_jetι j
  obtain ⟨g,hg⟩ := (R.reg_τ.thick j).exists_pullback h
  rw [show R.jetπ j = g by rw [← cancel_mono (R.baseι j), jetπ_baseι, hg.w]]
  exact hg.flip

theorem jetSplit (j : ℕ) : (R.jetF j).Split (R.jetπ j) d := by
  apply R.split.pull_of_regular (R.jetSq j)
  intro p
  have hj : 0 < j := Nat.pos_of_ne_zero fun e => (R.hyp_jetι j).nonunit p (by
    subst j; rw [Pi.pow_apply, pow_zero]; exact isUnit_one)
  obtain ⟨p,rfl⟩ := (R.closed hj).surjective p
  apply (R.powFlat_jet _).regular_of_mod ((R.hyp_closed hj).mapOs_zero_iff p)
  change IsRegular (((R.jetF j).pull (R.closed hj)).x p)
  rw [pull_closed]
  exact P.surface.x_regular p


instance : Smooth R.β := SmoothOfRelativeDimension.smooth 1 _

instance sft : IsSFT R.β where

abbrev baseSp (j : ℕ) := R.baseι j ≫ R.β

def baseClosed (hj : 0 < j) : Sp k ⟶ R.Base j :=
  R.B.cutLift R.b (by rw [map_pow, R.hyp_b.eq_zero, zero_pow hj.ne'])

@[reassoc (attr := simp)] theorem baseClosed_baseι (hj : 0 < j) :
    R.baseClosed hj ≫ R.baseι j = R.b := R.B.cutLift_ι ..

instance (hj : 0 < j) : Surjective (R.baseClosed hj) :=
  (R.hyp_b.factor (R.baseClosed_baseι hj)).surjective_of_powFlat
    ((R.reg_τ.thick j).powFlat_scalar R.regular_τ)

instance (j : ℕ) : Subsingleton (R.Base j) := by
  refine ⟨fun p q => ?_⟩
  have hj : 0 < j := Nat.pos_of_ne_zero fun e => (R.reg_τ.thick j).nonunit p (by
    subst j; rw [Pi.pow_apply, pow_zero]; exact isUnit_one)
  obtain ⟨p,rfl⟩ := (R.baseClosed hj).surjective p
  obtain ⟨q,rfl⟩ := (R.baseClosed hj).surjective q
  rw [Subsingleton.elim p q]

private theorem finite_pos (hj : 0 < j) : IsFinite (R.baseSp j) := by
  have : IsFinite (R.baseClosed hj ≫ R.baseSp j) := by
    rw [baseSp, baseClosed_baseι_assoc, b_β]
    infer_instance
  exact .of_comp_surjective (R.baseClosed hj) _

instance finite (j : ℕ) : IsFinite (R.baseSp j) := by
  have := R.finite_pos (Nat.succ_pos j)
  rw [show R.baseSp j = R.B.thickIncl R.τ (Nat.le_succ j) ≫ R.baseSp j.succ from
    (R.B.cutIncl_ι_assoc ..).symm]
  infer_instance

instance (j : ℕ) : IsProper (R.jetπ j) :=
  MorphismProperty.of_isPullback (P := @IsProper) (R.jetSq j) R.proper

theorem jetπ_baseSp (j : ℕ) : R.jetπ j ≫ R.baseSp j = R.jetSp j := R.jetπ_baseι_assoc ..

instance proper_jetSp (j : ℕ) : IsProper (R.jetSp j) := by rw [← jetπ_baseSp]; infer_instance

instance : IsNoetherian R.B := by
  have := LocallyOfFiniteType.isLocallyNoetherian R.β
  exact {}

instance : IsNoetherian R.X := by
  have := LocallyOfFiniteType.isLocallyNoetherian R.π
  have := QuasiCompact.compactSpace_of_compactSpace R.π
  exact {}


theorem closedDSq (hj : 0 < j) (m : ℕ) :
    IsPullback (R.closedD hj m) (P.ι m) ((R.jetF j).ι m) (R.closed hj) :=
  isPullback_mapD ..

abbrev jetTD (j m : ℕ) := ((R.jetF j).ι m).rawMap (R.jetT j)

theorem hyp_closedD (hj : 0 < j) (m : ℕ) :
    (R.closedD hj m).IsHypersurface (R.jetTD j m) :=
  (R.hyp_closed hj).pull (R.closedDSq hj m).flip

instance (hj : 0 < j) (m : ℕ) : IsClosedImmersion (R.closedD hj m) :=
  (R.hyp_closedD hj m).closed

instance (hj : 0 < j) (m : ℕ) : Surjective (R.closedD hj m) :=
  MorphismProperty.of_isPullback (P := @Surjective) (R.closedDSq hj m).flip (by infer_instance)

theorem powFlat_jetD (p : (R.jetF j).D m) :
    IsPowFlat (((R.jetF j).D m).Os p) (R.jetTD j m p) j := by
  have sq : R.F.pull (R.jetι j) = R.jetF j := rfl
  have h := (R.hyp_jetι j).pull (isPullback_mapD sq m).flip
  rw [map_pow, t, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap] at h
  have := R.split.flat_D m
  convert! h.powFlat_scalar ((R.F.ι m ≫ R.π).regular_rawMap_of_flat R.regular_τ) p using 1
  rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, mapD_ι_assoc]
  simp [jetTD, jetT, t]


@[simp] theorem ι_pointD (hj : 0 < j) (hm : 0 < m) (b : Mark d) :
    (R.jetF j).ι m (R.pointD hj hm b) = R.point hj b := by
  rw [pointD, point, ← Scheme.Hom.comp_apply, (R.closedDSq hj m).w, Scheme.Hom.comp_apply,
    P.ι_pointD]

theorem jet_point (hj : 0 < j) (b : Mark d) (s : R.Base j) :
    (R.jetSplit j).point b s = R.point hj b :=
  (P.split.point_map (R.jetSplit j) (R.pull_closed hj) b _ s (Subsingleton.elim ..)).symm

theorem jet_pointD (hj : 0 < j) (hm : 0 < m) (b : Mark d) (s : R.Base j) :
    (R.jetSplit j).pointD hm b s = R.pointD hj hm b := by
  apply ((R.jetF j).ι m).isClosedEmbedding.injective
  rw [ι_pointD, Split.ι_pointD, R.jet_point hj]

theorem exists_pointD (hj : 0 < j) (hm : 0 < m) {b : Side} {p : (R.jetF j).D m}
    (hp : ¬ IsUnit ((R.jetF j).axisD b m p)) : ∃ i, R.pointD hj hm (b,i) = p := by
  simpa only [R.jet_pointD hj] using (R.jetSplit j).exists_pointD hm hp

end Panel.Path
end OAI.AlgebraicGeometry.FunctionFieldBSD
