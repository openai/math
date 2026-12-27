module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Wing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
Local component index and global Tamagawa factors.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSD.Common BSDSpec.Elliptic Cubic IsLocalRing

namespace Component
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {V : WeierstrassCurve (Padic p)}
local notation "ι" => algebraMap ℤ_[p] ℚ_[p]
local notation "j" => residue ℤ_[p]

def test (V : WeierstrassCurve ℚ_[p]) (x y : ℚ_[p]) :=
  ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ‖2*y + V.a₁*x + V.a₃‖ = 1 ∨ ‖V.a₁*y - (3*x^2 + 2*V.a₂*x + V.a₄)‖ = 1

def good (V : WeierstrassCurve ℚ_[p]) : V.toAffine.Point → Prop
  | .zero => True
  | .some x y _ => test V x y

variable {W : WeierstrassCurve (PadicInt p)}

private lemma test_integral {x y : ℤ_[p]} (h : W.toAffine.Equation x y) :
    (Point.affine _ _ h).Regular ↔ test (W.map ι) (ι x) (ι y) := by
  rw [← Point.regular_map_iff W j rfl, Point.map_affine,Point.regular_affine,
      WeierstrassCurve.Affine.nonsingular_iff',and_iff_right (h.map _)]
  unfold test
  have g (z : ℤ_[p]) : ‖ι z‖ ≤ 1 := z.prop
  rw [imp_iff_right (g _),imp_iff_right (g _), or_comm]
  have k (z : ℤ_[p]) : j z ≠ 0 ↔ ‖ι z‖ = 1 :=
    (residue_ne_zero_iff_isUnit z).trans PadicInt.isUnit_iff
  have y' := k (2*y + W.a₁*x + W.a₃)
  have x' := k (W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄))
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at x' y'
  exact or_congr y' x'

private lemma lift_bijective :
    Function.Bijective (fun P : Point W => P.map ι rfl) :=
  (space W).map_bijective_valuation (a := RingHom.id ℤ_[p]) (b := ι) rfl

private lemma test_lift {x y : ℚ_[p]} (h : (W.map ι).toAffine.Equation x y)
    (P : Point W) (e : P.map ι rfl = .affine _ _ h) :
    P.Regular ↔ test (W.map ι) x y := by
  by_cases t : ∃ a b k, P = Point.affine a b k
  · obtain ⟨a,b,k,rfl⟩ := t
    rw [Point.map_affine,Point.affine_eq_affine] at e
    obtain ⟨rfl,rfl⟩ := e
    exact test_integral k
  have n : ¬ (Plane.xy.chart W).contains (f := .id _) P := by
    rw [Plane.chart_contains]
    exact mt (Point.inChart_iff P).mp t
  have o : P.map j rfl = .origin _ := by
    apply (Point.cases_field _).resolve_right
    intro he
    apply n
    rw [← (Plane.xy.chart W).contains_map_local_iff _ j rfl, Plane.chart_contains]
    exact (Point.inChart_iff _).mpr he
  rw [← Point.regular_map_iff W j rfl,o]
  refine iff_of_true (@Point.regular_origin _ _ _) ?_
  intro hx hy
  let a : ℤ_[p] := ⟨x,hx⟩
  let b : ℤ_[p] := ⟨y,hy⟩
  have k : W.toAffine.Equation a b :=
    (W.toAffine.map_equation (IsFractionRing.injective _ ℚ_[p]) ..).mp h
  exfalso
  refine t ⟨a,b,k,lift_bijective.1 ?_⟩
  dsimp only
  rw [e,Point.map_affine]
  rfl

abbrev model (V : WeierstrassCurve ℚ_[p]) [V.IsElliptic] := (ec V).toAV

def identify (V : WeierstrassCurve ℚ_[p]) [V.IsElliptic] :
    V.toAffine.Point ≃+ (grp V).pts ℚ_[p] := ofPt V (.id _)

variable [ell : (W.map (algebraMap (PadicInt p) (Padic p))).IsElliptic]

private lemma realize_eq (P : (sm W).pts ℤ_[p]) :
    realize P = P.val.map ι rfl := by
  exact upgrade_hom (W.map ι) (.id _) ((sm W).map ι rfl P)

lemma good_iff (x : (W.map ι).toAffine.Point) :
    good (W.map ι) x ↔ identify (W.map ι) x ∈ realize.range := by
  cases x with
  | zero =>
    change True ↔ identify _ 0 ∈ _
    rw [map_zero]
    exact iff_of_true trivial (zero_mem _)
  | some x y h =>
    have e : identify (W.map ι) (.some x y h) = Point.affine _ _ h.1 :=
      ofPt_some (W.map ι) (.id _) _
    rw [good,e]
    constructor
    · intro t
      obtain ⟨P,hP⟩ := lift_bijective.2 (Point.affine _ _ h.1)
      exact ⟨⟨P,(test_lift _ P hP).mpr t⟩,(realize_eq _).trans hP⟩
    · rintro ⟨P,hP⟩
      exact (test_lift _ P.val ((realize_eq P).symm.trans hP)).mp P.prop

private lemma wing_index (m : (W.map ι).IsMinimal ℤ_[p])
    {M : GroupModel ℤ_[p] (grp (W.map ι))} (ner : M.IsNeron) [M.scheme.FiniteType] :
    (realize (W:=W)).range.index = ((M.scheme.bc j).neutralι.onPts (ResidueField ℤ_[p])).range.index := by
  have := ner.smooth
  have t := (PadicInt.maximalIdeal_eq_span_p (p := p)).symm
  have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by rw [t]; infer_instance
  let red : M.scheme.pts ℤ_[p] →+ (M.scheme.bc j).pts (ResidueField ℤ_[p]) :=
    M.scheme.map j (f := algebraMap ℤ_[p] ℤ_[p]) (g := j) rfl
  have hr : Function.Surjective red := Neron.Congruence.residue_surjective _ _ t
  rw [← AddSubgroup.index_comap_of_surjective realize.range ner.bijective_points.2,
    ← AddSubgroup.index_comap_of_surjective _ hr]
  congr 1
  exact AddSubgroup.ext (range_reduction m ner j)

private lemma local_index (m : (W.map ι).IsMinimal ℤ_[p]) :
    (realize (W:=W)).range.index = (model (W.map ι)).localTamagawa := by
  let A := model (W.map ι)
  let N : GroupModel ℤ_[p] (grp (W.map ι)) := A.localNeron
  have : N.scheme.FiniteType := inferInstanceAs A.localNeron.scheme.FiniteType
  exact wing_index m (M := N) A.localNeron_spec

private def Matches (V : WeierstrassCurve ℚ_[p]) [V.IsElliptic] :=
  ∃ H : AddSubgroup V.toAffine.Point, (∀ x, x ∈ H ↔ good V x) ∧
    H.index = (model V).localTamagawa

private lemma matches_integral (m : (W.map ι).IsMinimal ℤ_[p]) : Matches (W.map ι) := by
  let i := identify (W.map ι)
  exact ⟨realize.range.comap i.toAddMonoidHom, fun x => (good_iff x).symm,
    (AddSubgroup.index_comap_of_surjective _ i.surjective).trans (local_index m)⟩

lemma has_model (m : V.IsMinimal ℤ_[p]) : ∃ W : WeierstrassCurve ℤ_[p], V = W.map ι := by
  have : V.IsIntegral ℤ_[p] := inferInstance
  obtain ⟨⟨W,e⟩⟩ := this
  exact ⟨W,e⟩

private lemma matches_all [V.IsElliptic] (m : V.IsMinimal ℤ_[p]) : Matches V := by
  obtain ⟨W,rfl⟩ := has_model m
  exact matches_integral m

end Component

open Component
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

lemma component (m : Minimal E) (p : Nat.Primes) :
    (∀ x, x ∈ smoothSubgroup E p ↔ nonsingular E p x) ∧
    tamagawa E p = (ec E).toAV.tamagawa (ratPlace p) := by
  obtain ⟨H,h,t⟩ := matches_all (V := E.map (algebraMap ℚ ℚ_[p])) (m p)
  change AddSubgroup (Points E ℚ_[p]) at H
  have hm (x) : x ∈ H ↔ nonsingular E p x := by
    refine (h x).trans ?_
    cases x <;> rfl
  have eq : smoothSubgroup E p = H := by
    unfold smoothSubgroup
    rw [← show (H : Set (Points E ℚ_[p])) = {x | nonsingular E p x} from Set.ext hm,
      AddSubgroup.closure_eq]
  unfold tamagawa
  rw [eq]
  exact ⟨hm,t⟩

open Y

lemma lattice_local {p : ℕ} [Fact p.Prime] (V : WeierstrassCurve ℚ_[p]) [V.IsElliptic]
    (m : V.IsMinimal ℤ_[p]) (a : ℚ_[p]) :
    a • dg V ∈ (model V).localLie ↔ ‖a‖ ≤ 1 := by
  obtain ⟨W,rfl⟩ := has_model m
  let A := model (W.map (algebraMap ℤ_[p] ℚ_[p]))
  exact lattice m (M := A.localNeron) A.localNeron_spec _

lemma lattice_global (m : Minimal E) (a : ℚ) :
    a • dg E ∈ (ec E).toAV.integralLieZ ↔ ∀ p : Nat.Primes, ‖(a : ℚ_[p])‖ ≤ 1 := by
  rw [AV.mem_integralLieZ]
  refine forall_congr' fun p => ?_
  change Nat.Primes at p
  let i := algebraMap ℚ ℚ_[p]
  change (grp E).lieBaseChange i (a • dg E) ∈ (model (E.map i)).localLie ↔ _
  rw [LinearMap.map_smulₛₗ,dg_bc]
  exact lattice_local (E.map i) (m p) _

private lemma integer (a : ℚ) (h : ∀ p : Nat.Primes, ‖(a : ℚ_[p])‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = a := by
  refine ⟨a.num,Rat.coe_int_num_of_den_eq_one ?_⟩
  by_contra ne
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
  let : Fact p.Prime := ⟨hp⟩
  have lt : ‖(a.den : ℚ_[p])‖ < 1 := by
    simpa using (Padic.norm_intCast_lt_one_iff (p := p) (k := a.den)).mpr (by exact_mod_cast hd)
  have g : (p : ℤ) ∣ a.num := by
    apply Padic.norm_intCast_lt_one_iff.mp
    have e : (a.num : ℚ_[p]) = a*(a.den : ℚ_[p]) := by
      exact_mod_cast a.mul_den_eq_num.symm
    rw [e,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h ⟨p,hp⟩)) lt
  have g' : p ∣ a.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr g
  exact hp.not_dvd_one (a.reduced ▸ Nat.dvd_gcd g' hd)

private lemma spans {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (b : Unit → M) (x : M) (r : R) (h : r • -b () = x) :
    x ∈ Submodule.span R (Set.range b) := by
  rw [← h]
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span ⟨(), rfl⟩))

lemma basis_global (m : Minimal E) :
    ∃ b : Module.Basis Unit ℚ (grp E).Lie, b () = -dg E ∧ (ec E).toAV.IsNeronBasis b := by
  let v : Unit → (grp E).Lie := fun _ => -dg E
  have li : LinearIndependent ℚ v := linearIndependent_unique_iff.mpr (neg_ne_zero.mpr (dg_ne _))
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    rintro x -
    obtain ⟨a,rfl⟩ := dg_spans E x
    exact spans _ _ a (by simp [v])
  refine ⟨Module.Basis.mk li sp,by simp [v],?_⟩
  change Submodule.span ℤ (Set.range (Module.Basis.mk li sp)) = (ec E).toAV.integralLieZ
  rw [Module.Basis.coe_mk]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_,rfl⟩
    have t := (lattice_global m 1).mpr (by simp)
    rw [one_smul] at t
    exact Submodule.neg_mem _ t
  · intro x hx
    obtain ⟨a,rfl⟩ := dg_spans E x
    obtain ⟨z,rfl⟩ := integer a ((lattice_global m _).mp hx)
    exact spans _ _ z (by dsimp [v]; rw [neg_neg]; exact (Int.cast_smul_eq_zsmul ℚ z _).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
