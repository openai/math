module

public import OAI.ArithmeticGeometry.Langlands.FF.DVR
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors
public import OAI.ArithmeticGeometry.Langlands.FF.Extend.Cocycle
import OAI.ArithmeticGeometry.Langlands.FF.BaseChange
import OAI.ArithmeticGeometry.Langlands.DVRHull.DVRHullExists
public import OAI.NumberTheory.Langlands.SenDensity
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Homogeneous extension of the affine period pair

Glue the extension field, obstruction lemma, and period ring functoriality
to produce the extension data.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Extend

open NumberTheory.Langlands

open Filter Topology
open B

open PeriodRR

variable [Theory] {p : ℕ} [Fact p.Prime]
variable [Theta]

variable {C D : Type}
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedAlgebra (Cp p) C] [Perfectoid p C]
  [NormedField D] [NormedAlgebra ℚ_[p] D] [IsUltrametricDist D] [CompleteSpace D]
  [NormedAlgebra (Cp p) D] [Perfectoid p D]

variable (p C D) in
structure Emb where
  f : C →ₐ[ℚ_[p]] D
  norm_le : ∀ x, ‖f x‖ ≤ ‖x‖
  base : ∀ x : Cp p, f (algebraMap _ _ x) = algebraMap _ _ x

namespace Emb

variable (g : Emb p C D) (H : LocalPoint p C) (J : LocalPoint p D)

abbrev tilt :=
  Tilt.map p g.f.toRingHom (continuous_of_norm_le g.norm_le)

abbrev ann (I : Region) :=
  mapA p I g.f.toRingHom g.norm_le

omit [Theta] [Perfectoid p C] [Perfectoid p D] in
lemma ann_t : g.ann .unit (t p C .unit) = t p D .unit :=
  mapA_t (Tilt.ext (fun _ => g.base _))

abbrev integral : H.O →ₐ[ℚ_[p]] J.O := H.map J (g.ann _) (dvd_of_eq g.ann_t.symm)

abbrev field : H.K →ₐ[ℚ_[p]] J.K := H.mapK' J (g.ann _) g.ann_t

lemma res_int (x) : J.res (g.integral H J x) = g.f (H.res x) :=
  H.res_map J (g.ann _) _ _ (fun _ => theta_mapA _) x

lemma int_t : g.integral H J (H.ι (t p C .unit)) = J.ι (t p D .unit) := by
  rw [integral, H.map_ι, g.ann_t]

lemma field_inc (x : H.O) :
    g.field H J (algebraMap _ _ x) = algebraMap _ _ (g.integral H J x) :=
  H.mapK_inc J _ _ _ x

lemma affine_mem (x) (hx : Affine H x) : Affine J (g.field H J x) := by
  obtain ⟨n, y, hy, eq⟩ := hx
  refine ⟨n, g.ann _ y, ?_, ?_⟩
  · rw [ann, ← mapA_frob, hy, map_mul, map_pow, map_natCast]
  · have h := congrArg (g.field H J) eq
    rw [map_mul, map_pow, field_inc, field_inc, int_t, integral, H.map_ι,
      ann, mapA_res] at h
    exact h

variable [TLaws] [CharZero C] [CharZero D]
  [IsAlgClosed C] [IsAlgClosed D] [ScalarTheory]

abbrev pair := H.dvr.pair _ (fundamental H)

def hom : PairHom (pair H) (pair J) :=
  H.pairHom J (g.ann _) g.ann_t (fundamental H) (fundamental J) g.f
    (fun _ => theta_mapA _) (g.affine_mem H J)

end Emb

section
variable (H : LocalPoint p C)

local notation "t₀" => t p C Region.unit

lemma mu_factor [Divisors] :
    ∃ u : H.O, H.ι (mu p C .unit) = H.ι t₀ * u ∧ H.res u = 1 := by
  have h : H.res (H.ι (mu p C .unit)) = 0 := by
    rw [H.res_ι, mu, map_sub, theta_teich, sharp_eps, map_one, sub_self]
  obtain ⟨u, hu⟩ := (H.dvr.eq_zero_iff _).mp h
  refine ⟨u, hu, ?_⟩
  obtain ⟨w, hw⟩ := Divisors.mu_sq_dvd (p := p) (A := C) .unit
  have eq := congrArg H.ι hw
  rw [map_sub, map_mul, map_pow, hu, mul_pow, sq, mul_assoc, mul_assoc] at eq
  have e : 1 - u = H.ι t₀ * (u^2 * H.ι w) := by
    apply mul_left_cancel₀ H.dvr.ne_zero
    rw [mul_sub, mul_one, eq]
  have e' := congrArg H.res e
  rw [map_sub, map_one, map_mul, H.dvr.vanishes, zero_mul] at e'
  exact (sub_eq_zero.mp e').symm



/-- A lift invariant under the stabilizer of the residue would split the
Kummer cocycle of a compatible root sequence modulo the second jet. -/
lemma deriv [Divisors] (x : Tilt p C) (hne : x.sharp ≠ 0) (z : H.O)
    (hz : H.res z = x.sharp)
    (fix : ∀ g : Emb p C C, g.f x.sharp = x.sharp → g.integral H H z = z) :
    ∃ b : C,
      (∀ g : Emb p C C, g.tilt x = x → g.f b = b) ∧
      (∀ g : Emb p C C, g.tilt x = eps p C * x → g.f b - b = 1) := by
  let lift y := H.ι (teich p .unit y)
  have lx : H.res (lift x) = x.sharp := (H.res_ι _).trans (theta_teich _)
  obtain ⟨w, hw⟩ : H.ι t₀ ∣ lift x - z :=
    (H.dvr.eq_zero_iff _).mp (by rw [map_sub, lx, hz, sub_self])
  have diff (g : Emb p C C) (fixx : g.f x.sharp = x.sharp)
      (v : H.O) (e : lift (g.tilt x) - lift x = H.ι t₀ * v) :
      g.f (H.res w) - H.res w = H.res v := by
    rw [← g.res_int H H, ← map_sub]
    congr 1
    apply mul_left_cancel₀ H.dvr.ne_zero
    have hg := congrArg (g.integral H H) hw
    rw [map_sub, fix g fixx, map_mul, g.int_t] at hg
    rw [mul_sub, ← hg, ← hw, sub_sub_sub_cancel_right, ← e]
    dsimp only [lift]
    rw [Emb.integral, H.map_ι, Emb.ann, mapA_teich _ (fun (h : Region.unit.plus) => h.elim)]
  refine ⟨H.res w / x.sharp, fun g hg => ?_, fun g hg => ?_⟩
  · have e : g.f x.sharp = x.sharp := congrArg (fun a => a.sharp) hg
    have h := diff g e 0 (by rw [hg, sub_self, mul_zero])
    rw [map_zero, sub_eq_zero] at h
    rw [map_div₀, h, e]
  · have e : g.f x.sharp = x.sharp := by
      change (g.tilt x).sharp = x.sharp
      rw [hg, map_mul, sharp_eps, one_mul]
    obtain ⟨u, hu, hu'⟩ := mu_factor H
    rw [map_div₀, e, ← sub_div, diff g e (u * lift x), map_mul, hu', one_mul, lx, div_self hne]
    rw [hg, ← mul_assoc, ← hu]
    unfold lift
    rw [← map_mul, ← map_sub, mu, sub_mul, one_mul, teich_mul]
    all_goals exact fun h => h.elim

end

variable {Ω : Type} [NontriviallyNormedField Ω] [CharZero Ω] [CompleteSpace Ω]
  [IsUltrametricDist Ω] [IsAlgClosed Ω] [Rich Ω]
variable [NormedAlgebra ℚ_[p] Ω] [NormedAlgebra (Cp p) Ω]
  [IsScalarTower ℚ_[p] (Cp p) Ω] [Perfectoid p Ω]
variable (H : LocalPoint p (Cp p)) (J : LocalPoint p Ω)

local notation "ι" => algebraMap (Cp p) Ω

abbrev inc : Emb p (Cp p) Ω where
  f := IsScalarTower.toAlgHom ..
  norm_le := by simp
  base := by simp

/-- Movement and obstruction over the chosen field. -/
lemma both [Sen.AxAPI] [Divisors] :
    (∀ x : Ω, (¬ ∃ a, ι a = x) → ∀ y : Ω,
      ∃ g : Emb p Ω Ω, ∃ n : ℕ, n ≠ 0 ∧ g.f x = x + n * y) ∧
    (∃ x : Ω, ∀ z : J.O, J.res z = x →
      ∃ g : Emb p Ω Ω, g.f x = x ∧ g.integral J J z ≠ z) := by
  let i : Cp p →ₐ[ℚ_[p]] Ω := inc.f
  let K := i.fieldRange
  let : IsAlgClosed K := IsAlgClosed.of_ringEquiv _ _ i.equivFieldRange.toRingEquiv
  have iso : Isometry ι := Isometry.of_dist_eq (by simp [dist_eq_norm_sub, ← map_sub])
  have cl : IsClosed (K : Set Ω) := iso.isClosedEmbedding.isClosed_range
  obtain ⟨s, hs, ds⟩ := TopologicalSpace.exists_countable_dense (Cp p)
  let S := ι '' s
  have hS : S.Countable := hs.image _
  have hk : S ⊆ K := Set.image_subset_range ..
  have hd : (K : Set Ω) ⊆ closure S := by
    rintro _ ⟨a, rfl⟩
    exact mem_closure_image iso.continuous.continuousAt (ds a)
  have ext (φ) (hφ : Pres φ) (fix : Fixes S φ) :
      ∃ g : Emb p Ω Ω, ∀ x, g.f x = φ x := by
    have norm x := (hφ x).le
    have base a : φ (ι a) = ι a :=
      (isClosed_eq (continuous_of_norm_le norm) continuous_id).closure_subset_iff.mpr
        (fun x hx => fix x hx) (hd ⟨a, rfl⟩)
    refine ⟨⟨⟨φ, ?_⟩, norm, base⟩, fun _ => rfl⟩
    intro a
    rw [IsScalarTower.algebraMap_apply _ (Cp p)]
    exact base _
  have hp : ‖(p : Ω)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] Ω), norm_algebraMap, norm_one, mul_one]
    exact Padic.norm_p_lt_one
  constructor
  · intro x hx y
    let : IsAlgClosed (K.restrictScalars ℚ) := ‹IsAlgClosed K›
    have h : x ∉ closure (K : Set Ω) := by rw [cl.closure_eq]; exact hx
    obtain ⟨φ, hφ, fix, n, hn, e⟩ := move_nat (K.restrictScalars ℚ) hS hk x h y hp
    obtain ⟨g, hg⟩ := ext φ hφ fix
    exact ⟨g, n, hn, (hg x).trans e⟩
  obtain ⟨a, hne, _, ha⟩ := outside K S hS hd
  obtain ⟨x, rfl⟩ := Tilt.surjective_sharp (p := p) a
  have val (i) : x.val i ^ (p^i) = x.sharp := by
    induction i with
    | zero => rw [pow_zero, pow_one]; rfl
    | succ i ih => rw [pow_succ', pow_mul, x.val_pow_p, ih]
  have sep i := separates K (x.val i) (p^i) (by rw [val]; exact ha)
  have nz i : x.val i ≠ 0 := by
    intro h
    exact hne (by rw [← val i, h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
  let u (i) : K := ⟨(eps p Ω).val i, (Tilt.eps p).val.val i, rfl⟩
  refine ⟨x.sharp, fun z hz => ?_⟩
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := deriv J x hne z hz h
  have hb0 φ (hφ : Pres φ) (fix : Fixes S φ) (hx : ∀ i, φ (x.val i) = x.val i) :
      φ b = b := by
    obtain ⟨g, hg⟩ := ext φ hφ fix
    rw [← hg]
    exact hb g (Tilt.ext (fun i => (hg _).trans (hx i)))
  obtain ⟨φ, hφ, fix, hx, ne⟩ := obstruction K S hS hk hd x.val x.val_pow_p nz sep u
    (fun i => Subtype.ext ((eps p Ω).val_pow_p i)) (Subtype.ext sharp_eps) b hb0
  obtain ⟨g, hg⟩ := ext φ hφ fix
  apply ne
  rw [← hg, hb', norm_one]
  exact Tilt.ext (fun i => by rw [Tilt.val_mul]; exact (hg _).trans (hx i))

variable [Sen.AxAPI] [Divisors] [TLaws] [ScalarTheory]
variable (Ω)

include Ω in
public theorem extend :
    Nonempty (Extension (H.dvr.pair _ (fundamental H))) := by
  obtain ⟨J⟩ : Nonempty (LocalPoint p Ω) :=
    DVRHull.nonempty ⟨theta_surjective, theta_eq_zero_iff⟩ t_ne_zero
  obtain ⟨move, x, obs⟩ := both J
  exact ⟨{
    L := J.K
    Q := Emb.pair J
    base := inc.hom H J
    constants := by
      intro x ha ho
      obtain ⟨a, rfl⟩ := affine_constants J ha ho
      exact ⟨_, affine_algebraMap H a, (inc.field H J).commutes a⟩
    I := Emb p Ω Ω
    action := fun g => g.hom J J
    fixed := by
      intro g a
      change g.field J J (inc.field H J a) = inc.field H J a
      refine DVRHull.mapK_mapK _ _ _ (fun x => ?_) a
      exact mapA_ofCp g.base _
    move := move
    obstruction := by
      refine ⟨x, fun z hz => ?_⟩
      obtain ⟨y, hy⟩ := z.property
      obtain ⟨g, hg, ne⟩ := obs y ((J.dvr.res_eq _ _ z y hy).symm.trans hz)
      refine ⟨g, hg, fun e => ne (J.injective ?_)⟩
      rw [← g.field_inc, hy]
      exact e
  }⟩

end OAI.ArithmeticGeometry.Langlands.FF.Extend
