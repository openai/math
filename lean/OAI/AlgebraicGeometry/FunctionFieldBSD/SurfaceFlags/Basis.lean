module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.PanelCorner

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


end OAI.AlgebraicGeometry.FunctionFieldBSD

open Function Module

namespace IsPowFlat

/-- Reduction modulo a regular element preserves power-flatness. -/
theorem mod_regular {R S : Type*} [CommRing R] [CommRing S] {x t : R}
    {n : ℕ} (hx : IsPowFlat R x n) (ht : IsRegular t) {f : R →+* S}
    (hs : Function.Surjective f) (hf : ∀ a, f a = 0 ↔ t ∣ a) :
    IsPowFlat S (f x) n := by
  intro i j e a
  change f x ^ j * a = 0 ↔ ∃ b, f x ^ i * b = a
  constructor
  · obtain ⟨a, rfl⟩ := hs a
    rw [← map_pow, ← map_mul, hf]
    rintro ⟨b, hb⟩
    have : x ^ i * b = 0 := ht.left (by
      beta_reduce
      rw [mul_zero, mul_left_comm, ← hb, ← mul_assoc, ← pow_add, e]
      exact hx.nil _)
    obtain ⟨b, rfl⟩ := (hx ((add_comm j i).trans e) b).mp this
    beta_reduce at hb
    rw [smul_eq_mul, mul_left_comm t, ← sub_eq_zero, ← mul_sub] at hb
    obtain ⟨c, hc⟩ := (hx e _).mp hb
    exact ⟨f c, by rw [← map_pow, ← map_mul, show x ^ i * c = a - t*b from hc, map_sub,
      (hf _).mpr (dvd_mul_right ..), sub_zero]⟩
  · rintro ⟨b, rfl⟩
    rw [← mul_assoc, ← pow_add, add_comm, e, ← map_pow,
      show x^n = 0 by simpa using hx.nil 1, map_zero, zero_mul]


variable {k R ι : Type*} [CommRing k] [CommRing R] [Algebra k R] [Fintype ι]
    {x : R} {n : ℕ}

/-- A basis modulo x lifts, with x-power multiples. -/
theorem basis_mod (hx : IsPowFlat R x n) (v : ι → R)
    (hli : ∀ g : ι → k, x ∣ ∑ i, g i • v i → ∀ i, g i = 0)
    (hsp : ∀ a : R, ∃ g : ι → k, x ∣ a - ∑ i, g i • v i) :
    ∃ b : Basis (ι × Fin n) k R, ∀ i, b i = v i.1 * x ^ i.2.val := by
  refine ⟨.mk (v := fun i => v i.1 * x ^ i.2.val) ?_ ?_, congrFun (Basis.coe_mk ..)⟩
  · rw [Fintype.linearIndependent_iff]
    rintro g hg ⟨i, j⟩
    rw [Fintype.sum_prod_type_right] at hg
    simp only [← smul_mul_assoc, ← Finset.sum_mul] at hg
    induction j using WellFoundedLT.induction generalizing i with
    | ind j ih =>
      apply hli (fun i => g (i,j)) _ i
      have he := congrArg (· * x ^ (n-1-j.val)) hg
      simp only [Finset.sum_mul, mul_assoc, ← pow_add, zero_mul] at he
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at he
      · simp only [← Finset.sum_mul] at he
        rw [mul_comm] at he
        obtain ⟨b,hb⟩ := (hx (show 1+(j.val+(n-1-j.val)) = n by omega) _).mp he
        exact ⟨b, by simpa using hb.symm⟩

      · intro k _ hne
        rcases lt_or_gt_of_ne hne with h|h
        · simp [ih k h]
        · simp [pow_eq_zero_of_le (show n ≤ k.val+(n-1-j.val) by omega)
            (by simpa using hx.nil 1)]
  · suffices ∀ j ≤ n, ∀ a : R, a * x ^ j ∈
        Submodule.span k (Set.range fun i : ι × Fin n => v i.1 * x ^ i.2.val) by
      exact fun a _ => by simpa using this 0 (Nat.zero_le _) a
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      intro a
      rw [show x ^ n = 0 by simpa using hx.nil 1, mul_zero]
      exact Submodule.zero_mem _
    | of_succ j hj ih =>
      intro a
      obtain ⟨g,b,e⟩ := hsp a
      rw [sub_eq_iff_eq_add.mp e, add_mul, mul_comm x b, mul_assoc, ← pow_succ',
        Finset.sum_mul]
      refine Submodule.add_mem _ (ih b) (Submodule.sum_mem _ fun i _ => ?_)
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, ⟨j,hj⟩), rfl⟩)


theorem basis_lift (hx : IsPowFlat R x n) {S : Type*} [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (hf : ∀ a, f a = 0 ↔ x ∣ a)
    (b : Basis ι k S) (v : ι → R) (hv : ∀ i, f (v i) = b i) :
    ∃ b : Basis (ι × Fin n) k R, ∀ i, b i = v i.1 * x ^ i.2.val := by
  apply hx.basis_mod
  · intro g hg
    apply Fintype.linearIndependent_iff.mp b.linearIndependent g
    simpa only [map_sum, map_smul, hv] using (hf _).mpr hg
  · intro a
    exact ⟨b.repr (f a), (hf _).mp (by simp [hv, b.sum_repr])⟩

variable {K : Type*} [Field K] [Algebra K R]

theorem basis_field (hx : IsPowFlat R x n) (hne : ¬ IsUnit x)
    (ha : ∀ a, ∃ c : K, x ∣ a - algebraMap K R c) :
    ∃ b : Basis (Fin n) K R, ∀ i, b i = x ^ i.val := by
  obtain ⟨b,hb⟩ := hx.basis_mod (k := K) (fun _ : Unit => (1 : R))
    (by
      intro g hg i
      simp [Algebra.smul_def] at hg
      by_contra h
      exact hne (isUnit_of_dvd_unit hg ((isUnit_iff_ne_zero.mpr h).map _)))
    (fun a => by obtain ⟨c,hc⟩ := ha a; exact ⟨fun _ => c, by simp [Algebra.smul_def,hc]⟩)
  exact ⟨b.reindex (Equiv.punitProd _), by intro; rw [Basis.reindex_apply, hb, one_mul]; rfl⟩

end IsPowFlat


namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace BFlag

variable {X S : Scheme.{0}} {b : Side} {m n : ℕ}

abbrev xK (F : BFlag X) (b : Side) (m n : ℕ) :=
  (F.inc b m n).rawMap F.x

abbrev axisK (F : BFlag X) (b : Side) (m n : ℕ) :=
  (F.κι b m n).rawMap (F.axisD b m)

theorem nonunit_xK (F : BFlag X) (p : F.K b m n) : ¬ IsUnit (F.xK b m n p) := by
  rw [xK, Scheme.Hom.rawMap_apply, isUnit_map_iff]
  exact F.nonunit_D (F.κι b m n p)

namespace Over

variable {F : BFlag X} {π : X ⟶ S} {d : ℕ} (h : F.Over π d)
include h

theorem powFlat_xK (p : F.K b m n) :
    IsPowFlat ((F.K b m n).Os p) (F.xK b m n p) m := by
  rw [xK, inc, Scheme.Hom.comp_rawMap, RingHom.comp_apply, Scheme.Hom.rawMap_apply]
  exact ((F.hypD m).powFlat_scalar h.x_regular _).mod_regular
    ((h.axisD_regular b m _).pow n)
    (SurjectiveOnStalks.stalkMap_surjective (F.κι b m n) p)
    ((F.hypK b m n).mapOs_zero_iff p)

theorem powFlat_axisK (p : F.K b m n) :
    IsPowFlat ((F.K b m n).Os p) (F.axisK b m n p) n :=
  (F.hypK b m n).powFlat_scalar (h.axisD_regular b m) p

end Over
end BFlag


namespace Panel

open BFlag Scheme.Hom

variable {k : Type} [Field k] {d m n : ℕ} (P : Panel k d) {b : Side}

theorem approximate_point {p : P.X} (hx : ¬ IsUnit (P.F.x p))
    (hy : ¬ IsUnit (P.F.axis b p)) (a : P.X.𝒪 p) :
    ∃ (c : k) (u v : P.X.Os p),
      a - P.π.spStalk p c = P.F.x p * u + P.F.axis b p * v := by
  obtain ⟨p, rfl⟩ := (P.F.range_inc zero_lt_one zero_lt_one _).mpr ⟨hx,hy⟩
  obtain ⟨c,hc⟩ := (P.bijective_simple p).surjective ((P.F.inc ..).mapOs p a)
  rw [πK, πD, ← Category.assoc, comp_spStalk] at hc
  refine ⟨c, ?_⟩
  have := P.F.inc_mapOs_zero p (a - P.π.spStalk _ c)
  rw [pow_one, pow_one] at this
  exact this.mp ((map_sub ..).trans (sub_eq_zero.mpr hc.symm))

abbrev algebraK (p : P.K b m n) : Algebra k ((P.K b m n).Os p) :=
  ((P.πK b m n).spStalk p).toAlgebra


private theorem basisX (p : P.K b m 1) :
    letI := P.algebraK p
    ∃ B : Basis (Fin m) k ((P.K b m 1).Os p),
      ∀ i, B i = P.F.xK b m 1 p ^ i.val := by
  let := P.algebraK p
  refine (P.surface.powFlat_xK p).basis_field (P.F.nonunit_xK p) ?_
  intro a
  let f := P.F.inc b m 1
  obtain ⟨a,ha⟩ := (show Function.Surjective (f.mapOs p) from
    SurjectiveOnStalks.stalkMap_surjective f p) a
  obtain ⟨c,u,v,hc⟩ := P.approximate_point (p := f p)
    (P.F.nonunit_D (P.κι b m 1 p)) (P.F.nonunit_K p) a
  have hy : f.mapOs p (P.F.axis b _) = 0 :=
    (P.F.inc_mapOs_zero ..).mpr ⟨0,1,by rw [pow_one, mul_one, mul_zero, zero_add]⟩
  have hsc : algebraMap k ((P.K b m 1).Os p) c = f.mapOs p (P.π.spStalk _ c) := by
    change (P.πK b m 1).spStalk p c = _
    rw [πK, πD, ← Category.assoc, comp_spStalk]
    rfl
  refine ⟨c, f.mapOs p u, ?_⟩
  rw [← ha, hsc, ← map_sub, hc, map_add, map_mul, map_mul, hy, zero_mul, add_zero]
  rfl


theorem exists_basisK (p : P.K b m n) :
    letI := P.algebraK p
    ∃ B : Basis (Fin m × Fin n) k ((P.K b m n).Os p),
      ∀ i, B i = P.F.xK b m n p ^ i.1.val * P.F.axisK b m n p ^ i.2.val := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h => (P.F.hypK b m n).nonunit p (by
    subst n
    rw [Pi.pow_apply, pow_zero]
    exact isUnit_one)
  let f : P.K b m 1 ⟶ P.K b m n := (P.D m).thickIncl _ hn
  have hf : f ≫ P.κι b m n = P.κι b m 1 := (P.D m).cutIncl_ι _
  have hj : f.IsHypersurface (P.F.axisK b m n) :=
    (show (P.κι b m 1).IsHypersurface (P.F.axisD b m) from
      pow_one (P.F.axisD b m) ▸ P.F.hypK b m 1).factor hf
  obtain ⟨p,rfl⟩ := (hj.surjective_of_powFlat (fun q => P.surface.powFlat_axisK q)).1 p
  let := P.algebraK p
  let := P.algebraK (f p)
  obtain ⟨B,hB⟩ := P.basisX p
  let φ : (P.K b m n).Os (f p) →ₐ[k] (P.K b m 1).Os p := ⟨f.mapOs p, by
    intro c
    change f.mapOs p ((P.πK b m n).spStalk (f p) c) = (P.πK b m 1).spStalk p c
    rw [show P.πK b m 1 = f ≫ P.πK b m n by simp [πK, ← hf], comp_spStalk f]
    rfl⟩

  refine (P.surface.powFlat_axisK (f p)).basis_lift φ (hj.mapOs_zero_iff p)
    B (fun i => P.F.xK b m n (f p) ^ i.val) ?_
  intro i
  have e : f.rawMap (P.F.xK b m n) = P.F.xK b m 1 := by
    rw [xK, ← RingHom.comp_apply, ← comp_rawMap, inc, ← Category.assoc, hf]
  rw [hB, map_pow, ← e]
  rfl

def monomialBasis (p : P.K b m n) :
    letI := P.algebraK p; Basis (Fin m × Fin n) k ((P.K b m n).Os p) :=
  (P.exists_basisK p).choose

theorem monomialBasis_apply (p : P.K b m n) (i) :
    P.monomialBasis p i =
      P.F.xK b m n p ^ i.1.val * P.F.axisK b m n p ^ i.2.val :=
  (P.exists_basisK p).choose_spec i

end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
