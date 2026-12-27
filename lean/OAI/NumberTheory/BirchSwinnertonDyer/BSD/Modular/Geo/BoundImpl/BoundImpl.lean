module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tidy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.Generators

/-!
# Bounded denominators: implementation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open GF Common

namespace BoundImpl

/-! ### Two transports of integral relations -/

section Integral

open Polynomial

variable {R E F₀ K L : Type*}
  [CommRing R] [Field E] [Field F₀] [Algebra R F₀] [Field K]
  [CommRing L] [Algebra L K]

private lemma through (f : E →+* F₀) (g : E →+* K) (x j : E)
    (h : IsIntegral (Algebra.adjoin R ({f j} : Set F₀)) (f x))
    (hj : g j ∈ (algebraMap L K).range)
    (hr : ∀ c : R, ∃ a, f a = algebraMap R F₀ c ∧ g a ∈ (algebraMap L K).range) :
    IsIntegral L (g x) := by
  let A := Algebra.adjoin R ({f j} : Set F₀)
  have lift (y : F₀) (hy : y ∈ A) : ∃ a, f a = y ∧ g a ∈ (algebraMap L K).range := by
    induction hy using Algebra.adjoin_induction with
    | mem y hym =>
      obtain rfl : y = f j := hym
      exact ⟨j,rfl,hj⟩
    | algebraMap y => exact hr y
    | add x y _ _ hx hy =>
      obtain ⟨a,rfl,ha⟩ := hx
      obtain ⟨b,rfl,hb⟩ := hy
      exact ⟨a+b,map_add ..,by rw [map_add]; exact add_mem ha hb⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,rfl,ha⟩ := hx
      obtain ⟨b,rfl,hb⟩ := hy
      exact ⟨a*b,map_mul ..,by rw [map_mul]; exact mul_mem ha hb⟩
  obtain ⟨p,mp,hp⟩ := h
  let p' := p.map (algebraMap A F₀)
  have cl (n) : ∃ a, f a = p'.coeff n ∧ g a ∈ (algebraMap L K).range :=
    lift _ (by rw [show p' = p.map (algebraMap A F₀) from rfl, coeff_map]; exact (p.coeff n).property)
  have hl : p' ∈ lifts f := (lifts_iff_coeff_lifts _).mpr fun n =>
    ⟨_,(cl n).choose_spec.1⟩
  obtain ⟨r,hr',_,mr⟩ := lifts_and_degree_eq_and_monic hl (mp.map _)
  have hk : r.map g ∈ lifts (algebraMap L K) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    rw [coeff_map]
    obtain ⟨a,ha,hg⟩ := cl n
    rwa [show r.coeff n = a from f.injective (by rw [← coeff_map,hr',ha])]
  obtain ⟨s,hs,_,ms⟩ := lifts_and_degree_eq_and_monic hk (mr.map g)
  have rx : r.eval x = 0 := f.injective (by
    rw [map_zero,←eval_map_apply,hr']
    dsimp only [p']
    rw [eval_map,hp])
  exact ⟨s,ms,by rw [←eval_map,hs,eval_map_apply,rx,map_zero]⟩

private lemma cleared (f : E →+* F₀) (g : E →+* K) (x j : E) (M : Submonoid L)
    (hn : ∀ m : M, algebraMap L K m ≠ 0)
    (h : IsIntegral (Algebra.adjoin R ({f j} : Set F₀)) (f x))
    (hj : ∃ m : M, algebraMap L K m * g j ∈ (algebraMap L K).range)
    (hr : ∀ c : R, ∃ a, f a = algebraMap R F₀ c ∧
      ∃ m : M, algebraMap L K m * g a ∈ (algebraMap L K).range) :
    ∃ m : M, IsIntegral L (algebraMap L K m * g x) := by
  let S := Localization M
  have un (m : M) : IsUnit (algebraMap L K m) := (hn m).isUnit
  let d : S →+* K := IsLocalization.lift un
  let := d.toAlgebra
  let : IsScalarTower L S K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq un a).symm
  have l (z : K) (hz : ∃ m : M, algebraMap L K m * z ∈ (algebraMap L K).range) :
      z ∈ (algebraMap S K).range := by
    obtain ⟨m,y,hy⟩ := hz
    refine ⟨IsLocalization.mk' S y m, mul_left_cancel₀ (hn m) ?_⟩
    rw [←hy, IsScalarTower.algebraMap_apply L S K m, ← map_mul,
        IsLocalization.mk'_spec', ← IsScalarTower.algebraMap_apply]
  obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M _
    (through f g x j h (l _ hj) (fun c => by
      obtain ⟨a,e,hz⟩ := hr c
      exact ⟨a,e,l _ hz⟩))
  exact ⟨m,by rw [←Algebra.smul_def]; exact hm⟩

end Integral

/-! ### Arithmetic-to-local bounds on coefficients -/

open scoped LaurentSeries IntermediateField
variable (q : Nat.Primes)

private lemma local_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x : K} (h : IsIntegral (LocalInt K) x) : ‖x‖ ≤ 1 := by
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact y.property

private lemma at_le {x : ℂ} (h : IsIntegral ℤ x) : ‖atPlace q x‖ ≤ 1 :=
  local_le (h.map_of_comp_eq (algebraMap _ _) (atPlace q).toRingHom (Subsingleton.elim ..))

private lemma cyclo (N : ℕ) [NeZero N] (s : ℂ⸨X⸩)
    (hc : ∀ i, s.coeff i ∈ ℚ⟮qp N 1⟯)
    (hi : ∀ i, IsIntegral ℤ (s.coeff i)) :
    Tidy q s := by
  constructor
  · exact isBounded_iff_forall_norm_le.mpr ⟨1,by rintro _ ⟨i,rfl⟩; exact at_le q (hi _)⟩
  · obtain ⟨x,hx⟩ := (mem_range_qbarComplex _).mpr
      ((qp_primitive N).isIntegral (NeZero.pos _)).tower_top.isAlgebraic
    let K := approximant q {x}
    have mem : atPlace q (qp N 1) ∈ K := by
      rw [←hx,atPlace_qbarComplex]
      exact IntermediateField.subset_adjoin _ _ ⟨x,rfl,rfl⟩
    let p : ℂ →ₐ[ℚ] Cp q := { (atPlace q).toRingHom with
      commutes' := fun _ => map_ratCast (atPlace q) _ }
    have le : ℚ⟮qp N 1⟯ ≤ (K.restrictScalars ℚ).comap p :=
      IntermediateField.adjoin_simple_le_iff.mpr mem
    intro ε hε
    refine ⟨_,Set.finite_singleton x, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨atPlace q (s.coeff i),le (hc i), by simpa⟩

/-! ### At fixed level -/

open F DiskFrac

private lemma qmap_frac (N : ℕ) [NeZero N] :
    ∃ g : levelField N →ₐ[ℂ] DiskFrac q, ∀ x, complexLaur (g x) = qmap N x := by
  let K := (complexLaur (q := q)).fieldRange
  let L := K.comap (qmap N)
  let M := L.map (levelField N).val
  have le : levelField N ≤ M := integral_packets N _ (fun u h A _ hi => by
    have l : F.Level (u A) N := h.level_of A
    refine ⟨⟨u A,l⟩, ?_, rfl⟩
    change qmap N _ ∈ K
    rw [qmap_apply]
    exact (cyclo q N _ (h.coeff_mem (A := A) (l.hasQ (NeZero.pos _))) hi).frac)
  apply factor_through _ _ complexLaur_injective
  intro x
  obtain ⟨y,hy,e⟩ := le x.property
  obtain rfl : y = x := Subtype.ext e
  exact hy

private def J (N : ℕ) : levelField N :=
  ⟨j, level_j.mono (one_dvd _)⟩

private lemma good_J (N : ℕ) [NeZero N] :
    Good (qmap N (J N)) ((N:ℤ)*(-1)) := by
  rw [qmap_apply]
  change Good (qexp N j) _
  have he := q_j.dilate N
  rw [one_mul] at he
  rw [qexp_eq he]
  exact good_j.dilate N

private lemma tidy_level [IsIntegrallyClosed (Disk q)]
    (N : ℕ) [NeZero N] (x : levelField N) (h : x.val.Hol) :
    Tidy q (qmap N x) := by
  obtain ⟨g,hg⟩ := qmap_frac q N
  rw [←hg,tidy_iff]
  have hj : Tidy q (complexLaur (g (J N))) := by
    rw [hg]; exact (good_tidy q (good_J N)).1
  let f := (levelField N).val.toRingHom
  let M := Submonoid.powers (Disk.X (q := q))
  let k := algebraMap (Disk q) (DiskFrac q)
  have c : ∃ m : M, IsIntegral (Disk q) (k m * g x) := by
    refine cleared f g.toRingHom x (J N) M (R := ℂ) ?_ h.integral ?_ ?_
    · rintro ⟨_,n,rfl⟩
      apply norm_pos_iff.mp
      change 0 < ‖algebraMap _ _ (Disk.X ^ n)‖
      simp
    · obtain ⟨n,y,e⟩ := (tidy_iff _).mp hj
      exact ⟨⟨_,n,rfl⟩,y,e⟩
    · intro a
      refine ⟨algebraMap _ _ a, rfl, 1, algebraMap _ _ a, ?_⟩
      change _ = algebraMap _ _ (1 : Disk q) * g _
      rw [map_one,one_mul,g.commutes,← IsScalarTower.algebraMap_apply]
  obtain ⟨⟨_,n,rfl⟩,hm⟩ := c
  exact ⟨n, IsIntegrallyClosed.isIntegral_iff.mp hm⟩

lemma tidy [IsIntegrallyClosed (Disk q)] {d : ℕ} {f : F} (h : f.Hol)
    {s : ℂ⸨X⸩} (hs : f.mer.HasQ d s) :
    Tidy q s := by
  obtain ⟨N,hN,l⟩ := f.level
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero d := ⟨hs.pos.ne'⟩
  have ht := tidy_level q (d*N) ⟨f,l.mono (dvd_mul_left ..)⟩ h
  rw [qmap_apply] at ht
  change Tidy _ (qexp _ f) at ht
  rwa [qexp_eq (hs.dilate N),Tidy.dilate_iff] at ht

lemma fraction [IsIntegrallyClosed (Disk q)] {d : ℕ} {f : F}
    {s : ℂ⸨X⸩} (hs : f.mer.HasQ d s) :
    ∃ x : DiskFrac q, complexLaur x = s := by
  obtain ⟨p,hp,h⟩ := f.clear
  let a := Polynomial.aeval j p
  have ha : a.Level d := (level_one.mpr (slash_aeval p)).mono (one_dvd _)
  let t := qexp d a
  have ht : a.mer.HasQ d t := ha.hasQ hs.pos
  have ne : t ≠ 0 := fun he =>
    hp (transcendental_iff_injective.mp transcendental_j (by
      rw [map_zero]
      exact (map_eq_zero _).mp (ht.zero_iff.mpr he)))
  obtain ⟨y,hy⟩ := (tidy q (hol_aeval p) ht).frac
  have hs' : (a*f).mer.HasQ d (t*s) := by rw [map_mul]; exact ht.mul hs
  obtain ⟨z,hz⟩ := (tidy q h hs').frac
  exact ⟨z/y, by rw [map_div₀,hy,hz,mul_div_cancel_left₀ _ ne]⟩

/-! ### Global denominator -/

private abbrev Entire (f : F) : Prop :=
  IsIntegral (Algebra.adjoin ℤ ({j} : Set F)) f

private lemma entire_multiple {f : F} (h : f.Hol)
    (ha : IsAlgebraic (RatFunc ℚ) f) :
    ∃ c : ℕ, 0 < c ∧ Entire (c * f) := by
  let L := Algebra.adjoin ℤ ({j} : Set F)
  let M : Submonoid L := {
    carrier := { x | ∃ n : ℕ, 0 < n ∧ (n : L) = x }
    one_mem' := ⟨1,Nat.one_pos,Nat.cast_one⟩
    mul_mem' := by
      rintro _ _ ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩
      exact ⟨_,Nat.mul_pos hm hn,Nat.cast_mul ..⟩
  }
  have step : ∃ m : M, Entire (algebraMap L F m * f) := by
    refine cleared (.id _) (.id _) f j M ?_ (h.integralQ ha) ?_ ?_
    · rintro ⟨_,n,hn,rfl⟩
      change algebraMap L F n ≠ 0
      simp [hn.ne']
    · refine ⟨1,⟨j,Algebra.subset_adjoin (Set.mem_singleton _)⟩,?_⟩
      rw [OneMemClass.coe_one,map_one,one_mul]; rfl
    · intro r
      refine ⟨_,rfl,⟨r.den,r.den,r.den_pos,rfl⟩,r.num,?_⟩
      change algebraMap L F r.num = algebraMap L F r.den * algebraMap ℚ F r
      rw [map_intCast,map_natCast]
      simpa only [map_mul,map_intCast,map_natCast] using
        congrArg (algebraMap ℚ F) (Rat.den_mul_eq_num r).symm
  obtain ⟨⟨_,n,hn,rfl⟩,hs⟩ := step
  change Entire (algebraMap L F n * f) at hs
  rw [map_natCast] at hs
  exact ⟨n,hn,hs⟩

private lemma entire_gal {f : F} (hf : Entire f) (σ : ℂ ≃+* ℂ) :
    Entire (gal σ f) := by
  refine through (.id _) (gal σ).toRingHom f j hf ?_ ?_
  · change gal σ j ∈ _
    rw [gal_j]
    exact ⟨⟨j, Algebra.subset_adjoin (Set.mem_singleton _)⟩,rfl⟩
  · intro c
    refine ⟨_,rfl,c,?_⟩
    rw [map_intCast]
    exact (map_intCast _ c).symm

private lemma entire_bound_level [IsIntegrallyClosed (Disk q)]
    (N : ℕ) [NeZero N] (x : levelField N) (h : x.val.Hol) (hx : Entire x.val) (i : ℤ) :
    ‖atPlace q ((qmap N x).coeff i)‖ ≤ 1 := by
  obtain ⟨g,hg⟩ := qmap_frac q N
  rw [← hg]
  have tx : Tidy q (complexLaur (g x)) := hg x ▸ tidy_level q N x h
  refine (norm_le_tidy tx).mp (local_le ?_) i
  refine through (levelField N).val.toRingHom g.toRingHom x (J N) hx ?_ ?_
  · have hj : ‖g (J N)‖ ≤ 1 := by
      have e := good_J N
      rw [←hg] at e
      exact (norm_le_tidy (good_tidy q e).1).mpr (good_tidy q e).2
    exact ⟨⟨_,hj⟩,rfl⟩
  · intro c
    exact ⟨c,map_intCast ..,c,by rw [map_intCast,map_intCast]⟩

private lemma entire_bound [IsIntegrallyClosed (Disk q)] {d : ℕ} {f : F} (h : f.Hol)
    (hf : Entire f) {s : ℂ⸨X⸩} (hs : f.mer.HasQ d s) (i : ℤ) :
    ‖atPlace q (s.coeff i)‖ ≤ 1 := by
  obtain ⟨N,hN,l⟩ := f.level
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero d := ⟨hs.pos.ne'⟩
  have ht := entire_bound_level q (d*N) ⟨f,l.mono (dvd_mul_left ..)⟩ h hf (N*i)
  rw [qmap_apply] at ht
  rwa [qexp_eq (hs.dilate N),dilate_coeff_mul] at ht

private lemma fixed_int {x : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, σ x = x)
    (hb : ∀ q : Nat.Primes, ‖atPlace q x‖ ≤ 1) : ∃ z : ℤ, (z : ℂ) = x := by
  obtain ⟨r,rfl⟩ := rat_of_fixed x h
  use r.num
  suffices r.den = 1 by exact_mod_cast Rat.coe_int_num_of_den_eq_one this
  by_contra he
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  suffices ∀ q : Nat.Primes, ¬ q.val ∣ r.den from this ⟨_,hp⟩ hd
  intro q hd
  have hi : ‖(r : ℚ_[q])‖ ≤ 1 := by
    rw [← norm_algebraMap' (Cp q),map_ratCast]
    simpa using hb q
  exact (PadicInt.norm_natCast_lt_one_iff (p := q)).mpr hd |>.ne
    (PadicInt.isUnit_iff.mp (PadicInt.isUnit_den r hi))

private lemma integral_orbit {x : ℂ} (ha : IsAlgebraic ℚ x)
    (hb : ∀ q : Nat.Primes, ∀ σ : ℂ ≃+* ℂ, ‖atPlace q (σ x)‖ ≤ 1) :
    IsIntegral ℤ x := by
  let S := Set.range (fun σ : ℂ ≃+* ℂ => σ x)
  have fin : S.Finite := by
    obtain ⟨p,hp,e⟩ := ha
    refine (p.rootSet_finite ℂ).subset ?_
    rintro _ ⟨σ,rfl⟩
    let u : ℂ →ₐ[ℚ] ℂ := { σ.toRingHom with commutes' := fun _ => map_ratCast σ _ }
    exact Polynomial.mem_rootSet.mpr ⟨hp,
      (Polynomial.aeval_algHom_apply u _ _).trans (by rw [e,map_zero])⟩
  refine Orbit.integral fin ⟨1,rfl⟩ (Int.cast_injective) fun n => ?_
  obtain ⟨z,hz⟩ := fixed_int
    (fun σ => Orbit.fixed fin σ (by rintro _ ⟨τ,rfl⟩; exact ⟨σ*τ,rfl⟩) n)
    (fun q => Orbit.coeff_mem fin
      ((localSubring (Cp q)).toSubring.comap (atPlace q).toRingHom)
      (by rintro _ ⟨σ,rfl⟩; exact hb q σ) n)
  exact ⟨z,hz⟩

lemma denominator [∀ q, IsIntegrallyClosed (Disk q)]
    {f : F} (h : f.Hol) {d : ℕ} {s : ℂ⸨X⸩} (hs : f.mer.HasQ d s)
    (ha : ∀ i, IsAlgebraic ℚ (s.coeff i)) :
    ∃ c : ℕ, 0 < c ∧ ∀ i, IsIntegral ℤ (c * s.coeff i) := by
  obtain ⟨c,hc,he⟩ := entire_multiple h ((algebraic_iff_coeff hs).mpr ha)
  have ch : (c*f).Hol := holRing.mul_mem (natCast_mem _ _) h
  have cs : (c*f).mer.HasQ d (algebraMap ℂ _ c * s) := by
    rw [map_mul,map_natCast,← map_natCast (algebraMap ℂ Mer)]
    exact (Mer.q_const hs.pos _).mul hs
  have acl : IsAlgebraic ℚ (c:ℂ) := by
    rw [←map_natCast (algebraMap ℚ ℂ)]
    exact isIntegral_algebraMap.isAlgebraic
  refine ⟨c,hc,fun i => integral_orbit (acl.mul (ha i)) (fun q σ => ?_)⟩
  have b := entire_bound q (ch.gal σ) (entire_gal he σ) (q_gal σ cs) i
  rw [coeffMap_coeff,LaurentSeries.algebraMap_apply] at b
  change ‖atPlace q (σ ((HahnSeries.single 0 (c:ℂ) * s).coeff i))‖ ≤ 1 at b
  rwa [HahnSeries.coeff_single_mul,sub_zero] at b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.BoundImpl
