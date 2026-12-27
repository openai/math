module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Uniform

/-!
# Wild depth in elliptic curves

We characterize positive-depth codimension by unipotent traces,
and by triviality (using monodromy at positive depth).
The latter criterion is independent of auxiliary prime by the
uniform monodromy API + Euler compatibility after local base change.

This justifies independent-rank ramification integrals.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Wild

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Nat (Primes)
open MeasureTheory Module

/-! ## A trace calculation -/

section Two

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Modular

lemma quad (hv : finrank k V = 2) {A : End k V} (hd : LinearMap.det A = 1) :
    A ^ 2 = LinearMap.trace k V A • A - 1 := by
  have : Module.Finite k V := Module.finite_of_finrank_pos (by rw [hv]; decide)
  let b := finBasisOfFinrankEq _ _ hv
  apply (LinearMap.toMatrix b b).injective
  rw [map_sub, map_smul, ← LinearMap.toMatrix_pow, Mat.sq, LinearMap.det_toMatrix, hd,
    LinearMap.trace_eq_matrix_trace _ b, one_smul, LinearMap.toMatrix_one]

lemma nil (hv : finrank k V = 2) {A : End k V} (hd : LinearMap.det A = 1)
    (ht : LinearMap.trace k V A = 2) : IsNilpotent (A - 1) := by
  refine ⟨2, ?_⟩
  rw [pow_two, sub_mul, mul_sub, ← pow_two, quad hv hd, ht, two_smul,
    mul_one, one_mul]
  abel

variable {G : Type*} [Group G] {ρ : Representation k G V} {H : Subgroup G}
  (hv : finrank k V = 2)
  (hd : ∀ g ∈ H, LinearMap.det (ρ g) = 1)
  (ht : ∀ g ∈ H, LinearMap.trace k V (ρ g) = 2)

include hv hd ht

private lemma inverse {g : G} (hg : g ∈ H) :
    ρ (g⁻¹) = 1 + 1 - ρ g := by
  have h := congrArg (· * ρ (g⁻¹)) (quad hv (hd g hg))
  simp only [pow_two, mul_assoc, ht g hg, two_smul, sub_mul, add_mul,
    show ρ g * ρ (g⁻¹) = 1 by rw [← map_mul, mul_inv_cancel, map_one], mul_one,
    one_mul] at h
  rw [h]
  abel

private lemma anti {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    (ρ g - 1) * (ρ h - 1) = -((ρ h - 1) * (ρ g - 1)) := by
  have t := inverse hv hd ht (H.mul_mem hg hh)
  rw [mul_inv_rev, map_mul, map_mul, inverse hv hd ht hg, inverse hv hd ht hh] at t
  linear_combination (norm := noncomm_ring) t

variable [CharZero k]

private lemma triple {g h j : G} (hg : g ∈ H) (hh : h ∈ H) (hj : j ∈ H) :
    (ρ g - 1) * ((ρ h - 1) * (ρ j - 1)) = 0 := by
  let Z := (ρ h - 1) * (ρ j - 1)
  have hc : (ρ g - 1) * Z = Z * (ρ g - 1) := by
    unfold Z; rw [← mul_assoc, anti hv hd ht hg hh, neg_mul, mul_assoc,
      anti hv hd ht hg hj, mul_neg, neg_neg, mul_assoc]
  have ha : (ρ g - 1) * Z = -(Z * (ρ g - 1)) := by
    have hz : Z = (ρ (h*j) - 1) - (ρ h - 1) - (ρ j - 1) := by
      unfold Z; rw [map_mul]; noncomm_ring
    rw [hz, mul_sub, mul_sub,
      anti hv hd ht hg (H.mul_mem hh hj), anti hv hd ht hg hh, anti hv hd ht hg hj]
    simp only [sub_mul]
    abel
  apply (smul_eq_zero.mp (show (2:k) • ((ρ g - 1) * Z) = 0 from ?_)).resolve_left (by norm_num)
  rw [two_smul, ← eq_neg_iff_add_eq_zero]
  rwa [← hc] at ha

omit ht in
lemma trace_test :
    0 < finrank k (inertiaSpace ρ H) ↔ ∀ g ∈ H, LinearMap.trace k V (ρ g) = 2 := by
  have : Module.Finite k V := Module.finite_of_finrank_pos (by rw [hv]; decide)
  rw [finrank_pos_iff]
  constructor
  · intro hn g hg
    obtain ⟨x,hx⟩ := exists_ne (0 : inertiaSpace ρ H)
    have ne : x.val ≠ 0 := fun e => hx (Subtype.ext e)
    have h := DFunLike.congr_fun (quad hv (hd g hg)) x.val
    have hi : ρ g x.val = x.val := x.property ⟨g,hg⟩
    simp only [pow_two, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      End.one_apply, hi] at h
    apply smul_left_injective k ne
    dsimp only
    rw [two_smul]
    exact (eq_sub_iff_add_eq.mp h).symm
  · intro ht
    by_contra hn
    have h' : ∀ v : V, v ≠ 0 → ∃ g ∈ H, (ρ g - 1) v ≠ 0 := by
      intro v hv'
      by_contra! he
      exact hn ⟨⟨⟨v, (mem_inertiaSpace ..).mpr (fun g hg => sub_eq_zero.mp (he g hg))⟩,
        0, fun e => hv' (congrArg Subtype.val e)⟩⟩
    have : Nontrivial V := (finrank_pos_iff).mp (show 0 < finrank k V by omega)
    obtain ⟨v,hv'⟩ := exists_ne (0 : V)
    obtain ⟨j,hj,hj'⟩ := h' v hv'
    obtain ⟨h,hh,hh'⟩ := h' _ hj'
    obtain ⟨g,hg,hg'⟩ := h' _ hh'
    exact hg' (DFunLike.congr_fun (triple hv hd ht hg hh hj) v)

end Two

/-! ## Uniform local monodromy -/

private lemma invar {G k V W : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ)
    (H : Subgroup G) :
    finrank k (inertiaSpace ρ H) = finrank k (inertiaSpace σ H) := by
  refine (e.toLinearEquiv.ofSubmodules _ _ ?_).finrank_eq
  ext x
  obtain ⟨y,rfl⟩ := e.toLinearEquiv.surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_inertiaSpace, mem_inertiaSpace]
  change _ ↔ ∀ g ∈ H, σ g (e y) = e y
  simp only [← e.comm, (show Function.Injective e from e.toLinearEquiv.injective).eq_iff]

variable (E : EC ℚ) {p p' q : Primes}

private noncomputable abbrev loc (v : FPlace ℚ) (p : Primes) :=
  (E.VpRep p).res v.loc

private lemma invloc (v : FPlace ℚ) (S : Subgroup (GalAbs v.Completion))
    (hS : IsOpen (S : Set (GalAbs v.Completion))) (p p' : Primes)
    (hp : (p.val : LocalRes v.Completion) ≠ 0) (hp' : (p'.val : LocalRes v.Completion) ≠ 0) :
    finrank ℚ_[p] (inertiaSpace (loc E v p).ρ (S ⊓ localInertia _)) =
    finrank ℚ_[p'] (inertiaSpace (loc E v p').ρ (S ⊓ localInertia _)) :=
  (invar (E.resVp p v.prolong) _).trans
    (((E.locAV v).finrank_inertia_eq S hS p p' hp hp').trans
      (invar (E.resVp p' v.prolong) _).symm)

private theorem res_ne (hp : p ≠ q) : (p.val : LocalRes (ratPlace q).Completion) ≠ 0 := by
  have := (ratPlace q).charP_localRes
  rw [Ne, CharP.cast_eq_zero_iff _ (ratPlace q).p]
  exact fun hd => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp hd).symm)

private lemma loc_iff (v : FPlace ℚ) (p : Primes) (r : ℝ) :
    v.absUpper r ≤ (E.ρV p).ker ↔ localUpper v.Completion r ≤ (loc E v p).ρ.ker :=
  Subgroup.map_le_iff_le_comap

private lemma independent (hp : p ≠ q) (hp' : p' ≠ q) {r : ℝ} (hr : 0 < r) :
    (ratPlace q).absUpper r ≤ (E.ρV p).ker ↔
    (ratPlace q).absUpper r ≤ (E.ρV p').ker := by
  rw [loc_iff, loc_iff]
  have ht {g} := wild_independent (g := g) (loc E (ratPlace q)) (invloc E _) (res_ne hp) (res_ne hp')
  exact ⟨fun h _ hg => (ht (localUpper_le_wild _ hr hg)).mp (h hg),
    fun h _ hg => (ht (localUpper_le_wild _ hr hg)).mpr (h hg)⟩

private lemma bound (hp : p ≠ q) :
    ∃ r, (ratPlace q).absUpper r ≤ (E.ρV p).ker := by
  obtain ⟨r,hr⟩ := uniform_upper (loc E (ratPlace q)) (invloc E _)
  exact ⟨r,(loc_iff ..).mpr (hr _ (res_ne hp))⟩

private lemma in_inertia (q : Primes) (r : ℝ) :
    (ratPlace q).absUpper r ≤ (ratPlace q).inertia :=
  Subgroup.map_mono (localUpper_le_inertia _ _)

lemma det_inertia (hp : p ≠ q) :
    ∀ g ∈ (ratPlace q).inertia, LinearMap.det (E.ρV p g) = 1 := by
  intro g hg
  rw [E.det_ρV, cyc_inertia _ hp.symm hg, Units.val_one, map_one]

lemma kill (hp : p ≠ q) {r : ℝ} (hr : 0 < r)
    (h : ∀ g ∈ (ratPlace q).absUpper r, LinearMap.trace ℚ_[p] (E.Vp p) (E.ρV p g) = 2) :
    (ratPlace q).absUpper r ≤ (E.ρV p).ker := by
  rw [loc_iff]
  refine positiveUpper_le_ker _ (res_ne hp) hr ?_
  intro g hg
  have hg' : (ratPlace q).loc g ∈ (ratPlace q).absUpper r := ⟨g,hg,rfl⟩
  exact nil (E.finrank_Vp_eq_two p) (det_inertia E hp _ (in_inertia q r hg')) (h _ hg')

/-! ## The integrals -/

private lemma dim_low (hp : p ≠ q) {r : ℝ} (hr : r ≤ 0) :
    E.codimAux p q r = 2 - E.degree q := by
  rw [codimAux, FPlace.absUpper, localUpper_nonpos _ hr,
    Factors.degree_eq_finrank E hp]; rfl

private lemma dim_zero {r : ℝ} (h : (ratPlace q).absUpper r ≤ (E.ρV p).ker) :
    E.codimAux p q r = 0 := by
  rw [codimAux, (Factors.full_space_iff ..).mpr h, E.finrank_Vp_eq_two,
    Nat.cast_ofNat, sub_self]

open scoped Classical in
private lemma dim_high (hp : p ≠ q) {r : ℝ} (hr : 0 < r) :
    E.codimAux p q r = if (ratPlace q).absUpper r ≤ (E.ρV p).ker then 0 else 2 := by
  split_ifs with h
  · exact dim_zero E h
  unfold codimAux
  rw [sub_eq_self, Nat.cast_eq_zero, ← Nat.le_zero, ← Nat.not_lt]
  exact fun ht => h (kill E hp hr ((trace_test (E.finrank_Vp_eq_two p)
    (fun _ hg => det_inertia E hp _ (in_inertia q r hg))).mp ht))

theorem codim_eq (hp : p ≠ q) (r : ℝ) :
    E.codim q r = E.codimAux p q r := by
  classical
  have hx : auxPrime (ratPlace q) ≠ q := auxPrime_ne _
  unfold codim
  rcases le_or_gt r 0 with hr | hr
  · rw [dim_low E hx hr, dim_low E hp hr]
  · rw [dim_high E hx hr, dim_high E hp hr]
    exact if_congr (independent E hx hp hr) rfl rfl

open scoped Classical in
theorem codim_high (hp : p ≠ q) {r : ℝ} (hr : 0 < r) :
    E.codim q r = if (ratPlace q).absUpper r ≤ (E.ρV p).ker then 0 else 2 :=
  (codim_eq E hp r).trans (dim_high E hp hr)

variable (q)

theorem codim_nonneg (r : ℝ) : 0 ≤ E.codim q r := by
  rw [codim, codimAux, sub_nonneg, ← Nat.cast_ofNat (R := ℝ), Nat.cast_le]
  exact (Submodule.finrank_le _).trans (E.finrank_Vp_eq_two _).le

theorem antitone_codim : Antitone (E.codim q) := by
  intro r s h
  rw [codim, codimAux, codimAux, sub_le_sub_iff_left, Nat.cast_le]
  refine Submodule.finrank_mono (fun _ hx g => hx ⟨g,?_⟩)
  have hm : (ratPlace q).absUpper s ≤ (ratPlace q).absUpper r :=
    Subgroup.map_mono (antitone_localUpper _ h)
  exact hm g.property

theorem codim_integrableOn (a : ℝ) : IntegrableOn (E.codim q) (Set.Ioi a) := by
  -- compact-support argument as for Artin codim
  obtain ⟨b,hb⟩ := bound E (p := auxPrime (ratPlace q)) (q := q) (auxPrime_ne _)
  have h : IntegrableOn (E.codim q) (Set.Icc a b) :=
    ((antitone_codim E q).antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
  rintro r ⟨(hr : a < r), hn⟩
  exact le_antisymm ((antitone_codim E q (show b ≤ r from le_of_not_ge fun h' =>
    hn ⟨hr.le,h'⟩)).trans (dim_zero E hb).le) (codim_nonneg ..)

theorem conductorExp_eq :
    E.conductorExp q = 2 - E.degree q + E.swan q := by
  have hr : (-1 : ℝ) ≤ 0 := by norm_num
  have hi := (codim_integrableOn E q (-1)).mono_set
    (Set.Ioc_subset_Ioi_self : Set.Ioc (-1:ℝ) 0 ⊆ _)
  rw [conductorExp, swan, ← Set.Ioc_union_Ioi_eq_Ioi hr,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi
      (codim_integrableOn E q 0)]
  refine congrArg (· + _) ?_
  rw [setIntegral_congr_fun measurableSet_Ioc (f := E.codim q) (g := fun _ => 2 - (E.degree q : ℝ))
      (fun _ h => dim_low E (q := q) (auxPrime_ne _) h.2),
    setIntegral_const, Real.volume_real_Ioc_of_le hr]
  simp

theorem swan_eq_zero {q : Primes} (h : E.degree q ≠ 0) : E.swan q = 0 := by
  obtain ⟨p,hp⟩ := exists_ne q
  have ht := (trace_test (E.finrank_Vp_eq_two p) (det_inertia E hp)).mp
    (by rw [← Factors.degree_eq_finrank E hp]; omega)
  unfold swan
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0), integral_zero]
  intro r hr
  rw [codim_eq E hp]
  exact dim_zero E (kill E hp hr (fun _ hg => ht _ (in_inertia q r hg)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Wild
