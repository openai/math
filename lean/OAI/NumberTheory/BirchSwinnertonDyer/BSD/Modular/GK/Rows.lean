module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GK.Component
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GK.Flat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Width
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tidy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Supplying row witnesses

First study flatness under dilations and scalings. This gives the local
step for the Hecke argument, and the coefficient estimate: scaling by
slightly less than one annihilates any sufficiently flat class, by the
inverse function theorem on the disk as Cp-Banach algebra.

Build the Root of Component from a suitable series f. Its archimedean
conjugates are supposed to be unramified p-th powers of holomorphic
functions with the appropriate shear invariance. We also require that f
itself (not necessarily its root) has algebraic coefficients with
bounded denominators. We bootstrap qualitative disk Kummer conditions
(on all conjugates) to the row counting inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace GK
open Geo GF Common Disk
open scoped LaurentSeries

variable {p : Nat.Primes}

local notation "ι" => algebraMap (Disk p) (DiskFrac p)
local notation "L" => DiskFrac.complexLaur

/-! ### Dilation and scaling -/

variable {H : Subgroup (Gq p)} {d : ℕ} {x : Wild p}

section Scale
variable (c : ℂˣ) (hc : ‖atPlace p c‖ ≤ 1)

lemma Defect.scale {a : Cp p} (h : Defect H d x a) :
    Defect ⊥ d (Kum.map (DiskFrac.rotate c hc) x) (a * (atPlace p c)^d) := by
  obtain ⟨u,g,rfl,r,_⟩ := h
  refine ⟨rotate c hc u, ⟨(norm_rotate_le _ _ _).trans g.norm,
    by simp [coeff_rotate, g.coeff_zero], ?_⟩, coeff_rotate .., ?_, ?_⟩
  · intro i hi hd
    rw [coeff_rotate, g.vanish _ hi hd, zero_mul]
  · rw [← DiskFrac.rotate_disk]
    exact r.map _
  · simp

lemma Flat.scale_near (h : Flat H d x) :
    ∃ v, (Kum.map (DiskFrac.rotate c hc) x).Rep (ι v) ∧ ‖v-1‖ ≤ ‖atPlace p c‖^d := by
  obtain ⟨_,u,g,_,r,_⟩ := h
  refine ⟨rotate c hc u, DiskFrac.rotate_disk c hc u ▸ r.map _, Disk.norm_le.mpr fun i => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp [coeff_rotate, g.coeff_zero, coeff_one]
  rw [map_sub, coeff_one, _root_.ite_eq_right hi.ne', sub_zero, coeff_rotate]
  rcases lt_or_ge i d with l|l
  · rw [g.vanish i hi l, zero_mul, norm_zero]; positivity
  · rw [norm_mul, norm_pow]
    apply le_trans _ (pow_le_pow_of_le_one (norm_nonneg _) hc l)
    exact mul_le_of_le_one_left (by positivity) ((norm_coeff_le _ _).trans g.norm)

end Scale

variable (n : ℕ) [NeZero n]

lemma Flat.dilate (h : Flat H d x) :
    Flat ⊥ (d*n) (Kum.map (DiskFrac.dilate n) x) := by
  obtain ⟨_,u,g,_,r,_⟩ := h
  refine ⟨_, Disk.dilate n u, ?_, rfl, DiskFrac.dilate_disk n u ▸ r.map _, by simp⟩
  constructor
  · rw [norm_dilate]
    exact g.norm
  · simp [coeff_dilate, g.coeff_zero]
  intro i hi hd
  rw [coeff_dilate]
  split
  · exact g.vanish _ (Nat.div_pos (Nat.le_of_dvd hi ‹_›) (NeZero.pos n))
      ((Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr hd)
  · rfl

lemma Flat.dilate_step (h : Flat H d x) (hd : 0 < d) (hn : 1 < n) :
    Flat ⊥ (d+1) (Kum.map (DiskFrac.dilate n) x) :=
  (h.dilate n).mono (Nat.succ_le_of_lt (by simpa using mul_lt_mul_of_pos_left hn hd))

lemma rot_norm {c : ℂˣ} {m : ℕ} (hc : (c : ℂ)^m = 1) (hm : 0 < m) :
    ‖atPlace p c‖ ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) hm.ne',
    ← norm_pow, ← map_pow, hc, map_one, norm_one]

/-- Descent step for GKdim. Think c the spins at Hecke neighbors, all of order dividing d;
the total sum of spun classes matches a combination of dilated flat classes and so already
has improved flatness. Hence the original has improved flatness. -/
lemma Flat.step_rotate [IsIntegrallyClosed (Disk p)]
    {T : Type*} [Fintype T] (h : Flat H d x) (hd : 0 < d)
    (ht : ¬ p.val ∣ Fintype.card T)
    (c : T → ℂˣ) (hc : ∀ i, (c i : ℂ)^d = 1)
    (r : Flat ⊥ (d+1)
      (∑ i, Kum.map (DiskFrac.rotate (c i) (rot_norm (hc i) hd)) x)) :
    Flat H (d+1) x := by
  obtain ⟨a,h⟩ := h
  apply h.step hd
  have e (i : T) :
      Defect ⊥ d (Kum.map (DiskFrac.rotate (c i) (rot_norm (hc i) hd)) x) a := by
    simpa only [← map_pow, hc, map_one, mul_one] using h.scale (c i) (rot_norm (hc i) hd)
  have near := (Defect.sum Finset.univ _ (fun _ => a) hd (fun i _ => e i)).near
    (r.defect_zero hd) hd
  rwa [sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul,
    norm_char_unit _ ht, one_mul] at near

/-! ### Coefficient bound -/

open Real Filter Topology

variable [IsIntegrallyClosed (Disk p)]

lemma zero_class_bound {m : ℕ} {w : ℂ⸨X⸩} {u : Disk p}
    (hm : 0 < m) (hr : (0 : Kum m (DiskFrac p)).Rep (ι u))
    (he : L (ι u) = w^m) (hn : ‖u‖ ≤ 1) (i : ℕ) :
    ‖atPlace p (w.coeff i)‖ ≤ 1 := by
  have : ∃ t : Disk p, L (ι t) = w := by
    obtain ⟨v,e⟩ := exists_disk_root hr hm
    rw [← e, map_pow, map_pow] at he
    obtain ⟨z,_,ez⟩ := roots_scalar hm he.symm
    refine ⟨algebraMap ℂ _ z * v, ?_⟩
    rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply, AlgHom.commutes, ← ez]
  obtain ⟨t,rfl⟩ := this
  rw [← map_pow, ← map_pow] at he
  rw [DiskFrac.complexLaur_disk', laurent_coeff]
  apply (norm_coeff_le _ _).trans
  rwa [← pow_le_one_iff_of_nonneg (norm_nonneg _) hm.ne', ← norm_pow,
    ← DiskFrac.injective (DiskFrac.complexLaur_injective he)]

omit [IsIntegrallyClosed (Disk p)] in
private lemma disk_root_radius (p : Nat.Primes) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Disk p, ‖u-1‖ < ε → ∃ v, v^p.val = u := by
  have mem : Set.range (fun v : Disk p => v ^ p.val) ∈ 𝓝 (1 : Disk p) := by
    have h := hasStrictFDerivAt_pow (𝕜 := Cp p) (x := (1 : Disk p)) p.val
    rw [← one_pow p.val]
    rw [← h.map_nhds_eq_of_surj]
    · exact range_mem_map
    rw [LinearMap.range_eq_top, one_pow, nsmul_one]
    intro v
    refine ⟨(p.val : Cp p)⁻¹ • v, ?_⟩
    change (p.val : Disk p) * _ = _
    rw [← map_natCast (algebraMap (Cp p) (Disk p)), ← Algebra.smul_def]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr p.property.ne_zero) _
  obtain ⟨ε,e,h⟩ := Metric.mem_nhds_iff.mp mem
  exact ⟨ε,e,fun _ g => h (by simpa only [Metric.mem_ball, dist_eq_norm] using g)⟩

omit [IsIntegrallyClosed (Disk p)] in
private lemma tiny_arg (p : Nat.Primes) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ c : ℂˣ, ‖atPlace p c‖ ≤ 1 ∧ ‖atPlace p c‖^(N^2) < ε ∧
      exp (-((N : ℝ)⁻¹/2)) ≤ ‖atPlace p c‖ := by
  obtain ⟨z,hz,l⟩ := NormedField.exists_norm_lt (Cp p) (lt_min he one_pos)
  obtain ⟨l,l'⟩ := lt_min_iff.mp l
  have t : Tendsto (fun N : ℕ => exp (-((N : ℝ)/2))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ)<2))
  filter_upwards [eventually_gt_atTop 0, t.eventually (ge_mem_nhds hz)]
    with N hn (hl : exp (-((N : ℝ)/2)) ≤ _)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((atPlace p).symm z) (pow_pos hn 2)
  have e : ‖atPlace p a‖^(N^2) = ‖z‖ := by rw [← norm_pow, ← map_pow, ha,
    RingEquiv.apply_symm_apply]
  have h : exp (-((N : ℝ)⁻¹/2)) ≤ ‖atPlace p a‖ := by
    rw [← pow_le_pow_iff_left₀ (exp_pos _).le (norm_nonneg _) (pow_pos hn 2).ne',
      e, ← exp_nat_mul]
    rwa [show ((N^2 : ℕ) : ℝ) * (-((N : ℝ)⁻¹/2)) = -((N : ℝ)/2) by
      push_cast
      field_simp]
  have ha0 : a ≠ 0 := (map_ne_zero _).mp (norm_pos_iff.mp ((exp_pos _).trans_le h))
  exact ⟨Units.mk0 a ha0, (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_pos hn 2).ne').mp
    (e.trans_le l'.le), e.trans_lt l, h⟩

/-- Flat class of depth N² forces the needed mild denominators. -/
def FlatBound (p : Nat.Primes) (N : ℕ) : Prop :=
  ∀ {H : Subgroup (Gq p)} {x : Wild p} {w : ℂ⸨X⸩} {u : Disk p},
    Flat H (N^2) x → x.Rep (algebraMap _ _ u) →
    L (algebraMap _ (DiskFrac p) u) = w^p.val → ‖u‖ ≤ 1 →
    ∀ i : ℕ, ‖atPlace p (w.coeff i)‖ ≤ exp ((i * (N : ℝ)⁻¹)/2)

variable (p)

theorem eventually_flat_bound : ∀ᶠ N in atTop, FlatBound p N := by
  obtain ⟨ε,he,root⟩ := disk_root_radius p
  filter_upwards [tiny_arg p he] with N hc
  obtain ⟨c,hc,ltε,lo⟩ := hc
  intro H x w u hf hr hw hu i
  have z : Kum.map (DiskFrac.rotate c hc) x = 0 := by
    obtain ⟨v,hv,n⟩ := hf.scale_near c hc
    obtain ⟨f,e⟩ := root v (n.trans_lt ltε)
    exact hv.zero_iff.mpr ⟨ι f, by rw [← map_pow, e]⟩
  have r := hr.map (DiskFrac.rotate c hc)
  rw [z, DiskFrac.rotate_disk] at r
  have b := zero_class_bound (w := GF.scale c w) p.property.pos r
    (by rw [← DiskFrac.rotate_disk, DiskFrac.complexLaur_rotate, hw, map_pow])
    ((norm_rotate_le _ _ _).trans hu) i
  rw [scale_coeff, zpow_natCast, map_mul, map_pow, norm_mul, norm_pow] at b
  rw [← div_le_one (exp_pos _), div_eq_mul_inv, ← exp_neg, mul_div_assoc, ← mul_neg, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le lo i) (norm_nonneg _)).trans b

end GK

namespace GK
open Auto GF Geo Common Real Filter
open scoped LaurentSeries MatrixGroups

variable {p : Nat.Primes} {S : Scope} {M N : ℕ} {f : ℂ⸨X⸩}

/-! ### Archimedean realization -/

lemma Law.root {g : Mer} (h : Law N 0 (g^p.val)) : Law (N*p.val) 0 g := by
  constructor
  · intro z
    have l := (Mer.reg_iff _ _).mp (h.hol z)
    rw [map_pow] at l
    apply (Mer.reg_iff _ _).mpr
    by_contra! k
    have a (n : ℕ) : ((Mer.expansion z g)^(n+1)).orderTop < 0 := by
      induction n with
      | zero => simpa using k
      | succ n ih =>
        rw [pow_succ, HahnSeries.orderTop_mul]
        exact (add_le_of_nonpos_right k.le).trans_lt ih
    exact (a (p.val-1)).not_ge (by rwa [Nat.sub_add_cancel p.property.pos])
  · obtain ⟨c,hc,e⟩ := roots_scalar p.property.pos
      (x := Mer.slash (GQ.int (shear N)) g) (y := g) (by rw [← map_pow, h.eqn, pow_zero, one_mul])
    have h0 : shear 0 = 1 := by
      apply mul_left_cancel (a := shear 0)
      rw [← shear_add, add_zero, mul_one]
    have nx (n : ℕ) :
        Mer.slash (GQ.int (shear (N*n))) g = algebraMap _ _ (c^n) * g := by
      induction n with
      | zero => simp [h0, Mer.slash_one]
      | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one, shear_add, map_mul, Mer.slash_mul, ih, map_mul,
          AlgEquiv.commutes, e, pow_succ, map_mul, mul_assoc]
    rw [Nat.cast_mul, nx, hc, map_one, pow_zero]

def Steady (S : Scope) (w : ℂ⸨X⸩) : Prop := ∀ σ ∈ S.grp, coeffMap σ w = w

lemma Steady.coeff (h : Steady S f) (i : ℤ) : S.Const (f.coeff i) := by
  intro σ hσ
  rw [← coeffMap_coeff, h σ hσ]

abbrev integers : Subring ℂ := (integralClosure ℤ ℂ).toSubring

/-- Archimedean realization at each conjugate. -/
structure Hosts (S : Scope) (p : Nat.Primes) (M N : ℕ) (f : ℂ⸨X⸩) : Prop where
  steady : Steady S f
  lead : f.leadingCoeff = 1
  clear : ∃ r : ℕ, 0 < r ∧ CoeffIn integers (r * f)
  arch (σ : CA) : ∃ t : ℂ⸨X⸩, t^p.val = coeffMap σ f ∧
    ∃ g : Mer, g.HasQ M t ∧ Law N 0 g

lemma Hosts.radical (h : Hosts S p M N f) :
    ∃ t, t^p.val = f ∧ Steady S t := by
  obtain ⟨u,eu,_⟩ := h.arch 1
  rw [show coeffMap 1 f = f by ext; simp] at eu
  have hp (n : ℕ) : (u^n).leadingCoeff = u.leadingCoeff^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ih]
  have lead : u.leadingCoeff^p.val = 1 := by rw [← hp, eu, h.lead]
  have l0 : u.leadingCoeff ≠ 0 := fun e => by
    rw [e, zero_pow p.property.ne_zero] at lead
    exact zero_ne_one lead
  let t := algebraMap _ ℂ⸨X⸩ u.leadingCoeff⁻¹ * u
  have lt : t.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_mul, lead_c, inv_mul_cancel₀ l0]
  have et : t^p.val = f := by
    rw [mul_pow, ← map_pow, inv_pow, lead, inv_one, map_one, one_mul, eu]
  exact ⟨t,et,fun σ hσ =>
    roots_unique p.property.pos (by rw [← map_pow, et, h.steady σ hσ])
      (by rw [lead_gal, lt, map_one])⟩

lemma Hosts.seen (h : Hosts S p M N f) {t : ℂ⸨X⸩} (ht : t^p.val = f)
    (hn : 0 < N) (r : ℕ) (σ : CA) :
    ∃ B, Seen M N 0 (coeffMap σ (r*t)) (exp B) := by
  obtain ⟨u,eu,g,q,l⟩ := h.arch σ
  obtain ⟨c,_,e⟩ := roots_scalar p.property.pos (x := coeffMap σ t) (y := u)
    (by rw [eu, ← map_pow, ht])
  rw [map_mul, map_natCast, e, ← mul_assoc, ← map_natCast (algebraMap ℂ ℂ⸨X⸩), ← map_mul]
  refine Seen.of_law ((Mer.q_const q.pos _).mul q) ⟨(Mer.hol_const _).mul l.hol, ?_⟩ hn
  rw [map_mul, AlgEquiv.commutes, l.eqn, pow_zero, one_mul, one_mul]

/-! ### Disk realization -/

variable {q : Nat.Primes}

local notation "L" => DiskFrac.complexLaur

/-- f belongs to disk fractions and represents x there. -/
def Reports (f : ℂ⸨X⸩) (x : Kum p (DiskFrac q)) : Prop :=
  ∃ a, x.Rep a ∧ L a = f

lemma Reports.times_power {x : Kum p (DiskFrac q)} (h : Reports f x)
    (z : DiskFrac q) (hz : z ≠ 0) :
    Reports ((L z)^p.val * f) x := by
  obtain ⟨a,r,rfl⟩ := h
  refine ⟨z^p.val * a, ?_, by rw [map_mul, map_pow]⟩
  simpa [Kum.kill] using ((Kum.rep_unit p hz.isUnit.unit).pow p.val).add r

lemma Steady.disk (h : Steady S f) (hi : CoeffIn integers f)
    (hn : 0 ≤ f.orderTop) (σ : CA) (q : Nat.Primes) :
    ∃ u : Disk q, L (algebraMap _ (DiskFrac q) u) = coeffMap σ f ∧ ‖u‖ ≤ 1 := by
  have inorm (i : ℤ) : ‖atPlace q ((coeffMap σ f).coeff i)‖ ≤ 1 := by
    have : IsIntegral ℤ (atPlace q ((coeffMap σ f).coeff i)) := by
      rw [coeffMap_coeff]
      exact (show IsIntegral ℤ _ from hi i).map (σ.trans (atPlace q)).toRingHom.toIntAlgHom
    obtain ⟨y,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (this.tower_top (A := LocalInt (Cp q)))
    rw [← e]
    exact y.2
  have tidy : Tidy q (coeffMap σ f) := RelTB.of_totallyBounded ((S.tb q 1).subset (by
    rintro _ ⟨i,rfl⟩
    refine ⟨?_, inorm i⟩
    simpa only [coeffMap_coeff] using ((h.coeff i).conj σ).here q))
  obtain ⟨u,e⟩ := tidy.disk (by rwa [coeffMap_order])
  exact ⟨u, (DiskFrac.complexLaur_disk' u).trans e, Disk.norm_le_laurent.mpr (by rw [e]; exact inorm)⟩

/-- All conjugates represent sufficiently flat classes. -/
structure Pass (S : Scope) (p : Nat.Primes) (N : ℕ) (f : ℂ⸨X⸩) : Prop where
  away (q : Nat.Primes) : q ≠ p → ∀ σ : CA,
    Reports (coeffMap σ f) (0 : Kum p (DiskFrac q))
  wild (σ : CA) : ∃ x : Wild p, Reports (coeffMap σ f) x ∧
    Flat (S.localGrp p) (scale N ^ 2) x

lemma Pass.times_power (h : Pass S p N f) {b : ℂ⸨X⸩}
    (hb : b ≠ 0)
    (he : ∀ q (σ : CA), ∃ z : DiskFrac q, L z = coeffMap σ b) :
    Pass S p N (b^p.val * f) := by
  have aux {q} {σ : CA} {x : Kum p (DiskFrac q)} (hx : Reports (coeffMap σ f) x) :
      Reports (coeffMap σ (b^p.val * f)) x := by
    obtain ⟨z,e⟩ := he q σ
    rw [map_mul, map_pow, ← e]
    refine hx.times_power _ ?_
    intro hz
    exact (map_ne_zero (coeffMap σ)).mpr hb (by rw [← e, hz, map_zero])
  constructor
  · exact fun _ n σ => aux (h.away _ n σ)
  · intro σ
    obtain ⟨x,r,k⟩ := h.wild σ
    exact ⟨x,aux r,k⟩

variable [∀ q : Nat.Primes, IsIntegrallyClosed (Disk q)]

lemma Pass.small {w : ℂ⸨X⸩} (h : Pass S p N (w^p.val))
    (hn : 0 ≤ w.orderTop) (hs : Steady S w)
    (hi : CoeffIn integers (w^p.val)) (bound : FlatBound p (scale N)) :
    Small S p N w := by
  have nn (k : ℕ) : 0 ≤ (w^k).orderTop := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, HahnSeries.orderTop_mul]; exact add_nonneg ih hn
  have st : Steady S (w^p.val) := fun σ hσ => by rw [map_pow, hs σ hσ]
  have aux {q} {σ : CA} {x : Kum p (DiskFrac q)}
      (r : Reports (coeffMap σ (w^p.val)) x) :
      ∃ u : Disk q, x.Rep (algebraMap _ _ u) ∧
        L (algebraMap _ (DiskFrac q) u) = coeffMap σ w ^ p.val ∧ ‖u‖ ≤ 1 := by
    obtain ⟨a,ra,ea⟩ := r
    obtain ⟨u,e,n⟩ := st.disk hi (nn _) σ q
    exact ⟨u, (DiskFrac.complexLaur_injective (ea.trans e.symm)) ▸ ra, e.trans (map_pow _ _ _), n⟩
  refine ⟨hn,hs,?_,?_⟩
  · intro q ne σ i
    obtain ⟨u,r,e,n⟩ := aux (h.away q ne σ)
    rw [← coeffMap_coeff]
    exact zero_class_bound p.property.pos r e n i
  · intro σ i
    obtain ⟨x,r,k⟩ := h.wild σ
    obtain ⟨u,r,e,n⟩ := aux r
    rw [← coeffMap_coeff]
    exact bound k r e n i

variable [NeZero M]

/-- A ticket-like input with the disk conditions gives a suitable radical,
after scaling by a nonzero integer. -/
theorem Hosts.root (h : Hosts S p M N f) (pass : Pass S p N f)
    (bound : FlatBound p (scale N)) (hn : 0 < N) :
    ∃ r : ℕ, 0 < r ∧ ∃ w, w^p.val = (r : ℂ⸨X⸩)^p.val * f ∧ Root S p M N w := by
  have : CharZero ℂ⸨X⸩ := charZero_of_injective_ringHom (algebraMap ℂ ℂ⸨X⸩).injective
  obtain ⟨r,r0,i⟩ := h.clear
  obtain ⟨t,e,st⟩ := h.radical
  let w := r*t
  have ew : w^p.val = (r : ℂ⸨X⸩)^p.val * f := by rw [mul_pow, e]
  have sw : Steady S w := fun σ hσ => by rw [map_mul, map_natCast, st σ hσ]
  refine ⟨r,r0,w,ew,sw,h.seen e hn r,?_⟩
  have iw : CoeffIn integers (w^p.val) := by
    rw [ew, show (r : ℂ⸨X⸩)^p.val = r^(p.val-1) * (r : ℂ⸨X⸩) by
      rw [← pow_succ, Nat.sub_add_cancel p.property.pos], mul_assoc]
    exact ((CoeffIn.natCast _).pow _).mul i
  have pw : Pass S p N (w^p.val) := by
    rw [ew]
    exact pass.times_power (Nat.cast_ne_zero.mpr r0.ne')
      (fun q σ => ⟨r, by rw [map_natCast, map_natCast]⟩)
  filter_upwards [row_nonneg M w] with k hnn b
  have g := good_basisRow M b
  refine Pass.small ?_ (hnn b) (fun σ hσ => ?_) ?_ bound
  · rw [mul_pow, mul_comm]
    exact pw.times_power g.ne fun q σ => by rw [g.fixed]; exact (good_tidy q g).1.frac
  · rw [map_mul, sw σ hσ, g.fixed]
  · rw [mul_pow]
    exact iw.mul ((g.integral.mono bot_le).pow _)

/-- Uniform bound to use once sufficiently many flatness conditions are imposed. -/
def TerminalBound (S : Scope) (p : Nat.Primes) (M N : ℕ) [NeZero M] : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (Y : Type) [Finite Y] (x : Y → Kum p A)
      (T : Type) [Finite T] (f : T → A →ₐ[ℂ] ℂ⸨X⸩),
    Function.Injective x →
    (∀ a : A, ∃ b, a*b*a = a) →
    (∀ a b, (∀ t, f t a = f t b) → a = b) →
    (∀ t, ∃ a, f t a = jSeries M) →
    (∀ y t, ∃ a, (x y).Rep a ∧ Hosts S p M N (f t a) ∧ Pass S p N (f t a)) →
    Nat.card Y ≤ scale N ^ (7 * Nat.card T)

theorem eventually_terminal_bound (S : Scope) (p : Nat.Primes) (M : ℕ) [NeZero M] :
    ∀ᶠ N in atTop, TerminalBound S p M N := by
  filter_upwards [component_bound S p M, scale_top.eventually (eventually_flat_bound p),
    eventually_gt_atTop 0] with N count bound hn
  intro A _ _ Y _ x T _ f hx reg inj j hall
  apply count A Y x T (fun t => (f t).toRingHom) hx reg inj j
  intro y t
  obtain ⟨a,ra,host,pass⟩ := hall y t
  obtain ⟨r,r0,w,e,hw⟩ := host.root pass bound hn
  refine ⟨(r : A)^p.val * a, ?_, w, by rw [e, map_mul, map_pow, map_natCast]; rfl, hw⟩
  have u : IsUnit (r : A) := by
    rw [← map_natCast (algebraMap ℂ A)]
    exact (Nat.cast_ne_zero.mpr r0.ne').isUnit.map _
  simpa [Kum.kill] using ((Kum.rep_unit p u.unit).pow p.val).add ra

end GK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
