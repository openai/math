module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Flux
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Hit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Centralize

/-!
# Field layers
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSDSpec.Recovery.Prime

open BSD

/-- Conjugates of the chosen Frobenius. -/
public abbrev wind (p : Nat.Primes) (x : GalAbs ℚ) := x * fro p * x⁻¹

open Common Real Filter

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Places K]
    (i : K →ₐ[ℚ] AlgebraicClosure ℚ)

private abbrev pour := (GalAbs.quotient i).toMonoidHom

private def Dry (M : ℕ) : Prop :=
  ∀ p, Good M p → (ratPlace p).inertia ≤ (pour i).ker

variable {i} {M : ℕ}

private lemma Dry.index (h : Dry i M) {p} (hp : Good M p) :
    ((ratPlace p).over i).ramificationIdx ℚ = 1 :=
  ((ratPlace p).inertia_le_ker_iff i).mp (h _ hp)

private lemma Dry.clear (h : Dry i M) (hM : 0 < M) : Clear K M := by
  refine ⟨hM, ?_⟩
  intro p
  contrapose
  intro hp
  apply (not_dvd_discr_iff_ramificationIdx _ _).mpr
  intro w hw
  have : ((ratPlace p).over i).below ℚ = w.below ℚ := by
    rw [FPlace.below_over,w.below_rat,hw]
  obtain ⟨σ,rfl⟩ := FPlace.exists_smul_eq this
  rw [FPlace.ramificationIdx_smul]
  exact h.index hp

private lemma pinch {F : Type} [Group F] [Finite F] (x : F) :
    Law.coset ⊥ x = Law.point x := by
  classical
  ext y
  simp [Law.coset_apply,Law.point_apply,inv_mul_eq_one,eq_comm]

private lemma Dry.law (h : Dry i M) {p} (hp : Good M p) :
    frobLaw K p 1 = (Law.point (pour i (fro p))).centralize := by
  let w := (ratPlace p).over i
  have bot : w.inertiaOver ℚ = ⊥ := by
    rw [Subgroup.eq_bot_iff_card,FPlace.card_inertiaOver]; exact h.index hp
  have fr : pour i (fro p) = w.frobOver ℚ :=
    (ratPlace p).quotient_arithFrob_of_unramified i (h.index hp)
  rw [frobLaw_eq _ _ _ w ((ratPlace p).below_over i), FPlace.frobDist,
    bot,pinch,zpow_one,fr]

private lemma Dry.lift (h : Dry i M) {p} (hp : Good M p)
    {g : Gal(K/ℚ)} (hg : frobLaw K p 1 g ≠ 0) :
    ∃ x, pour i (wind p x) = g := by
  classical
  rw [h.law hp,Law.centralize,Law.bind_apply,Law.expect_uniform,smul_eq_mul] at hg
  obtain ⟨y,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hg).2
  obtain ⟨x,rfl⟩ := (show Function.Surjective (pour i) from GalAbs.quotient_surjective i) y
  rw [Law.point_map,Law.point_apply] at e
  refine ⟨x,?_⟩
  rw [wind,map_mul,map_mul,map_inv]
  split at e
  · symm
    assumption
  · contradiction

private lemma fix (S : Subgroup (GalAbs ℚ)) [S.Normal]
    (hs : IsOpen (S : Set (GalAbs ℚ))) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (a : F →ₐ[ℚ] AlgebraicClosure ℚ), (pour a).ker = S := by
  obtain ⟨L,h⟩ := GalAbs.exists_quotient_ker_eq S hs
  have gal : IsGalois ℚ L := L.isGalois
  exact ⟨L,inferInstance,NumberField.of_module_finite ℚ L,gal,L.val,h⟩

section Layer

variable {A : Type} [Ring A] [Algebra ℤ_[2] A] [TopologicalSpace A]
    [Module.Finite ℤ_[2] A] [Module.Free ℤ_[2] A]
    [T2Space A] [IsTopologicalAddGroup A] [ContinuousSMul ℤ_[2] A]

public structure Sheet (M d : ℕ) (f : GalAbs ℚ →* A) : Prop where
  pos : 0 < M
  cont : Continuous f
  rank : Module.finrank ℤ_[2] A ≤ d
  ram {p} : Good M p → (ratPlace p).inertia ≤ f.ker

variable {f : GalAbs ℚ →* A} {d : ℕ}

private structure Covers (M d : ℕ) (f : GalAbs ℚ →* A) (j : ℕ)
    (r : GalAbs ℚ →* Gal(K/ℚ)) : Prop where
  surj : Function.Surjective r
  size : Nat.card Gal(K/ℚ) ≤ (2^j)^d
  clear : Clear K M
  near {x y} : r x = r y → Near j (f x) (f y)
  lift {p} (hp : Good M p) {g} (hg : frobLaw K p 1 g ≠ 0) : ∃ x, r (wind p x) = g

private lemma Sheet.cover (h : Sheet M d f) (j : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : Places F)
      (r : GalAbs ℚ →* Gal(F/ℚ)), Covers M d f j r := by
  obtain ⟨F,_,_,_,a,ha⟩ := fix _ (isOpen_veil f h.cont j)
  let := Places.canonical F
  have surj : Function.Surjective (pour a) := GalAbs.quotient_surjective a
  have dry : Dry a M := by
    intro p hp
    rw [ha]
    exact (h.ram hp).trans (ker_le_veil f j)
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,pour a,
    surj,?_,dry.clear h.pos,?_,dry.lift⟩
  · rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ surj).toEquiv,ha]
    exact (veil_size f j).trans (Nat.pow_le_pow_right (by positivity) h.rank)
  · intro x y e
    rw [near_iff, QuotientGroup.eq, ← ha,MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]

/-- All residues hit at the test primes. -/
public lemma Sheet.single {N g : ℕ} (h : Sheet (2*N) (8*g^2) f)
    (hg : 1 ≤ g) (y : GalAbs ℚ) :
    ∃ p, Good (2*N) p ∧ p ≤ width g N ∧
      ∃ x, Near 1 (f y) (f (wind p x)) := by
  obtain ⟨F,_,_,_,_,r,H⟩ := h.cover 1
  have hd : (512 : ℝ) ≤ 2^(8*g^2+1) := by
    rw [show (512:ℝ)=2^9 by norm_num]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith
  have hn : 2*↑(Nat.card Gal(F/ℚ)) ≤ (2:ℝ)^(8*g^2+1) := by
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact_mod_cast (by simpa using H.size : Nat.card Gal(F/ℚ) ≤ 2^(8*g^2))
  obtain ⟨p,hp,hw,e⟩ := hit H.clear _ hd hn (r y)
  obtain ⟨x,hx⟩ := H.lift hp e
  exact ⟨p,hp,hw,x,H.near hx.symm⟩

private lemma cut {s : Finset Nat.Primes} {b : ℝ} (hb : 0 ≤ b)
    (hits : ∀ g, b / Nat.card Gal(K/ℚ) ≤ ∑ p ∈ s, log p * frobLaw K p 1 g)
    (S : Finset Gal(K/ℚ)) (C : ℕ) (hC : Nat.card Gal(K/ℚ) ≤ C * S.card) :
    ∃ u ⊆ s, (∀ p ∈ u, ∃ g ∈ S, frobLaw K p 1 g ≠ 0) ∧
      b ≤ C * ∑ p ∈ u, log p := by
  classical
  let u := s.filter (fun p => ∃ g ∈ S, frobLaw K p 1 g ≠ 0)
  have us : u ⊆ s := Finset.filter_subset ..
  refine ⟨u,us,fun _ hp => (Finset.mem_filter.mp hp).2,?_⟩
  let n : ℝ := Nat.card Gal(K/ℚ)
  have hn : 0 < n := size_pos
  calc
    b ≤ C * S.card * (b/n) := by
      nth_rw 1 [show b=n*(b/n) by field_simp]
      exact mul_le_mul_of_nonneg_right (by unfold n; exact_mod_cast hC) (by positivity)
    _ = C * ∑ _g ∈ S, (b/n) := by simp [mul_assoc]
    _ ≤ _ := ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ g ∈ S, ∑ p ∈ u, log p * frobLaw K p 1 g := by
      apply Finset.sum_le_sum
      intro g hg
      rw [Finset.sum_subset us]
      · exact hits g
      · intro p hp h
        exact mul_eq_zero_of_right _ (by_contra fun e => h (Finset.mem_filter.mpr ⟨hp,g,hg,e⟩))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro p _
      rw [← Finset.mul_sum]
      apply mul_le_of_le_one_right (log_nonneg (by exact_mod_cast p.2.one_le))
      rw [← (frobLaw K p 1).sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Law.nonneg ..)

/-- Quantitative hits of residue sets at growing levels. -/
public lemma Sheet.many (h : Sheet M d f) {l : ℝ} (hl : l < 1/2) (C : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ j : ℕ, (2^j)^d ≤ exp (l*v) →
      ∀ P, Wraps C P → ∃ u : Finset Nat.Primes,
        (∀ p ∈ u, Good M p ∧ log p ∈ Set.Ioo v (v+1) ∧
          ∃ x y, P y ∧ Near j (f y) (f (wind p x))) ∧
        0.02 * exp (v+1) ≤ C * ∑ p ∈ u, log p := by
  classical
  filter_upwards [hits M hl] with v hv j hj P hP
  obtain ⟨s,hs,hits⟩ := hv
  obtain ⟨F,_,_,_,_,r,H⟩ := h.cover j
  have size : Nat.card Gal(F/ℚ) ≤ exp (l*v) := le_trans (by exact_mod_cast H.size) hj
  let S := Finset.univ.filter (fun g => ∃ y, P y ∧ r y = g)
  obtain ⟨u,us,hu,w⟩ := cut (by positivity) (hits F H.clear size) S C
    (hP.card r H.surj S (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,rfl⟩))
  refine ⟨u,?_,w⟩
  intro p hp
  obtain ⟨t,good⟩ := hs _ (us hp)
  obtain ⟨g,hg,e⟩ := hu _ hp
  obtain ⟨y,hy,rfl⟩ := (Finset.mem_filter.mp hg).2
  obtain ⟨x,hx⟩ := H.lift good e
  exact ⟨good,t,x,y,hy,H.near hx.symm⟩

variable (τ : A →ₗ[ℤ_[2]] ℤ_[2])

omit [Module.Free ℤ_[2] A] [T2Space A] [IsTopologicalAddGroup A] [ContinuousSMul ℤ_[2] A] in
private lemma Sheet.woven (h : Sheet M d f) :
    Sheet M d (weave f) :=
  ⟨h.pos,weave_cont f h.cont,(cloth_size f).trans h.rank,
    fun hp => by rw [weave_ker]; exact h.ram hp⟩

private def inset := τ.comp (cloth f).toSubmodule.subtype

/-- Vanishing on test Frobenius elements implies vanishing
on the whole image. -/
public lemma Sheet.test {N g : ℕ} (h : Sheet (2*N) (8*g^2) f)
    (ht : ∀ p, Good (2*N) p → p ≤ width g N →
      ∀ x, τ (f (wind p x)) = 0) :
    ∀ y, τ (f y) = 0 := by
  rcases Nat.eq_zero_or_pos g with rfl|hg
  · have hd : Module.finrank ℤ_[2] A = 0 := by simpa using h.rank
    have : Subsingleton A := Module.finrank_zero_iff.mp hd
    exact fun _ => by rw [Subsingleton.elim (f _) 0,map_zero]
  let := cloth_finite f
  let := cloth_free f
  let : IsTopologicalAddGroup (cloth f) :=
    inferInstanceAs (IsTopologicalAddGroup (cloth f).toSubmodule)
  let : ContinuousSMul ℤ_[2] (cloth f) :=
    inferInstanceAs (ContinuousSMul ℤ_[2] (cloth f).toSubmodule)
  let S := (inset (f := f) τ).ker
  have : S = ⊤ := woven_fill _ (woven_weave f) _ fun y => by
    obtain ⟨p,hp,hw,x,e⟩ := h.woven.single hg y
    exact ⟨_,ht p hp hw x,e⟩
  intro y
  change weave f y ∈ S
  rw [this]; trivial

omit [TopologicalSpace A] [T2Space A] [IsTopologicalAddGroup A] [ContinuousSMul ℤ_[2] A] in
/-- τ-images of a single power sequence aren't periodic ⇒ find
a mover in the (woven) level 2 kernel ⇒ lots of middle residues. -/
public lemma spin_wrap
    (hp : ¬ (∀ x, ∃ m : ℕ, 0 < m ∧ ∀ k, τ (f (x^(m+k))) = τ (f (x^k)))) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ j in atTop,
      Wraps C (fun y => Middle j (res j (τ (f y)))) := by
  let := cloth_finite f
  let := cloth_free f
  push Not at hp
  obtain ⟨x,hx⟩ := hp
  obtain ⟨m,hm,h⟩ := exists_pow_mem_veil (weave f) 2 x
  obtain ⟨k,hk⟩ := hx m hm
  rw [pow_add] at hk
  exact wrap_rotation (τ := inset τ) (woven_weave f) h ⟨x^k,hk⟩

end Layer

end BSDSpec.Recovery.Prime

end

/-!
# Joint representation: finite trace test; unit energy
-/

noncomputable section

namespace BSDSpec.Recovery.Prime

open BSD Real Filter

variable {T U : Target} {M g : ℕ} (l : Lens M T) (u : Lens M U)

private abbrev joint := l.rep.prod u.rep

private def tau : Frame T × Frame U →ₗ[ℤ_[2]] ℤ_[2] :=
  (Matrix.traceLinearMap _ ℤ_[2] ℤ_[2]).comp (LinearMap.fst _ _ _) -
    (Matrix.traceLinearMap _ ℤ_[2] ℤ_[2]).comp (LinearMap.snd _ _ _)

private lemma sheet (hM : 0 < M) (ht : T.g ≤ g) (hu : U.g ≤ g) :
    Sheet M (8*g^2) (joint l u) := by
  refine ⟨hM,l.cont.prodMk u.cont,?_,?_⟩
  · simp [Frame,Mat,Module.finrank_prod, Module.finrank_matrix]
    nlinarith
  · intro p hp x hx
    exact Prod.ext (l.ram hp hx) (u.ram hp hx)

private lemma value {p} (hp : Good M p) (k : ℕ) :
    tau (joint l u (fro p ^ k)) = ↑(T.t p k - U.t p k) := by
  change (l.rep _).trace - (u.rep _).trace = _
  rw [l.tr hp,u.tr hp,Int.cast_sub]

private lemma class_value {p} (hp : Good M p) (x) :
    tau (joint l u (wind p x)) = ↑(T.t p 1 - U.t p 1) := by
  have comm (a b : Frame T × Frame U) : tau (a*b) = tau (b*a) :=
    congrArg₂ (· - ·) (Matrix.trace_mul_comm a.1 b.1) (Matrix.trace_mul_comm a.2 b.2)
  rw [← value l u hp 1, pow_one, wind, map_mul, comm, ← map_mul, inv_mul_cancel_left]

public lemma result : PrimeTest := by
  intro T U g N ht hu bt bu
  constructor
  · intro h p _ _ _ _
    rw [iso_t h]
  intro test
  have hm : 0 < 2*N := Nat.mul_pos (by decide) bt.1
  obtain ⟨l⟩ := lens T bt
  obtain ⟨u⟩ := lens U bu
  have van : ∀ y, tau (joint l u y) = 0 := by
    refine (sheet l u hm ht hu).test tau ?_
    intro p hp hw x
    have v := test p p.2 (fun d => hp (dvd_mul_of_dvd_right d _))
      (fun e => hp (by rw [e]; exact dvd_mul_right ..)) hw
    rw [class_value l u hp,v,sub_self,Int.cast_zero]
  apply close_iso hm
  intro p hp k
  rw [← sub_eq_zero]
  apply Int.cast_injective (α := ℤ_[2])
  rw [← value l u hp, van, Int.cast_zero]

private lemma wraps (hm : 0 < M) (h : ¬ T.A.Isogenous U.A) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ j in atTop,
      Wraps C (fun y => Middle j (res j (tau (joint l u y)))) := by
  apply spin_wrap
  intro per
  apply h
  apply close_iso hm
  intro p hp
  obtain ⟨m,hm,e⟩ := per (fro p)
  refine quiet l u hp hm (fun k => ?_)
  apply Int.cast_injective (α := ℤ_[2])
  rw [← value l u hp,← value l u hp,e]

private def depth (κ v : ℝ) := ⌊κ*v/log 2⌋₊

private lemma depth_top {κ : ℝ} (h : 0 < κ) : Tendsto (depth κ) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_id.const_mul_atTop h).atTop_div_const (log_pos (by norm_num)))

private lemma depth_bounds {κ v : ℝ} (h : 0 < κ) (hv : 0 ≤ v) :
    2 ^ depth κ v ≤ exp (κ*v) ∧ exp (κ*v) ≤ 2 * 2 ^ depth κ v := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [← pow_succ', ← log_le_iff_le_exp (by positivity),
    ← le_log_iff_exp_le (by positivity), log_pow, log_pow, ← le_div_iff₀ hl, ← div_le_iff₀ hl]
  push_cast
  exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩

private lemma rich (h : ¬ T.A.Isogenous U.A)
    (ht : T.g ≤ g) (hu : U.g ≤ g) {κ : ℝ} (hκ : 0 < κ) (hk : 8*(g:ℝ)^2*κ < 1/2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ v : ℝ in atTop, ∃ s : Finset Nat.Primes,
        (∀ p ∈ s, log p ∈ Set.Ioo v (v+1) ∧ exp (κ*v)/8 ≤ |(T.t p 1 : ℝ) - U.t p 1|) ∧
        c * exp (v+1) ≤ ∑ p ∈ s, log p := by
  obtain ⟨m,hm,⟨l⟩,⟨u⟩⟩ := lenses T U
  obtain ⟨C,hC,w⟩ := wraps l u hm h
  refine ⟨0.02/C, by positivity, ?_⟩
  filter_upwards [(sheet l u hm ht hu).many hk C, (depth_top hκ).eventually w,
    eventually_ge_atTop 0] with v a b hv
  let j := depth κ v
  obtain ⟨e,e'⟩ := depth_bounds hκ hv
  have hi : (2^j)^(8*g^2) ≤ exp (8*(g:ℝ)^2*κ*v) := by
    apply (pow_le_pow_left₀ (by positivity) e _).trans
    rw [← exp_nat_mul]
    push_cast
    rw [← mul_assoc]
  obtain ⟨s,hs,r⟩ := a j hi _ b
  rw [div_mul_eq_mul_div]
  refine ⟨s,?_,(div_le_iff₀' (by positivity)).mpr r⟩
  intro p hp
  obtain ⟨good,t,x,y,mid,near⟩ := hs _ hp
  refine ⟨t,?_⟩
  have ze := near.res_eq tau
  rw [class_value l u good, map_intCast] at ze
  have hard : 2^j ≤ 4 * |(T.t p 1 : ℝ) - U.t p 1| := by
    exact_mod_cast mid _ ze.symm
  linarith only [hard,e']

private lemma unit_term {v κ : ℝ} (hv : 0 ≤ v) (p : Nat.Primes)
    (hp : log p ∈ Set.Ioo v (v+1)) (hz : exp (κ*v)/8 ≤ |(T.t p 1 : ℝ) - U.t p 1|) :
    log p * (v * (exp (κ*v)/8)^2 / (exp (v+1))^2) ≤ (T.flux p - U.flux p)^2 := by
  have p0 : (0:ℝ) < p := by exact_mod_cast p.2.pos
  have hlog : 0 ≤ log p := hv.trans hp.1.le
  conv_rhs =>
    rw [T.flux_prime p.2, U.flux_prime p.2, ← sub_div, ← mul_sub, div_pow, mul_pow, neg_sq,
      ← sq_abs (_ - _), sq (log _), mul_assoc (log _), mul_div_assoc]
  gcongr
  · exact hp.1.le
  · exact (log_le_iff_le_exp p0).mp hp.2.le

public theorem unit_impl (T U : Target) (h : ¬ T.A.Isogenous U.A)
    (g : ℕ) (hg : 1 ≤ g) (ht : T.g ≤ g) (hu : U.g ≤ g)
    (κ : ℝ) (hκ : 0 < κ) (hk : κ < 1/(16*(g:ℝ)^2)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ v : ℝ in atTop, ∃ s : Finset ℕ,
        (∀ p ∈ s, p.Prime ∧ Real.log p ∈ Set.Ico v (v+1)) ∧
        c*v*Real.exp (-(1 - 2*κ)*v) ≤ ∑ p ∈ s, (T.flux p - U.flux p)^2 := by
  have g0 : (0:ℝ) < g := by exact_mod_cast hg
  rw [lt_div_iff₀ (by positivity)] at hk
  obtain ⟨c,hc,a⟩ := rich h ht hu hκ (by linarith)
  refine ⟨c/64*exp (-1), by positivity, ?_⟩
  filter_upwards [a, eventually_ge_atTop 0] with v e hv
  obtain ⟨s,hs,sz⟩ := e
  let f : Nat.Primes ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨s.map f, ?_, ?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hn
    exact ⟨p.2,(hs _ hp).1.1.le,(hs _ hp).1.2⟩
  rw [Finset.sum_map]
  calc
    _ = c * exp (v+1) * (v * (exp (κ*v)/8)^2 / exp (v+1)^2) := by
      field_simp
      rw [mul_comm (exp (-1)) v]
      simp only [sq,mul_assoc,← exp_add]
      ring_nf
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right sz (by positivity)).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun p hp => unit_term hv p (hs _ hp).1 (hs _ hp).2)

end BSDSpec.Recovery.Prime

end
end OAI.NumberTheory.BirchSwinnertonDyer
