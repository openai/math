module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Reciprocity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Cyclotomic reciprocity characters

The two elementary sides (idele and Galois) at prime level.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Common
namespace Dirichlet

private abbrev inf : Place ℚ := .infinite ratInf
private def pos (x : inf.Completionˣ) := (0:ℝ) < (x:ℝ)
private def target : (v : Place ℚ) → Subgroup v.Completionˣ
  | .finite p => U (.finite p)
  | .infinite () => {
      carrier := {x | pos x}
      one_mem' := zero_lt_one (α := ℝ)
      mul_mem' := mul_pos (α := ℝ)
      inv_mem' := fun {x} h => by
        change (0:ℝ) < ((x⁻¹ : _ˣ):ℝ)
        rw [Units.val_inv_eq_inv_val, inv_pos]
        exact h }

/-- Positive everywhere-unit slice. -/
private def slice : Subgroup (Ide ℚ) where
  carrier := {x | ∀ v, x v ∈ target v}
  one_mem' v := (target v).one_mem
  mul_mem' a b v := (target v).mul_mem (a v) (b v)
  inv_mem' a v := (target v).inv_mem (a v)

private lemma slice_open : IsOpen (slice : Set (Ide ℚ)) := by
  refine slice.isOpen_of_mem_nhds (g := 1) (RP.box_nhds U_open
    (B := fun v => target v) ?_ (Place.eventually_cofinite_iff.mpr
      (Eventually.of_forall fun _ => Set.Subset.rfl)))
  rintro (p|⟨⟩)
  · exact (U_open _).mem_nhds (U _).one_mem
  · exact Units.continuous_val.continuousAt (Ioi_mem_nhds (zero_lt_one (α:=ℝ)))

private lemma mod_eq (v : Place ℚ) (x) : modAt v x = ‖(x:v.Completion)‖ := by
  change (_:ℝ) ^ v.localDegree = _
  rw [Place.localDegree_rat, pow_one]

private lemma slice_unique {x : Ide ℚ} (h : x ∈ slice) (e : q x = 1) : x = 1 := by
  have i : modAt inf (x inf) = 1 := by
    have M := modulus_q x
    rw [e, map_one, finprod_eq_single _ inf] at M
    · exact M.symm
    · rintro (p|⟨⟩) hz
      · rw [mod_eq]
        exact (U_finite _ _).mp (h _)
      · exact (hz rfl).elim
  rw [mod_eq] at i
  have p : (0:ℝ) < x inf := h inf
  obtain ⟨y,rfl⟩ := (QuotientGroup.eq_one_iff x).mp e
  have : y = 1 := by
    ext
    apply (algebraMap ℚ ℝ).injective
    rw [Units.val_one, map_one]
    change ‖algebraMap ℚ ℝ y‖ = 1 at i
    change (0:ℝ) < algebraMap ℚ ℝ y at p
    rwa [Real.norm_of_nonneg p.le] at i
  rw [this, map_one]

private def pr (p : Nat.Primes) : ℚˣ := Units.mk0 p.val (by exact_mod_cast p.2.ne_zero)

private lemma pr_at (p : Nat.Primes) (v : Place ℚ) :
    (atPlace v (pr p) : v.Completion) = p.val := map_natCast (algebraMap ℚ _) _

private lemma pr_mem (p : Nat.Primes) (v : Place ℚ) (h : v ≠ .finite p) :
    atPlace v (pr p) ∈ target v := by
  rcases v with q|⟨⟩
  · rw [target, U_finite, pr_at]
    exact Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes q.p.2 p.2).mpr (fun e => h (congrArg Place.finite (Subtype.ext e))))
  · change (0:ℝ) < atPlace inf _
    rw [pr_at]
    exact Nat.cast_pos.mpr p.2.pos

private lemma correct (p : FPlace ℚ) (x : p.Completionˣ) (n : ℤ)
    (h : modAt (.finite p) x = (p.p.val:ℝ)^(-n)) :
    inject (.finite p) x / principal ℚ (pr p.p ^ n) ∈ slice := by
  intro v
  rw [RestrictedProduct.div_apply, principal_apply, map_zpow]
  by_cases e : v = .finite p
  · subst v
    rw [mod_eq] at h
    have np : ‖(p.p.val:(Place.finite p).Completion)‖ = (p.p.val:ℝ)⁻¹ := Padic.norm_p
    rw [inject_same, target, U_finite, Units.val_div_eq_div_val, norm_div, h,
      Units.val_zpow_eq_zpow_val, norm_zpow, pr_at, np, inv_zpow, zpow_neg]
    exact div_self (inv_ne_zero (zpow_ne_zero _ (by exact_mod_cast p.p.2.ne_zero)))
  · rw [inject_ne _ _ _ e, one_div]
    exact (target v).inv_mem ((target v).zpow_mem (pr_mem p _ e) _)

private lemma slice_all (c : Classes ℚ) : ∃ x ∈ slice, q x = c := by
  change c ∈ slice.map q
  suffices slice.map q = ⊤ by rw [this]; exact trivial
  refine top_of_tail _ (open_q.isOpenMap _ slice_open) (Place.eventually_cofinite_iff.mpr ?_)
  exact Eventually.of_forall fun p x =>
    ⟨_, correct p x _ (DVR.mod p x), by rw [map_div, q_one, div_one]; rfl⟩

private def rep (c : Classes ℚ) : Ide ℚ := (slice_all c).choose

private lemma mem (c) : rep c ∈ slice := (slice_all c).choose_spec.1
private lemma qrep (c) : q (rep c) = c := (slice_all c).choose_spec.2

private lemma rep_eq {c x} (h : x ∈ slice) (e : q x = c) : rep c = x :=
  div_eq_one.mp (slice_unique (slice.div_mem (mem _) h) (by rw [map_div,qrep,e,div_self']))

variable (r : Nat.Primes)

private def u (c : Classes ℚ) : ℤ_[r] :=
  ⟨((rep c (.finite (ratPlace r)))⁻¹ : _ˣ),
    ((U_finite _ _).mp ((target (.finite (ratPlace r))).inv_mem (mem c _))).le⟩

private def modHom : Classes ℚ →* ZMod r.val :=
  (PadicInt.toZMod (p:=r.val)).toMonoidHom.comp {
    toFun := u r
    map_one' := by
      apply Subtype.ext
      simp only [u, rep_eq slice.one_mem (map_one q), one_apply, inv_one]
      rfl
    map_mul' := by
      intro c d
      have e : rep (c*d) = rep c * rep d :=
        rep_eq (slice.mul_mem (mem _) (mem _)) (by rw [map_mul,qrep,qrep])
      apply Subtype.ext
      simp only [u,e,mul_apply, mul_inv]
      rfl }

private lemma small : ∀ᶠ y in 𝓝 1, modHom r y = 1 := by
  rw [← map_one (q (K:=ℚ)), ← open_q.map_nhds_eq, eventually_map]
  let v := Place.finite (ratPlace r)
  have near : ∀ᶠ x : Ide ℚ in 𝓝 1, ‖((x v)⁻¹ : _ˣ) - (1 : v.Completion)‖ < 1 :=
    (((Units.continuous_val.comp (continuous_eval v).inv).sub continuous_const).norm.tendsto _)
      (gt_mem_nhds (by simp))
  filter_upwards [slice_open.mem_nhds slice.one_mem, near] with x hx h
  change PadicInt.toZMod (u r (q x)) = 1
  rw [← map_one (PadicInt.toZMod (p := r.val)), ← sub_eq_zero, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZMod]
  change ¬ IsUnit _
  rw [PadicInt.isUnit_iff]
  have g : ‖u r (q x) - 1‖ < 1 := by
    simp only [u,rep_eq hx rfl]
    exact h
  exact g.ne

private lemma eval (p : FPlace ℚ) (ne : p.p ≠ r) (x : p.Completionˣ) (n : ℕ)
    (h : modAt (.finite p) x = (p.p.val:ℝ)^(-(n:ℤ))) :
    modHom r (lip (.finite p) x) = (p.p.val:ZMod r.val)^n := by
  have pv : Place.finite (ratPlace r) ≠ .finite p := fun e => ne (Place.finite.inj e).symm
  have z : u r (lip (.finite p) x) = (p.p.val:ℤ_[r])^n := by
    apply Subtype.ext
    simp only [u, rep_eq (correct p x _ h)
      (c := lip (.finite p) x) (by rw [map_div,q_one,div_one]; rfl), zpow_natCast,
      div_apply, inject_ne _ _ _ pv, one_div, inv_inv, principal_apply]
    rw [map_pow, Units.val_pow_eq_pow_val, pr_at]
    exact (PadicInt.coe_pow _ _).trans (by simp) |>.symm
  change PadicInt.toZMod (u _ _) = _
  rw [z,map_pow,map_natCast]

private lemma minus : modHom r (lip inf (-1)) = -1 := by
  have m (v : Place ℚ) : atPlace v (-1) = -1 :=
    Units.ext (show algebraMap ℚ v.Completion (-1) = -1 by simp)
  have good : inject inf (-1) * principal ℚ (-1) ∈ slice := by
    intro v
    rw [mul_apply,principal_apply,m]
    rcases v with p|⟨⟩
    · rw [inject_ne _ _ _ (by intro e; cases e), one_mul, target, U_finite]
      simp
    · change inject inf (-1) inf * -1 ∈ target inf
      rw [inject_same, neg_one_mul, neg_neg]
      exact (target inf).one_mem
  have z : u r (lip inf (-1)) = -1 := by
    apply Subtype.ext
    simp only [u,rep_eq good (c := lip inf (-1)) (by rw [map_mul,q_one]; exact mul_one (lip inf (-1))),
      mul_apply, inject_ne inf _ (.finite (ratPlace r)) (by intro e; cases e),
      one_mul, principal_apply, m]
    simp
  change PadicInt.toZMod (u _ _) = _
  rw [z, map_neg, map_one]

variable {K : Type} [Field K] [NumberField K] [Places K]

variable (K)

@[no_expose] def cycClass : Classes K →* (ZMod r.val)ˣ :=
  (modHom r).toHomUnits.comp (normClass ℚ)

lemma cycClass_small : ∀ᶠ x in 𝓝 1, cycClass r K x = 1 := by
  have t : Tendsto (normClass ℚ (L := K)) (𝓝 1) (𝓝 1) :=
    map_one (normClass ℚ (L:=K)) ▸ normClass_cont.tendsto _
  exact (t.eventually (small r)).mono fun _ h => Units.ext h

variable {K}

private lemma norm_minus {p : Place ℚ} (w : Fiber K p) (h : w.1.localDegree = 1) :
    letI := w.1.completionAlg w.2
    normTo p.Completion (-1 : w.1.Completionˣ) = -1 := by
  let := w.1.completionAlg w.2
  apply Units.ext
  change Algebra.norm p.Completion (-1 : w.1.Completion) = -1
  have t := fiberTower w
  let : FiniteDimensional p.Completion w.1.Completion := t.finiteDimensional
  simpa [t.finrank,w.1.relDegree_rat,h] using
    Algebra.norm_algebraMap (S := w.1.Completion) (-1 : p.Completion)

lemma cycClass_minus (v : IPlace K) (h : v.localDegree = 1) :
    cycClass r K (lip (.infinite v) (-1)) = -1 := by
  let w : Fiber K inf := ⟨.infinite v, rfl⟩
  rw [cycClass, MonoidHom.comp_apply, normClass_lip w, norm_minus w h]
  exact Units.ext (minus r)

lemma prime {s : Nat.Primes} (h : s ≠ r) : ¬ s.val ∣ r.val :=
  fun d => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq s.2 r.2).mp d))

lemma cycClass_finite (v : FPlace K) (h : v.p ≠ r) (x) :
    cycClass r K (lip (.finite v) x) =
      cycMod K r.val v.arithFrob ^ DVR.ord v x := by
  let p := ratPlace v.p
  let w : Fiber K (.finite p) := ⟨.finite v, congrArg Place.finite v.below_rat⟩
  have aux (y) (n : ℕ) (e : DVR.ord v y = n) :
      cycClass r K (lip (.finite v) y) = cycMod K r.val v.arithFrob ^ n := by
    rw [cycClass, MonoidHom.comp_apply, normClass_lip w]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, cycMod_arithFrob v (prime r h), v.q_eq_p_pow,
      Nat.cast_pow, ← pow_mul]
    apply eval r p h
    let := w.1.completionAlg w.2
    refine (tower_mod_norm (fiberTower w) y).trans ((DVR.mod v y).trans ?_)
    rw [e,v.q_eq_p_pow,Nat.cast_pow,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,pow_mul]
    rfl
  obtain ⟨u,hu,E⟩ := DVR.split v x
  conv_lhs => rw [E]
  rw [map_mul,map_mul,map_zpow,map_zpow,aux _ 1 (DVR.ord_pi _),
    aux _ 0 ((DVR.ord_zero _ _).mpr hu), pow_one,pow_zero,mul_one]

end Dirichlet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
