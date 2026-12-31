module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SymbolAlgebra.Definition
public import OAI.Analysis.AsymptoticField.Param
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.VectorCalculus.RayIntegrals

/-!
# Operator calculus on the box

Angle averaging and mean-free integration commute with derivations: differentiate
under the integrals. Along the angle itself we have FTC and an integration by parts
against the sawtooth. Thus e.g. the average projects onto the kernel of the single
angle derivation, and the integral inverts the derivation on the oscillations.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.SymbolAlgebra.A

open Set Analysis.AsymptoticField Filter Topology

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {D : Dom I}
variable {p : Pt I}

/-! ## Differential -/

theorem deriv_apply_of_eqOn (a : A D) {f} (h : EqOn a f D.S) (v) (hp : p ∈ D.S) :
    deriv v a p = dirDerivWithin univ v f p :=
  (deriv_apply _ _ hp).trans (dirDerivWithin_congr_open D.isOpen_S hp h v)

theorem deriv_comm (v w) (a : A D) : deriv v (deriv w a) = deriv w (deriv v a) :=
  ext fun _ hp => (deriv_apply_of_eqOn _ (fun _ h => deriv_apply _ _ h) _ hp).trans
    (((a.regAt hp).dirDerivWithin_comm v w).trans
      (deriv_apply_of_eqOn _ (fun _ h => deriv_apply _ _ h) _ hp).symm)

@[simp] theorem deriv_const (v : Pt I) (x : 𝓡) : deriv v (const x : A D) = 0 :=
  ext fun _ hp => (deriv_apply _ _ hp).trans (dirDerivWithin_const x v)

@[simp] theorem deriv_zero_dir (a : A D) : deriv 0 a = 0 :=
  ext fun _ hp => (deriv_apply _ _ hp).trans (dirDerivWithin_zero_dir _ a)

theorem deriv_add_dir (v w) (a : A D) :
    deriv (v + w) a = deriv v a + deriv w a := by
  ext p hp
  rw [add_apply, deriv_apply _ _ hp, deriv_apply _ _ hp, deriv_apply _ _ hp, dirDerivWithin_add_dir]

theorem deriv_smul_dir (r : 𝓡) (v) (a : A D) :
    deriv (r • v) a = r • deriv v a := by
  ext p hp
  rw [smul_apply, deriv_apply _ _ hp, deriv_apply _ _ hp, dirDerivWithin_smul_dir, smul_eq_mul]

theorem hasDerivAt_comp (a : A D) {φ : 𝓡 → Pt I} {v} {t : 𝓡}
    (h : HasDerivAt φ v t) (hp : φ t ∈ D.S) :
    HasDerivAt (fun r => a (φ r)) (deriv v a (φ t)) t := by
  rw [deriv_apply _ _ hp]
  exact hasDerivAt_dirDerivWithin_comp (a.regAt hp).diff h

/-! ## Time operators -/

theorem hasDerivAt_dt (a : A D) (hp : p ∈ D.S) :
    HasDerivAt (fun t => a (t, p.2)) (dt a p) p.1 :=
  (a.hasDerivAt_comp ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ p.2)) hp :)

theorem prim_dt (a : A D) : prim (dt a) = a - start a := by
  apply ext
  intro p hp
  rw [sub_apply, start_apply _ hp, prim_apply _ hp]
  exact intervalIntegral_eq_sub_of_deriv D.time_ord (ni_time _ hp)
    (fun _ ht => a.hasDerivAt_dt (time_mem hp ht)) D.U₀ hp.1

@[simp] theorem dt_prim (a : A D) : dt (prim a) = a :=
  ext fun _ hp => ((prim a).hasDerivAt_dt hp).unique
    (((hasDerivWithinAt_intervalIntegral D.time_ord (ni_time a hp) D.U₀ hp.1).congr
      (fun _ ht => prim_apply a (time_mem hp ht)) (prim_apply a hp)).hasDerivAt
        (D.isOpen_U.mem_nhds hp.1))

@[simp] theorem start_prim (a : A D) : start (prim a) = 0 :=
  ext fun _ hp => (start_apply _ hp).trans
    ((prim_apply _ (time_mem hp D.U₀)).trans (intervalIntegral_same ..))

@[simp] theorem start_start (a : A D) : start (start a) = start a :=
  ext fun _ hp => (start_apply _ hp).trans
    ((start_apply _ (time_mem hp D.U₀)).trans (start_apply _ hp).symm)

@[simp] theorem start_const (x : 𝓡) : start (const x : A D) = const x :=
  ext fun _ hp => start_apply _ hp

theorem ext_dt {a b : A D} (h : dt a = dt b) (h₀ : start a = start b) : a = b := by
  have e := congrArg prim h
  rw [prim_dt, prim_dt, h₀] at e
  exact sub_left_injective e

theorem deriv_start (v : Pt I) (a : A D) :
    deriv v (start a) = start (deriv (0, v.2) a) := by
  apply ext
  intro p hp
  have hp0 := time_mem hp D.U₀
  rw [deriv_apply_of_eqOn _ (fun _ h => start_apply _ h) _ hp,
    start_apply _ hp, deriv_apply _ _ hp0]
  let L : Pt I →L[𝓡] Pt I := ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ..)
  exact CDR.cds_comp_clm (x := p) L (a.regAt hp0).cdr [v]

@[simp] theorem dt_start (a : A D) : dt (start a) = 0 := by
  rw [dt, deriv_start, show ((0, et.2) : Pt I) = 0 from rfl, deriv_zero_dir, map_zero]

theorem dx_start (i) (a : A D) : dx i (start a) = start (dx i a) :=
  deriv_start _ _

theorem da_start (i) (a : A D) : da i (start a) = start (da i a) :=
  deriv_start _ _

theorem static_iff {a : A D} : Static a ↔ dt a = 0 :=
  ⟨fun h => (congrArg dt h.symm).trans (dt_start _),
    fun h => ext_dt ((dt_start _).trans h.symm) (start_start _)⟩

theorem Static.dt {a : A D} (h : Static a) : dt a = 0 := static_iff.mp h

theorem Static.prim_mul {a : A D} (h : Static a) (b : A D) :
    prim (a * b) = a * prim b := by
  apply ext_dt
  · rw [dt_prim, Derivation.leibniz, dt_prim, h.dt, smul_zero, add_zero, smul_eq_mul]
  · rw [start_prim, map_mul, start_prim, mul_zero]

theorem static_const (x : 𝓡) : Static (const x : A D) := start_const x

theorem static_start (a : A D) : Static (start a) := start_start a

theorem horiz_prim {v : Pt I} (hv : v.1 = 0) (a : A D) :
    deriv v (prim a) = prim (deriv v a) := by
  apply ext_dt
  · rw [dt_prim, show dt (deriv v (prim a)) = deriv v (dt (prim a)) from deriv_comm .., dt_prim]
  · have e := deriv_start v (prim a)
    rw [show (0, v.2) = v from Prod.ext hv.symm rfl, start_prim, map_zero] at e
    rw [start_prim, ← e]

theorem dx_prim (i) (a : A D) : dx i (prim a) = prim (dx i a) :=
  horiz_prim rfl _

theorem da_prim (i) (a : A D) : da i (prim a) = prim (da i a) :=
  horiz_prim rfl _

/-! ## Angular operators -/

private theorem dirDerivWithin_kern_arg (i : I) {k : 𝓡 → 𝓡} (a : A D)
    (hp : p ∈ D.S) (v) (t : 𝓡) :
    dirDerivWithin univ v (fun x => k t * a (arc D i x t)) p =
      k t * deriv v a (arc D i p t) := by
  rw [deriv_apply _ _ (arc_mem i hp t)]
  exact (dirDerivWithin_smul_post (fun x => a (arc D i x t)) ..).trans
    (congrArg (k t * ·) (dirDerivWithin_comp_add_right ..))

private theorem deriv_kern (i : I) {k} (hk : RegularOn k (uIcc 0 1))
    (F : A D → A D) (h : ∀ a, EqOn (F a) (kern i k a) D.S) (v) (a) :
    deriv v (F a) = F (deriv v a) :=
  ext fun _ hp =>
    (deriv_apply_of_eqOn _ (h a) _ hp).trans <|
    ((reg_kern_arg i hk a).cds_intervalIntegral_const_open D.isOpen_S hp [v]).trans <|
    (intervalIntegral_congr (fun _ _ => dirDerivWithin_kern_arg _ _ hp v _)).trans (h _ hp).symm

theorem deriv_avg (v) (i : I) (a : A D) : deriv v (avg i a) = avg i (deriv v a) :=
  deriv_kern i (.const 1) (avg i) (fun _ _ hp =>
    (avg_apply _ _ hp).trans (kern_one ..).symm) v a

theorem deriv_anti (v) (i : I) (a : A D) : deriv v (anti i a) = anti i (deriv v a) :=
  deriv_kern i (reg_saw _ _) (anti i) (fun _ _ hp =>
    (anti_apply _ _ hp).trans (kern_saw _ _ hp).symm) v a

theorem dt_avg (i) (a : A D) : dt (avg i a) = avg i (dt a) := deriv_avg ..

theorem dx_avg (j i) (a : A D) : dx j (avg i a) = avg i (dx j a) := deriv_avg ..

theorem da_avg (j i) (a : A D) : da j (avg i a) = avg i (da j a) := deriv_avg ..

theorem dt_anti (i) (a : A D) : dt (anti i a) = anti i (dt a) := deriv_anti ..

theorem dx_anti (j i) (a : A D) : dx j (anti i a) = anti i (dx j a) := deriv_anti ..

theorem da_anti (j i) (a : A D) : da j (anti i a) = anti i (da j a) := deriv_anti ..

theorem hasDerivAt_da (i : I) (a : A D) (hp : p ∈ D.S) (t : 𝓡) :
    HasDerivAt (fun x => a (p + x • ea i)) (da i a (p + t • ea i)) t :=
  a.hasDerivAt_comp (hasDerivAt_add_smul t p (ea i)) (D.add_ea_mem hp i t)

theorem hasDerivAt_arc (i : I) (a : A D) (hp : p ∈ D.S) (t : 𝓡) :
    HasDerivAt (fun x => a (arc D i p x)) (D.per i * da i a (arc D i p t)) t := by
  simpa only [one_mul, smul_eq_mul] using!
    (hasDerivAt_da i a hp _).scomp t ((hasDerivAt_id t).mul_const (D.per i))

@[simp] theorem avg_da_self (i : I) (a : A D) : avg i (da i a) = 0 := by
  apply ext
  intro p hp
  change avg i (da i a) p = 0
  apply (mul_eq_zero.mp (show D.per i * _ = 0 from ?_)).resolve_left (D.per_pos i).ne'
  rw [avg_apply _ _ hp]
  exact (intervalIntegral_smul (ni_arc i _ hp) (D.per i)).symm.trans <|
    (intervalIntegral_eq_sub (ni_arc i a hp)
      (fun _ _ => (hasDerivAt_arc i a hp _).hasDerivWithinAt)).trans <| by
        simpa [arc, sub_eq_zero] using a.periodic i hp

@[simp] theorem da_avg_self (i : I) (a : A D) : da i (avg i a) = 0 :=
  (da_avg ..).trans (avg_da_self ..)

@[simp] theorem anti_da_self (i : I) (a : A D) : anti i (da i a) = osc i a := by
  apply ext
  intro p hp
  have h := intervalIntegral_parts (a := 0) (b := 1) (g := fun t => t - 1/2) (g' := fun _ => 1)
    (.sub .id (.const _)) (.const _) (ni_arc i a hp)
    (.mul (.const _) (ni_arc i (da i a) hp))
    (fun t _ => ((hasDerivAt_id t).sub_const _).hasDerivWithinAt)
    (fun _ _ => (hasDerivAt_arc i a hp _).hasDerivWithinAt)
  rw [anti_apply _ _ hp, osc_eq, sub_apply, avg_apply _ _ hp]
  refine (intervalIntegral_smul (ni_saw_arc i _ hp) (D.per i)).symm.trans ?_
  refine (intervalIntegral_congr (fun _ _ => mul_left_comm _ _ _)).trans (h.trans ?_)
  simp only [arc, one_mul, zero_mul, zero_smul, add_zero, one_smul, a.periodic i hp]
  rw [← sub_smul, sub_sub_sub_cancel_right, sub_zero, one_smul]

@[simp] theorem da_anti_self (i : I) (a : A D) : da i (anti i a) = osc i a :=
  (da_anti ..).trans (anti_da_self ..)

/-! ## Independence from angles -/

theorem indep_iff {i : I} {a : A D} : Indep i a ↔ da i a = 0 := by
  refine ⟨fun h => (congrArg (da i) h.symm).trans (da_avg_self ..), fun h => ?_⟩
  have e := anti_da_self i a
  rw [h, map_zero, osc_eq] at e
  exact (sub_eq_zero.mp e.symm).symm

theorem Indep.da {i : I} {a : A D} (h : Indep i a) : da i a = 0 := indep_iff.mp h

theorem indep_avg (i : I) (a : A D) : Indep i (avg i a) :=
  indep_iff.mpr (da_avg_self ..)

theorem indep_const (i : I) (x : 𝓡) : Indep i (const x : A D) :=
  indep_iff.mpr (deriv_const ..)

@[simp] theorem avg_avg_self (i : I) (a : A D) : avg i (avg i a) = avg i a := indep_avg ..

@[simp] theorem avg_const (i : I) (x : 𝓡) : avg i (const x : A D) = const x := indep_const ..

@[simp] theorem avg_one (i : I) : avg i (1 : A D) = 1 := avg_const i 1

@[simp] theorem avg_osc_self (i : I) (a : A D) : avg i (osc i a) = 0 := by
  rw [osc_eq, map_sub, avg_avg_self, sub_self]

@[simp] theorem osc_avg_self (i : I) (a : A D) : osc i (avg i a) = 0 := by
  rw [osc_eq, avg_avg_self, sub_self]

@[simp] theorem osc_osc_self (i : I) (a : A D) : osc i (osc i a) = osc i a := by
  rw [osc_eq, avg_osc_self, sub_zero]

theorem avg_add_osc (i : I) (a : A D) : avg i a + osc i a = a := add_sub_cancel ..

theorem shift_of_da_zero {i : I} {a : A D} (hp : p ∈ D.S)
    (h : ∀ t : 𝓡, da i a (p + t • ea i) = 0) (t : 𝓡) :
    a (p + t • ea i) = a p := by
  have hn : NearlyInternalOn (fun s => a (p + s • ea i)) (uIcc 0 t) :=
    a.reg.ni.comp (by fun_prop) (fun _ _ => D.add_ea_mem hp i _)
  have hd (s : 𝓡) := hasDerivAt_da i a hp s
  simp only [h] at hd
  simpa using hn.eq_of_deriv_zero (fun s _ => (hd s).hasDerivWithinAt)

theorem Indep.shift {i : I} {a : A D} (h : Indep i a) (hp : p ∈ D.S) (t : 𝓡) :
    a (p + t • ea i) = a p :=
  shift_of_da_zero hp (by rw [h.da]; exact fun _ => rfl) _

theorem Indep.update {i : I} {a : A D} (h : Indep i a) (hp : p ∈ D.S)
    {z : I → 𝓡} (hz : ∀ j, j ≠ i → z j = p.2.2 j) :
    a (p.1, p.2.1, z) = a p := by
  have e : p + (z i - p.2.2 i) • ea i = (p.1, p.2.1, z) := by
    refine Prod.ext (by simp [ea]) (Prod.ext (by simp [ea]) (funext fun j => ?_))
    by_cases hj : j = i
    · subst j; simp [ea]
    · simp [ea, hj, hz j hj]
  exact e ▸ h.shift hp _

/-- Invariance under changing any number of irrelevant coordinates. -/
theorem eq_of_indep {a : A D} {p} (hp : p ∈ D.S) {z : I → 𝓡}
    (h : ∀ i, z i ≠ p.2.2 i → Indep i a) : a (p.1, p.2.1, z) = a p := by
  let y (s : Finset I) (j) := if j ∈ s then z j else p.2.2 j
  suffices ∀ s, a (p.1, p.2.1, y s) = a p by simpa [y] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [y]
  | @insert i s hi ih =>
    have e : ∀ j, j ≠ i → y (insert i s) j = y s j := fun j hji => by simp [y, hji]
    apply Eq.trans _ ih
    by_cases he : z i = p.2.2 i
    · congr 3
      funext j
      obtain rfl | hj := eq_or_ne j i
      · simp [y, he]
      exact e j hj
    · have hp' : (p.1, p.2.1, y s) ∈ D.S := ⟨hp.1, hp.2.1, trivial⟩
      exact (h i he).update hp' e

private theorem ramp_zero (c : 𝓡) : intervalIntegral 0 1 (fun t => (t - 1/2) * c) = 0 := by
  have hd (t : 𝓡) : HasDerivAt (fun x => x * (x - 1) * (c / 2)) ((t - 1/2) * c) t := by
    convert! ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).sub_const 1)).mul_const (c / 2) using 1
    ring
  exact (intervalIntegral_eq_sub (by fun_prop) (fun t _ => (hd t).hasDerivWithinAt)).trans (by simp)

theorem anti_of_shift {i : I} {a : A D} (hp : p ∈ D.S)
    (h : ∀ t : 𝓡, a (p + t • ea i) = a p) : anti i a p = 0 := by
  simp only [anti_apply _ _ hp, h, ramp_zero, mul_zero]

theorem Indep.anti_self {i : I} {a : A D} (h : Indep i a) : anti i a = 0 :=
  ext fun _ hp => anti_of_shift hp (h.shift hp)

@[simp] theorem anti_avg_self (i : I) (a : A D) : anti i (avg i a) = 0 :=
  (indep_avg ..).anti_self

@[simp] theorem anti_osc_self (i : I) (a : A D) : anti i (osc i a) = anti i a := by
  rw [osc_eq, map_sub, anti_avg_self, sub_zero]

/-! ## Intertwining

An additive operator commuting with differentiation automatically commutes
with these projections: it preserves both kernel and image, hence respects
the decomposition into average and oscillation. The other commutation rules
also follow algebraically.
-/

theorem map_avg {F : Type*} [FunLike F (A D) (A D)] [AddMonoidHomClass F (A D) (A D)]
    (f : F) (i : I) (h : ∀ a, f (da i a) = da i (f a)) (a) :
    f (avg i a) = avg i (f a) := by
  have h₁ : avg i (f (avg i a)) = f (avg i a) := indep_iff.mpr <| by
    rw [← h, da_avg_self, map_zero]
  have h₂ : f a = f (avg i a) + da i (f (anti i a)) := by
    rw [← h, ← map_add, da_anti_self, avg_add_osc]
  rw [h₂, map_add, h₁, avg_da_self, add_zero]

theorem anti_avg (i j) (a : A D) : anti i (avg j a) = avg j (anti i a) :=
  map_avg _ _ (fun _ => (da_anti ..).symm) a

@[simp] theorem avg_anti_self (i) (a : A D) : avg i (anti i a) = 0 := by
  rw [← anti_avg, anti_avg_self]

@[simp] theorem osc_anti_self (i) (a : A D) : osc i (anti i a) = anti i a := by
  rw [osc_eq, avg_anti_self, sub_zero]

theorem ext_da (i : I) {a b : A D} (h : da i a = da i b) (ha : avg i a = avg i b) : a = b := by
  have e := congrArg (anti i) h
  rw [anti_da_self, anti_da_self, osc_eq, osc_eq, ha] at e
  exact sub_left_injective e

theorem map_anti {F : Type*} [FunLike F (A D) (A D)] [AddMonoidHomClass F (A D) (A D)]
    (f : F) (i : I) (h : ∀ a, f (da i a) = da i (f a)) (a) :
    f (anti i a) = anti i (f a) := by
  apply ext_da i
  · rw [← h, da_anti_self, da_anti_self, osc_eq, osc_eq, map_sub, map_avg _ _ h]
  · rw [← map_avg _ _ h, avg_anti_self, avg_anti_self, map_zero]

theorem avg_comm (i j) (a : A D) : avg i (avg j a) = avg j (avg i a) :=
  map_avg _ _ (fun _ => (da_avg ..).symm) a

theorem anti_comm (i j) (a : A D) : anti i (anti j a) = anti j (anti i a) :=
  map_anti _ _ (fun _ => (da_anti ..).symm) a

theorem prim_avg (i) (a : A D) : prim (avg i a) = avg i (prim a) :=
  map_avg _ _ (fun _ => (da_prim ..).symm) a

theorem prim_anti (i) (a : A D) : prim (anti i a) = anti i (prim a) :=
  map_anti _ _ (fun _ => (da_prim ..).symm) a

theorem start_avg (i) (a : A D) : start (avg i a) = avg i (start a) :=
  map_avg _ _ (fun _ => (da_start ..).symm) a

theorem start_anti (i) (a : A D) : start (anti i a) = anti i (start a) :=
  map_anti _ _ (fun _ => (da_start ..).symm) a

variable {i : I} {a b : A D}

theorem Indep.da_mul (h : Indep i a) (b : A D) : A.da i (a * b) = a * A.da i b := by
  rw [Derivation.leibniz, h.da, smul_zero, add_zero, smul_eq_mul]

theorem Indep.avg_mul (h : Indep i a) (b : A D) : avg i (a * b) = a * avg i b :=
  (map_avg (AddMonoidHom.mulLeft a) i (fun _ => (h.da_mul _).symm) b).symm

theorem Indep.anti_mul (h : Indep i a) (b : A D) : anti i (a * b) = a * anti i b :=
  (map_anti (AddMonoidHom.mulLeft a) i (fun _ => (h.da_mul _).symm) b).symm

theorem Indep.osc_mul (h : Indep i a) (b : A D) : osc i (a * b) = a * osc i b := by
  rw [osc_eq, osc_eq, h.avg_mul, mul_sub]

/-! ## Invariance -/

theorem Indep.add (ha : Indep i a) (hb : Indep i b) : Indep i (a + b) := by
  unfold Indep; rw [map_add, ha, hb]

theorem Indep.neg (ha : Indep i a) : Indep i (-a) := by
  unfold Indep; rw [map_neg, ha]

theorem Indep.sub (ha : Indep i a) (hb : Indep i b) : Indep i (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem Indep.mul (ha : Indep i a) (hb : Indep i b) : Indep i (a * b) := by
  unfold Indep; rw [ha.avg_mul, hb]

theorem Indep.deriv (ha : Indep i a) (v) : Indep i (A.deriv v a) := by
  unfold Indep; rw [← deriv_avg, ha]

theorem Indep.avg (ha : Indep i a) (j) : Indep i (A.avg j a) := by
  unfold Indep; rw [avg_comm, ha]

theorem Indep.anti (ha : Indep i a) (j) : Indep i (A.anti j a) := by
  unfold Indep; rw [← anti_avg, ha]

theorem Indep.prim (ha : Indep i a) : Indep i (A.prim a) := by
  unfold Indep; rw [← prim_avg, ha]

theorem Indep.start (ha : Indep i a) : Indep i (A.start a) := by
  unfold Indep; rw [← start_avg, ha]

theorem indep_zero (i : I) : Indep i (0 : A D) := map_zero _

theorem indep_one (i : I) : Indep i (1 : A D) := avg_one i

theorem indep_sum {J : Type*} {s : Finset J} {f : J → A D}
    (h : ∀ j ∈ s, Indep i (f j)) : Indep i (∑ j ∈ s, f j) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl h)

theorem Static.mul (ha : Static a) (hb : Static b) : Static (a * b) := by
  unfold Static; rw [map_mul, ha, hb]

theorem Static.add (ha : Static a) (hb : Static b) : Static (a + b) := by
  unfold Static; rw [map_add, ha, hb]

theorem Static.neg (ha : Static a) : Static (-a) := by
  unfold Static; rw [map_neg, ha]

theorem Static.sub (ha : Static a) (hb : Static b) : Static (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem Static.deriv (ha : Static a) (v) : Static (A.deriv v a) :=
  static_iff.mpr <| (deriv_comm et v a).trans (by rw [← A.dt, ha.dt, map_zero])

theorem Static.avg (ha : Static a) (i) : Static (A.avg i a) := by
  unfold Static; rw [start_avg, ha]

theorem Static.anti (ha : Static a) (i) : Static (A.anti i a) := by
  unfold Static; rw [start_anti, ha]

end PressureFeedback.SymbolAlgebra.A

end

end OAI.MathematicalPhysics.NavierStokes
