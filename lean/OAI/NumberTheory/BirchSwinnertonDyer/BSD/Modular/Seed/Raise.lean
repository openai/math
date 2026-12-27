module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed.Octahedron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Raise

/-!
From an Artin weight-one form to a weight-two signal for its half
cyclotomic twist.
We keep the same level outside 3.

The weight raising follows the approach of
`OAI.NumberTheory.RankCircuits.XL.Seed.Raise`. For each residue t
modulo a power of 3, multiply by an auxiliary weight-one form congruent
to the constant given by the half-character at t. Project the product
to the progression t. Summing over t raises the weight and introduces
the twist at the same time.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed

open Common UpperHalfPlane Filter CongruenceSubgroup
open scoped ModularForm MatrixGroups

abbrev three : Nat.Primes := ⟨3,by decide⟩
variable (X : Start three)

def rGL : Gℚ →* GL (Fin 2) k₃ :=
  MonoidHom.toHomUnits X.r.toMonoidHom

def finiteLift : GRep Gℚ R₃ where
  __ := (Units.coeHom _).comp (octahedral.comp (rGL X))
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro g
    refine continuousAt_const (y := (octahedral (rGL X g)).val) |>.congr ?_
    filter_upwards [X.r.continuous.continuousAt (x:=g) ((isOpen_discrete {X.r g}).mem_nhds rfl)] with h hh
    exact congrArg (fun x => (octahedral x).val) (Units.ext (Eq.symm hh))

theorem finiteLift_apply (g) : finiteLift X g = (octahedral (rGL X g)).val := rfl


theorem finiteLift_mod (g) : (finiteLift X g).map mod₃ = X.r g :=
  congrArg Units.val (mod₃_octahedral _)

theorem finiteLift_det (g) :
    (finiteLift X g).det = ω₃ (mod₃ (cyc ℚ three g)) := by
  rw [finiteLift_apply, det_octahedral]
  exact congrArg ω₃ (X.cyclo g)

theorem finiteLift_conj : finiteLift X qbarConj = signMat _ :=
  octahedral_diag (x := rGL X qbarConj) X.conj

theorem finiteLift_eq {g h} (e : X.r g = X.r h) : finiteLift X g = finiteLift X h :=
  congrArg (fun x => (octahedral x).val) (show rGL X g = rGL X h from Units.ext e)

def twist : GRep Gℚ R₃ where
  toFun g := half (cyc ℚ three g) • finiteLift X g
  map_one' := by simp
  map_mul' x y := by rw [smul_mul_smul_comm]; simp
  continuous_toFun := (continuous_half.comp (Units.continuous_val.comp
    (cyc_continuous ℚ three))).smul (finiteLift X).continuous

theorem twist_apply (g) : twist X g = half (cyc ℚ three g) • finiteLift X g := rfl

theorem twist_frob {q} (hq : q ≠ three) :
    (twist X).tr (Frob q) = half q.val * (finiteLift X).tr (Frob q) := by
  rw [GRep.tr,twist_apply,Matrix.trace_smul,cyc_Frob hq]
  rfl


theorem half_neg_one : half (-1) = 1 :=
  (half_root _).unique ⟨half_sq _,mod₃_half _⟩ (by simp)

theorem restore : X.Restore (twist X) where
  cyclo g := by
    rw [twist_apply, Matrix.det_smul,Fintype.card_fin,half_sq,finiteLift_det,mul_right_comm,
      ← sq,ω₃_sq (unit₃.mp (cyc ℚ three g).isUnit),one_mul]
    rfl
  conj := by rw [twist_apply,finiteLift_conj,cyc_qbarConj, Units.val_neg, Units.val_one,
    half_neg_one, one_smul]
  red := by
    ext g i j
    rw [GRep.extend_entry,twist_apply,Matrix.smul_apply,smul_eq_mul]
    change mod₃ _ = _
    rw [map_mul,mod₃_half,square₃ (unit₃.mp (cyc ℚ three g).isUnit), one_mul,← finiteLift_mod]
    rfl

theorem twist_Iq {q} (hq : q ≠ three) {i} (hi : i ∈ Iq q) (h : X.r (loc q i) = 1) :
    twist X (loc q i) = 1 := by
  rw [twist_apply,Modular.cyc_loc,cyc_Iq hq hi, Units.val_one,map_one,one_smul,
    finiteLift_eq X (show _ = X.r 1 by rw [map_one,h]),map_one]


/-- Output target of the converse theorem. -/
structure WeightOne (N : ℕ) (f : ℍ → ℂ) (a : ℕ → R₃) : Prop where
  qseries : QSeries 1 f (arch three ∘ a)
  one : a 1 = 1
  controlled : Controlled f
  transform : ∀ γ ∈ Gamma0 (N*3), f ∣[(1:ℤ)] γ = arch three (ω₃ (γ 0 0)) • f
  euler : ∀ᶠ q : Nat.Primes in cofinite, ∀ m,
    a (q*m) + ω₃ q.val * (if q.val ∣ m then a (m/q) else 0) =
      (finiteLift X).tr (Frob q) * a m

variable {X} {N : ℕ} {f : ℍ → ℂ} {a : ℕ → R₃}

namespace WeightOne

variable (h : WeightOne X N f a)
include h

theorem invariant : Invariant (Gamma1 (N*3)) 1 f := by
  intro γ hγ
  rw [h.transform _ (Gamma1_in_Gamma0 _ hγ), ((Gamma1_mem 3 _).mp
    (gamma1_mono (dvd_mul_left ..) hγ)).1,map_one,map_one,one_smul]

theorem twisted :
    let b (m : ℕ) := half m * a m
    ∀ᶠ q : Nat.Primes in cofinite, ∀ m,
      b (q*m) + q.val * (if q.val ∣ m then b (m/q) else 0) =
        (twist X).tr (Frob q) * b m := by
  dsimp only
  filter_upwards [h.euler, eventually_cofinite_ne three] with q eq hq m
  rw [Nat.cast_mul,map_mul,twist_frob _ hq]

  rw [mul_mul_mul_comm (half _) ((finiteLift X).tr _), ← eq m,mul_add]
  congr 1
  split
  · have e : (q.val : k₃) ≠ 0 := by
      have hu := (cyc ℚ three (Frob q)).isUnit
      rw [cyc_Frob hq] at hu
      simpa using unit₃.mp hu
    rw [show half m = half q.val * half ↑(m/q) by
      rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' ‹q.val ∣ m›]]
    have he : half q.val ^ 2 * ω₃ q.val = q.val := by
      rw [half_sq,map_natCast,mul_right_comm,← sq,ω₃_sq e,one_mul]
    linear_combination -(half ↑(m/q) * a (m/q)) * he
  · simp


theorem eigen (n) : Eigen three n (twist X) (fun m => red three n (half m * a m)) := by
  filter_upwards [h.twisted] with q eq
  funext m
  simpa [T,apply_ite (red three n)] using congrArg (red three n) (eq m)

end WeightOne


/- Package the auxiliary family, reindexed by the half-character of
a progression index. -/

private def u (n : ℕ) (t : Coeff three n) : Coeff three n :=
  red three n (half t.val)

private theorem u_red (n) (x : R₃) : u n (red three n x) = red three n (half x) := by
  apply half_congr
  simp [red]

private theorem u_sq_mul (n) (x : ℤ) (t : Coeff three n) :
    u n ((x:Coeff three n)^2 * t) = red three n (ω₃ x) * x * u n t := by
  obtain ⟨y,rfl⟩ := ZMod.ringHom_surjective (red three n) t
  rw [← map_intCast (red three n), ← map_pow, ← map_mul, u_red,u_red,
    map_mul (f:=half),map_pow, half_sq,map_intCast,map_mul,map_mul]


namespace WeightOne

private theorem family (h : WeightOne X N f a) (n) :
    ∃ F : Coeff three n → ℍ → ℂ, (∀ t, Controlled (F t)) ∧
      (∀ γ ∈ Gamma0 (N*3*three.val^n), ∀ t,
        F t ∣[(2:ℤ)] γ = F ((γ 0 0 : Coeff three n)^2 * t)) ∧
      ∀ t, Res three n (F t) (fun m => u n t * red three n (a m)) := by
  obtain ⟨g,b,hodd,hslash,hc,hq,hb⟩ :=
    Quasi.auxiliary (three.val^n) ((show Odd three.val by decide).pow)
  refine ⟨fun t => f * g (u n t), fun t => h.controlled.mul (hc _),?_,?_⟩
  · intro γ hγ t
    dsimp only
    have hg := gamma0_mono (dvd_mul_right ..) hγ
    rw [show (2:ℤ) = 1+1 by rfl, ModularForm.mul_slash_SL2,h.transform _ hg,
      hslash _ (gamma0_mono (dvd_mul_left ..) hγ), u_sq_mul]
    have ad := gamma0_ad (gamma0_mono (dvd_mul_left 3 _) hg)
    have e : (γ 0 0 : k₃) ≠ 0 := left_ne_zero_of_mul_eq_one ad
    rcases sq_eq_one_iff.mp (ω₃_sq e) with he | he <;>
      simp [he,hodd]

  · intro t
    have hr : Res three n f (fun m => red three n (a m)) :=
      ⟨a,h.qseries,fun _ => rfl⟩
    convert hr.mul (Res.of_int (hq (u n t))) using 1
    funext m
    rw [Finset.sum_eq_single_of_mem (m,0) (by simp)]
    · simp [hb,mul_comm]
    rintro ⟨i,j⟩ hij hne
    have : j ≠ 0 := by
      rintro rfl
      simp [show i = m from by simpa using hij] at hne
    simp [hb,this]


theorem raise [NeZero N] (h : WeightOne X N f a) (n : ℕ) :
    Signal three n (N * 3 * three.val^n * (three.val^n)^2) (twist X) := by
  obtain ⟨F,hc,hs,hr⟩ := h.family n
  have hi (t) : Invariant (Gamma1 (N*3*three.val^n)) 2 (F t) := by
    intro γ hγ
    rw [hs _ (Gamma1_in_Gamma0 _ hγ), ((Gamma1_mem ..).mp
      (gamma1_mono (dvd_mul_left ..) hγ)).1, one_pow, one_mul]
  apply signal (f := ∑ t, slice 1 t (F t)) (restore X) _ _ _ (h.eigen n)
  · refine ⟨Controlled.sum (fun t _ => (hc t).slice t), fun γ hγ => ?_⟩
    have hg := gamma0_mono (dvd_mul_right ..) hγ
    simp_rw [SlashAction.sum_slash, slice_slash (hi _) hγ, hs _ hg]
    let a : (Coeff three n)ˣ := Units.mkOfMulEqOne _ _
      (gamma0_ad (gamma0_mono (dvd_mul_left ..) hg))
    have e : (γ 0 0 : Coeff three n)^2 = ↑(a^2) := (Units.val_pow_eq_pow_val a 2).symm
    simp only [e]
    exact Equiv.sum_comp (a^2).mulLeft (fun t => slice 1 t (F t))

  · convert Res.sum (fun t _ => (hr t).slice t) using 1
    funext m
    rw [map_mul,← u_red,map_natCast]
    simp [Finset.sum_apply]
  · simp [h.one]

end WeightOne

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed
