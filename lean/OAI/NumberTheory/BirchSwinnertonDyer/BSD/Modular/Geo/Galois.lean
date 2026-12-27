module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Corr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Width
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo

/-!
# The Galois action on tuples

Using GF’s action on the modular function field, and the cyclotomic
change-of-tag. This action commutes with all finite correspondences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

variable {N : ℕ} [NeZero N]
variable (σ τ : ℂ ≃+* ℂ)

lemma cyc_autRat (N : ℕ) [NeZero N] :
    Common.cycMod ℚ N (autRat σ) = GF.cyc N σ := by
  obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) N
  apply Units.ext
  apply (Common.cycMod_unique (autRat σ) h _).mpr
  apply qbarComplex.injective
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [qbarComplex_autRat, map_pow]
  exact GF.cyc_spec N σ (by rw [← map_pow, h.pow_eq_one, map_one])

/-- The cyclotomic character on abstract complex automorphisms. -/
def cycHat : (ℂ ≃+* ℂ) →* Uhat where
  toFun s q := Common.cyc ℚ q (autRat s)
  map_one' := by funext; simp
  map_mul' := by intros; funext; simp

lemma cycHat_apply (q : Nat.Primes) : cycHat σ q = Common.cyc ℚ q (autRat σ) := rfl

lemma reduce_cycHat_pow (q : Nat.Primes) (n : ℕ) :
    Uhat.reduce (q.val^n) (cycHat σ) = GF.cyc (q.val^n) σ := by
  rw [← cyc_autRat, Uhat.reduce_pow]
  exact Units.ext (Common.cyc_toZModPow ..)

/-- The adelic cyclotomic matrix. -/
def D : (ℂ ≃+* ℂ) →* Khat where
  toFun s := Khat.diag 1 (cycHat s)
  map_one' := by simp
  map_mul' := by simp [Khat.diag_mul]

lemma D_eq : D σ = Khat.diag 1 (cycHat σ) := rfl

lemma D_apply (q : Nat.Primes) : D σ q = GL2.diag 1 (cycHat σ q) := rfl

@[simp] lemma D_det : (D σ).det = cycHat σ := by simp [D_eq]

lemma D_comm : Commute (D σ) (D τ) := by
  show D σ * D τ = D τ * D σ
  simp [D_eq, Khat.diag_mul, mul_comm (cycHat σ)]

@[simp] lemma reduce_D (N : ℕ) [NeZero N] :
    Khat.reduce N (D σ) = GF.dmat N σ := by
  apply GL2.factor_ext
  intro q
  unfold factorCast
  rw [Khat.cast_reduce, GF.cast_dmat, D_eq, Khat.reduce_diag, map_one, reduce_cycHat_pow, GF.dmat]

@[simp] lemma reduce_cycHat (N : ℕ) [NeZero N] :
    Uhat.reduce N (cycHat σ) = GF.cyc N σ := by
  rw [← D_det, ← Khat.det_reduce, reduce_D, GF.det_dmat]

lemma D_diag_comm (a b : ℚˣ) (h) : Commute (includeG (D σ)) (ratG (GQ.diag a b h)) := by
  apply G.commute
  intro q
  rw [ratG_apply, ratAt_diag, includeG_apply, D_apply, includeK_diag]
  exact (by simp [Commute, SemiconjBy, GL2.diag_mul, mul_comm])

variable {p q : Nat.Primes}

lemma cycHat_atGal (g : Gq q) (p : Nat.Primes) :
    cycHat (atGal q g) p = Common.cyc ℚ_[q] p g := by
  rw [cycHat_apply, autRat_atGal, cyc_loc]

lemma D_inertia {g : Gq q} (h : g ∈ Iq q) (hp : p ≠ q) :
    D (atGal q g) p = 1 := by
  rw [D_apply, cycHat_atGal, cyc_Iq hp.symm h]
  simp

lemma cycHat_Fq (hp : p ≠ q) :
    (cycHat (atGal q (Fq q)) p).val = q.val := by
  rw [cycHat_atGal, cyc_Fq hp.symm]

open scoped MatrixGroups

lemma int_upper (x : ℤ) : GQ.int (ModularGroup.T ^ x) = GQ.upper x := by
  ext i j
  rw [GQ.int_apply, ModularGroup.coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp

open OnePoint in
lemma rational_induction {P : GQ → Prop}
    (int : ∀ γ, P (GQ.int γ)) (diag : ∀ a d h, P (GQ.diag a d h))
    (mul : ∀ r s, P r → P s → P (r*s)) (r : GQ) : P r := by
  have up (x : ℚ) : P (GQ.upper x) := by
    let d : ℚ := x.den
    have hd : 0 < d := Nat.cast_pos.mpr x.den_pos
    have hd' : 0 < d⁻¹ := inv_pos.mpr hd
    have e : GQ.upper x =
        GQ.diag d⁻¹ 1 (by simpa) * GQ.upper x.num * GQ.diag d 1 (by simpa) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply, hd.ne']
      rw [mul_comm, ← div_eq_mul_inv]
      exact x.num_div_den.symm
    rw [e, ← int_upper]
    exact mul _ _ (mul _ _ (diag ..) (int _)) (diag ..)
  obtain ⟨γ,hγ⟩ := GQ.exists_int (r • (∞ : OnePoint ℚ))
  rw [← mul_inv_cancel_left (GQ.int γ) r]
  refine mul _ _ (int _) ?_
  let t := (GQ.int γ)⁻¹ * r
  have ht : t 1 0 = 0 := by
    rw [← GQ.smul_infty_eq]
    unfold t
    rw [mul_smul, ← hγ, inv_smul_smul]
  have hp : 0 < t 0 0 * t 1 1 := by simpa [GQ.det_eq, ht] using t.det_pos
  have hn : t 0 0 ≠ 0 := (mul_ne_zero_iff.mp hp.ne').1
  have e : t = GQ.diag _ _ hp * GQ.upper (t 0 1 / t 0 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply, ht]
    field_simp
  change P t
  rw [e]
  exact mul _ _ (diag ..) (up _)

namespace E

open GF

variable {U V : Level}

private def twist (f : E U) (t : G) : F :=
  F.gal σ (eval (includeG (D σ) * t) f)

private lemma int_twist_one (f : E U) (γ : SL(2,ℤ)) :
    F.slash (GQ.int γ) (F.gal σ (eval (includeG (D σ)) f)) =
      F.gal σ (eval (includeG (D σ) * (ratG (GQ.int γ))⁻¹) f) := by
  obtain ⟨n,hn,le⟩ := U.exists_principal_le
  have : NeZero n := ⟨hn⟩
  let d := dmat n σ
  obtain ⟨δ,hδ⟩ := GF.exists_red (d * GF.red n γ * d⁻¹) (by simp)
  have he : GF.red n δ * d = d * GF.red n γ := by rw [hδ]; group
  rw [← F.gal_slash σ (eval_level le f _) he, eval_slash, rat_int, ← map_inv includeG, ← map_mul]
  refine congrArg _ (eval_same_red le f ?_)
  simp [red_int,hδ,d,mul_assoc]

private lemma twist_slash (f : E U) (r : GQ) :
    ∀ t, F.slash r (twist σ f t) = twist σ f ((ratG r)⁻¹ * t) := by
  induction r using rational_induction with
  | int γ =>
    intro t
    obtain ⟨V,hV⟩ := U.shrink_sub t
    simpa only [twist, eval_shift, mul_assoc] using
      int_twist_one σ (shift t hV f) γ
  | diag a d h =>
    intro t
    have ne := mul_ne_zero_iff.mp h.ne'
    have comm := D_diag_comm σ (Units.mk0 a ne.1) (Units.mk0 d ne.2) h
    change Commute _ (ratG (GQ.diag a d h)) at comm
    unfold twist
    rw [← F.gal_diag, ← mul_assoc, comm.inv_right.eq, mul_assoc, ← map_inv,
      eval_rat, inv_inv]
  | mul r s hr hs =>
    intro t
    rw [F.slash_mul, hr,hs,map_mul,mul_inv_rev,mul_assoc]

private def turn (f : E U) : E U :=
  mk U (twist σ f)
    (fun r t => by rw [twist_slash,map_inv,inv_inv])
    (fun t u hu => by unfold twist; rw [← mul_assoc,eval_fixed _ _ hu])

private lemma eval_turn (f : E U) (t) :
    eval t (turn σ f) = F.gal σ (eval (includeG (D σ) * t) f) := eval_mk ..

private lemma turn_one (f : E U) : turn 1 f = f :=
  ext' fun _ => by simp [eval_turn,F.gal_one]

private lemma turn_turn (f : E U) : turn (σ*τ) f = turn σ (turn τ f) :=
  ext' fun _ => by rw [eval_turn, eval_turn, eval_turn,
    F.gal_mul, map_mul, (D_comm σ τ).eq,map_mul,mul_assoc]

/-- Galois action on tuples. -/
@[no_expose]
def gal (U : Level) : (ℂ ≃+* ℂ) →* (E U ≃+* E U) where
  toFun s := {
    toFun := turn s
    invFun := turn s⁻¹
    left_inv _ := by rw [← turn_turn, inv_mul_cancel, turn_one]
    right_inv _ := by rw [← turn_turn, mul_inv_cancel, turn_one]
    map_mul' _ _ := ext' (by simp [eval_turn])
    map_add' _ _ := ext' (by simp [eval_turn])
  }
  map_one' := DFunLike.ext _ _ turn_one
  map_mul' _ _ := DFunLike.ext _ _ (turn_turn _ _)

lemma eval_gal (f : E U) (t : G) :
    eval t (gal U σ f) = F.gal σ (eval (includeG (D σ) * t) f) := eval_turn ..

lemma eval_gal_int (f : E U) (k : Khat) :
    eval (includeG k) (gal U σ f) = F.gal σ (eval (includeG (D σ * k)) f) := by
  rw [eval_gal, map_mul]

lemma gal_const (c : ℂ) :
    gal U σ (algebraMap ℂ (E U) c) = algebraMap ℂ (E U) (σ c) :=
  ext' (by simp [eval_gal,F.gal_const])

@[simp] lemma gal_j : gal U σ (j U) = j U :=
  ext (by intro k; rw [eval_gal_int, eval_j,eval_j,F.gal_j])

lemma gal_shift (g : G) (hg : Shift U V g) (f : E U) :
    gal V σ (shift g hg f) = shift g hg (gal U σ f) :=
  ext' (by simp [eval_gal, mul_assoc])

lemma gal_pull (h : V ≤ U) (f : E U) :
    gal V σ (pull h f) = pull h (gal U σ f) :=
  ext' (by simp [eval_gal])

lemma gal_deck (g : G) (hg : g ∈ Subgroup.normalizer U.sub) (f : E U) :
    gal U σ (deck g hg f) = deck g hg (gal U σ f) :=
  ext' (by simp [eval_gal,mul_assoc])

end E

open E

variable {ι : Type} [Fintype ι] {U V : Level} {r : ι → G}

lemma Corr.gal_prod (c : Corr U V r) (f : E U) :
    gal V σ (c.prod f) = c.prod (gal U σ f) :=
  ext' (by simp [eval_gal,c.eval_prod,mul_assoc])

lemma Corr.gal_sum (c : Corr U V r) (f : E U) :
    gal V σ (c.sum f) = c.sum (gal U σ f) :=
  ext' (by simp [eval_gal,c.eval_sum,mul_assoc])

variable {t : G} {d : ℕ}

lemma Width.of_turn (h : Width U (includeG (D σ) * t) d) :
    Width U t d := by
  refine ⟨h.pos, fun f => ?_⟩
  obtain ⟨g,rfl⟩ := (gal U σ).surjective f
  rw [eval_gal]
  exact GF.F.period_gal σ (h.periodic g) h.pos

lemma Width.turn (h : Width U t d) :
    Width U (includeG (D σ) * t) d := by
  apply Width.of_turn σ⁻¹
  simpa

lemma Width.series_gal (h : Width U t d) (f : E U) :
    h.series (gal U σ f) = GF.coeffMap σ ((h.turn σ).series f) := by
  rw [series_eq, eval_gal, GF.F.qexp_gal σ h.pos ((h.turn σ).periodic f), series_eq]

lemma Width.turn_int {k : Khat} (h : Width U (includeG k) d) :
    Width U (includeG (D σ * k)) d := by
  rw [map_mul]
  exact h.turn σ

lemma Width.series_gal_int {k : Khat} (h : Width U (includeG k) d) (f : E U) :
    h.series (gal U σ f) = GF.coeffMap σ ((h.turn_int σ).series f) := by
  rw [series_gal]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
