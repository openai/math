module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Mismatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Tuning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaShows

/-!
# Archimedean identification of scalars

Sector mismatch is impossible by the unit power argument:
choose peaking inputs to contract on the other sectors;
there we may apply the dial for a fixed multiple of each power at
no positive fee. Pass its action to the bead by hiking the port,
then divide. This identifies arithmetic scalar projections with
sector projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P2 P3 P5.Lie Proj.Hom TopologicalSpace
variable {C : Context} (B : Bead C) (p : Nat.Primes)

/-- Sector action as matrix. -/
def thetaMat (τ : ℕ) :
    LocallyConstant ArchSector ℂ →ₙₐ[ℝ]
      Matrix (B.S τ).shape (B.S τ).shape (End C.R.W.arch) where
  toFun φ := (B.theta φ τ).matrix
  map_zero' := by rw [theta_zero]; rfl
  map_add' _ _ := by rw [theta_add]; rfl
  map_mul' _ _ := by rw [mul_comm, theta_mul]; rfl
  map_smul' _ _ := by rw [theta_smul]; rfl

lemma thetaMat_one {τ} (ht : Small τ) : B.thetaMat τ 1 = (B.S τ).real.proj :=
  (congrArg matrix (B.theta_one ht)).trans (matrix_id _)

lemma fit_thetaMat (φ) {τ} (ht : Small τ) :
    (C.R.lie p).Fit (B.thetaMat τ φ) :=
  ((C.R.lie_good_iff p).mp (B.toSpec.shows_theta C φ ht).good).2.2.fit B.x

open Odd Pole

lemma Spec.price_small (s : Spec) (γ : ArchSector) (z : Qbar)
    (hz : z ≠ 0) (h : ‖γ.emb z‖ ≤ Real.exp (-18000)) :
    s.price z (label γ) ≤ 0 := by
  let x := γ.toPlace
  change s.rule.tariff _ _ (.inl x.1) ≤ 0
  rw [Ruler.tariff_apply, toll_arch _ x.2, growth_inl, ArchSector.toPlace_abs]
  have k := (Real.log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero γ.emb).mpr hz))).mpr h
  have hs := s.rule.s_pos
  have c := s.rule.charge_save s.span_window (k.trans (by norm_num))
  have d := c.trans (mul_le_mul_of_nonneg_left k (by positivity))
  rw [show s.rule.m = 2 from rfl, Nat.cast_ofNat]
  linarith

open BSD.Bound

lemma tidy_tunes {I : Type} {b : Budget I} {z : I → Qbar}
    (h : WidthOK b (fun i => (B.price (z i))⁺)) :
    TidyMotion C.R.plot b (fun i => B.tune (z i)) :=
  tidy_tune C B.toSpec (fun _ => B.x) (h.pull _)

lemma tune_mem (z) : B.tune z ∈ B.steadyRing :=
  ⟨B.tune_fit z, B.tidy_tunes (.const _ _)⟩

abbrev tone (z : Qbar) : B.steadyRing := ⟨B.tune z, B.tune_mem z⟩

lemma Spec.ok_price_pow (s : Spec) {I : Type} {b : Budget I} {j : I → ℕ}
    (hj : Runs b j) (η : Qbar) :
    WidthOK b (fun i => (s.price (Scale.dyadic * η^(j i+1)))⁺) := by
  refine tariff_ok (.const ..) (.const ..) (fun _ => s.span_window) ?_
  refine .mul (.const ..) (ScaledModerate.of_le'
    (f := fun i => hgt Scale.dyadic + hgt (η^(j i+1))) ?_ (fun i => ?_))
  · simp only [hgt_pow, Nat.cast_add, Nat.cast_one]
    exact .add (.const ..) ((ScaledModerate.add hj (.const ..)).mul (.const ..))
  · rw [abs_of_nonneg (hgt_nonneg _)]
    exact hgt_mul_le ..

def formalRealMat (τ : ℕ) :
    Formal →ₙ+* Matrix (B.S τ).shape (B.S τ).shape (End C.R.W.arch) where
  toFun z := rm (B.formal z τ)
  map_zero' := by
    rw [formal_zero]
    unfold rm toReal; rw [Functor.map_zero]; rfl
  map_add' x y := by
    rw [formal_add]
    unfold rm toReal; rw [Functor.map_add]; rfl
  map_mul' _ _ := by rw [mul_comm, formal_mul, rm_comp]

lemma thetaMat_formal (φ z τ) :
    Commute (B.thetaMat τ φ) (B.formalRealMat τ z) :=
  congrArg matrix (B.theta_formal φ z τ).symm

lemma thetaMat_eval (z τ) :
    B.thetaMat τ (ArchSector.eval z) = B.formalRealMat τ (Formal.canon z) :=
  congrArg matrix (B.theta_eval z τ)

lemma formalRealMat_lift {τ} (ht : Small τ) {z : Qbar} (hz : IsIntegral ℤ z) :
    B.formalRealMat τ (Formal.lift z) = (Scale.dyadic:ℝ)⁻¹ •
      rm (B.enact (B.tune (Scale.dyadic * z)) τ) := by
  have nsmul (n : ℕ) (f : (B.S τ).rational ⟶ (B.S τ).rational) :
      rm (n • f) = n • rm f := by
    induction n with
    | zero =>
      rw [zero_nsmul, zero_nsmul]
      simp only [rm, toReal, Functor.map_zero]; rfl
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul, ← ih]
      simp only [rm, toReal, Functor.map_add]; rfl
  change rm (B.formal (Formal.lift z) τ) = _
  rw [B.formal_lift ht, ← Scale.factor_dyadic hz, ← Scale.num, ← factor_lifted,
    nsmul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
  exact_mod_cast (Scale.pos z).ne'

variable {τ : ℕ}

lemma alpha_act (ht : Small τ) (x) {m} (hm : B.Fit m) :
    B.alpha x τ ≫ B.enact m τ = B.enact m τ ≫ B.alpha x τ := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  apply toFinite_inj p
  unfold toFinite
  rw [Functor.map_comp, Functor.map_comp, show (Raw.baseChange (C.R.af p)).map (B.alpha x τ)
    = _ from B.alpha_jet p ht x]
  exact (B.act_jet p ht hm _).symm

lemma theta_act (ht : Small τ) (φ) {m} (hm : B.Fit m) :
    B.theta φ τ ≫ (B.enact m τ).toReal = (B.enact m τ).toReal ≫ B.theta φ τ :=
  B.theta_intertwine B _ (fun x => by
    unfold toReal; rw [← Functor.map_comp, ← Functor.map_comp, B.alpha_act ht x hm]) φ

lemma sectorLink (ht : Small τ) :
    SectorLink (C.R.lie p) (B.daylight ht) (B.thetaMat τ) := by
  have d : 0 < (Scale.dyadic : ℝ) := Nat.cast_pos.mpr Scale.dyadic_pos
  refine ⟨(B.daylight_one ht).trans (B.thetaMat_one ht).symm, fun φ => B.fit_thetaMat p φ ht,
    Real.exp (-18000) / Scale.dyadic, div_pos (Real.exp_pos _) d, ?_⟩
  intro U η hi hn h
  let y (m : ℕ) := η^(m+1)
  let z (m : ℕ) := Scale.dyadic * y m
  have lift (m) := B.formalRealMat_lift ht (z := y m) (hi.pow _)
  refine ⟨fun m => B.formalRealMat τ (Formal.lift (y m)),
    fun _ _ => (B.thetaMat_formal ..).symm, ?_, ?_, ?_⟩
  · intro m φ
    dsimp only; rw [lift]
    exact (B.daylight_act ht φ (B.tone (z m))).symm.smul_left _
  · intro m
    have a : Formal.res (Formal.lift (y m) - Formal.canon (y m)) = 0 := by simp
    erw [B.thetaMat_eval (y m) τ, sq, ← map_sub, ← map_mul, Formal.square_zero a a, map_zero]
  have ad (m) := (B.tune_admits (z m)).mono (le_posPart _)
  have hu (m) (γ) (mem : γ ∈ U) : (B.price (z m))⁺ (label γ) ≤ ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero, Pole.posPart_apply]
    have nz : z m ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Scale.dyadic_pos.ne') (pow_ne_zero _ hn)
    refine (posPart_eq_zero.mpr (B.toSpec.price_small γ _ nz ?_)).le
    simp only [z,y,map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
    rw [mul_comm]
    have e := h γ mem
    apply (le_div_iff₀ d).mp
    refine (pow_le_of_le_one (norm_nonneg _) (e.trans ?_) (by omega)).trans e
    exact (div_le_one d).mpr ((Real.exp_le_one_iff.mpr (by norm_num)).trans
      (by exact_mod_cast Scale.dyadic_pos))
  have ok := B.toSpec.ok_price_pow Lookout.runs_first η
  obtain ⟨_,r,_⟩ := (B.rail_at ht).exists
  have pace : (r.spine p).Pace pc 0 (fun m => LC.indicator U (B.tone (z m))) := by
    refine r.pace_piece p (fun _ => U) (m := fun j => B.tune (z j))
      (e := fun j => (B.price (z j))⁺) (B.tidy_tunes ok) ok ad hu fun m => ?_
    classical
    ext γ
    rw [flow_apply, LC.indicator_apply, piece, LC.indicator_apply]
    split <;> rfl
  refine (pace.mix.smul_moderate (.const _ (Scale.dyadic:ℝ)⁻¹)).congr fun m => ?_
  dsimp only; rw [lift, mul_smul_comm]
  congr 1
  refine ((B.bandMix ht).act_indicator U (B.tone (z m))).trans (congrArg (· * _) ?_)
  change B.daylight ht ((LC.indicator U (1:ℤ)).map Int.cast) = _
  congr 1
  classical
  ext γ; by_cases mem : γ ∈ U <;> simp [LC.indicator_apply,mem]

lemma thetaMat_real (ht : Small τ) (φ : LocallyConstant ArchSector ℝ) :
    B.thetaMat τ (φ.map Complex.ofReal) = B.daylight ht φ :=
  (B.sectorLink ⟨2,Nat.prime_two⟩ ht).agree φ

theorem ScopeImpl.theta_int (φ : LocallyConstant ArchSector ℤ) {τ} (h : Small τ) :
    B.theta (φ.map fun x : ℤ => (x : ℂ)) τ = B.scope φ τ := by
  refine ext_matrix ?_
  have e : φ.map (Int.cast : ℤ → ℂ) =
      (φ.map (Int.cast : ℤ → ℝ)).map Complex.ofReal := by ext γ : 1; simp
  rw [e]
  exact (B.thetaMat_real h _).trans (B.daylight_int h φ)

/-! ## Denominators

Via interpolation with offset (Tuning).
-/

lemma alpha_simple (z : Qbar) :
    B.alpha z 1 = B.lifted z 1 := by
  apply toFinite_inj ⟨2,Nat.prime_two⟩
  rw [B.alpha_jet _ (.inl rfl), lifted_simple]

theorem formal_lift_integral (ht : Small τ) {z : Qbar} {d : ℕ}
    (hz : IsIntegral ℤ ((d : Qbar) * z)) :
    ∃ f : B.S τ ⟶ B.S τ, f.over (C.R.palette.live B.support) ∧
      f.rational = (Scale.dyadic * d) • B.formal (Formal.lift z) τ := by
  rw [B.formal_lift ht]
  exact B.lifted_integral ht hz

theorem alpha_integral {z : Qbar} {d : ℕ} (hz : IsIntegral ℤ ((d : Qbar) * z)) :
    ∃ f : B.S 1 ⟶ B.S 1, f.over (C.R.palette.live B.support) ∧
      f.rational = (Scale.dyadic * d) • B.alpha z 1 := by
  rw [alpha_simple]
  exact B.lifted_integral (.inl rfl) hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
