module
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Service
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
import OAI.NumberTheory.HeckeWeil.T.Core.Shift
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale

/-!
# Price landing

Load HW prices through panels and change of units.
Using pure scalar twists at finite trims to compare scores on both sides,
conclude exact agreement through trim limit.
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.RankCircuits ScoreSector
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM.TPM.LandingProof

local notation "Loc" => OAI.NumberTheory.Transcendence.Tensor.Layout

/-! ## Change of units and isometric placement -/

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K}
variable (P : Price E C) {d : ℝ} (hd : 0 < d)

open OAI.NumberTheory.ExtendedRiemannHypothesis (scaleBot)

lemma charge (r : ℝ) :
    (C.inUnits hd).charge r = scaleBot d⁻¹ (C.charge r) := by
  simp [Tariff.charge, Tariff.inUnits, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, div_eq_inv_mul]

lemma cc : (C.inUnits hd).c = d⁻¹ * C.c := by
  simp only [Tariff.c, Tariff.inUnits]
  split <;> ring

def units : Price E (C.inUnits hd) where
  val L T := scaleBot d⁻¹ (P.val (L.map (d • ·)) T)
  val_eq_bot := OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_eq_bot.trans P.val_eq_bot
  val_tmul L M T U := by rw [L.map_prod, P.val_tmul, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add]
  val_smul L a T := by
    rw [P.val_smul, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, Tariff.scalar, Tariff.scalar, charge]; rfl
  val_mv h T := by
    rw [charge, ← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono (by positivity) (P.val_mv (h.map _) T)
  direct hs hl h := by
    rw [P.direct (hs.image _) (map_supp hl _) ?_, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_soft (by positivity),
      width_smul, abs_of_pos hd, mul_add, inv_mul_cancel_left₀ hd.ne', cc]
    intro a ha i j x y r
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact h b hb i j x y (r b rfl)
  move L a b T := by
    simp only [Layout.map_prod, Layout.map_atom]
    convert OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono (by positivity : 0 ≤ d⁻¹) (P.move _ (d • a) _ T) using 1
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, dist_smul₀, Real.norm_of_nonneg hd.le,
      mul_assoc, inv_mul_cancel_left₀ hd.ne']

lemma units_real {X : Type} [Finite X] (L : Loc E X) (T : X → K) :
    (units P hd).real L T * d = P.real (L.map (d • ·)) T := by
  change (scaleBot _ _).unbotD 0 * _ = (P.val _ _).unbotD 0
  cases P.val (L.map (d • ·)) T
  · simp
  · simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.unbotD_coe]
    field_simp

end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Deck E}
variable {K : Type} [Field K] {B : Primer D K}
variable {v : FinPlace K} {t : ℕ+}
variable (p : Panel B (.fin v) t) {d : ℝ} (hd : 0 < d)
variable (j : Site →ₗᵢ[ℝ] FloorSpace E)

def normalized : Price Site (ticketTariff v t hd) :=
  units (p.base.pull j.isometry) hd


variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma relay (ι : F →ₗᵢ[ℝ] E) {g : F → E} (hg : Isometry g) :
    ∃ φ : E → E, Isometry φ ∧ ∀ x, φ (ι x) = g x := by
  let a := hg.affineIsometryOfStrictConvexSpace
  let b := a.linearIsometry.comp ι.equivRange.symm.toLinearIsometry
  refine ⟨(· + g 0) ∘ b.extend, (isometry_add_right _).comp b.extend.isometry, fun x => ?_⟩
  change b.extend (ι.equivRange x) + a 0 = a x
  rw [LinearIsometry.extend_apply]
  change a.linearIsometry (ι.equivRange.symm _) + a 0 = _
  rw [ι.equivRange.symm_apply_apply]
  simpa using (a.map_vadd 0 x).symm

open Module

def inR (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G] :
    F →ₗᵢ[ℝ] WithLp 2 (G × F) where
  toFun x := WithLp.toLp 2 (0,x)
  map_add' x y := by apply WithLp.ofLp_injective; ext <;> simp
  map_smul' a x := by apply WithLp.ofLp_injective; ext <;> simp
  norm_map' x := by simp

lemma into [FiniteDimensional ℝ F] (h : finrank ℝ F ≤ finrank ℝ E) :
    Nonempty (F →ₗᵢ[ℝ] E) := by
  let G := EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ F))
  let H := WithLp 2 (G × F)
  have e : finrank ℝ H = finrank ℝ E := by
    rw [(WithLp.linearEquiv _ ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      Nat.sub_add_cancel h]
  let u := ((stdOrthonormalBasis ℝ H).reindex (finCongr e)).repr.trans
    (stdOrthonormalBasis ℝ E).repr.symm
  exact ⟨u.toLinearIsometry.comp (inR G)⟩

lemma deckEntry (h : 2 ≤ finrank ℝ E) : Nonempty (Site →ₗᵢ[ℝ] FloorSpace E) := by
  apply into
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq,
    (WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq,
    finrank_prod, finrank_prod, finrank_euclideanSpace_fin]
  omega

lemma compat (ι : F →ₗᵢ[ℝ] Site) {g : F → FloorSpace E} (hg : Isometry g)
    {X : Type} [Finite X] (L : Loc F X) (T : X → Cp v.1) :
    (normalized p hd j).real (L.map ι) T * d =
      p.price.real (L.map (fun x => D.a.site (g (d • x)))) T := by
  obtain ⟨φ,hφ,e⟩ := relay (j.comp ι) hg
  rw [normalized, units_real]
  change p.base.real ((_ : Loc _ _).map j) _ = _
  rw [← p.inv _ _ φ hφ, ← p.rest]
  simp only [← Layout.map_comp]
  refine congrArg (fun f => p.price.real (L.map f) T) (funext fun x => ?_)
  simp [← e, map_smul]

lemma cloudCompat {g : Plane → FloorSpace E} (hg : Isometry g)
    {X : Type} [Finite X] (L : Loc Plane X) (T : X → Cp v.1) :
    (normalized p hd j).real (L.map (cloud 1)) T * d =
      p.airPrice.real (L.map (fun x => D.a.site (g (d • x)))) T := by
  rw [show cloud 1 = (inR ℝ) by funext x; simp only [cloud, one_smul]; rfl]
  exact compat p hd j _ hg L T

/-! ## Scalar twists -/

section Twist

variable {C : Tariff K}

def wage (C : Tariff K) (x : K) : ℝ := C.lam * Real.log (C.abv x)

lemma wage_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    wage C (x * y) = wage C x + wage C y := by
  rw [wage, map_mul, Real.log_mul (C.abv.pos hx).ne' (C.abv.pos hy).ne', mul_add]; rfl

lemma wage_inv (x : K) : wage C x⁻¹ = -wage C x := by
  simp [wage]

lemma wage_dense [IsAlgClosed K] (large : ∃ x, 1 < C.abv x)
    (r ε : ℝ) (he : 0 < ε) :
    ∃ y, y ≠ 0 ∧ r ≤ wage C y ∧ wage C y ≤ r + ε := by
  obtain ⟨x,hx⟩ := large
  have hx0 := C.abv.pos_iff.mp (zero_lt_one.trans hx)
  have hw : 0 < wage C x := mul_pos C.pos (Real.log_pos hx)
  obtain ⟨q,l,u⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hw).mpr
    (show r < r + ε by linarith))
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ q.num) q.den_pos
  have e := congrArg (wage C) hy
  rw [wage, wage, map_pow, map_zpow₀, Real.log_pow, Real.log_zpow] at e
  have e' : wage C y = q * wage C x := by
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff (by positivity), wage, wage]
    linear_combination e
  refine ⟨y, ?_, e'.symm ▸ ((div_lt_iff₀ hw).mp l).le, e'.symm ▸ ((lt_div_iff₀ hw).mp u).le⟩
  intro hz
  rw [hz, zero_pow q.den_pos.ne'] at hy
  exact zpow_ne_zero _ hx0 hy.symm

variable {X : Type} [Finite X]

lemma twist [IsAlgClosed K] (large : ∃ x, 1 < C.abv x)
    {S : Type} {L : Loc S X} {s : X → ℝ} (hs : L.view.Score s) {ε : ℝ} (he : 0 < ε) :
    ∃ f : X → K, L.Pure f ∧ ∀ x, f x ≠ 0 ∧ s x ≤ wage C (f x) ∧ wage C (f x) ≤ s x + ε := by
  induction hs generalizing ε with
  | const r =>
      obtain ⟨y,hy⟩ := wage_dense large r ε he
      exact ⟨_, L.pure_const y, fun _ => hy⟩
  | @site a s ha =>
      choose y hy using fun r => wage_dense large r ε he
      refine ⟨y ∘ s, ?_, fun x => hy _⟩
      have h : L.At a (y ∘ s) := fun _ _ h => congrArg y (ha h)
      exact h.pure
  | add _ _ i j =>
      obtain ⟨f,hf,fi⟩ := i (half_pos he)
      obtain ⟨g,hg,gi⟩ := j (half_pos he)
      refine ⟨_, hf.mul hg, fun x => ?_⟩
      rw [wage_mul (fi x).1 (gi x).1]
      exact ⟨mul_ne_zero (fi x).1 (gi x).1, add_le_add (fi x).2.1 (gi x).2.1,
        by linarith [(fi x).2.2,(gi x).2.2]⟩

omit [Finite X] in
lemma inverse {S : Type} {L : Loc S X} {f : X → K} (h : L.Pure f) : L.Pure (fun x => (f x)⁻¹) := by
  obtain ⟨s,c,g,h,e⟩ := h
  refine ⟨s,c⁻¹,fun i x => (g i x)⁻¹, ?_, ?_⟩
  · exact fun i _ _ hi => congrArg Inv.inv (h i _ _ hi)
  · intro x; dsimp; rw [e, mul_inv, Finset.prod_inv_distrib]

lemma hw_le [ScoreAPI] [C.Full] (P : Price E C) (na : ¬ C.arch) {L : Loc E X}
    {s t : X → ℝ} (hs : L.view.Score s) (ht : L.view.Score t)
    {f : X → K} (hf : L.Pure f) (hf0 : ∀ x, f x ≠ 0)
    (h : ∀ x, t x + wage C (f x) ≤ s x)
    {T U : X → K} (e : ∀ x, U x = T x * f x) :
    P.score L.view t U ≤ P.score L.view s T := by
  rw [show U = mv (Matrix.diagonal f) T by rw [mv_diagonal]; ext x; rw [e,mul_comm]]
  refine (P.score_mv hs ht (.diagonal hf) T).trans (add_le_of_nonpos_right ?_)
  rw [← WithBot.coe_zero]
  apply C.toll_le_of_nonarch na
  intro y x
  by_cases hy : y = x
  · subst y
    rw [Matrix.diagonal_apply_eq, Tariff.scalar, Tariff.charge, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot,
        ite_eq_right (C.abv.pos (hf0 x)).ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, add_comm, zero_add, ← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr (h x)
  · simp [Matrix.diagonal_apply_ne _ hy]

omit [Finite X] in
lemma rc_le {S : Type} {v : AbsoluteValue K ℝ} {W : Finset S → ℝ} (Q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v)
    {L : Loc S X} {s t : X → ℝ} (hs : L.IsScore s)
    {f : X → K} (hf : L.Pure f)
    (h : ∀ x, t x + Real.log (v (f x)) ≤ s x)
    {T U : X → K} (e : ∀ x, U x = T x * f x) :
    Q.sector L t U ≤ Q.sector L s T :=
  Q.sector_le_of_pull_mul (f := id) hs (fun _ _ _ => id) hf e (fun x _ => h x)

include hd in
lemma bridge [ScoreAPI] [IsAlgClosed K] (P : Price E C) (na : ¬ C.arch)
    (large : ∃ x, 1 < C.abv x)
    {R S : Type} {v : AbsoluteValue K ℝ} {W : Finset S → ℝ} (Q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v)
    (rel : ∀ x : K, Real.log (v x) = d * wage C x)
    (L : Loc R X) (φ : R → E) (ψ : R → S)
    (matchPrice : ∀ T, P.real (L.map φ) T * d = Q.real (L.map ψ) T)
    (s : X → ℝ) (hs : L.IsScore s) (T : X → K) :
    embedBot (P.score (L.map φ).view s T) * (d : EReal) =
      Q.sector (L.map ψ) (fun x => d * s x) T := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  let L₁ := L.map φ
  let L₂ := L.map ψ
  have sep : L₁.view.Separates := fun _ _ => L₁.separate
  have hs₁ : L₁.view.Score s := (hs.map φ).toView
  let s₂ x := d * s x
  have hs₂ : L₂.IsScore s₂ := (hs.map ψ).const_mul d
  by_cases hz : T = 0
  · rw [(P.score_eq_bot sep).mpr hz, Q.sector_eq_bot.mpr hz, embedBot_bot,
        EReal.bot_mul_coe_of_pos hd]
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (mt (P.score_eq_bot sep (s := s)).mp hz)
  obtain ⟨b,hb⟩ : ∃ b : ℝ, (b : EReal) = Q.sector L₂ s₂ T :=
    ⟨_, EReal.coe_toReal (Q.sector_ne_top _ _ _) (mt Q.sector_eq_bot.mp hz)⟩
  rw [← ha, ← hb, embedBot_coe, ← EReal.coe_mul]
  congr 1
  suffices wiggle : ∀ ε : ℝ, 0 < ε → |a*d - b| ≤ ε*d by
    by_contra h
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
    have hle := wiggle ((|a*d - b|/2) / d) (div_pos (half_pos hpos) hd)
    rw [div_mul_cancel₀ _ hd.ne'] at hle
    linarith
  intro ε he
  obtain ⟨f,hf,h⟩ := twist large hs.toView he
  have nz x := (h x).1
  let U x := T x * f x
  have fwd x : U x = T x * f x := rfl
  have back x : T x = U x * (f x)⁻¹ := by rw [fwd,mul_inv_cancel_right₀ (nz x)]
  have z : U ≠ 0 := fun hu => hz (funext fun x => by rw [back,hu]; simp)
  let r := P.real L₁ U
  have val : P.val L₁ U = ↑r := by
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp (mt (P.val_eq_bot (L := L₁)).mp z)
    simp [r, Price.real, ← hc]
  have eq : r*d = Q.real L₂ U := matchPrice _
  have al : r + -ε ≤ a := by
    have l := hw_le P na hs₁ (.const (-ε)) (hf.map φ) nz
      (fun x => by linarith [(h x).2.2]) fwd
    rwa [P.score_const_layout, val, ← ha, ← WithBot.coe_add, WithBot.coe_le_coe] at l
  have au : a ≤ r := by
    have l := hw_le P na (.const 0) hs₁ ((inverse hf).map φ)
      (fun x => inv_ne_zero (nz x)) (fun x => by rw [wage_inv]; linarith [(h x).2.1]) back
    rwa [P.score_const_layout, val, ← ha, WithBot.coe_zero, add_zero, WithBot.coe_le_coe] at l
  have bl : r*d + (-ε*d) ≤ b := by
    have l := rc_le Q (t := fun _ => -ε*d) hs₂ (hf.map ψ) (fun x => by
      rw [rel]; unfold s₂
      linarith [mul_le_mul_of_nonneg_left (h x).2.2 hd.le]) fwd
    rwa [Q.sector_const_score _ _ z, ← eq, ← hb, EReal.coe_le_coe_iff] at l
  have bu : b ≤ r*d := by
    have l := rc_le Q (t := s₂) (.const L₂ 0) ((inverse hf).map ψ) (fun x => by
      rw [rel,wage_inv]; unfold s₂
      linarith [mul_le_mul_of_nonneg_left (h x).2.1 hd.le]) back
    rwa [Q.sector_const_score _ _ z, add_zero, ← eq, ← hb, EReal.coe_le_coe_iff] at l
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right al hd.le, bu]
  · linarith only [mul_le_mul_of_nonneg_right au hd.le, bl]

end Twist

/-! ## Landing -/

lemma landing [ScoreAPI] : p.Landing (normalized p hd j) where
  rests g hg {_} _ L T := by
    have h := compat p hd j (LinearIsometry.id) hg L T
    rwa [show L.map (LinearIsometry.id) = L from L.map_id] at h
  lands g hg U := by
    let i := Aero.Inner.fin v.2
    have rel (x : Cp v.1) :
        Real.log (i.w p.state x) = d * wage (ticketTariff v t hd) x := by
      rw [i.log_w]
      change 1 * Real.log (i.v x) / (t : ℝ) =
        d * ((1 / (t : ℝ) / d) * Real.log (i.v x))
      field_simp
    let ψ := fun x => D.a.site (g (d • x))
    let := i.algClosed
    apply ((U.push ψ d).tendsto_price_trim p.airPrice).congr
    intro k
    exact (bridge hd (normalized p hd j) id (NormedField.exists_lt_norm (Cp v.1) 1)
      p.airPrice rel (U.locY k) (cloud 1) ψ (cloudCompat p hd j hg _) _ (U.isScore_Y k)
      (U.val ∘ U.inc k)).symm

public theorem provide [ScoreAPI] : LandingTheorem := by
  intro E _ _ _ h D K _ B v t p d hd
  obtain ⟨j⟩ := deckEntry h
  exact ⟨_, landing p hd j⟩

end OAI.NumberTheory.BSD.RADCOM.TPM.LandingProof
