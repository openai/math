module
public import OAI.NumberTheory.HeckeWeil.T.Cube.Base
public import OAI.NumberTheory.HeckeWeil.T.Norm.Op
public import OAI.NumberTheory.Transcendence.TensorRate.ProfileSpanProofs
public import OAI.NumberTheory.HeckeWeil.T.Width.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
import OAI.NumberTheory.Transcendence.TensorRate.JointConvexityProofs

/-!
# TensorPrice flat homogeneous price as exact price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft logBot expBot scaleBot)
open scoped Classical

namespace Convert

open Schanuel OAI.NumberTheory.Transcendence.TensorRate TensorPrice

variable {E K : Type} [Field K]
variable (p : TensorPrice.Price K E)
variable {X Y : Type} [Finite X] [Finite Y]

/-- Log quote in nats. -/
def v (L : Layout E X) (T : X → K) : WithBot ℝ :=
  logBot (p.ρ (Raw.of L T).obj)

lemma bot {L : Layout E X} {T : X → K} : v p L T = ⊥ ↔ T = 0 := by
  rw [v, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_eq_bot]
  change _ ↔ (Raw.of L T).val = 0
  rw [← Raw.obj_zero]
  exact ⟨fun h ↦ Classical.byContradiction fun g ↦ (p.pos_ρ g).ne' h, fun e => by rw [e, p.ρ_zero]⟩

lemma v_eq {T : X → K} (hT : T ≠ 0) (L : Layout E X) :
    v p L T = ↑(p (Raw.of L T).obj * Real.log 2) := by
  have ne : (Raw.of L T).obj ≠ 0 := mt Raw.obj_zero.mp hT
  rw [v, p.ρ_of ne, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot, ite_eq_right (by positivity), Real.log_rpow (by norm_num)]

lemma prod (L : Layout E X) (M : Layout E Y) (T U) :
    v p (L.prod M) (tmul T U) = v p L T + v p M U := by
  unfold v
  change logBot (p.ρ ((Raw.of L T).obj * (Raw.of M U).obj)) = _
  rw [p.ρ_mul, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_mul]

lemma res {L : Layout E X} {M : Layout E Y} {T U} (h : L.Res T M U) :
    v p M U ≤ v p L T :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_mono (p.nonneg_ρ _) (p.ρ_res (Obj.res_obj.mpr h))

lemma smul (L : Layout E X) (a : K) (T) :
    v p L (a • T) = (Tariff.cold K).scalar a + v p L T := by
  by_cases ha : a = 0
  · subst a; simp [bot]
  rw [Tariff.cold_scalar ha, zero_add]
  have g (b : K) (t) : v p L (b • t) ≤ v p L t := by
    rw [show b • t = (fun x => t x * b) from funext fun _ => mul_comm ..]
    exact res _ (Layout.res_mul t (L.pure_const b))
  exact le_antisymm (g ..) (by simpa [ha] using g a⁻¹ (a • T))

lemma linear {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    v p M (mv A T) ≤ v p L T + (Tariff.cold K).charge ((Tariff.cold K).op A) := by
  by_cases ha : A = 0
  · simp [ha, (bot p).mpr rfl]
  rw [← Tariff.feeOp, Tariff.cold_feeOp ha, add_zero]
  apply res
  let := Fintype.ofFinite X
  unfold mv
  simpa only [finsum_eq_sum_of_fintype, mul_comm] using Layout.res_pull_contract T
    (show (M.prod L).Local L Prod.snd from fun _ _ _ h => h.2) h

variable [NormedAddCommGroup E]

-- Via wire, as in OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement.
lemma move (hd : p.d = dist) (L : Layout E Y) (a b : E) (T) :
    v p ((Layout.atom b X).prod L) T ≤
      v p ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X)) := by
  by_cases hX : Nonempty X
  swap
  · have := not_nonempty_iff.mp hX
    rw [(bot p).mpr (Subsingleton.elim T _)]
    exact bot_le
  have nz : wire X K ≠ 0 := by
    let x := Classical.choice hX
    exact fun h => by simpa [wire] using congrFun h (x, x)
  have w : v p (Layout.wire a b X) (wire X K) = ↑(dist a b * Real.log (Nat.card X)) := by
    rw [v_eq p nz]
    change (↑(p (Raw.edge K a b X).obj * Real.log 2) : WithBot ℝ) = _
    rw [p.edge, hd, mul_assoc, bits, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  rw [← w, ← prod]
  apply res
  let := Fintype.ofFinite X
  let M := ((Layout.atom b X).prod L).prod (Layout.atom a X)
  have hf : M.Local (((Layout.atom a X).prod L).prod (Layout.wire a b X))
      (fun q => ((q.2, q.1.2), (q.2, q.1.1))) :=
    fun _ _ _ h => ⟨⟨h.2, h.1.2⟩, h.2, h.1.1⟩
  simpa [wire] using Layout.res_pull_contract (tmul T (wire X K)) hf (M.pure_const (1 : K))

lemma soft_eq {I : Type} [Fintype I] {w : ℝ} (hw : 0 ≤ w) (y : WithBot ℝ) (x : I → WithBot ℝ)
    (h : SoftEq w (expBot y) (fun i => expBot (x i))) : y = soft w x := by
  rcases hw.eq_or_lt with rfl | hw
  · rw [SoftEq, ite_eq_right (lt_irrefl _)] at h
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    apply eq_of_forall_ge_iff
    intro z
    rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot, h]
    simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot, true_and, Finset.sup_le_iff,
      Finset.mem_univ, forall_true_left]
  · rw [SoftEq, ite_eq_left hw] at h
    apply OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero hw.ne')
    apply OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
    have e (a : WithBot ℝ) : expBot (scaleBot w⁻¹ a) = expBot a ^ w⁻¹ := by
      cases a with
      | bot => exact (Real.zero_rpow (by positivity)).symm
      | coe a =>
        change Real.exp (w⁻¹ * a) = (Real.exp a) ^ w⁻¹
        rw [← Real.exp_mul, mul_comm]
    simpa only [OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hw.ne', e] using h

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma flat (hd : p.d = dist) (s : Finset E) :
    p.width (Subtype.val : s → E) = width s := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : PriceCorrespondence := PriceCorrespondence.holds
  let q : Rates K E := ⟨_, PriceCorrespondence.rates p⟩
  let f : ↥(Set.univ : Set E) → E := Subtype.val
  let g (x : s) : (Set.univ : Set E) := ⟨x, trivial⟩
  change q.width (f ∘ g) = _
  rw [FlatLaw.holds q Set.univ (convex_univ) f
    (by intro x y; change p.d _ _ = _; rw [hd]; rfl) g]
  rw [show Finset.univ.image (fun x => (g x : E)) = s from by ext; simp [g]]
  exact (width_W s).symm

/-- Convert a flat price to `Price`. -/
def price (hd : p.d = dist) : Price E (Tariff.cold K) where
  val := v p
  val_eq_bot := bot p
  val_tmul := prod p
  val_smul := smul p
  val_mv := linear p
  move := move p hd
  direct := by
    intro X I _ _ s L T hs hL hT
    have := hs.to_subtype
    rw [show (Tariff.cold K).c = 0 by simp, add_zero, ← flat p hd]
    apply soft_eq (p.nonneg _)
    simp_rw [v, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_logBot (p.nonneg_ρ _)]
    let : PriceCorrespondence := PriceCorrespondence.holds
    exact PriceCorrespondence.direct _ _ _ _ (fun x hx => ⟨⟨x, hL hx⟩, rfl⟩)
      fun i _ _ _ _ hx hy e => hT _ i.2 _ _ _ _ e hx hy

omit [FiniteDimensional ℝ E] in
lemma subadd (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p)
    {I : Type} (f g : I → E) (x) :
    p (Obj.map (f + g) x) ≤ p (Obj.map f x) + p (Obj.map g x) := by
  let t : ℝ := 1 / 2
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num [t]
  let h := (t • ·) ∘ (f + g)
  have k (i : I) : h i = AffineMap.lineMap (f i) (g i) t := by
    rw [AffineMap.lineMap_apply_module, show 1 - t = t by norm_num [t], ← smul_add]
    rfl
  let : PriceHull := PriceHull.holds
  have j := PriceHull.joint p x f g h t ht
    (by intro i; rw [hd, k, dist_left_lineMap, Real.norm_of_nonneg ht.1])
    (by intro i; rw [hd, k, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)])
  unfold h at j
  rw [← Obj.map_map, show p (Obj.map (t • ·) _) = _ from hp _ ht.1 _] at j
  unfold t at j
  linarith only [j]

/-- Convert a homogeneous flat price to `ExactPrice`. -/
def exactPrice (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p) :
    ExactPrice E K where
  toPrice := price p hd
  hom L T r hr := by
    change v p _ _ = scaleBot r (v p L T)
    by_cases h : T = 0
    · simp [h, (bot p).mpr rfl]
    rw [v_eq _ h, v_eq _ h, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
      show p (Raw.of (L.map (r • ·)) T).obj = r * p (Raw.of L T).obj
        from hp r hr.le (Raw.of L T).obj, mul_assoc]
  transl L T e := by
    change v p _ _ = v p L T
    by_cases h : T = 0
    · simp [h, (bot p).mpr rfl]
    let x := (Raw.of L T).obj
    have le (f : E → E) (c : E) : p (Obj.map (fun a => f a + c) x) ≤ p (Obj.map f x) := by
      simpa only [p.colocate, add_zero] using! subadd p hd hp f (fun _ => c) x
    rw [v_eq _ h, v_eq _ h]
    congr 2
    change p (Obj.map (· + e) x) = p x
    apply le_antisymm
    · simpa only [Obj.map_id] using! le id e
    · have b := le (· + e) (-e)
      rwa [show (fun a => a + e + -e) = id by funext; simp, Obj.map_id] at b

lemma real (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p) (L : Layout E X) (T : X → K) :
    (exactPrice p hd hp).real L T = p (Raw.of L T).obj * Real.log 2 := by
  change (v p L T).unbotD 0 = _
  by_cases h : T = 0
  · rw [(bot p).mpr h, WithBot.unbotD_bot, Raw.obj_zero.mpr h, p.zero, zero_mul]
  rw [v_eq _ h, WithBot.unbotD_coe]

end Convert

end OAI.NumberTheory.HeckeWeil.T
