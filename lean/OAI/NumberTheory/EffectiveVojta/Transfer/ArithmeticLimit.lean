module

public import OAI.NumberTheory.EffectiveVojta.Transfer.ArithmeticLimitData
public import OAI.NumberTheory.EffectiveVojta.Transfer.LimitingGloballyValuedField
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translation

/-!
# Constructing an arithmetic limit

Instantiate `Loeb.Costs` with the normalized mean on an internal number field,
and apply `exists_globallyValuedField`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel

namespace Build

variable {C : Type*} (M : ManySortedModel C)
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

-- A few additional first-order properties needed for the construction
def Extra : Prop :=
  (∀ (H : M.R) (c : M.Cost N) (r : M.R),
    M.Internal fun d => c ≤ d ∧ M.mean d / H ≤ r) ∧
  (∃ f : M.ty (N.place ⟶ₛ .real), ∀ v : M.Place N, f v = v.logP)

def extra : Event fun M : ManySortedModel C => Extra M N := by
  transfer
  intro c
  constructor
  · exact fun _ _ _ => ⟨_, fun _ => Iff.rfl⟩
  · exact ⟨_, fun _ => rfl⟩

variable {M N} [M.Basic] [M.NumberFieldTheory N] [M.Saturated]

omit [M.Basic] in
lemma sat {A : Fam C} (p : ℕ → M.ty A → Prop) (hp : ∀ i, M.Internal (p i))
    (h : ∀ n : ℕ, ∃ x, ∀ i < n, p i x) : ∃ x, ∀ i, p i x :=
  M.saturate p hp fun s => (h (s.sup id + 1)).imp fun _ hx i hi =>
    hx i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

variable {H : M.R}

def costs (X : Extra M N) (h : Unlimited H) : Loeb.Costs M.R (M.Cost N) (M.Place N) where
  mean := {
    toFun c := M.mean c / H
    map_add' := by simp [add_div]
    map_smul' := by simp [mul_div_assoc] }
  mean_mono := fun _ _ h' => div_le_div_of_nonneg_right (M.mean_mono h') h.nonneg
  eval v := {
    toFun c := c v
    map_add' := fun _ _ => Cost.add_apply ..
    map_smul' := fun _ _ => Cost.smul_apply .. }
  le := Cost.le_iff
  clip := M.exists_mask
  satCost a r := sat _ (fun _ => X.1 ..)
  satPlace b := sat (fun i v => 0 < b i v) fun i => by
    simpa only [Cost.zero_apply] using M.internal_cost_lt 0 (b i)

lemma exists_limit (X : Extra M N) {E : Type} [Field E] [Countable E]
    (φ : E →+* M.ty N) (h : Unlimited H)
    (hb : ∀ x, Modest H (M.height (φ x))) : Nonempty (Limit H φ) := by
  let L := costs X h
  let c := fun x => M.logAbs (φ x)
  have hm {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : c (x * y) = c x + c y := by
    simpa only [c, map_mul] using M.logAbs_mul ((map_ne_zero φ).mpr hx) ((map_ne_zero φ).mpr hy)
  have ha {x y : E} (hxy : x + y ≠ 0) (v) :
      c (x + y) v ≤ (c x v ⊔ c y v) + (c 2 v ⊔ 0) := by
    have h' : φ x + φ y ≠ 0 := by rw [← map_add]; exact (map_ne_zero φ).mpr hxy
    rw [sup_comm _ 0]
    simpa only [c, map_add, map_ofNat, Cost.add_apply, Cost.sup_apply, Cost.zero_apply] using
      Cost.le_iff.mp (M.logAbs_add_le h') v
  have prod (x : E) : L.mean (c x) = 0 := by
    change M.mean (M.logAbs (φ x)) / H = 0
    rw [mean_logAbs, zero_div]
  have norm (x : E) : L.mean |c x| = 2 * M.height (φ x) / H :=
    congrArg (· / H) (M.mean_abs_logAbs _)
  have bound (x : E) : Limited (L.mean |c x|) := by
    rw [norm]
    exact ((Limited.ofNat 2).mul_modest (hb x)).limited_div
  have tiny (x : E) (hx : Little H (M.height (φ x))) : Tiny (L.mean |c x|) := by
    rw [norm]
    exact ((Limited.ofNat 2).mul_little hx).tiny_div
  have two : Tiny (L.mean |c 2|) := by
    apply tiny
    rw [map_ofNat]
    exact (M.limited_height_natCast N 2).little h
  obtain ⟨D, G, hμ, ctrl, read, trivial⟩ := L.exists_globallyValuedField (inv_pos.mpr h.pos) h.tiny_inv
    c (by simp [c]) hm (fun _ _ => ha) prod bound two
  -- The log-prime cost, localized to the support
  obtain ⟨f, hf⟩ := X.2
  refine ⟨{
    unlimited := h
    V := D.Spot
    G := G
    spot := fun v => v.place
    scl := D.d
    scl_nonneg := D.nonneg
    scl_pos := fun v => v.pos
    τ := D.read (M.onSupport D.d f)
    τ_meas := D.measurable _
    τ_eq := ?_
    val := fun v x => ⟨v.pos, (ctrl x).modest _ (L.eval_mono _), (read v x).symm⟩
    trivial := fun x hx => trivial x (tiny x hx)
    ctrl := ctrl
    integral := ?_ }⟩
  · intro v
    have he : M.onSupport D.d f v.place = v.place.logP := by
      rw [onSupport_apply, ite_eq_right (show D.d v.place ≠ 0 from v.pos.ne'), hf]
    rw [← he]
    rfl
  · intro x g hx hg
    have he : D.read x = g := funext fun v => (hg v).eq
    rw [← he, hμ]
    exact ⟨D.integrable hx, h.pos, (modest_iff_limited_div h.pos).mpr (D.limited hx),
      (D.integral hx).symm⟩

end Build

end OAI.NumberTheory.EffectiveVojta.Transfer
