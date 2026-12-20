module
public import OAI.NumberTheory.BSD.C10.DSL.ConfigOps
public import Mathlib.Analysis.SpecialFunctions.Exp
public import OAI.NumberTheory.BSD.Cat.FunDefs
public import OAI.NumberTheory.BSD.Prob.Penalty.OK
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Function

namespace OAI.NumberTheory.BSD.C10.Loss
variable {C : Stage} {X Y M M' H H' K K' : C.Obj}

/-- Loss due to pulling back through a new exit. -/
def fee (P : M.Cut → M'.Cut) (U : M.Cut) : ℝ := len U - len (P U)

/-- A pull-through-exit has cap-fee q at a specified target.
Namely, it costs (in rank) at least q there, up to a Lipschitz
error for nearby cuts. -/
def Capped (P : M.Cut → M'.Cut) (V : M.Cut) (q t : ℝ) : Prop :=
  ∀ U, 0 ≤ fee P U ∧
    q - t * (len V + len U - 2 * len (V ⊓ U)) ≤ fee P U

theorem capped_of_pressure {W : ℝ → Penalty M.Cut → ℝ}
    (P : M.Cut → M'.Cut) (V : M.Cut) (q : ℝ) {t c : ℝ} (h : PressureOK len W)
    (mask : ∀ U, fee P U = capCost len W U 1 c)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (htc : t ≤ c)
    (hq : capCost len W V t t = q) :
    Capped P V q t := by
  intro U
  rw [mask]
  refine ⟨h.capCost_nonneg _ zero_le_one (ht.trans htc),
    le_trans ?_ (h.capCost_mono _ (add_nonneg ht ht) ht₁ htc)⟩
  cash only [hq, h.capCost_move V U (add_nonneg ht ht)]

private theorem pre_len {f : X ⟶ₒ M} (h : Injective f) (U : M.Cut) :
    len (f.comap U) = len (f.range ⊓ U) := by
  rw [← f.map_comap, Obj.Hom.len_map_of_injective h]

/-- Key square. `f` is joint exit of previous shots over the base;
`g` is that exit with a new shot installed. Their ranges are related
by pullback through the new shot exit, hence we can charge the change
in loss at the intersection with the old joint range. -/
theorem charge [C.Strict] (f : X ⟶ₒ M) (g : Y ⟶ₒ M')
    (hf : Injective f) (hg : Injective g) (hv : Y.vol = X.vol)
    (P : M.Cut → M'.Cut) (inf_P : ∀ U V, P (U ⊓ V) = P U ⊓ P V)
    (sq : g.range ≤ P f.range)
    (h : ∀ U, 0 ≤ fee P U)
    (V : M.Cut) :
    fee P f.range = 0 ∧
      len (f.comap V) - len (g.comap (P V)) = fee P (f.range ⊓ V) := by
  have lf : len f.range = X.vol := Obj.Hom.len_map_of_injective hf ⊤
  have lg : len g.range = Y.vol := Obj.Hom.len_map_of_injective hg ⊤
  have eq : g.range = P f.range := by
    refine eq_of_len_eq sq (le_antisymm (len_mono sq) ?_)
    rw [lg, hv, ← lf]
    exact sub_nonneg.mp (h f.range)
  unfold fee
  rw [pre_len hf, pre_len hg, inf_P, ← eq, lf, lg, hv, sub_self]
  exact ⟨rfl, rfl⟩

private theorem split_len {j : K ⟶ₒ M} {p : M ⟶ₒ H} (e : j.LExact p)
    (U : M.Cut) :
    len (p.map U) + len (j.comap U) = len U := by
  rw [pre_len e.1, show j.range = p.ker from e.2, inf_comm]
  exact p.rank U

/-- Split off the heads of the previous exit portions from the rest. -/
theorem split
    {j : K ⟶ₒ M} {p : M ⟶ₒ H} (e : j.LExact p)
    {j' : K' ⟶ₒ M'} {p' : M' ⟶ₒ H'} (e' : j'.LExact p')
    (P : M.Cut → M'.Cut) (PH : H.Cut → H'.Cut) (PK : K.Cut → K'.Cut)
    (hm : Monotone P)
    (hp : ∀ V, P (p.comap V) = p'.comap (PH V))
    (hj : ∀ U, PK (j.comap U) = j'.comap (P U))
    (U : M.Cut) :
    fee PH (p.map U) + fee PK (j.comap U) ≤ fee P U := by
  unfold fee
  rw [sub_add_sub_comm, split_len e U, hj, ← split_len e' (P U)]
  refine sub_le_sub le_rfl (add_le_add (len_mono ?_) le_rfl)
  rw [p'.gc, ← hp]
  exact hm (p.gc.le_u_l _)

private theorem mono_P (P : M.Cut → M'.Cut) (inf_P : ∀ U V, P (U ⊓ V) = P U ⊓ P V) :
    Monotone P := by
  intro U V h; rw [← inf_eq_left, ← inf_P, inf_eq_left.mpr h]

theorem fee_submod (P : M.Cut → M'.Cut) (inf_P : ∀ U V, P (U ⊓ V) = P U ⊓ P V)
    (U V : M.Cut) :
    fee P (U ⊓ V) + fee P (U ⊔ V) ≤ fee P U + fee P V := by
  have h : len (P U ⊔ P V) ≤ len (P (U ⊔ V)) :=
    len_mono (sup_le (mono_P P inf_P le_sup_left) (mono_P P inf_P le_sup_right))
  unfold fee
  rw [inf_P]
  cash only [h, len_val U V, len_val (P U) (P V)]

/-- An interval for the loss increment `L`, given current loss `b`.
All lengths absolute (no normalization). `h` and `k` are cap-fees
on the head and kernel parts, `t` cap parameter, `v` fee on the
whole target. -/
structure Estimate (L b h k t v : ℝ) : Prop where
  nonneg : 0 ≤ L
  lower : h - t * b ≤ L
  upper : L ≤ v - k + t * b

theorem increment [C.Strict]
    (f : X ⟶ₒ M) (g : Y ⟶ₒ M')
    {j : K ⟶ₒ M} {p : M ⟶ₒ H} (e : j.LExact p)
    {j' : K' ⟶ₒ M'} {p' : M' ⟶ₒ H'} (e' : j'.LExact p')
    (head : Bijective (p.comp f))
    (hg : Injective g) (hv : Y.vol = X.vol)
    (P : M.Cut → M'.Cut) (PH : H.Cut → H'.Cut) (PK : K.Cut → K'.Cut)
    (inf_P : ∀ U V, P (U ⊓ V) = P U ⊓ P V)
    (hp : ∀ V, P (p.comap V) = p'.comap (PH V))
    (hj : ∀ U, PK (j.comap U) = j'.comap (P U))
    (sq : g.range ≤ P f.range)
    (V : M.Cut) (h k t : ℝ)
    (hh : Capped PH (p.map V) h t)
    (hk : Capped PK (j.comap V) k t) :
    Estimate
      (len (f.comap V) - len (g.comap (P V)))
      (len (p.map V) - len (f.comap V))
      h k t (fee P V) := by
  have hf : Injective f := fun _ _ hab => head.1 (congrArg p hab)
  have sp := split e e' P PH PK (mono_P P inf_P) hp hj
  have boundH U : fee PH (p.map U) ≤ fee P U :=
    (le_add_of_nonneg_right (hk _).1).trans (sp U)
  have boundK U : fee PK (j.comap U) ≤ fee P U :=
    (le_add_of_nonneg_left (hh _).1).trans (sp U)
  have nn U := (hh _).1.trans (boundH U)
  obtain ⟨zero,eq⟩ := charge f g hf hg hv P inf_P sq nn V
  rw [eq]
  refine ⟨nn _, ?_, ?_⟩
  · -- Charge projected intersection. No length lost in projecting the joint range.
    refine le_trans ?_ (boundH _)
    have capped := (hh (p.map (f.range ⊓ V))).2
    rw [inf_eq_right.mpr (p.map_mono inf_le_right), ← f.map_comap,
      ← Obj.Hom.comp_map, Obj.Hom.len_map_of_injective head.1] at capped
    rw [← f.map_comap, ← Obj.Hom.comp_map]
    cash only [capped]
  · -- Submodularity; charge kernel part of the span.
    have capped := (hk (j.comap (f.range ⊔ V))).2.trans (boundK _)
    rw [inf_eq_left.mpr (j.comap_mono le_sup_right)] at capped
    have proj : p.map (f.range ⊔ V) = ⊤ := by
      rw [Obj.Hom.map_sup]
      have top : p.map f.range = ⊤ :=
        (Obj.Hom.comp_map p f ⊤).symm.trans (Obj.Hom.range_eq_top.mpr head.2)
      rw [top, top_sup_eq]
    have lp : len (p.map (f.range ⊔ V)) = len f.range := by
      rw [proj]
      exact (Obj.Hom.vol_eq head).symm.trans (Obj.Hom.len_map_of_injective hf ⊤).symm
    have budget :
        len (j.comap V) + len (j.comap (f.range ⊔ V)) - 2 * len (j.comap V)
        = len (p.map V) - len (f.comap V) := by
      cash only [lp, split_len e (f.range ⊔ V), split_len e V, len_val f.range V, pre_len hf V]
    rw [budget] at capped
    cash only [fee_submod P inf_P f.range V, zero, capped]


/-! ### Summing increments -/

theorem idx_induction {motive : Idx → Prop}
    (emp : ∀ (I : Idx), IsEmpty I → motive I)
    (step : ∀ (I J : Idx) (g : J ↪ I) (j : Unit ↪ I),
      Partition g j → motive J → motive I)
    (I : Idx) : motive I := by
  refine (measure (fun J : Idx => Fintype.card J)).wf.induction I ?_
  intro K ih
  rcases isEmpty_or_nonempty K with h | ⟨⟨i⟩⟩
  · exact emp K h
  let J := Idx.of {k : K // k ≠ i}
  let g : J ↪ K := ⟨Subtype.val, Subtype.val_injective⟩
  let j : Unit ↪ K := ⟨fun _ => i, fun _ _ _ => rfl⟩
  have part : Partition g j :=
    ⟨fun k _ => k.property, fun k =>
      if h : k = i then .inr ⟨(), h.symm⟩ else .inl ⟨⟨k,h⟩, rfl⟩⟩
  refine step K J g j part (ih J ?_)
  change Fintype.card J < Fintype.card K
  rw [← Fintype.card_congr part.equiv, Fintype.card_sum, Fintype.card_eq_one_iff.mpr
      (show ∃ u : Unit, ∀ v, v = u from ⟨(), fun _ => rfl⟩)]
  exact Nat.lt_succ_self _

theorem estimate_of_mul {L b h k t v m : ℝ} (hm : 0 < m)
    (e : Estimate (m*L) (m*b) (m*h) (m*k) t (m*v)) : Estimate L b h k t v where
  nonneg := nonneg_of_mul_nonneg_right e.nonneg hm
  lower := (mul_le_mul_iff_right₀ hm).mp (by cash only [e.lower])
  upper := (mul_le_mul_iff_right₀ hm).mp (by cash only [e.upper])

structure Budget (L lo hi err : ℝ) : Prop where
  nonneg : 0 ≤ L
  lower : lo - err*L ≤ L
  upper : L ≤ hi + err*L

private theorem Budget.step {b lo hi err b' h k t v a : ℝ} (ind : Budget b lo hi err)
    (step : Estimate (b' - b) b h k t v)
    (he : 0 ≤ err + t) (ha : v - k ≤ a) :
    Budget b' (lo + h) (hi + a) (err + t) := by
  have grow := sub_nonneg.mp step.nonneg
  have err' := mul_le_mul_of_nonneg_left grow he
  exact ⟨ind.nonneg.trans grow, by cash only [err', ind.lower, step.lower],
    by cash only [err', ha, ind.upper, step.upper]⟩

private theorem splitSum {I J : Idx} {g : J ↪ I} {j : Unit ↪ I}
    (part : Partition g j) (x : I → ℝ) :
    ∑ i, x i = ∑ i, x (g i) + x (j ()) := by
  rw [← part.equiv.sum_comp x, Fintype.sum_sum_type]
  simp

/-- Telescope along subbatches. Here `b I f` is the loss after adding
queries indexed by `I` via the injection `f`. -/
theorem telescope (K : Idx) (b : ∀ I : Idx, (I ↪ K) → ℝ)
    (h a : K → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (emp : ∀ (I : Idx) f, IsEmpty I → b I f = 0)
    (step : ∀ (I J : Idx) (g : J ↪ I) (j : Unit ↪ I), Partition g j → ∀ (f : I ↪ K),
      ∃ k v, v - k ≤ a (f (j ())) ∧
        Estimate (b I f - b J (g.trans f)) (b J (g.trans f)) (h (f (j ()))) k t v) :
    Budget (b K (.refl _)) (∑ i, h i) (∑ i, a i) (Fintype.card K * t) := by
  suffices ∀ I : Idx, ∀ f : I ↪ K,
      Budget (b I f) (∑ i, h (f i)) (∑ i, a (f i)) (Fintype.card I * t) from this K (.refl _)
  apply idx_induction
  · intro I hi f
    rw [emp I f hi, Fintype.sum_empty, Fintype.sum_empty]
    constructor <;> simp
  intro I J g j part ih f
  obtain ⟨k,v,ha,e⟩ := step I J g j part f
  rw [splitSum part, splitSum part (fun i => a (f i)), ← Fintype.card_congr part.equiv,
    Fintype.card_sum]
  have : Fintype.card Unit = 1 := by simp
  rw [this, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact (ih (g.trans f)).step e
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) ht) ha

section Copies
variable (D : Idx) {N : ℕ} {A δ : ℝ} (hN : 0 < N)
include hN

private theorem bound_exp (hA : 0 ≤ A)
    (J : Idx) (g : J ↪ D × Fin N) :
    (1 + A / N) ^ Fintype.card J ≤ Real.exp (Fintype.card D * A) := by
  have hc := Fintype.card_le_of_injective g g.injective
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  calc
    _ ≤ Real.exp (A/N) ^ Fintype.card J := by
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ Real.exp (A/N) ^ (Fintype.card D * N) :=
      pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hc
    _ = _ := by
      rw [← Real.exp_nat_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by positivity)]

private theorem sum_copies (δ : ℝ) (F : D → ℝ) :
    ∑ i : D × Fin N, δ / N * F i.1 = δ * ∑ i, F i := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ _ : Fin N, δ / N * F i = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

theorem copies (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (b : ∀ I : Idx, (I ↪ D × Fin N) → ℝ)
    (F G : D → ℝ) (hFG : ∀ i, F i ≤ G i)
    (u : ℝ) (hu : 0 ≤ u)
    (emp : ∀ (I : Idx) f, IsEmpty I → b I f = 0)
    (step : ∀ (I J : Idx) (g : J ↪ I) (j : Unit ↪ I), Partition g j →
      ∀ (f : I ↪ D × Fin N),
        let L := (1 + A/N) ^ Fintype.card J
        let i := (f (j ())).1
        let τ := δ / N
        Estimate (b I f - b J (g.trans f)) (b J (g.trans f))
          (τ * F i) ((L-1)*(τ*F i)) (τ*u) (L*(τ*G i))) :
    Budget (b (.of (D × Fin N)) (.refl _))
      (δ * ∑ i, F i)
      (δ * ((∑ i, F i) + Real.exp (Fintype.card D * A) * ((∑ i, G i) - ∑ i, F i)))
      (Fintype.card D * δ * u) := by
  let R := Real.exp (Fintype.card D * A)
  let G' (i : D) := F i + R * (G i - F i)
  have sumG : ∑ i, G' i = (∑ i, F i) + R * ((∑ i, G i) - ∑ i, F i) := by
    unfold G'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have err : (Fintype.card (D × Fin N) : ℝ) * (δ / N * u) = Fintype.card D * δ * u := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc, ← mul_assoc _ _ u,
      mul_div_cancel₀ _ (by positivity), mul_assoc]
  rw [← sumG, ← sum_copies D hN, ← sum_copies D hN, ← err]
  refine telescope (.of (D × Fin N)) b (fun i => δ / N * F i.1)
    (fun i => δ / N * G' i.1) _ (by positivity) emp ?_
  intro I J g j part f
  refine ⟨_, _, ?_, step I J g j part f⟩
  unfold G'
  cash only [mul_le_mul_of_nonneg_right
    (show (1 + A / N) ^ Fintype.card J ≤ R from bound_exp D hN hA J (g.trans f))
    (mul_nonneg (show 0 ≤ δ / (N : ℝ) by positivity)
      (sub_nonneg.mpr (hFG (f (j ())).1)))]

end Copies
end OAI.NumberTheory.BSD.C10.Loss
