module

public import OAI.NumberTheory.BSD.C03.Lit.Cost

/-!
# Consequences of global cost bounds

* Global costs give local bounds, uniformly over places.
* For matrices having *some* cost, local bounds suffice for a proposed cost
  (only finitely many places can differ).
* No matrix of negative cost degree, except eventually zero.
* For degree-zero scalar costs inversion negates cost.
* Examples.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD.Lit.Space.Mat

variable {Ω Ω' F E : Amb} {p q : Option Nat.Primes}
variable {X Y Z W : Space} {d e : Budget Ω}
variable {A B : X.Mat Y}

theorem Bound.uniform [NumberField F] {b : World → ℝ}
    (h : A.Bound b) (hA : A.Over F) (hb : OnField F b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D in dlarge, ∀ w i j, w.v (A D i j) ≤ radius D (b w + ε) := by
  have hn : (0:ℝ) < (Module.finrank ℚ F : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Module.finrank_pos)
  filter_upwards [h.eventually (mul_pos hn (half_pos hε)), hA] with D hD hF w i j
  obtain ⟨g,fg,ng,sg,hg⟩ := hD
  by_contra! hx
  have hle : (w.spot F).weight * ε ≤ asum g := by
    refine single_le_asum _ fg ng (fun w' hw => ?_)
    have he : ∀ x : F, w.v x = w'.v x :=
      fun x => (w.spot_abs F x).symm.trans (hw x)
    rw [hb he, show w.v (A D i j) = w'.v (A D i j) from OnField.abs (hF i j) he] at hx
    exact le_of_not_gt fun h' =>
      hx.not_ge ((hg w' i j).trans (radius_mono (add_le_add_right h'.le _)))
  exact (mul_lt_mul_of_pos_left (half_lt_self hε) hn).not_ge
    ((mul_le_mul_of_nonneg_right (Spot.inv_finrank_le_weight _) hε.le).trans
      (hle.trans sg))

theorem Cost.uniform (h : A.Cost d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D in dlarge, ∀ w i j, w.v (A D i j) ≤ radius D (d w + ε) := by
  obtain ⟨F,-,nf,hA,hd⟩ := h.common_nf
  exact h.bound.uniform hA hd hε

theorem Cost.localBound (h : A.Cost d) (w : World) :
    A.localBound w.v (d w) :=
  fun _ hε => (h.uniform hε).mono fun _ hD => hD w

theorem Cost.localCost [NumberField Ω] (h : A.Cost d) (v : Spot Ω p) :
    A.localCost v (d v.world) :=
  ⟨h.over,h.localBound v.world⟩

theorem localBound_uniform [NumberField F] {b : World → ℝ}
    (hA : A.Over F) (hb : OnField F b)
    {P : World → Prop} (hP : OnField F P)
    (h : ∀ w : World, P w → A.localBound w.v (b w))
    (s : Finset (Option Nat.Primes)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D in dlarge, ∀ w : World, w.base ∈ s → P w →
      ∀ i j, w.v (A D i j) ≤ radius D (b w + ε) := by
  have H : ∀ᶠ D in dlarge, ∀ p ∈ s, ∀ v : Spot F p, P v.world →
      ∀ i j, v.world.v (A D i j) ≤ radius D (b v.world + ε) :=
    (eventually_all_finset s).mpr fun _ _ => eventually_all.mpr fun v =>
      eventually_all.mpr fun hv => (h _ hv).eventually hε
  filter_upwards [hA,H] with D hF hD w hw hw' i j
  have h' := hD _ hw (w.spot F) (by rwa [hP.spot_world]) i j
  rw [hb.spot_world, (OnField.abs (hF i j)).spot_world] at h'
  exact h'

/-- Patch a global estimate, paying a small extra on finitely many places. -/
theorem Bound.patch {b : World → ℝ} (s : Finset (Option Nat.Primes))
    (h : ∀ ε > 0, ∀ᶠ D in dlarge,
      ∃ g : World → ℝ, WFinite g ∧ (∀ w, 0 ≤ g w) ∧ asum g ≤ ε ∧
        ∀ w i j, w.v (A D i j) ≤ radius D (b w + g w +
          if w.base ∈ s then ε else 0)) :
    A.Bound b := by
  intro ε hε
  let δ := ε / (1 + s.card)
  have hδ : 0 < δ := by unfold δ; positivity
  let k : Budget ⊥ := δ • ∑ p ∈ s, Budget.rat p
  have hk (w : World) : k w = if w.base ∈ s then δ else 0 := by
    simp [k, Finset.sum_ite_eq]
  have hk' (w) : 0 ≤ k w := by
    rw [hk]; split; exact hδ.le; exact le_rfl
  have dk : asum k = δ * s.card := by
    change k.degree = _
    simp [k]
  filter_upwards [h δ hδ] with D hD
  obtain ⟨g,fg,ng,sg,hg⟩ := hD
  refine ⟨_,fg.add k.wFinite,fun w => add_nonneg (ng w) (hk' w),?_,?_⟩
  · rw [asum_add,dk]
    calc
      _ ≤ δ + δ * s.card := add_le_add sg le_rfl
      _ = δ * (1 + s.card) := by ring
      _ = ε := div_mul_cancel₀ _ (by positivity)
  · intro w i j
    rw [hk, ← add_assoc]
    exact hg w i j

theorem Bound.of_finite_support {b : World → ℝ} (s : Finset (Option Nat.Primes))
    (h : ∀ ε > 0, ∀ᶠ D in dlarge, ∀ w i j, w.v (A D i j) ≤ radius D (b w +
      if w.base ∈ s then ε else 0)) :
    A.Bound b := by
  apply patch s
  intro ε hε
  filter_upwards [h ε hε] with D hD
  exact ⟨_,WFinite.zero,fun _ => le_rfl,by rw [asum_zero]; exact hε.le,
    fun w i j => by rw [add_zero]; exact hD w i j⟩

theorem Bound.of_local [NumberField F] {b : World → ℝ}
    (hA : A.Over F) (hb : OnField F b)
    (h : ∀ w : World, A.localBound w.v (b w))
    (s : Finset (Option Nat.Primes))
    (h' : ∀ᶠ D in dlarge, ∀ w : World, w.base ∉ s →
      ∀ i j, w.v (A D i j) ≤ radius D (b w)) :
    A.Bound b := by
  apply of_finite_support s
  intro ε hε
  filter_upwards [localBound_uniform hA hb (OnField.const True) (fun w _ => h w) s hε,h']
    with D hD hD' w i j
  split
  · exact hD w ‹_› trivial i j
  · rw [add_zero]
    exact hD' w ‹_› i j

theorem Cost.of_localBound (h : A.Cost d)
    (hle : ∀ w, A.localBound w.v (e w)) :
    A.Cost e := by
  obtain ⟨F,-,i,hA⟩ := h.over_nf
  obtain ⟨E,-,j,he⟩ := e.over_nf
  refine ⟨h.over_nf, ?_⟩
  let s := d.support ∪ e.support
  apply Bound.patch s
  intro ε hε
  have h' := localBound_uniform (F:=F⊔E) (hA.mono le_sup_left) (he.mono le_sup_right)
    (OnField.const True) (fun w _ => hle w) s hε
  filter_upwards [h.bound.eventually hε,h'] with D hD hD'
  obtain ⟨g,fg,ng,sg,hg⟩ := hD
  refine ⟨g,fg,ng,sg, fun w i j => ?_⟩
  split
  · exact (hD' w ‹_› trivial i j).trans (radius_mono (add_le_add (le_add_of_nonneg_right (ng w)) le_rfl))
  · rename_i hw
    simp only [s, Finset.mem_union, not_or] at hw
    rw [add_zero,e.eq_zero_of_notMem_support _ hw.2, ← d.eq_zero_of_notMem_support _ hw.1]
    exact hg w i j

theorem Good.cost_iff_localBound (h : A.Good Ω) :
    A.Cost d ↔ ∀ w, A.localBound w.v (d w) := by
  obtain ⟨_,he⟩ := h.exists_cost
  exact ⟨fun hd w => hd.localBound w,he.of_localBound⟩

theorem Good.cost_iff_localCost [NumberField Ω] (h : A.Good Ω) :
    A.Cost d ↔ ∀ p (v : Spot Ω p), A.localCost v (d v.world) := by
  refine ⟨fun hd _ v => hd.localCost v, fun hd => h.cost_iff_localBound.mpr (fun w => ?_)⟩
  rw [← d.onField.spot_world w]
  exact (localCost.iff_of_abs_eq h.over (fun x => (w.spot_abs _ x).symm)).mp (hd _ (w.spot _))

private theorem normlog {x} (hx : x ∈ alg) (D : ℕ+) :
    WFinite (fun w => Real.log (w.v x) / K D) ∧
      asum (fun w => Real.log (w.v x) / K D) = 0 := by
  simp_rw [div_eq_mul_inv]
  refine ⟨(WFinite.log_v hx).mul_const _,?_⟩
  rw [asum_mul_const,asum_log_v hx]
  simp

theorem Cost.eventually_zero_of_degree_neg (h : A.Cost d) (hd : d.degree < 0) :
    ∀ᶠ D in dlarge, A D = 0 := by
  obtain ⟨F,-,nf,hF⟩ := h.over_nf
  filter_upwards [hF,h.bound.eventually (half_pos (neg_pos.mpr hd))] with D hD hD'
  obtain ⟨g,fg,-,sg,hg⟩ := hD'
  ext i j
  rw [Matrix.zero_apply]
  by_contra hx
  obtain ⟨fx,sx⟩ := normlog (le_alg F (hD i j)) D
  have H := asum_mono fx (d.wFinite.add fg) (fun w =>
    (le_radius_iff (w.v.pos hx)).mp (hg w i j))
  rw [sx,asum_add] at H
  change 0 ≤ d.degree + asum g at H
  linarith

theorem Cost.scalar_inv {x : ℕ+ → ℂ} (h : (Mat.scalar unit x).Cost d) (hd : d.degree = 0) :
    (Mat.scalar unit x⁻¹).Cost (-d) := by
  obtain ⟨F,hF,nf,hx⟩ := h.over_nf
  rw [Over.scalar_unit_iff] at hx
  refine ⟨⟨F,hF,nf,(Over.scalar_unit_iff _).mpr
    (hx.mono fun _ hD => F.inv_mem hD)⟩,(Bound.scalar_unit_iff _).mpr ?_⟩
  intro ε hε
  filter_upwards [hx,(Bound.scalar_unit_iff _).mp h.bound ε hε] with D hD hD'
  by_cases hx : x D = 0
  · exact ⟨_,WFinite.zero,fun _ => le_rfl,by rw [asum_zero]; exact hε.le,
      fun _ => by simp [hx,radius_nonneg]⟩
  obtain ⟨g,fg,ng,sg,hg⟩ := hD'
  obtain ⟨fx,sx⟩ := normlog (le_alg F hD) D
  refine ⟨_,(d.wFinite.add fg).sub fx,
    fun w => sub_nonneg.mpr ((le_radius_iff (w.v.pos hx)).mp (hg w)),?_,?_⟩
  · rw [asum_sub,asum_add,sx,show asum d = 0 from hd]
    simpa using sg
  · intro w
    rw [Pi.inv_apply,le_radius_iff (w.v.pos (inv_ne_zero hx)),map_inv₀,Real.log_inv,
      neg_div,Budget.neg_apply]
    linarith [ng w]

/-! ## Examples -/

theorem Bound.of_bounded_error {b g : World → ℝ} (fg : WFinite g)
    (h : ∀ᶠ D in dlarge, ∀ w i j,
      w.v (A D i j) ≤ Real.exp ((K D : ℝ) * b w + g w)) :
    A.Bound b := by
  let k := fun w => g w ⊔ 0
  have fk : WFinite k := fg.max WFinite.zero
  intro ε hε
  filter_upwards [h,K_cast_tendsto.eventually (eventually_ge_atTop (asum k / ε))]
    with D hD hD'
  have hK := K_cast_pos D
  refine ⟨_,fk.mul_const (K D : ℝ)⁻¹,
    fun w => mul_nonneg le_sup_right (inv_nonneg.mpr hK.le),?_,?_⟩
  · rw [asum_mul_const, ← div_eq_mul_inv, div_le_iff₀ hK, _root_.mul_comm]
    exact (div_le_iff₀ hε).mp hD'
  · intro w i j
    refine (hD w i j).trans (Real.exp_le_exp.mpr ?_)
    rw [_root_.mul_add,mul_left_comm _ (k w),mul_inv_cancel₀ hK.ne']
    simpa using (show g w ≤ k w from le_sup_left)

open IntermediateField in
theorem Cost.of_finite_values (s : Finset ℂ)
    (hs : ∀ x ∈ s, x ∈ Ω) (h' : ∀ x ∈ s, x ∈ alg)
    (h : ∀ᶠ D in dlarge, ∀ i j, A D i j = 0 ∨ A D i j ∈ s) :
    A.Cost (0 : Budget Ω) := by
  constructor
  · refine ⟨adjoin ℚ (s : Set ℂ),adjoin_le_iff.mpr (fun x => hs x),
      numberField_adjoin s.finite_toSet h',h.mono fun D hD i j => ?_⟩
    rcases hD i j with ha | ha
    · rw [ha]; exact zero_mem _
    · exact subset_adjoin _ _ ha
  · let k := fun x (w : World) => Real.log (w.v x) ⊔ 0
    have fk : WFinite (fun w => ∑ x ∈ s, k x w) :=
      WFinite.sum fun x hx => (WFinite.log_v (h' x hx)).max WFinite.zero
    apply Bound.of_bounded_error fk
    filter_upwards [h] with D hD w i j
    by_cases hz : A D i j = 0
    · rw [hz,map_zero]; exact Real.exp_nonneg _
    simp only [Budget.zero_apply, MulZeroClass.mul_zero, zero_add]
    rw [← Real.log_le_iff_le_exp (w.v.pos hz)]
    exact le_trans (show _ ≤ k (A D i j) w from le_sup_left)
      (Finset.single_le_sum (f:=fun x => k x w) (fun _ _ => le_sup_right)
        ((hD i j).resolve_left hz))

theorem cost_const {x : ℂ} (hx : x ∈ Ω) (hx' : x ∈ alg) :
    (scalar X (fun _ => x)).Cost (0 : Budget Ω) := by
  apply Cost.of_finite_values {x} (by simpa using hx) (by simpa using hx')
  refine Eventually.of_forall fun _ i j => ?_
  by_cases h : i = j <;> simp [h]

theorem _root_.OAI.NumberTheory.BSD.Lit.v_le_one {x : ℂ} (hx : IsIntegral ℤ x)
    (w : World) (hw : w.base ≠ none) : w.v x ≤ 1 := by
  cases w with
  | inf => exact (hw rfl).elim
  | fin σ => exact finEmb_norm_le_one σ.toRingHom ⟨x,hx⟩

theorem _root_.OAI.NumberTheory.BSD.Lit.isIntegral_of_v_le_one {x : ℂ} (hx : x ∈ alg)
    (h : ∀ w : World, w.base ≠ none → w.v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨F,i,hF⟩ := exists_numberField hx
  suffices hx : IsIntegral ℤ (⟨x,hF⟩ : F) from hx.map F.val
  apply integral_of_fin
  intro p σ
  rw [← Spot.finite_abs, ← Spot.world_abs]
  exact h _ (by simp)

theorem Bound.of_integral {r : ℝ}
    (hI : ∀ᶠ D in dlarge, ∀ i j, IsIntegral ℤ (A D i j))
    (h : ∀ ε > 0, ∀ᶠ D in dlarge, ∀ w : World, w.base = none →
      ∀ i j, w.v (A D i j) ≤ radius D (r+ε)) :
    A.Bound (winf r) := by
  apply Bound.of_finite_support {none}
  intro ε hε
  filter_upwards [hI,h ε hε] with D hI hD w i j
  cases w with
  | inf σ =>
    simpa [winf,wbase] using hD (.inf σ) rfl i j
  | fin σ =>
    simpa [winf,wbase] using v_le_one (hI i j) (.fin σ) (by simp)

theorem Cost.of_integral [NumberField F] {r : ℝ} (hF : F ≤ Ω) (hA : A.Over F)
    (hI : ∀ᶠ D in dlarge, ∀ i j, IsIntegral ℤ (A D i j))
    (h : ∀ ε > 0, ∀ᶠ D in dlarge, ∀ w : World, w.base = none →
      ∀ i j, w.v (A D i j) ≤ radius D (r+ε)) :
    A.Cost (r • Budget.rat none : Budget Ω) :=
  of_bound ((Bound.of_integral hI h).mono (fun w => by
    cases w <;> simp [winf,wbase])) hA hF

/-- Integer-valued matrices of polynomial (or even sub-exponential) size. -/
theorem Cost.of_int
    (h : ∀ ε > 0, ∀ᶠ D in dlarge, ∀ i j, ∃ n : ℤ,
      A D i j = n ∧ |(n : ℝ)| ≤ radius D ε) :
    A.Cost (0 : Budget Ω) := by
  rw [← zero_smul ℝ (Budget.rat none : Budget Ω)]
  apply of_integral bot_le
  · filter_upwards [h 1 one_pos] with D hD i j
    obtain ⟨n,hn,-⟩ := hD i j
    rw [hn]; exact intCast_mem _ _
  · filter_upwards [h 1 one_pos] with D hD i j
    obtain ⟨n,hn,-⟩ := hD i j
    rw [hn]; exact isIntegral_algebraMap
  · intro ε hε
    filter_upwards [h ε hε] with D hD w hw i j
    obtain ⟨n,hn,hn'⟩ := hD i j
    rw [hn,zero_add]
    cases w with
    | fin => simp at hw
    | inf σ =>
      change ‖σ (n : ℂ)‖ ≤ _
      simpa using hn'

theorem cost_floor (r : ℝ) :
    (scalar unit (fun D => (⌊r * (D.val : ℝ)⌋ : ℤ))).Cost (0 : Budget Ω) := by
  apply Cost.of_int
  intro ε hε
  filter_upwards [eventually_mul_pow_le_radius hε (|r|+1) 1] with D hD i j
  refine ⟨⌊r * (D.val : ℝ)⌋, by cases i; cases j; simp, le_trans ?_ hD⟩
  calc
    _ ≤ |r * (D.val : ℝ)| + 1 := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (r * (D.val : ℝ)), Int.lt_floor_add_one (r * (D.val : ℝ))]
      · linarith [le_abs_self (r * (D.val : ℝ)), Int.floor_le (r * (D.val : ℝ))]
    _ ≤ _ := by
      have hK : (D.val : ℝ) ≤ K D := by
        exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) D.val)
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ D.val), pow_one,
        _root_.add_mul, _root_.one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hK (abs_nonneg _))
        (by exact_mod_cast one_le_K D)

end OAI.NumberTheory.BSD.Lit.Space.Mat

end
end
