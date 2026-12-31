module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Tariff

/-!
# The ledger lemma

For two short relative changes with the second far to the right,
the scalar intersection is the contact tariff up to bounded
horizontal error. We give the direction using the distant estimate,
assuming the reverse (a consequence of jets).

Only scalar left inputs (boxes) are needed in the distant estimate:
allowing all good payments in the jet bound absorbs sub-boxes.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Set Surface Age Age.Score _root_.MeasureTheory TimeGroup Multiplicative

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {a b : ℝ} {f g : Age G}

local notation "X" => box (G := G) 0 a (a+spanLen)

private lemma short_box : Short a X := ⟨box_nonneg _ _ _, box_inPitch _ _ _⟩

section

variable (p : Nat.Primes)

private noncomputable def back (n : ℕ+) : TimeGroup G :=
  (ofAdd (n.val * logPrime p),1)⁻¹

private noncomputable def due (a : ℝ) (g : Age G) (n : ℕ+) (y : TimeGroup G) : ℝ :=
  let x := y * back p n
  u x * box 0 a (a+spanLen) x * g y

private lemma due_nonneg (h : Remote a b g) (n y) : 0 ≤ due p a g n y :=
  mul_nonneg (mul_nonneg (u_pos _).le (short_box.val _)) (h.val _)

private lemma due_box (z : PhasePair G p) (n : ℕ+) (hn : due p a g n (B.focal b z) ≠ 0) :
    B.focalIndex b z - n.val = B.focalIndex a z ∧
      due p a g n (B.focal b z) = fee B a b g X z := by
  let x := B.focal b z * back p n
  have hx : x.1.toAdd ∈ Ioc a (a + spanLen) := by
    by_contra h
    apply hn
    change u x * (X) x * _ = _
    rw [box_apply, ite_eq_right h, mul_zero, zero_mul]
  have e : (phaseLeg (B.phi p) (B.focalIndex b z - n.val) z).1.toAdd = x.1.toAdd := by
    simp [x,focal,phaseLeg_time,back]; ring
  have m : B.focalIndex b z - n.val = B.focalIndex a z := by
    rw [← B.leg_mem_iff]
    rw [window, mem_ofPred, e]
    exact ⟨hx.1, by linarith [span_pos,span_small,log_two_le_logPrime p,hx.2]⟩
  refine ⟨m,?_⟩
  rw [m] at e
  change (B.focal a z).1.toAdd = _ at e
  change u x * (X) x * _ = _
  rw [fee,tag,rayFactor,min_eq_right]
  · simp only [box_apply, u, e]
    field_simp [(splitRay_pos a).ne']
  · rw [u,e,splitRay,←Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith [hx.2])

private lemma due_sum (h : Remote a b g) (z : PhasePair G p) (t : Finset ℕ+) :
    ∑ n ∈ t, due p a g n (B.focal b z) ≤ fee B a b g X z := by
  by_cases ht : ∀ n ∈ t, due p a g n (B.focal b z) = 0
  · rw [Finset.sum_eq_zero ht]
    exact mul_nonneg (h.tag_nonneg ..) (short_box.val _)
  push Not at ht
  obtain ⟨n,hn,ne⟩ := ht
  obtain ⟨e,eq⟩ := due_box p z n ne
  rw [Finset.sum_eq_single_of_mem n hn, eq]
  intro m _ hne
  by_contra h
  apply hne
  exact PNat.coe_injective (by have := (due_box p z m h).1; omega)

private lemma due_int (n) : Integrable (due p a g n) (kappa G) := by
  obtain ⟨C,h⟩ := g.bounded
  have k := (X).integrable_u
  exact (((measurePreserving_mul_right (kappa G) (back p n)).integrable_comp
    k.aestronglyMeasurable).mpr k).mul_bdd g.measurable.aestronglyMeasurable (.of_forall h)

variable (B) [SecondCountableTopology G]

private lemma due_integral (h : Remote a b g) (n) :
    scalarFee X g p n = ∫ z, due p a g n (B.focal b z) ∂legMeasure G p := by
  rw [B.integral_focal b (due_int p n), setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← integral_mul_right_eq_self (due p a g n) (back p n)⁻¹]
    simp only [due, mul_inv_cancel_right, back, inv_inv, scalarFee, logPrime]
  · intro y hy
    simp only [due, h.window p y hy,mul_zero]

private lemma prime_le (h : Remote a b g) (t : Finset ℕ+) :
    ∑ n ∈ t, scalarFee X g p n ≤ ∫ z, fee B a b g X z ∂legMeasure G p := by
  have hint (n) := B.integrable_focal (p := p) b (due_int (a := a) (g := g) p n)
  simp_rw [due_integral B p h]
  rw [← integral_finsetSum t (fun n _ => hint n)]
  exact integral_mono (integrable_finsetSum _ (fun n _ => hint n))
    (fee_int _ _ _ _ (X).integrable) (fun z => due_sum p h z t)

end

variable [SecondCountableTopology G]

private lemma box_ledger (hd : B.score.Distant) (hk : B.goodᶜ.Finite) :
    ∃ C, ∀ b g, Remote a b g → ∃ s,
      B.score.I X g ≤ C * H g + tariff B a b g s X := by
  classical
  refine ⟨Real.exp ((a+spanLen)/2) * (10 + ∑ p ∈ hk.toFinset, logPrime p),
    fun b g h => ?_⟩
  obtain ⟨r,hr,hI⟩ := hd hk.toFinset a spanLen span_pos span_small b h.far g h.nn h.pitch
  let s := r.image Prod.fst
  let t := r.image Prod.snd
  have hs (p) (hp : p ∈ s) : p ∈ B.good := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    simpa using hr q hq
  refine ⟨s.subtype (· ∈ B.good), hI.trans (add_le_add le_rfl ?_)⟩
  calc
    _ ≤ ∑ q ∈ s ×ˢ t, scalarFee X g q.1 q.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun q hq => Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hq,Finset.mem_image_of_mem _ hq⟩
      · intro q _ _
        rw [due_integral B q.1 h]
        exact integral_nonneg (fun _ => due_nonneg q.1 h _ _)
    _ ≤ _ := by
      rw [Finset.sum_product', ← Finset.sum_subtype_of_mem _ hs]
      exact Finset.sum_le_sum fun p _ => prime_le B p h t

variable (B) in
/-- Jet coverage of the tariff on scalars. -/
@[expose] def Covers : Prop :=
  ∀ ⦃a b f g⦄, Short a f → Remote a b g → ∀ s,
    tariff B a b g s f ≤ B.score.I f g

lemma ledger (hd : B.score.Distant) (hk : B.goodᶜ.Finite) (h : Covers B)
    (k : Short a f) :
    ∃ C, ∀ b g, Remote a b g → ∃ s,
      B.score.I f g ≤ C * H g + tariff B a b g s f := by
  obtain ⟨D,hD,hf⟩ := k.pitch.packet
  obtain ⟨C,hC⟩ := box_ledger (a := a) hd hk
  refine ⟨D*C,fun b g hg => ?_⟩
  obtain ⟨s,hs⟩ := hC b g hg
  have kn : Short a (D • X - f) :=
    ⟨sub_nonneg.mpr ((le_abs_self _).trans hf),(short_box.pitch.smul D).sub k.pitch⟩
  have q := h kn hg s
  change tariff B a b g s (D • ⇑X - ⇑f) ≤ _ at q
  rw [tariff_sub _ _ _ _ _ ((X).integrable.smul _) f.integrable, tariff_smul,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at q
  exact ⟨s,by linarith only [q, mul_le_mul_of_nonneg_left hs hD]⟩

end OAI.NumberTheory.Langlands.BlochKato.Transverse
