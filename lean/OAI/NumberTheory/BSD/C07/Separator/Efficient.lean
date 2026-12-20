module

public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C07.Profile.Law
public import OAI.NumberTheory.BSD.C04.Slot.API

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.Masks
variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr} {G : PhaseGroup}
variable (M : Masks x G) (l : Filter ℝ) {w : ℝ}

/-- Efficient vanishing near a set: successively as thickness goes to
zero and log-frequency goes to infinity. -/
def EfficientOn (D : (x.tape w).Cut) (s : Set (Z G)) : Prop :=
  ∃ U, IsOpen U ∧ s ⊆ U ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in l, ∀ Q : Profile G,
      (∀ z, Q z ≠ 0 → (Z.e t)⁻¹ * z ∈ U) → (∀ z, Q z ≤ h) →
        gap D (M.tapeKer w Q) ≤ ε * h

abbrev Efficient (D : (x.tape w).Cut) (z : Z G) : Prop :=
  M.EfficientOn l D {z}

variable {M l} {D D' : (x.tape w).Cut} {s s' : Set (Z G)}

theorem EfficientOn.mono (h : M.EfficientOn l D s) (le : D' ≤ D) : M.EfficientOn l D' s := by
  obtain ⟨U, op, sub, H⟩ := h
  refine ⟨U, op, sub, fun ε hε => ?_⟩
  filter_upwards [H ε hε] with h hh
  filter_upwards [hh] with t ht using
    fun Q hQ hQ' => (gap_mono_left le _).trans (ht Q hQ hQ')

theorem EfficientOn.sup (h : M.EfficientOn l D s) (h' : M.EfficientOn l D' s) :
    M.EfficientOn l (D ⊔ D') s := by
  obtain ⟨U, op, sub, H⟩ := h
  obtain ⟨U', op', sub', H'⟩ := h'
  refine ⟨U ∩ U', op.inter op', Set.subset_inter sub sub', fun ε hε => ?_⟩
  filter_upwards [H _ (half_pos hε), H' _ (half_pos hε)] with h hh hh'
  filter_upwards [hh, hh'] with t ht ht'
  intro Q hQ ub
  have b := add_le_add (ht Q (fun z hz => (hQ z hz).1) ub)
    (ht' Q (fun z hz => (hQ z hz).2) ub)
  simpa only [sup_idem, ← add_mul, add_halves] using (gap_sup_le ..).trans b

variable [A.Tensor] {V : PlaceEnv A pr} (hM : M.Base V) [GenericAPI]
include hM

theorem efficient_tapeKer_iff (P : Profile G) (z : Z G) :
    M.Efficient l (M.tapeKer w P) z ↔
    ∃ U ∈ 𝓝 z, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in l,
        ∀ Q : Profile G, (∀ y, y ∉ U → Q (Z.e t * y) = 0) → (∀ y, Q y ≤ h) →
          len (M.tapeKer w P) - len (M.tapeKer w (P ⊔ Q)) ≤ ε * h := by
  simp only [Efficient, EfficientOn, Set.singleton_subset_iff,
    hM.tape.tapeKer_sup, ← gap_eq]
  have e (U : Set (Z G)) (t : ℝ) (Q : Profile G) :
      (∀ y, y ∉ U → Q (Z.e t * y) = 0) ↔
        (∀ y, Q y ≠ 0 → (Z.e t)⁻¹ * y ∈ U) := by
    constructor
    · intro h y hy
      by_contra he
      exact hy (by simpa using h _ he)
    · intro h y hy
      by_contra he
      exact hy (by simpa using h _ he)
  simp_rw [e]
  constructor
  · rintro ⟨U,op,hz,H⟩
    exact ⟨U,op.mem_nhds hz,H⟩
  · rintro ⟨U,hU,H⟩
    refine ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr hU,fun ε hε => ?_⟩
    exact (H ε hε).mono fun _ hh => hh.mono fun _ ht Q hQ =>
      ht Q (fun y hy => interior_subset (hQ y hy))

theorem EfficientOn.union (h : M.EfficientOn l D s) (h' : M.EfficientOn l D s') :
    M.EfficientOn l D (s ∪ s') := by
  obtain ⟨U, op, sub, H⟩ := h
  obtain ⟨U', op', sub', H'⟩ := h'
  refine ⟨U ∪ U', op.union op', Set.union_subset_union sub sub', fun ε hε => ?_⟩
  filter_upwards [H _ (half_pos hε), H' _ (half_pos hε)] with h hh hh'
  filter_upwards [hh, hh'] with t ht ht'
  intro Q hQ ub
  let S := ((Z.e t)⁻¹ * ·) ⁻¹' U
  have ms : MeasurableSet S := op.measurableSet.preimage (by fun_prop)
  have a := ht (Q.cut S) (by
      intro z hz
      change z ∈ S
      by_contra he
      exact hz (by rw [Q.cut_apply _ ms, Set.indicator_of_notMem he]))
    (fun z => (Q.cut_le _ z).trans (ub z))
  have b := ht' (Q.cut Sᶜ) (by
      intro z hz
      rw [Q.cut_apply _ ms.compl] at hz
      have hz' : z ∈ Sᶜ := by
        by_contra he
        exact hz (Set.indicator_of_notMem he _)
      rw [Set.indicator_of_mem hz'] at hz
      exact (hQ z hz).resolve_left hz')
    (fun z => (Q.cut_le _ z).trans (ub z))
  have e : Q.cut S ⊔ Q.cut Sᶜ = Q := by
    ext z
    rw [Profile.sup_apply, Q.cut_apply _ ms, Q.cut_apply _ ms.compl]
    by_cases hz : z ∈ S <;> simp [hz, Q.nonneg]
  simpa only [inf_idem, ← hM.tape.tapeKer_sup, e, ← add_mul, add_halves] using
    (gap_inf_le ..).trans (add_le_add a b)

theorem EfficientOn.of_compact (hc : IsCompact s) (hne : s.Nonempty)
    (h : ∀ z ∈ s, M.Efficient l D z) :
    M.EfficientOn l D s := by
  apply hc.induction_on (p := M.EfficientOn l D)
  · obtain ⟨z,hz⟩ := hne
    obtain ⟨U, op, _, H⟩ := h z hz
    exact ⟨U, op, Set.empty_subset _, H⟩
  · rintro _ _ le ⟨U, op, sub, H⟩
    exact ⟨U, op, le.trans sub, H⟩
  · exact fun _ _ => EfficientOn.union hM
  · intro z hz
    obtain ⟨U, op, sub, H⟩ := h z hz
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (op.mem_nhds <| sub rfl), U, op, le_rfl, H⟩

omit hM [GenericAPI] in
theorem apart_shifts [l.NeBot] (hl : l ≤ atTop) (I : Band) {P : ℝ → Prop}
    (h : ∀ᶠ t in l, P t) :
    ∃ t : ℕ → ℝ, (∀ n, P (t n)) ∧ Pairwise (fun i j => (I.shift (t i)).Apart (I.shift (t j))) := by
  obtain ⟨a, ha⟩ := h.exists
  choose f hf hf' using fun b : ℝ => (h.and (hl <| eventually_ge_atTop (b + I.ell))).exists
  let t : ℕ → ℝ := Nat.rec a (fun _ => f)
  refine ⟨t, fun n => ?_, ?_⟩
  · cases n with
    | zero => exact ha
    | succ n => exact hf (t n)
  · have hm : Monotone t := monotone_nat_of_le_succ (fun n =>
      (le_add_of_nonneg_right I.ell_pos.le).trans (hf' (t n)))
    have aux (i j : ℕ) (hij : i < j) : I.hi + t i ≤ I.lo + t j := by
      have : t i + (I.hi - I.lo) ≤ t j := (hf' _).trans (hm (show i + 1 ≤ j from hij))
      linarith only [this]
    intro i j hij
    exact (lt_or_gt_of_ne hij).imp (aux i j) (aux j i)

variable [SlotAPI]

private theorem len_le_sum {ι : Type} [Fintype ι] (B : ι → Box)
    (ha : Pairwise fun i j => (B i).Apart (B j)) (hm : w ≤ ∑ i, (B i).m) :
    len D ≤ ∑ i, gap D (M.tapeKer w ((B i).profile G)) := by
  calc
    _ = len ((x.jointFiber B w).map D) :=
      (Hom.len_map_of_injective (hM.pre.jointFiber_injective ha hm) D).symm
    _ ≤ len (Cut.pi fun i => (x.eval (B i) w).fiber.map D) := by
      apply len_mono
      intro y hy
      obtain ⟨d,hd,rfl⟩ := Hom.mem_map.mp hy
      intro i
      exact Hom.mem_map.mpr ⟨d,hd,rfl⟩
    _ = _ := by simp_rw [Cut.len_pi, Hom.len_map, hM.tape.tapeKer_box]

theorem eq_bot_of_efficient [l.NeBot] (hl : l ≤ atTop) (hw : 0 < w)
    (h : ∀ g : G, M.Efficient l D (Z.mk 0 g)) :
    D = ⊥ := by
  obtain ⟨U, op, sub, H⟩ := EfficientOn.of_compact hM
    (isCompact_range (f := Z.mk (G := G) 0) (by fun_prop))
    (Set.range_nonempty _) (by rintro _ ⟨g,rfl⟩; exact h g)
  obtain ⟨I, hI⟩ : ∃ I : Band, I.zone G ⊆ U := by
    let f (p : ℝ × G) := Z.mk p.1 p.2
    obtain ⟨s,v,hs,_,hs0,hv,hsv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ))) isCompact_univ
      (op.preimage <| show Continuous f by fun_prop)
      (by rintro ⟨t,g⟩ ⟨ht,_⟩; cases ht; exact sub ⟨g,rfl⟩)
    obtain ⟨b,hb,hbs⟩ := exists_Ico_subset_of_mem_nhds
      (hs.mem_nhds <| hs0 (Set.mem_singleton 0)) (exists_gt _)
    refine ⟨⟨0,min b 0.54, lt_min hb (by norm_num), by rw [sub_zero]; exact min_le_right ..⟩, ?_⟩
    intro z hz
    rw [Band.mem_zone] at hz
    exact hsv (a := (z.t, z.g))
      ⟨hbs ⟨hz.1.le, hz.2.trans_le (min_le_left ..)⟩, hv (Set.mem_univ _)⟩
  apply len_eq_zero.mp
  refine le_antisymm ?_ (len_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let c := w / I.ell
  have hc : 0 < c := div_pos hw I.ell_pos
  have htend : Tendsto (fun n : ℕ => c / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn using div_pos hc (Nat.cast_pos.mpr hn)
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and
    (htend.eventually <| H _ (div_pos hε hc))).exists
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨t,ht,hapart⟩ := apart_shifts hl I hn'
  let B (i : Fin n) : Box := ⟨I.shift (t i), c / n, div_pos hc hn0⟩
  have ha : Pairwise fun i j => (B i).Apart (B j) :=
    fun _ _ hij => hapart (Fin.val_injective.ne hij)
  have hm : w ≤ ∑ i, (B i).m := by
    simp only [B, Box.m, Band.shift_ell, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hn0.ne']
    exact (div_mul_cancel₀ _ I.ell_pos.ne').ge
  refine (len_le_sum hM B ha hm).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ε / c * (c / n) := by
      refine Finset.sum_le_sum (fun i _ => ht i _ ?_ ((B i).profile_apply_le))
      intro z hz
      apply hI
      have hz' : z ∈ (B i).band.zone G := by
        by_contra he
        exact hz ((B i).profile_of_notMem he)
      rw [Band.mem_zone] at hz' ⊢
      change I.lo + t i < z.t ∧ z.t < I.hi + t i at hz'
      simp only [Z.t_mul, Z.t_inv, Z.t_e, neg_add_eq_sub]
      exact ⟨lt_sub_iff_add_lt.mpr hz'.1, sub_lt_iff_lt_add.mpr hz'.2⟩
    _ = ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_div_assoc, div_mul_cancel₀ _ hc.ne', mul_div_cancel₀ _ hn0.ne']

end OAI.NumberTheory.BSD.Masks
