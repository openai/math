module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Prism
public import OAI.NumberTheory.HeckeWeil.AR.Gap
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Slip
import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Sheet
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open OAI.NumberTheory.HeckeWeil.AR Finset

/-- A grid with first-axis packets as prescribed and a cut per label
(multiple occurrences allowed) on the other axis. -/
@[expose] public def weft {L Λ ι : Type*} [Lattice L] [OrderBot L]
    (P : Λ → ℝ → L) (t : ℝ) (s : Finset ι) (g : ι → Λ) (X : ι → L) : L :=
  s.sup fun i => P (g i) t ⊓ X i

variable {L Λ ι ι' : Type*} [ValLat L] [OrderBot L]
  {hi d w : L} {P Q : Λ → ℝ → L}
  {s : Finset ι} {g : ι → Λ} {X : ι → L} {s' : Finset ι'} {g' : ι' → Λ} {X' : ι' → L}
  {t : Finset Λ}

private def aux (P : Λ → ℝ → L) (t : Finset Λ) :=
  t.sup fun i => P i pack

private lemma tsum (ht : t.card = 20) : (∑ _i ∈ t, pack) = 1 - σ := by
  rw [sum_const, ht, nsmul_eq_mul]
  exact eq_sub_of_add_eq (by exact_mod_cast pack_eq)

private lemma pair (h : IsDFan hi 1 P) (ht : t.card = 20) {a : Λ} (ha : a ∉ t) :
    DFanPair 1 P (P a σ) (aux P t) :=
  h.pair_one ha σ_pos.le (fun _ _ => pack_pos.le) (by rw [tsum ht, add_sub_cancel])

omit [OrderBot L] in
private lemma mirror (hp : Prism len hi P Q d) : Prism len hi Q P d where
  le := hp.le
  cost := hp.cost
  left i := by rw [inf_comm]; exact hp.right i
  right i := by rw [inf_comm]; exact hp.left i
  meet i := by rw [inf_comm (Q _ _)]; exact hp.meet i

variable [IsModularLattice L]

private lemma stable (h : CompatibleDFans hi 1 1 P Q)
    (hx : ∀ i ∈ s, DFanStable hi 1 Q (X i)) (g : ι → Λ) (r) :
    DFanStable hi 1 Q (weft P r s g X) :=
  h.right.stable_sup fun i hi => (h.stable_left ..).inf (hx i hi)

private lemma ride (h : CompatibleDFans hi 1 1 P Q) (hp : Prism len hi P Q d)
    (hx : ∀ i ∈ s, DFanStable hi 1 Q (X i))
    (ht : t.card = 20) (hmiss : ∀ i ∈ s, g i ∉ t) :
    weft P δ s g X ≤ (d ⊓ weft Q σ s g X) ⊔ aux Q t := by
  refine Finset.sup_le fun i hi =>
    (((h.stable_left ..).inf (hx i hi)).splits (pair h.right ht (hmiss i hi))).le
      (le_trans (le_inf ?_ ?_) le_sup_left) (inf_le_right.trans le_sup_right)
  · exact (inf_le_inf inf_le_left le_rfl).trans (hp.left _)
  · refine le_trans ?_ (le_sup (f := fun i => Q (g i) σ ⊓ X i) hi)
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)

variable [Infinite Λ]

private lemma spectator (h : CompatibleDFans hi 1 1 P Q) (hp : Prism len hi P Q d)
    (hw : DFanStable hi 1 P w) (hw' : DFanStable hi 1 Q w)
    (ht : t.card = 20) :
    w ≤ (d ⊓ w) ⊔ aux P t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  obtain ⟨u, hu, hu'⟩ := t.finite_toSet.infinite_compl.exists_subset_card_eq n
  have hc : 1 ≤ ∑ _i ∈ u, δ := by
    rw [sum_const, nsmul_eq_mul, hu']
    exact (div_le_iff₀ δ_pos).mp hn.le
  conv_lhs => rw [← h.right.lower_cover hw' (fun _ _ => δ_pos.le) hc]
  refine Finset.sup_le fun i hi =>
    ((hw.inf (h.stable_right ..)).splits (pair h.left ht (hu hi))).le
      (le_trans (le_inf ?_ (inf_le_left.trans inf_le_left)) le_sup_left)
      (inf_le_right.trans le_sup_right)
  exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (hp.right _)

private lemma full (h : CompatibleDFans hi 1 1 P Q) (hp : Prism len hi P Q d)
    (ht : t.card = 20) :
    d ⊔ aux P t = hi := by
  have hw := spectator h hp h.left.stable_hi h.right.stable_hi ht
  rw [inf_eq_left.mpr hp.le] at hw
  exact le_antisymm (sup_le hp.le (Finset.sup_le fun _ _ => h.left.le ..)) hw

omit [IsModularLattice L] in
private lemma len_inf (hz : len (⊥ : L) = 0) (h : IsDFan hi 1 P) (hw : DFanStable hi 1 P w)
    (ht : t.card = 20) :
    len (w ⊓ aux P t) = len w * (1 - σ) := by
  rw [aux, h.rank_inf_join (.ofLen bot_le) hz hw]
  simp only [max_eq_right pack_pos.le, tsum ht, min_eq_right (sub_le_self _ σ_pos.le), div_one]

private lemma gap_aux (hz : len (⊥ : L) = 0) (h : IsDFan hi 1 P) {x : L}
    (hx : DFanStable hi 1 P x) (hw : DFanStable hi 1 P w)
    (ht : t.card = 20) :
    gap (x ⊔ aux P t) (w ⊔ aux P t) = σ * gap x w := by
  rw [gap_eq_sup, show (x ⊔ aux P t) ⊔ (w ⊔ aux P t) = (x ⊔ w) ⊔ aux P t from by
    rw [sup_sup_sup_comm, sup_idem], gap_eq_sup]
  linear_combination
    (len_val (x ⊔ w) (aux P t)) - (len_val w (aux P t)) -
    len_inf hz h (hx.sup hw) ht + len_inf hz h hw ht

omit [Infinite Λ] [IsModularLattice L] in
private lemma lower (hz : len (⊥ : L) = 0)
    (h : CompatibleDFans hi 1 1 P Q) (hp : Prism len hi P Q d)
    (ht : t.card = 20) :
    20 * ((pack * τ - 2 * τ ^ 2) * len hi) ≤ len ((d ⊓ aux P t) ⊓ aux Q t) := by
  let R (i) := d ⊓ (P i pack ⊓ Q i pack)
  have hi : t.SupIndep R := by
    have ht' : (∑ _i ∈ t, pack) ≤ 1 := by rw [tsum ht]; exact sub_le_self _ σ_pos.le
    exact (h.left.indep (fun _ _ => pack_pos.le) ht').mono fun _ _ =>
      inf_le_right.trans inf_le_left
  refine le_trans ?_ (len_mono (a := t.sup R) (Finset.sup_le fun i hi =>
    le_inf (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans
      (le_sup (f := fun i => P i pack) hi))))
      (inf_le_right.trans (inf_le_right.trans (le_sup (f := fun i => Q i pack) hi)))))
  rw [hi.len_sup_of_bot hz]
  simpa only [sum_const, ht, nsmul_eq_mul, Nat.cast_ofNat]
    using sum_le_sum (s := t) (fun i _ => hp.meet i)

private lemma small (hz : len (⊥ : L) = 0)
    (h : CompatibleDFans hi 1 1 P Q) (hp : Prism len hi P Q d)
    (ht : t.card = 20) :
    gap (d ⊓ aux P t) (aux Q t) ≤ σ * tol / 3 * len hi := by
  have hn : 2 * τ - σ - 20 * (pack * τ - 2 * τ ^ 2) ≤ σ * tol / 3 := by
    norm_num [tol, pack, σ, τ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (hz ▸ len_mono bot_le))
  have hl := len_inf hz h.left h.left.stable_hi ht
  rw [inf_eq_right.mpr (show aux P t ≤ hi from Finset.sup_le fun _ _ => h.left.le ..)] at hl
  have hv := len_val d (aux P t)
  rw [full h hp ht] at hv
  rw [gap_eq]
  linear_combination hp.cost + hl + hv + lower hz h hp ht

/-- Transfer an inclusion from grids on the surrogate fan `Q` to grids
on the vertical fan `P`, at the expense of a tiny error and smaller
vertical depth. -/
public theorem surrogate
    (hz : len (⊥ : L) = 0)
    (h : CompatibleDFans hi 1 1 P Q) (hp : Prism len hi P Q d)
    (hw : DFanStable hi 1 P w) (hw' : DFanStable hi 1 Q w)
    (hxp : ∀ i ∈ s, DFanStable hi 1 P (X i))
    (hxq : ∀ i ∈ s, DFanStable hi 1 Q (X i))
    (hxp' : ∀ i ∈ s', DFanStable hi 1 P (X' i))
    (hxq' : ∀ i ∈ s', DFanStable hi 1 Q (X' i))
    (he : weft Q σ s g X ⊓ weft Q σ s' g' X' ≤ w) :
    gap (weft P δ s g X ⊓ weft P δ s' g' X') w ≤ tol * len hi := by
  obtain ⟨t, ha, ht⟩ := ((s.finite_toSet.image g).union
    (s'.finite_toSet.image g')).infinite_compl.exists_subset_card_eq 20
  apply le_of_mul_le_mul_left _ σ_pos
  rw [← gap_aux hz h.right ((stable h hxq _ _).inf (stable h hxq' _ _)) hw' ht]
  refine (slip
    (ride h hp hxq ht (fun i hi hm => ha hm (Or.inl ⟨i, hi, rfl⟩)))
    (ride h hp hxq' ht (fun i hi hm => ha hm (Or.inr ⟨i, hi, rfl⟩)))
    ?_ (spectator h hp hw hw' ht)).trans ?_
  · obtain ⟨a, ha⟩ := t.finite_toSet.infinite_compl.nonempty
    have hc := pair h.left ht ha
    rw [← (((stable h.symm hxp g σ).splits hc).symm.inf_sup
      ((stable h.symm hxp' g' σ).splits hc).symm)]
    exact sup_le_sup_right he _
  · linear_combination 2 * small hz h.symm (mirror hp) ht + small hz h hp ht

end OAI.NumberTheory.BSD.RADCOM.Compare
